module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-! # Towers and Sat

* `TowerEnd.CommSat a f`: the tower operator commutes with the Sat operator
  on all live slots, with due regard to the shift.
* `TowerEnd.Simulates a f`: the Sat operator has nonnegative shift, and on
  all live slots it is the tower operation followed by an increase.
  Such a tower operation exists uniquely if the shift is invertible on slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.TowerEnd
open QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
  [Preadditive C] [HasCokernels C]
variable {F : T ⥤ C} {ps qs : List (Cut T)} {d e : T} {a b : TowerEnd F ps} {f : Sat F F d}

/-- Commutation on every live slot. -/
def CommSat (a : TowerEnd F ps) (f : Sat F F d) : Prop :=
  ∀ qs h, (f.qslot qs).append (slot qs h a) = (f.qslot qs).prepend (slot qs h a)

/-- Agreement on every live slot (after increasing by the fee). -/
structure Simulates (a : TowerEnd F ps) (f : Sat F F d) : Prop where
  nonneg : 0 ≤ d
  eq (qs : List (Cut T)) (h : Live F ps qs) :
    f.qslot qs = (Sat.ofNat (slot qs h a)).relax nonneg

/-- The given fee acts by monomorphisms on every live slot. -/
def RegFee (F : T ⥤ C) (ps : List (Cut T)) (d : T) : Prop :=
  ∀ qs (_ : Live F ps qs) x (hx : x ≤ x + d), Mono ((QSlot F qs).map (homOfLE hx))

def IsoFee (F : T ⥤ C) (ps : List (Cut T)) (d : T) : Prop :=
  ∀ qs (_ : Live F ps qs) x (hx : x ≤ x + d), IsIso ((QSlot F qs).map (homOfLE hx))

lemma IsoFee.reg (h : IsoFee F ps d) : RegFee F ps d := by
  intro qs hq x hx
  have := h qs hq x hx
  infer_instance

namespace CommSat

@[reassoc]
lemma app (h : CommSat a f) (hq : Live F ps qs) (x y : T) (i) :
    (f.qslot qs).app x y i ≫ (slot qs hq a).app y =
      (slot qs hq a).app x ≫ (f.qslot qs).app x y i :=
  congrArg (fun g => g.app x y i) (h qs hq)

lemma of_levels (h : ∀ n,
    let k := f.qslot (level ps n)
    k.append (atLevel n a) = k.prepend (atLevel n a)) : CommSat a f := by
  dsimp only at h
  intro qs hq
  obtain ⟨n,hn⟩ := hq.exists_level
  ext x y i
  simp only [Sat.append_app, Sat.prepend_app, slot_app]
  have he : (f.qslot _).app x y i ≫ TowerEnd.app _ (.level F ps n) y a =
      TowerEnd.app _ (.level F ps n) x a ≫ (f.qslot _).app x y i :=
    congrArg (fun g => g.app x y i) (h n)
  rw [← cancel_epi ((res F _ _ hn).app x), f.res_qslot_assoc _ _ hn hn,
    res_app _ _ _ (.level F ps n), res_app_assoc _ _ _ (.level F ps n),
    f.res_qslot _ _ hn hn, ← Category.assoc, he, Category.assoc]

lemma zero (ps) (f : Sat F F d) : CommSat (0 : TowerEnd F ps) f := by
  intro qs hq
  change (f.qslot qs).append (slot qs hq _).coeHom = (f.qslot qs).prepend (slot qs hq _).coeHom
  ext
  simp

lemma one (ps) (f : Sat F F d) : CommSat (1 : TowerEnd F ps) f := by
  intro qs hq
  change (f.qslot qs).append (slot qs hq _).coeHom = (f.qslot qs).prepend (slot qs hq _).coeHom
  ext
  simp [-End.one_def]

lemma add (h : CommSat a f) (h' : CommSat b f) : CommSat (a+b) f := by
  intro qs hq
  change (f.qslot qs).append (slot qs hq _).coeHom = (f.qslot qs).prepend (slot qs hq _).coeHom
  ext
  simp
  exact congrArg₂ _ (h.app hq ..) (h'.app hq ..)

lemma neg (h : CommSat a f) : CommSat (-a) f := by
  intro qs hq
  change (f.qslot qs).append (slot qs hq _).coeHom = (f.qslot qs).prepend (slot qs hq _).coeHom
  ext
  simp
  exact h.app hq ..

lemma mul (h : CommSat a f) (h' : CommSat b f) : CommSat (a*b) f := by
  intro qs hq
  ext
  simp [h'.app_assoc, h.app]

end CommSat

def commSatRing (ps) (f : Sat F F d) : Subring (TowerEnd F ps) where
  carrier := { a | CommSat a f }
  zero_mem' := .zero ps f
  one_mem' := .one ps f
  add_mem' := CommSat.add
  neg_mem' := CommSat.neg
  mul_mem' := CommSat.mul

namespace Simulates

@[reassoc]
lemma app (h : Simulates a f) (hq : Live F ps qs) (x y : T) (i : x + d ≤ y) :
    (f.qslot qs).app x y i =
      (slot qs hq a).app x ≫ (QSlot F qs).map
        (homOfLE ((le_add_of_nonneg_right h.nonneg).trans i)) :=
  congrArg (fun g => g.app x y i) (h.eq qs hq)

lemma relax (h : Simulates a f) (hle : d ≤ e) : Simulates a (f.relax hle) :=
  ⟨h.nonneg.trans hle, fun qs hq => by rw [Sat.relax_qslot, h.eq qs hq]; rfl⟩

lemma unique (h : Simulates a f) (h' : Simulates b f) (r : RegFee F ps d) : a = b := by
  apply slot_ext
  intro qs hq
  apply NatTrans.ext
  funext x
  have hx : x ≤ x + d := le_add_of_nonneg_right h.nonneg
  have := r qs hq x hx
  rw [← cancel_mono ((QSlot F qs).map (homOfLE hx)), ← h.app _ _ _ le_rfl, ← h'.app _ _ _ le_rfl]

lemma comp {g : Sat F F e} (h : Simulates a f) (h' : Simulates b g) :
    Simulates (b*a) (f.comp g) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, fun qs hq => ?_⟩
  rw [Sat.comp_qslot, map_mul]
  ext x y i
  rw [Sat.comp_app', h.app_assoc hq, h'.app hq, NatTrans.naturality_assoc, ← Functor.map_comp]
  simp only [Sat.relax_app, Sat.ofNat_app, End.mul_def, NatTrans.comp_app, Category.assoc]
  rfl

lemma exists_of_iso (ps) (f : Sat F F d) (hd : 0 ≤ d) (r : IsoFee F ps d) :
    ∃ a : TowerEnd F ps, Simulates a f := by
  let inc (qs) (x : T) := (QSlot F qs).map (homOfLE (show x ≤ x + d from le_add_of_nonneg_right hd))
  have iso (qs) (hq : Live F ps qs) (x) : IsIso (inc qs x) := r qs hq x _

  have ex (qs) (hq : Live F ps qs) x :
      ∃ g, g ≫ inc qs x = (f.qslot qs).app x _ le_rfl := by
    have := iso qs hq x
    exact ⟨(f.qslot qs).app x _ le_rfl ≫ inv (inc qs x), by simp⟩
  choose g hg using ex
  have fac (qs hq x y i) : g qs hq x ≫ (QSlot F qs).map
      (homOfLE ((le_add_of_nonneg_right hd).trans i)) = (f.qslot qs).app x y i := by
    rw [← (f.qslot qs).post le_rfl (homOfLE i), ← hg qs hq x]
    unfold inc
    rw [Category.assoc, ← Functor.map_comp]
    rfl
  let k (qs) (hq : Live F ps qs) : QSlot F qs ⟶ QSlot F qs := {
    app := g qs hq
    naturality := by
      intro x y i
      have := iso qs hq y
      rw [← cancel_mono (inc qs y), Category.assoc, hg, Sat.pre, Category.assoc]
      unfold inc
      rw [← Functor.map_comp]
      exact (fac ..).symm
  }
  refine ⟨TowerEnd.mk k ?_, hd, fun qs hq => ?_⟩
  · intro qs rs hq hr h
    ext x
    have := iso rs hr x
    rw [← cancel_mono (inc rs x)]
    dsimp only [k,NatTrans.comp_app]
    rw [Category.assoc,Category.assoc,hg, f.res_qslot _ _ h h, ← hg qs hq x]
    unfold inc
    rw [Category.assoc, NatTrans.naturality]
  · ext x y i
    exact (fac qs hq x y i).symm

lemma comm_of_commSat {c : TowerEnd F qs} (h : Simulates a f)
    (r : RegFee F ps d) (hc : CommSat c f) :
    Comm a c := by
  intro rs hp hq
  unfold Commute SemiconjBy
  apply NatTrans.ext
  funext x
  have hx : x ≤ x + d := le_add_of_nonneg_right h.nonneg
  have := r rs hp x hx
  rw [← cancel_mono ((QSlot F rs).map (homOfLE hx)), End.mul_def, End.mul_def,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, ← h.app _ _ _ le_rfl,
    ← hc.app hq, h.app_assoc hp, NatTrans.naturality, Category.assoc]

lemma commSat {g : Sat F F e} (h : Simulates a f)
    (r : RegFee F ps d)
    (hc : (f.comp g) = (g.comp f).relax (add_comm e d).le) :
    CommSat a g := by
  intro qs hq
  ext x y i
  simp only [Sat.append_app, Sat.prepend_app]
  have hx : y ≤ y + d := le_add_of_nonneg_right h.nonneg
  have := r qs hq y hx
  rw [← cancel_mono ((QSlot F qs).map (homOfLE hx)), Category.assoc, ← h.app _ _ _ le_rfl]
  have h₁ : x + d + e ≤ y + d := by rw [add_right_comm]; exact add_le_add_left i d
  have h₂ : x + (d + e) ≤ y + d := by rwa [← add_assoc]

  have he := congrArg (fun D => (D.qslot qs).app x _ h₂) hc
  rw [Sat.comp_qslot, Sat.relax_qslot, Sat.comp_qslot, Sat.relax_app,
    Sat.comp_app _ _ le_rfl h₁, Sat.comp_app _ _ i le_rfl, h.app_assoc hq, Sat.pre] at he
  rw [Category.assoc, Sat.post, he]

end Simulates

end BSD.SharedCat.TowerEnd

end OAI.NumberTheory.BirchSwinnertonDyer
