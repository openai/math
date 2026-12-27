module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PushSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExcursionTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Tester
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES

/-! Automatic parameter detection on measured sheaves. -/

/-!
### Attunes

Commutation with tower actions after an exact change of coefficients. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Sh QSlot

variable {I : Type}
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

variable {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {X : Sh I T C} (η : (push F).obj X ⟶ (push F).obj X)
variable {qs : List (Cut T)}

def onSlot (ps : List (Cut T)) :
    (push F).obj (QSlot X ps) ⟶ (push F).obj (QSlot X ps) :=
  (pushSlot F X ps).hom ≫ QSlot.map ps η ≫ (pushSlot F X ps).inv

def seatΓ [Finite I] : Γ X ⋙ F ⟶ Γ X ⋙ F :=
  (Γpush F _).hom ≫ Γmap η ≫ (Γpush F _).inv

def Attunes (a : TowerEnd X qs) : Prop :=
  ∀ (ps) (h : Live X qs ps),
    (push F).map (TowerEnd.slot ps h a) ≫ onSlot η ps =
      onSlot η ps ≫ (push F).map (TowerEnd.slot ps h a)

variable [Finite I] [LinearOrder I]

@[reassoc]
lemma onSlot_π (ps) :
    (push F).map (π X ps) ≫ onSlot η ps = η ≫ (push F).map (π X ps) := by
  rw [onSlot, pushSlot_hom_assoc, π_map_assoc, pushSlot_inv]

@[reassoc]
lemma onSlot_res {ps} (h : Restr X qs ps) :
    (push F).map (res X qs ps h) ≫ onSlot η ps =
      onSlot η qs ≫ (push F).map (res X qs ps h) := by
  rw [← cancel_epi ((push F).map (π X qs)), onSlot_π_assoc, ← (push F).map_comp_assoc,
    ← (push F).map_comp, π_res, onSlot_π]

lemma Attunes.of_level {a : TowerEnd X qs}
    (g : ∀ n, (push F).map (TowerEnd.atLevel n a) ≫ onSlot η _ =
      onSlot η _ ≫ (push F).map (TowerEnd.atLevel n a)) :
    Attunes η a := by
  intro ps h
  obtain ⟨n, r⟩ := h.exists_level
  have t : (push F).map (res X _ _ r) ≫ (push F).map (TowerEnd.slot ps h a) =
      (push F).map (TowerEnd.atLevel n a) ≫ (push F).map (res X _ _ r) := by
    rw [← (push F).map_comp, TowerEnd.res_slot _ _ _ (.level _ _ _), (push F).map_comp]
  rw [← cancel_epi ((push F).map (res X _ _ r)), ← Category.assoc, t, onSlot_res_assoc,
    Category.assoc, t, onSlot_res, ← Category.assoc, g, Category.assoc]

omit [AddCommGroup T] [IsOrderedAddMonoid T] [PreservesFiniteColimits F] [LinearOrder I] in
set_option backward.isDefEq.respectTransparency false in
lemma seatΓ_sq {Y : Sh I T C} (v : (push F).obj Y ⟶ (push F).obj Y) (a : X ⟶ Y) (x : T) :
    F.map ((Γmap a).app x) ≫ (seatΓ v).app x =
      (seatΓ η).app x ≫ F.map ((Γmap a).app x) ↔
    (Γmap ((push F).map a ≫ v)).app x = (Γmap (η ≫ (push F).map a)).app x := by
  have t : F.map ((Γmap a).app x) ≫ (Γpush F _).hom.app x =
      (Γpush F _).hom.app x ≫ (Γmap ((push F).map a)).app x :=
    NatTrans.congr_app (Γpush_naturality F a) x
  simp only [seatΓ, Γmap_comp, NatTrans.comp_app]
  rw [← cancel_mono ((Γpush F Y).hom.app x)]
  simp only [Category.assoc, Iso.inv_hom_id_app, t, Iso.inv_hom_id_app_assoc,
    Category.comp_id]
  rw [← Category.assoc, t, Category.assoc, cancel_epi]

@[reassoc]
lemma seatΓ_onSlot_π (ps) (x : T) :
    F.map ((Γmap (π X ps)).app x) ≫ (seatΓ (onSlot η ps)).app x =
      (seatΓ η).app x ≫ F.map ((Γmap (π X ps)).app x) :=
  (seatΓ_sq ..).mpr (by rw [onSlot_π])

variable {η}

omit [LinearOrder I] in

@[reassoc]
lemma Attunes.seatΓ_comm {a : TowerEnd X qs} (h : Attunes η a)
    (ps) (l : Live X qs ps) (x : T) :
    F.map ((Γmap (TowerEnd.slot ps l a)).app x) ≫ (seatΓ (onSlot η ps)).app x =
      (seatΓ (onSlot η ps)).app x ≫ F.map ((Γmap (TowerEnd.slot ps l a)).app x) :=
  (seatΓ_sq ..).mpr (by rw [h ps l])

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma seatΓ_under (ps) (x : T) :
    (seatΓ (onSlot η ps)).app x ≫ ((Txn.pushSlot F X ps).app x).hom =
      ((Txn.pushSlot F X ps).app x).hom ≫ (Γmap (QSlot.map ps η)).app x := by
  let e := pushSlot F X ps
  have sq : onSlot η ps ≫ e.hom = e.hom ≫ QSlot.map ps η := by
    simp [onSlot, e]
  rw [Txn.pushSlot, Txn.viaPush_def]
  change _ ≫ ((Γpush F _).hom.app x ≫ (Γmap e.hom).app x) =
    ((Γpush F _).hom.app x ≫ (Γmap e.hom).app x) ≫ _
  simp only [seatΓ, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← NatTrans.comp_app (Γmap _), ← Γmap_comp, sq, Γmap_comp, NatTrans.comp_app]

end BSD.P3.Timepiece.Escapement

end

/-!
### Hears

Automatic control of the scalar operators after exact realization. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits

open P2 SharedCat Log Refinement Sh QSlot

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable {M : Refinement R z p p} {n : ℕ} {B : AxBlock (Axis z) I}

set_option quotPrecheck false in
local notation "X" => (M.fplus n).mat B

variable {C : Type*} [Category.{0} C] [Abelian C]
variable {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ C}
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (η : End ((Sh.push F).obj ((M.fplus n).mat B)))

def Hears : Prop :=
  ∀ i b, Attunes η.coeHom ((M.phaseActions n B).act i b)

variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable [PreservesColimitsOfShape (Cut ℝ) F]

set_option quotPrecheck false in
local notation "ℓ(" i ", " k ")" => level [expPin p i 1] k

lemma Hears.test
    (tst : ∀ i b k D, Twist.Wide D → Epi ((Γmap (π X ℓ(i,k))).app D) →
      (reps _).essImage ((Γ (QSlot X ℓ(i,k))).obj D) →
      let q := F.map ((Γmap (π X ℓ(i,k))).app D)
      let a := F.map ((Γmap (TowerEnd.atLevel k ((M.phaseActions n B).act i b))).app D)
      ∀ t, q ≫ t = (seatΓ η.coeHom).app D ≫ q → a ≫ t = t ≫ a) :
    Hears η := by
  intro i b
  refine Attunes.of_level _ fun k => ?_
  have m := (M.fplus n).isPMat B
  have l : Regular X ℓ(i,k) :=
    ((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _
  have sh := (m.qslot l).toIsSheaf.push F
  refine sh.ext_high sh ?_
  filter_upwards [(atlas (RefinedPole p)).wide_high, (m.qslot l).repr_high,
    l.epi_high m.conc_high] with D hw hr he
  exact (seatΓ_sq ..).mp (tst i b k D hw he hr _ (seatΓ_onSlot_π η _ _))

theorem hears [Nontrivial I] : Hears η := by
  have : F.Additive := Functor.additive_of_preserves_binary_products _
  refine Hears.test _ fun i b k D hw he hr t ht => ?_
  exact M.apd_additive n B i D hw _ he hr (.level X _ k) b F
    (Functor.whiskerLeft (wideTwists p I) (seatΓ η.coeHom)) t ht

end BSD.P3.Timepiece.Escapement

end

/-!
### Travel

Commutation with exact translations. Larger window ≫ restriction then increase. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log
open Sh QSlot
open scoped Cut

section

variable {I : Type} [Finite I] [LinearOrder I]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]
variable {X : Sh I T (Obj P)} {a b : Cut T} {u : TowerEnd X [a]}
variable {C : Type*} [Category* C] [Abelian C]
variable {F : Obj P ⥤ C} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {η : End ((push F).obj X)}

set_option backward.isDefEq.respectTransparency false in
theorem Attunes.travel (h : Attunes η.coeHom u)
    (e : Patch.Excursion u b) (dom : ∃ m : ℕ, b ≤ m • a) (reg : Regular X [b])
    (ps) (l : Live X [a] ps) :
    let f := (e.out l).push F
    f.append (onSlot η ps) = f.prepend (onSlot η ps) := by
  obtain ⟨m, bm⟩ := dom
  obtain ⟨k, r⟩ := l.exists_level
  let ws := [k • a + b]
  have lw : Live X [a] ws := by
    refine .single ⟨k+m, (killed _ List.mem_cons_self).mono ?_⟩
    rw [add_nsmul]; gcongr
  have t : Restr X ws [k • a] :=
    fun _ hx => List.mem_singleton.mp hx ▸ (killed _ List.mem_cons_self).mono le_self_add

  apply Sat.ext'
  intro x
  let y := x + -b.val
  have xy : y ≤ x := add_le_of_nonpos_right (neg_nonpos.mpr b.2)
  let G := (Functor.whiskeringRight (Chart I) _ _).obj F
  have : PreservesFiniteLimits G := by constructor; intro; intros; unfold G; infer_instance
  let M := (push F).map (res X ws ps (t.trans r))
  let f := (e.out l).push F
  let fw := (e.out lw).push F
  have mf : M.app x ≫ f.app x y le_rfl = fw.app x y le_rfl ≫ M.app y := by
    have g := congrArg G.map (e.out_res lw (t.trans r) x y le_rfl)
    rw [G.map_comp, G.map_comp] at g; exact g
  have mv (d) : M.app d ≫ (onSlot η ps).app d = (onSlot η ws).app d ≫ M.app d :=
    NatTrans.congr_app (onSlot_res η (t.trans r)) d
  change f.app x y le_rfl ≫ (onSlot η ps).app y =
    (onSlot η ps).app x ≫ f.app x y le_rfl
  rw [← cancel_epi (M.app x), ← Category.assoc, mf, Category.assoc, mv, ← Category.assoc (M.app x),
    mv, Category.assoc, mf, ← Category.assoc, ← Category.assoc]

  -- M after fw forces equality if after increase.
  have kill {Z} (α β : Z ⟶ ((push F).obj (QSlot X ws)).obj y)
      (hyp : α ≫ ((push F).obj (QSlot X ws)).map (homOfLE xy) =
        β ≫ ((push F).obj (QSlot X ws)).map (homOfLE xy)) :
      α ≫ M.app y = β ≫ M.app y := by
    let u : Step X y ws y [k • a] := Step.self.mpr t
    let v : Step X y [k • a] y ps := Step.self.mpr r
    have s : Stripe y x [k • a] ws [b] := .tail (by simp [y]) rfl
    have := (s.ses reg).mono
    have g : α ≫ G.map u.hom = β ≫ G.map u.hom := by
      rw [← cancel_mono (G.map (s.fst.step (F := X)).hom), Category.assoc, Category.assoc,
        ← G.map_comp, Step.hom_trans, Step.hom_eq_map]
      exact hyp
    have w := g =≫ G.map v.hom
    rw [Category.assoc, Category.assoc, ← G.map_comp, Step.hom_trans, Step.hom_eq_res] at w
    exact w
  apply kill
  rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, Sat.post, Category.assoc, Sat.post]
  have z := h _ lw
  rw [← e.exact] at z
  exact NatTrans.congr_app z x

end

open Refinement

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable {M : Refinement R z p p} {n : ℕ} {B : AxBlock (Axis z) I}

set_option quotPrecheck false in
local notation "X" => (M.fplus n).mat B

variable {C : Type*} [Category.{0} C] [Abelian C]
variable {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ C}
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (η : End ((Sh.push F).obj ((M.fplus n).mat B)))

open _root_.MeasureTheory MeasureTheory Common.Hodge

variable {η}

theorem Hears.travel (h : Hears η) (i : I)
    (v : SimpleFunc (Phase p) (TiltInt p)) (hv : ∀ᵐ q, v q ≠ 0)
    (ps) (l : Live X [expPin p i 1] ps) :
    let f := ((M.excursion n B i v hv).out l).push F
    f.append (onSlot η ps) = f.prepend (onSlot η ps) :=
  (h i _).travel _ (excursion_dom i v)
    (((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _) _ _

end BSD.P3.Timepiece.Escapement

end

end OAI.NumberTheory.BirchSwinnertonDyer
