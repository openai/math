module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic

/-!
### Homogeneous isomorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
namespace BSD.SharedCat.Sat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e x y z : T}

/-- Invertible (at actual degree, no loss). -/
abbrev IsInvertible (f : Sat F G d) := IsIso f.asNat

namespace IsInvertible
variable {f : Sat F G d}

theorem app₀ (hf : f.IsInvertible) (x : T) : IsIso (f.app x _ le_rfl) :=
  inferInstanceAs (IsIso (f.asNat.app x))

theorem of_app₀ (h : ∀ x, IsIso (f.app x _ le_rfl)) : f.IsInvertible :=
  (NatTrans.isIso_iff_isIso_app f.asNat).mpr h

theorem app (hf : f.IsInvertible) (h : x+d ≤ y) (h' : y ≤ x+d) : IsIso (f.app x y h) := by
  rw [← f.post le_rfl (homOfLE h)]
  have : IsIso (homOfLE h) := .mk ⟨homOfLE h', Subsingleton.elim .., Subsingleton.elim ..⟩
  have := hf.app₀ x
  infer_instance

theorem app_eq (hf : f.IsInvertible) (h : x+d = y) : IsIso (f.app x y h.le) :=
  hf.app h.le h.ge

/-- Inverse Sat, with the inverse degree. -/
def inverse (hf : f.IsInvertible) : Sat G F (-d) where
  app y x h := letI := hf.app₀ x
    G.map (homOfLE (show y ≤ x+d by simpa only [← sub_eq_add_neg, sub_le_iff_le_add] using h))
      ≫ inv (f.app x _ le_rfl)
  pre _ _ := by rw [← G.map_comp_assoc]; rfl
  post {y x x'} h g := by
    have := hf.app₀ x'
    let j := homOfLE (add_le_add_left g.le d)
    rw [← cancel_mono (f.app x' _ le_rfl)]
    have hfg : F.map g ≫ f.app x' _ le_rfl = f.app x _ le_rfl ≫ G.map j := by
      rw [f.pre, f.post]
    rw [Category.assoc, hfg, Category.assoc, IsIso.inv_hom_id_assoc, ← G.map_comp,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl

@[reassoc]
theorem inverse_app (hf : f.IsInvertible)
    (h : x + -d ≤ y) (h' : y+d ≤ z) :
    hf.inverse.app x y h ≫ f.app y z h' =
      G.map (homOfLE ((show x ≤ y+d by simpa only [← sub_eq_add_neg, sub_le_iff_le_add] using h).trans h')) := by
  dsimp [inverse]
  rw [← f.post le_rfl (homOfLE h'), Category.assoc, IsIso.inv_hom_id_assoc, ← G.map_comp]
  rfl

@[reassoc]
theorem app_inverse (hf : f.IsInvertible)
    (h : x + d ≤ y) (h' : y + -d ≤ z) :
    f.app x y h ≫ hf.inverse.app y z h' =
      F.map (homOfLE ((show x ≤ y + -d by simpa only [← sub_eq_add_neg, le_sub_iff_add_le] using h).trans h')) := by
  have := hf.app₀ z
  rw [← cancel_mono (f.app z _ le_rfl), Category.assoc, inverse_app, f.post, f.pre]

theorem relax (hf : f.IsInvertible) (h : d ≤ e) (h' : e ≤ d) :
    (f.relax h).IsInvertible :=
  of_app₀ (fun x => hf.app _ (add_le_add_right h' x))

theorem comp {g : Sat G H e} (hf : f.IsInvertible) (hg : g.IsInvertible) :
    (f.comp g).IsInvertible := by
  refine of_app₀ fun x => ?_
  rw [Sat.comp_app']
  have := hf.app₀ x
  have := hg.app_eq (add_assoc x d e)
  infer_instance

theorem prepend (hf : f.IsInvertible) (g : H ⟶ F) [IsIso g] :
    (f.prepend g).IsInvertible := by
  refine of_app₀ fun x => ?_
  rw [Sat.prepend_app]
  have := hf.app₀ x
  infer_instance

theorem append (hf : f.IsInvertible) (g : G ⟶ H) [IsIso g] :
    (f.append g).IsInvertible := by
  refine of_app₀ fun x => ?_
  rw [Sat.append_app]
  have := hf.app₀ x
  infer_instance

theorem map {D : Type*} [Category* D] (hf : f.IsInvertible) (B : C ⥤ D) :
    (f.map B).IsInvertible := of_app₀ fun x => by
  have := hf.app₀ x
  exact inferInstanceAs (IsIso (B.map (f.app x _ le_rfl)))

theorem id (F : T ⥤ C) : (Sat.id F).IsInvertible := by
  refine of_app₀ fun x => ?_
  have L (y) (e : x+0 = y) : IsIso ((Sat.id F).app x y e.le) := by
    have ey : y=x := by rw [←e,add_zero]
    rw [Sat.id_app]
    subst ey
    simp
    infer_instance
  exact L _ rfl

theorem ofNat (f : F ⟶ G) [IsIso f] : (Sat.ofNat f).IsInvertible := (id G).prepend f

theorem nat {f : Sat F G 0} (hf : f.IsInvertible) : IsIso f.nat :=
  (NatTrans.isIso_iff_isIso_app _).mpr (fun x => hf.app_eq (add_zero x))

theorem iff_nat {f : Sat F G 0} : f.IsInvertible ↔ IsIso f.nat :=
  ⟨nat, fun h => by simpa using ofNat f.nat⟩

theorem iff_asNat' : f.IsInvertible ↔ IsIso f.asNat' := by
  constructor
  · exact fun h => (NatTrans.isIso_iff_isIso_app _).mpr (fun x => h.app_eq (sub_add_cancel x d))
  · intro h
    refine of_app₀ fun x => ?_
    suffices ∀ a b (e : a+d = b), IsIso (f.app a b e.le) from this _ _ rfl
    intro a b e
    have : a = b-d := eq_sub_of_add_eq e
    subst a
    exact (NatTrans.isIso_iff_isIso_app _).mp h _

theorem reindex₂ {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {e : U} (hf : f.IsInvertible) (i j : U ⥤ T)
    (h : ∀ x, i.obj x + d ≤ j.obj (x + e))
    (h' : ∀ x, j.obj (x + e) ≤ i.obj x + d) :
    (f.reindex₂ i j h).IsInvertible :=
  of_app₀ fun x => hf.app _ (h' x)

theorem invertedBy (hf : f.IsInvertible) : f.InvertedBy hf.inverse := by
  refine ⟨by simp, ?_, ?_⟩
  · ext; rw [comp_app', app_inverse]; rfl
  · ext; rw [comp_app', inverse_app]; rfl

end IsInvertible

variable {f : Sat F G d}

theorem InvertedBy.isInvertible_of_zero {g : Sat G F e} (h : f.InvertedBy g) (hh : d+e ≤ 0) :
    f.IsInvertible := .of_app₀ (fun _ => h.iso_app_zero hh _ le_rfl)

theorem InvertedBy.isInvertible {g : Sat G F (-d)} (h : f.InvertedBy g) :
    f.IsInvertible := h.isInvertible_of_zero (by simp)

theorem isInvertible_iff :
    f.IsInvertible ↔ ∃ g : Sat G F (-d), f.InvertedBy g :=
  ⟨fun hf => ⟨_,hf.invertedBy⟩, fun ⟨_,h⟩ => h.isInvertible⟩

namespace IsInvertible

theorem inverse_isInvertible (hf : f.IsInvertible) : hf.inverse.IsInvertible :=
  hf.invertedBy.symm.isInvertible_of_zero (by simp)

variable [HasZeroMorphisms C] [HasCokernels C]

theorem qslot (hf : f.IsInvertible) (ps : List (Cut T)) :
    (f.qslot ps).IsInvertible :=
  (hf.invertedBy.qslot ps).isInvertible

open QSlot

/-- Invertibility descends through compatible quotient slots. -/
theorem transfer (hf : f.IsInvertible) (ps : List (Cut T))
    {f' : Sat H K d} {a : F ⟶ H} {b : G ⟶ K}
    (ha : IsQuotient F ps a) (hb : IsQuotient G ps b)
    (h : ∀ x y e, a.app x ≫ f'.app x y e = f.app x y e ≫ b.app y) :
    f'.IsInvertible := by
  let i := ha.iso (π_isQuotient _ _)
  let j := hb.iso (π_isQuotient _ _)
  suffices e : f' = ((f.qslot ps).prepend i.hom).append j.inv by
    rw [e]
    exact ((hf.qslot ps).prepend _).append _
  ext x y e
  have := (ha x).epi
  rw [← cancel_epi (a.app x), h]
  simp [i,j]

end IsInvertible

open QSlot

variable [Preadditive C] [HasCokernels C]
variable {ps qs : List (Cut T)}

theorem IsInvertible.res (hf : (f.qslot ps).IsInvertible)
    (hF : Restr F ps qs) (hG : Restr G ps qs) :
    (f.qslot qs).IsInvertible :=
  hf.transfer qs (res_isQuotient hF) (res_isQuotient hG) (f.res_qslot _ _ _ _)

theorem IsInvertible.subset (hf : (f.qslot ps).IsInvertible) (h : ps ⊆ qs) :
    (f.qslot qs).IsInvertible :=
  hf.res (killed_of_subset _ h) (killed_of_subset _ h)

@[reassoc] theorem qslot_appendIso (f : Sat F G d) (ps qs : List (Cut T)) (x y : T) (h) :
    (f.qslot (ps ++ qs)).app x y h ≫ (appendIso G ps qs).hom.app y =
      (appendIso F ps qs).hom.app x ≫ ((f.qslot qs).qslot ps).app x y h := by
  rw [← cancel_epi ((π F (ps ++ qs)).app x),
      f.π_qslot_assoc, π_appendIso_hom_app_assoc, π_appendIso_hom_app,
      Sat.π_qslot, Sat.π_qslot_assoc]

theorem isInvertible_qslot_append :
    (f.qslot (ps ++ qs)).IsInvertible ↔ ((f.qslot qs).qslot ps).IsInvertible := by
  constructor
  · intro hf
    refine .of_app₀ (fun x => ?_)
    have := hf.app₀ x
    rw [← isIso_comp_left_iff ((appendIso F ps qs).hom.app x), ← qslot_appendIso]
    infer_instance
  · intro hf
    refine .of_app₀ (fun x => ?_)
    have := hf.app₀ x
    rw [← isIso_comp_right_iff _ ((appendIso G ps qs).hom.app _), qslot_appendIso]
    infer_instance

theorem IsInvertible.also (hf : (f.qslot ps).IsInvertible) (qs : List (Cut T)) :
    ((f.qslot qs).qslot ps).IsInvertible :=
  isInvertible_qslot_append.mp (hf.subset (List.subset_append_left ..))

end BSD.SharedCat.Sat

end OAI.NumberTheory.BirchSwinnertonDyer
