module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-! Consequences of a duration: killing, monicity, and partial inverses. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open BSD.SharedCat
open scoped BSD.SharedCat.Cut

variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace BSD.SharedCat.Sat

variable {D : Type*} [Category* D] [Preadditive D]
variable {F : T ⥤ D} {a : Cut T}

set_option backward.isDefEq.respectTransparency false in
/-- From reverse saturation to an inverse of multiplication (up to integer). -/
theorem exists_mul_increase {n : ℕ} {f : Sat F F (-a.val)}
    (h : f.relax (neg_nonpos.mpr a.2) = n • id _) :
    ∃ g, QSlot.increase F a ≫ g = n • 𝟙 _ ∧ g ≫ QSlot.increase F a = n • 𝟙 _ := by
  let g : F ⟶ translateBack a.val ⋙ F :=
    { app := fun x => f.app x (x - a) (sub_eq_add_neg ..).ge
      naturality := by intros; rw [Functor.comp_map, pre, post]; rfl }
  have H (x : T) : f.app x x (add_le_of_nonpos_right (neg_nonpos.mpr a.2)) = n • 𝟙 _ := by
    have := congrArg (fun j => app j x x (by simp)) h
    simpa using this
  refine ⟨g, NatTrans.ext (funext fun x => ?_), NatTrans.ext (funext fun x => ?_)⟩
  · simp [g,QSlot.increase,QSlot.inc,H]
    rfl
  · simp [g,QSlot.increase,QSlot.inc,H]

end BSD.SharedCat.Sat

namespace BSD.P3.Patch.NatDuration

variable {C : Type} [Preorder C] {D : Type*} [Category* D]
variable {F : T ⥤ C ⥤ D} {f : F ⟶ F} {a : Cut T}

theorem factor_app (h : NatDuration f a) (x) :
    ∃ e : F.obj x ≅ F.obj (x - a), f.app x = e.hom ≫ QSlot.inc F a x := by
  obtain ⟨v,hv,rfl⟩ := h
  have he : x + -a.val = x - a := (sub_eq_add_neg ..).symm
  have h' : ∀ y (he : x + -a.val = y), IsIso (v.app x y he.le) := by
    rintro _ rfl
    change IsIso (v.asNat.app _)
    infer_instance
  have := h' _ he
  exact ⟨asIso _, (v.post he.le _).symm⟩

theorem reg_iff (h : NatDuration f a) :
    QSlot.Reg F a ↔ ∀ x, Mono (f.app x) := by
  simp only [QSlot.Reg]
  refine forall_congr' fun x => ?_
  obtain ⟨e,he⟩ := h.factor_app x
  rw [he]
  refine ⟨fun h => by infer_instance, fun h => ?_⟩
  rw [← e.inv_hom_id_assoc (QSlot.inc F a x)]
  infer_instance

variable [Preadditive D]

theorem killed_iff (h : NatDuration f a) :
    QSlot.Killed F a ↔ f = 0 := by
  have hz : f = 0 ↔ ∀ x, f.app x = 0 :=
    ⟨fun h x => NatTrans.congr_app h x, fun h => NatTrans.ext (funext h)⟩
  rw [hz]
  refine forall_congr' fun x => ?_
  obtain ⟨e,he⟩ := h.factor_app x
  rw [he, ← cancel_epi e.hom, comp_zero]

lemma reverse (h : NatDuration f a) (g : F ⟶ F) (n : ℕ) (he : f ≫ g = n • 𝟙 F) :
    ∃ r : Sat F F (-a.val), r.relax (neg_nonpos.mpr a.2) = n • Sat.id _ := by
  obtain ⟨v,_,rfl⟩ := h
  refine ⟨v.append g, ?_⟩
  apply (Function.LeftInverse.injective Sat.ofNat_nat)
  apply NatTrans.ext
  funext x
  simpa using NatTrans.congr_app he x

lemma reverse_bezout {R : Type*} [Semiring R] (ρ : R →+* End F)
    {b : Cut T} {x y : R} (hx : NatDuration (ρ x) a)
    (hy : NatDuration (ρ y) b) (hk : QSlot.Killed F b)
    {n : ℕ} (h : ∃ s t, s * x + t * y = (n : R)) :
    ∃ r : Sat F F (-a.val), r.relax (neg_nonpos.mpr a.2) = n • Sat.id _ := by
  obtain ⟨s,t,e⟩ := h
  have ez : ρ y = 0 := hy.killed_iff.mp hk
  apply hx.reverse (ρ s)
  have := congrArg ρ e
  rw [map_add, map_mul, map_mul, ez, mul_zero, add_zero, map_natCast,
    ← nsmul_one] at this
  exact this

end BSD.P3.Patch.NatDuration

end OAI.NumberTheory.BirchSwinnertonDyer
