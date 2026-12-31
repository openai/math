module

public import OAI.GroupTheory.Langlands.GC.GMod.LowMap
public import OAI.GroupTheory.Langlands.GC.Size
public import OAI.GroupTheory.Langlands.GC.Compact

/-! # Counting solutions via obstruction -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

open Function

open GC (GMod Cx Loc)

variable (C : Cx) {T : Type} [AddCommGroup T]

lemma card_cycles (inj : Injective (C.d 0)) :
    Nat.card (C.cycles 1) = Nat.card (C.X 0) * Nat.card (C.H 1) := by
  let f := (C.d 0).codRestrict (C.cycles 1) (C.d_d _)
  apply GC.SES.card (f := f) (g := C.π 1)
  refine ⟨fun _ _ h ↦ inj (congrArg Subtype.val h), fun x ↦ ?_, C.π_surjective _⟩
  rw [C.π_eq_zero, C.mem_boundaries_succ]
  exact ⟨fun ⟨y,h⟩ ↦ ⟨y,Subtype.ext h⟩,by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩⟩

def pairs (f : T →+ C.X 2) : AddSubgroup (T × C.X 1) where
  carrier := {x | C.d 1 x.2 = f x.1}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  add_mem' hx hy :=
    (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  neg_mem' hx := (map_neg _ _).trans ((congrArg (-·) hx).trans (map_neg _ _).symm)

lemma card_pairs (f : T →+ C.X 2) (g : T →+ C.H 2)
    (cycle : ∀ t, C.d 2 (f t) = 0) (e : ∀ t, C.cls (f t) = g t) :
    Nat.card (pairs C f) = Nat.card (C.cycles 1) * Nat.card g.ker := by
  have ker t : g t = 0 ↔ ∃ y, C.d 1 y = f t := by
    rw [← e, C.cls_eq_zero (cycle t), C.mem_boundaries_succ]
  let l := ((AddMonoidHom.inr T _).comp (C.cycles 1).subtype).codRestrict (pairs C f)
    (fun y ↦ (show C.d 1 y = 0 from y.2).trans (map_zero f).symm)
  let r := ((AddMonoidHom.fst _ _).comp (pairs C f).subtype).codRestrict g.ker
    (fun x ↦ (ker _).mpr ⟨_,x.2⟩)
  apply GC.SES.card (f := l) (g := r)
  constructor
  · exact fun _ _ h ↦ Subtype.ext (congrArg (fun x : pairs C f ↦ x.1.2) h)
  · rintro ⟨⟨t,y⟩,h⟩
    constructor
    · intro e
      have et : t = 0 := congrArg Subtype.val e
      subst t
      exact ⟨⟨y,(show C.d 1 y = f 0 from h).trans (map_zero f)⟩,rfl⟩
    · rintro ⟨z,hz⟩
      rw [← hz]
      rfl
  · rintro ⟨t,h⟩
    obtain ⟨y,hy⟩ := (ker t).mp h
    exact ⟨⟨(t,y),hy⟩,rfl⟩

variable {G : Type} [Group G] [TopologicalSpace G]
    (L : Loc G) (A : GMod G)

lemma injective_d0 [Nonempty L.I] : Injective ((L.compact A).d 0) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  have loc := ((L.loc A).rel_cycle x).mp h
  let v : L.I := Classical.ofNonempty
  have lv : (A.restrict (L.r v)).f 0 x.1 = 0 := congrFun loc.2 v
  refine Prod.ext ?_ rfl
  change x.1 = 0
  apply A.eval0_inj
  rw [map_zero, ← GMod.eval0_restrict (r := L.r v), lv, map_zero]

lemma compact_count [Nonempty L.I] [IsTopologicalGroup G]
    (f : T →+ (L.compact A).X 2) (g : T →+ L.Hc A 2)
    (cycle : ∀ t, (L.compact A).d 2 (f t) = 0)
    (e : ∀ t, (L.compact A).cls (f t) = g t) :
    Nat.card (pairs (L.compact A) f) = Nat.card A * Nat.card (L.Hc A 1) * Nat.card g.ker := by
  have size : Nat.card ((L.compact A).X 0) = Nat.card A :=
    Nat.card_congr (Equiv.ofBijective (fun x ↦ A.eval0 x.1)
      ⟨fun _ _ h ↦ Prod.ext (A.eval0_inj h) rfl, fun a ↦ ⟨(A.mk0 a,()),A.eval0_mk0 a⟩⟩)
  rw [card_pairs _ f g cycle e, card_cycles _ (injective_d0 L A), size]

lemma primitive_iff (b : (L.localCx A).X 1) (x : (L.compact A).X 1) :
    (L.compact A).d 1 x = (0,b) ↔ A.Z1 (A.eval1 x.1) ∧
      ∀ v σ, A.eval1 x.1 (L.r v σ) =
        A.ρ (L.r v σ) ((A.res (L.r v)).eval0 (x.2 v)) -
          (A.res (L.r v)).eval0 (x.2 v) + (A.res (L.r v)).eval1 (b v) σ := by
  change (A.cx.d 1 x.1, (L.loc A).f 1 x.1 - (L.localCx A).d 0 x.2) = _ ↔ _
  rw [Prod.mk.injEq, A.d1_zero, sub_eq_iff_eq_add', funext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  change (A.restrict (L.r v)).f 1 x.1 = (A.res (L.r v)).cx.d 0 (x.2 v) + b v ↔ _
  rw [← (A.res (L.r v)).eval1_inj.eq_iff, map_add, funext_iff]
  simp only [GMod.eval1_restrict, Pi.add_apply, GMod.eval1_d]

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
