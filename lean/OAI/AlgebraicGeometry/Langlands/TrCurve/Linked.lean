module

public import Mathlib.LinearAlgebra.Trace

/-! Trace bookkeeping across exact sequences or products. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open Function LinearMap

variable {K : Type*} [Field K] {X Y Z : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module K X] [Module K Y] [Module K Z]
  {u : Module.End K X} {v : Module.End K Y} {w : Module.End K Z}
  {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z}


def Link (u : Module.End K X) (v : Module.End K Y) (f : X →ₗ[K] Y) : Prop :=
  ∀ x, f (u x) = v (f x)

namespace Link

theorem trace_eq (a : Link u v f) (hf : Bijective f) :
    trace K X u = trace K Y v := by
  let e := LinearEquiv.ofBijective f hf
  rw [← trace_conj' u e]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change e (u (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  exact a x

def image (a : Link u v f) : Module.End K f.range :=
  v.restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, a x⟩)

/-- Trace on the image. Enables telescoping through long exact sequences. -/
def tr (a : Link u v f) : K := trace K _ a.image

theorem tr_of_injective (a : Link u v f) (hf : Injective f) :
    a.tr = trace K _ u := by
  have : Link u a.image f.rangeRestrict := fun x => Subtype.ext (a x)
  exact (this.trace_eq ⟨fun _ _ e => hf (congrArg Subtype.val e),
    LinearMap.range_eq_top.mp f.range_rangeRestrict⟩).symm

theorem tr_of_surjective (a : Link u v f) (hf : Surjective f) :
    a.tr = trace K _ v := by
  have : Link a.image v f.range.subtype := fun _ => rfl
  exact this.trace_eq ⟨Subtype.val_injective, fun y => ⟨⟨_, hf y⟩, rfl⟩⟩

variable [FiniteDimensional K Y]

theorem trace_add (a : Link u v f) (b : Link v w g) (ex : Function.Exact f g) :
    trace K Y v = a.tr + b.tr := by
  let j := g.rangeRestrict
  have sj : Surjective j := range_eq_top.mp g.range_rangeRestrict
  have : FiniteDimensional K g.range := Module.Finite.of_surjective j sj
  have e (y) : j y = 0 ↔ y ∈ f.range :=
    Subtype.ext_iff.trans (ex y)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property j LinearMap.id sj
  have se (x) : j (s x) = x := DFunLike.congr_fun hs x
  let p := (LinearMap.id - s.comp j).codRestrict f.range (fun y => (e _).mp (by
    change j (y - s (j y)) = _
    rw [map_sub, se, sub_self]))
  have hp (x) : p (f.range.subtype x) = x := Subtype.ext (by
    change (x : Y) - s (j x) = _
    rw [(e _).mpr x.property, map_zero, sub_zero])
  have : v = (v ∘ₗ f.range.subtype) ∘ₗ p + (v ∘ₗ s) ∘ₗ j := by
    ext x
    change v x = v (x - s (j x)) + _
    rw [map_sub]; exact (sub_add_cancel ..).symm
  have h1 : p ∘ₗ (v ∘ₗ f.range.subtype) = a.image := by
    apply LinearMap.ext
    intro x
    exact hp (a.image x)
  have h2 : j ∘ₗ (v ∘ₗ s) = b.image := by
    apply LinearMap.ext
    intro x
    change j (v (s x)) = _
    have : ∀ y, j (v y) = b.image (j y) := fun y => Subtype.ext (b y)
    rw [this, se]
  apply (congrArg (trace K _) this).trans
  rw [map_add, trace_comp_comm' p, trace_comp_comm' j, h1, h2]
  rfl

theorem trace_exact (a : Link u v f) (b : Link v w g)
    (inj : Injective f) (ex : Function.Exact f g) (surj : Surjective g) :
    trace K Y v = trace K X u + trace K Z w := by
  rw [a.trace_add b ex, a.tr_of_injective inj, b.tr_of_surjective surj]

end Link

variable [FiniteDimensional K X] {ι : Type*} [Finite ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

theorem trace_pi (p : ∀ i, X →ₗ[K] V i) (hp : Bijective (pi p))
    (P : ι → Prop) (F : ∀ i : {i // P i}, Module.End K (V i))
    (fixed : ∀ i, Link u (F i) (p i))
    (moved : ∀ i, ¬P i → ∃ j ≠ i, ∀ x, p j x = 0 → p i (u x) = 0) :
    trace K X u = ∑ᶠ i, trace K _ (F i) := by
  classical
  cases nonempty_fintype ι
  let e := LinearEquiv.ofBijective (pi p) hp
  let s i := e.symm.toLinearMap.comp (single K V i)
  have eqn (i j x) : p j (s i x) = (Pi.single i x : ∀ i, V i) j :=
    congrFun (e.apply_symm_apply (Pi.single i x)) j
  have self (i x) : p i (s i x) = x := by rw [eqn, Pi.single_eq_same]
  have other {i j} x (h : j ≠ i) : p j (s i x) = 0 := by rw [eqn, Pi.single_eq_of_ne h]
  have : ∀ i, FiniteDimensional K (V i) :=
    fun i => Module.Finite.of_surjective (p i) (fun x => ⟨_, self i x⟩)
  have sum : u = ∑ i, s i ∘ₗ (p i ∘ₗ u) := by
    ext x
    apply hp.1
    funext j
    simp only [pi_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    change p j _ = p j _
    rw [map_sum, Finset.sum_eq_single j, self]
    · exact fun i _ h => other _ h.symm
    · simp
  apply (congrArg (trace K X) sum).trans
  rw [finsum_eq_sum_of_fintype, map_sum, ← Fintype.sum_subtype_add_sum_subtype P]
  apply Eq.trans _ (add_zero _)
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (p i ∘ₗ u) ∘ₗ s i = F i := by
      ext x
      simp only [LinearMap.comp_apply, fixed i _, self]
    rw [trace_comp_comm', hi]
  · refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨j, hj, h⟩ := moved i i.property
    have hi : (p i ∘ₗ u) ∘ₗ s i = 0 := by
      ext x
      exact h _ (other _ hj)
    rw [trace_comp_comm', hi, map_zero]

end OAI.AlgebraicGeometry.Langlands.TrCurve
