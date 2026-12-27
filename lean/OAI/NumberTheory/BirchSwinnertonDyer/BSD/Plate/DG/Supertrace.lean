module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractMaps
public import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Str

/-!
# Mixed supertrace

Companion to `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Weight/Str.lean`: here the maps are already linear; they need
not preserve degree, and the DG differential plays no role.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.DG

theorem Vanishes.subsingleton {A : DG} {i} (h : A.Vanishes i) : Subsingleton (A.slice i) :=
  ⟨fun x y => Subtype.ext ((h x.prop).trans (h y.prop).symm)⟩

variable {R : Type} [Field R] {A B C : DG}
variable [Module R A] [Module R B] [Module R C] [A.Linear R] [B.Linear R] [C.Linear R]
variable {i : ℤ}

variable (A R) in
def twistOdd : A →ₗ[R] A := ⟨A.odd, A.odd_smul⟩

@[simp] theorem twistOdd_apply (x : A) : A.twistOdd R x = A.odd x := rfl

variable (A R) in
/-- Supertrace: trace after composing with `odd`. -/
def supertrace : Module.End R A →ₗ[R] R :=
  LinearMap.trace R A ∘ₗ LinearMap.llcomp R A A A (A.twistOdd R)

theorem supertrace_eq (f) :
    A.supertrace R f = LinearMap.trace R A (A.twistOdd R ∘ₗ f) := rfl

open Weight (tw_linear_apply)

theorem supertrace_single (h : A.Single i) (f) :
    A.supertrace R f = tw i (LinearMap.trace R A f) := by
  rw [supertrace_eq, ← map_tw]
  exact congrArg _ (DFunLike.ext _ _ fun x =>
    ((h (f x)).odd).trans (tw_linear_apply ..).symm)

/-- Equality of traces across an intertwining equivalence. -/
theorem trace_inter {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : Module.End R M} {g : Module.End R N}
    (e : M ≃ₗ[R] N) (h : ∀ x, e (f x) = g (e x)) :
    LinearMap.trace R M f = LinearMap.trace R N g := by
  rw [← LinearMap.trace_conj' f e]
  congr 1; ext x; simp [LinearEquiv.conj_apply, h]

theorem supertrace_iso_tw {f : Module.End R A} {g : Module.End R B}
    {u : A →ₗ[R] B} (d : A.OfDeg B i u) (b : Bijective u) (h : ∀ x, u (f x) = g (u x)) :
    A.supertrace R f = tw i (B.supertrace R g) := by
  rw [supertrace_eq,supertrace_eq, ← map_tw]
  refine trace_inter (LinearEquiv.ofBijective u b) (fun x => ?_)
  rw [tw_linear_apply]
  change u (A.odd (f x)) = tw i (B.odd (g (u x)))
  rw [← h, d.odd, tw_tw]

theorem supertrace_iso {f : Module.End R A} {g : Module.End R B}
    {u : A →ₗ[R] B} (d : A.Graded B u) (b : Bijective u) (h : ∀ x, u (f x) = g (u x)) :
    A.supertrace R f = B.supertrace R g :=
  supertrace_iso_tw (ofDeg_zero.mpr d) b h

section Tensor

omit [A.Linear R] [B.Linear R] [C.Linear R] in
theorem odd_pair (p : A →ₗ[R] B →ₗ[R] C)
    (d : ∀ ⦃j k x y⦄, A.Deg j x → B.Deg k y → C.Deg (j+k) (p x y))
    (x y) :
    C.odd (p x y) = p (A.odd x) (B.odd y) := by
  induction x using DG.induction with
  | add x y hx hy => simp [hx,hy]
  | deg j x dx =>
    induction y using DG.induction with
    | add y z hy hz => simp [hy,hz]
    | deg k y dy =>
      rw [(d dx dy).odd,dx.odd,dy.odd,map_tw p,tw_linear_apply,map_tw,tw_add_apply]

variable [Module.Finite R A] [Module.Finite R B]

theorem supertrace_tensor {f : Module.End R A} {g : Module.End R B} {h : Module.End R C}
    (p : A →ₗ[R] B →ₗ[R] C)
    (d : ∀ ⦃j k x y⦄, A.Deg j x → B.Deg k y → C.Deg (j+k) (p x y))
    (b : Bijective (TensorProduct.lift p)) (e : ∀ x y, h (p x y) = p (f x) (g y)) :
    C.supertrace R h = A.supertrace R f * B.supertrace R g := by
  simp only [supertrace_eq]
  rw [← LinearMap.trace_tensorProduct']
  symm
  apply trace_inter (LinearEquiv.ofBijective _ b)
  intro z
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y => simp [e,odd_pair p d]

end Tensor

variable [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]

/-- Graded cyclicity. -/
theorem supertrace_cycle {f : A →ₗ[R] B} (d : A.OfDeg B i f) (g : B →ₗ[R] A) :
    A.supertrace R (g ∘ₗ f) = tw i (B.supertrace R (f ∘ₗ g)) := by
  rw [supertrace_eq,supertrace_eq,←LinearMap.comp_assoc,LinearMap.trace_comp_comm',←map_tw]
  congr 1
  ext x
  rw [tw_linear_apply]
  change f (A.odd (g x)) = tw i (B.odd (f (g x)))
  rw [d.odd,tw_tw]

section Contract

private noncomputable def sectionOf {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    {s : LinearMap.range f →ₗ[R] M // f.rangeRestrict ∘ₗ s = LinearMap.id} :=
  Classical.indefiniteDescription _ (f.rangeRestrict.exists_rightInverse_of_surjective (by simp))

variable {L M N P : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R L] [Module R M] [Module R N] [Module R P]
variable {u : L →ₗ[R] M} {v : M →ₗ[R] N} {w : N →ₗ[R] P}

private theorem sectionOf_prop (x) : u ((sectionOf u).1 x) = x :=
  congrArg Subtype.val (DFunLike.congr_fun (sectionOf u).2 x)

private def contract (e : Exact u v) : M →ₗ[R] L :=
  (sectionOf u).1 ∘ₗ (LinearMap.id - (sectionOf v).1 ∘ₗ v.rangeRestrict).codRestrict (LinearMap.range u)
    (fun x => (e _).mp (by
      simp only [LinearMap.sub_apply,LinearMap.id_apply, LinearMap.comp_apply, map_sub,sectionOf_prop]
      exact sub_self _))

private theorem contract_prop (e : Exact u v) (f : Exact v w) :
    u ∘ₗ contract e + contract f ∘ₗ v = LinearMap.id := by
  ext x
  simp only [contract, LinearMap.add_apply, LinearMap.comp_apply,sectionOf_prop]
  change x - (sectionOf v).1 (v.rangeRestrict x) + _ = x
  rw [sub_add,sub_eq_self,sub_eq_zero]
  congr 1
  apply Subtype.ext
  change v x = v x - (sectionOf w).1 (w.rangeRestrict (v x))
  rw [show w.rangeRestrict (v x) = 0 from Subtype.ext ((f _).mpr ⟨x,rfl⟩),map_zero,sub_zero]

end Contract

variable {f : Module.End R A} {g : Module.End R B} {h : Module.End R C}
variable {u : A →ₗ[R] B} {v : B →ₗ[R] C} {w : C →ₗ[R] A}

omit [C.Linear R] [Module.Finite R C] in
private theorem flux (d : A.OfDeg B i u) (e : Exact u v) (e' : Exact v w)
    (s : ∀ x, u (f x) = g (u x)) :
    B.supertrace R g =
      tw i (A.supertrace R (f ∘ₗ contract e ∘ₗ u)) + B.supertrace R (g ∘ₗ contract e' ∘ₗ v) := by
  have : g ∘ₗ u = u ∘ₗ f := DFunLike.ext _ _ fun x => (s x).symm
  rw [← LinearMap.comp_assoc,supertrace_cycle d,tw_tw,
    ← LinearMap.comp_assoc,←this,LinearMap.comp_assoc,←map_add,
    ← LinearMap.comp_add,contract_prop,LinearMap.comp_id]

-- Same cancellation mechanism as `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Weight/Str.lean` (here also mixed endomorphisms).
theorem supertrace_triangle {j k : ℤ}
    (du : A.OfDeg B i u) (dv : B.OfDeg C j v) (dw : C.OfDeg A k w)
    (pi : Even i) (pj : Even j) (pk : Odd k)
    (e₁ : Exact u v) (e₂ : Exact v w) (e₃ : Exact w u)
    (s : ∀ x, u (f x) = g (u x)) (t : ∀ x, v (g x) = h (v x)) (r : ∀ x, w (h x) = f (w x)) :
    B.supertrace R g = A.supertrace R f + C.supertrace R h := by
  rw [flux du e₁ e₂ s, flux dw e₃ e₁ r, flux dv e₂ e₃ t]
  simp [tw,pi,pj,Int.not_even_iff_odd.mpr pk]
  abel

theorem supertrace_slice (d : A.Graded A f) :
    A.supertrace R f = ∑ᶠ i, tw i (LinearMap.trace R _ (d.slice i)) := by
  let s := (A.finite_active R).toFinset
  have hs (i) (hi : i ∉ s) : A.Vanishes i := by simpa [s] using hi
  let q := A.twistOdd R ∘ₗ f
  let ι (i) : A.slice i →ₗ[R] A := (A.sliceSubmodule R i).subtype
  have eq : q = ∑ i ∈ s, ι i ∘ₗ (A.sliceProjLinear R i ∘ₗ q) := by
    ext x
    rw [LinearMap.sum_apply]
    exact ((sum_part_iff s).mpr (fun i hi => (hs i hi).part (q x))).symm
  change LinearMap.trace R A q = _
  rw [eq,map_sum,finsum_eq_sum_of_support_subset (s:=s)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : Module.Finite R (A.slice i) :=
      (inferInstance : Module.Finite R (A.sliceSubmodule R i))
    rw [LinearMap.trace_comp_comm',←map_tw]
    congr 1
    apply DFunLike.ext
    intro x
    rw [tw_linear_apply]
    apply Subtype.ext
    change A.part i (A.odd (f x)) = (A.slice i).subtype _
    rw [part_odd,(d x.prop).eq,map_tw]
    rfl
  · intro i hi
    by_contra h
    have := (hs i h).subsingleton
    apply hi
    dsimp only
    rw [show d.slice i = 0 from Subsingleton.elim ..,map_zero,tw_zero]

end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
