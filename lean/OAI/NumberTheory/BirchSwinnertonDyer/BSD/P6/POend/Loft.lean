module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Flight
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Lifting tests

The metric and flag hypotheses used in extracting label ranks from Ad.
Coordinates here are *wire* coordinates. A test specifies a target on
some coordinates in the ambient frame, typically prescribing a middle
vector and setting certain others to zero, with an unspecified lift in
the remaining coordinates. There are column (lower) and row (upper) versions.
Bounds and vanishing are imposed in the moving frame.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P6.POend
open Matrix Filter Asymptotics
open scoped Matrix.Norms.Operator

inductive Side
| lower
| upper

variable {ι : Type}

namespace Side

/-- Coordinates where vanishing (or exponential smallness) is required,
for a test at index r. -/
def Bad (σ : Side) (r p : ℤ) : Prop :=
  match σ with
  | .lower => p < r
  | .upper => r < p

variable [Fintype ι] [DecidableEq ι]

/-- Read a vector (resp. covector) in frame g. -/
def reader (σ : Side) (g : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  match σ with
  | .lower => g⁻¹
  | .upper => gᵀ

lemma reader_mul (σ : Side) (g h : Matrix ι ι ℂ) :
    σ.reader (g * h) = σ.reader h * σ.reader g := by
  cases σ <;> simp [reader, Matrix.mul_inv_rev]

lemma reader_one (σ : Side) : σ.reader (1 : Matrix ι ι ℂ) = 1 := by
  cases σ <;> simp [reader]

/-- Standard set of free coordinates. -/
def free (σ : Side) (s : Split ι) : Finset ι :=
  match σ with
  | .lower => s.K
  | .upper => s.Lᶜ

end Side

/-- Agreement off A. The constraint on lift y of x. -/
def Faces {R : Type*} (A : Finset ι) (x y : ι → R) : Prop :=
  ∀ ⦃i⦄, i ∉ A → y i = x i

namespace Faces

variable {R S : Type*} {A A' : Finset ι} {x x' y y' : ι → R}

lemma refl (A : Finset ι) (x : ι → R) : Faces A x x := fun _ _ => rfl

lemma mono (h : Faces A x y) (hA : A ⊆ A') : Faces A' x y :=
  fun _ hi => h (fun h => hi (hA h))

lemma map (h : Faces A x y) (f : R → S) :
    Faces A (fun i => f (x i)) (fun i => f (y i)) :=
  fun _ hi => congrArg f (h hi)

lemma smul [SMul S R] (h : Faces A x y) (c : S) : Faces A (c • x) (c • y) :=
  h.map (c • ·)

lemma add [Add R] (h : Faces A x y) (h' : Faces A x' y') :
    Faces A (x+x') (y+y') :=
  fun _ hi => congrArg₂ (· + ·) (h hi) (h' hi)

end Faces

variable [Fintype ι] [DecidableEq ι]

namespace Split

/-- For the special coordinate lower test, allow discrepancies also
on the middle coordinates other than j. -/
def extras (s : Split ι) (j : s.V) : Finset ι :=
  s.L.erase j

/-- Ambient target of an integral test on the middle coordinates. -/
def target (s : Split ι) (x : s.V → ℤ) : ι → ℂ :=
  s.embed (fun i => (x i : ℂ))

omit [Fintype ι] in
lemma target_cast (s : Split ι) (x : s.V → ℤ) (i) :
    s.target x i = ((s.embed x i : ℤ) : ℂ) :=
  congrFun (s.embed_map x (Int.cast : ℤ → ℂ) (by simp)) i

end Split

namespace Schedule

/-- Metric lifting hypothesis with exponent q. -/
def Meter (s : Schedule) (g : ℕ → Matrix ι ι ℂ) (σ : Side)
    (A : Finset ι) (x : ℕ → ι → ℂ) (q : ℝ) : Prop :=
  ∃ y : ℕ → ι → ℂ,
    (∀ᶠ n in s.u, Faces A (x n) (y n)) ∧
    s.Grade q (fun n => σ.reader (g n) *ᵥ y n)

namespace Shift

variable {s : Schedule}

/-- Flag lifting hypothesis for one orientation of the weights.
We allow a lift of larger size, using the digit shift. -/
def Test (h : s.Shift) (C : ℝ) (g : ℕ → Matrix ι ι ℂ) (σ : Side)
    (A : Finset ι) (x : ℕ → ι → ℂ) (r : ℤ) (w : ι → ℤ) : Prop :=
  ∃ y : ℕ → ι → ℂ,
    (∀ᶠ n in s.u, Faces A (x n) (y n)) ∧
    s.Mist h.width (fun n => σ.reader (g n) *ᵥ y n) ∧
    ∀ i, σ.Bad r (w i) → s.Mist (h.tiny C) (fun n => (σ.reader (g n) *ᵥ y n) i)

/-- Flag lifting in both orientations. -/
def Sees (h : s.Shift) (C : ℝ) (g : ℕ → Matrix ι ι ℂ) (σ : Side)
    (A : Finset ι) (x : ℕ → ι → ℂ) (r : ℤ) (w : ι → ℤ) : Prop :=
  h.Test C g σ A x r w ∧ h.Test C g σ A x r (-w)

end Shift

/-- Frame and dual both polynomially bounded. -/
def Bifit (s : Schedule) (g : ℕ → Matrix ι ι ℂ) (q : ℝ) : Prop :=
  s.Grade q g ∧ s.Grade q (fun n => (g n)⁻¹)

/-! Sequence estimates used with the tests. -/

section Maps
variable {s : Schedule} {q : ℝ}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {x : ℕ → E}

lemma Mist.star [StarAddMonoid E] [NormedStarGroup E] {r : ℕ → ℝ}
    (h : s.Mist r x) : s.Mist r (fun n => star (x n)) :=
  h.pull <| IsBigO.of_bound' (Eventually.of_forall fun _ => le_of_eq (norm_star _))

lemma Grade.linear [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E]
    (h : s.Grade q x) (f : E →ₗ[ℂ] F) :
    s.Grade q (fun n => f (x n)) :=
  h.pull <| IsBigO.of_bound _ (Eventually.of_forall fun _ => f.toContinuousLinearMap.le_opNorm _)

end Maps

variable {s : Schedule} {q p : ℝ} {r : ℕ → ℝ}
variable {g : ℕ → Matrix ι ι ℂ} {x : ℕ → ι → ℂ}

section
omit [DecidableEq ι]

lemma Grade.transpose (h : s.Grade q g) :
    s.Grade q (fun n => (g n)ᵀ) :=
  h.linear (transposeLinearEquiv ι ι ℂ ℂ).toLinearMap

lemma Grade.entry (h : s.Grade q g) (i j) : s.Grade q (fun n => g n i j) :=
  h.linear (entryLinearMap ℂ ℂ i j)

lemma Grade.mulVec (hg : s.Grade q g) (hx : s.Grade p x) :
    s.Grade (q+p) (fun n => g n *ᵥ x n) :=
  hg.pair_le hx (Eventually.of_forall fun _ => linfty_opNorm_mulVec ..)

lemma Grade.coord (hx : s.Grade p x) (i) :
    s.Grade p (fun n => x n i) :=
  hx.pull <| IsBigO.of_bound' (Eventually.of_forall fun _ => norm_le_pi_norm _ _)

lemma Mist.mulVec (hx : s.Mist r x) (hg : s.Grade q g) :
    s.Mist r (fun n => g n *ᵥ x n) :=
  hx.pair_le hg (Eventually.of_forall fun _ =>
    (linfty_opNorm_mulVec ..).trans_eq (mul_comm ..))

lemma Mist.coord (hx : s.Mist r x) (i) :
    s.Mist r (fun n => x n i) :=
  hx.pull <| IsBigO.of_bound' (Eventually.of_forall fun _ => norm_le_pi_norm _ _)

lemma Mist.apply (hg : s.Mist r g) (hx : s.Grade p x) :
    s.Mist r (fun n => g n *ᵥ x n) :=
  hg.pair_le hx (Eventually.of_forall fun _ => linfty_opNorm_mulVec ..)

lemma Mist.transpose (hg : s.Mist r g) :
    s.Mist r (fun n => (g n)ᵀ) := by
  let t := (transposeLinearEquiv ι ι ℂ ℂ).toLinearMap.toContinuousLinearMap
  exact hg.pull <| IsBigO.of_bound _ (Eventually.of_forall fun n => t.le_opNorm (g n))

end

lemma Bifit.mono (h : s.Bifit g q) (hle : q ≤ p) : s.Bifit g p :=
  ⟨h.1.mono hle,h.2.mono hle⟩

lemma Bifit.reader (h : s.Bifit g q) (σ : Side) :
    s.Grade q (fun n => σ.reader (g n)) := by
  cases σ
  · exact h.2
  · exact h.1.transpose

lemma Bifit.mul {f} (h : s.Bifit f q) (h' : s.Bifit g p) :
    s.Bifit (fun n => f n * g n) (q+p) :=
  ⟨h.1.mul h'.1, by
    simp_rw [Matrix.mul_inv_rev]
    exact (h'.2.mul h.2).eq (add_comm ..)⟩

lemma Bifit.const (f : Matrix ι ι ℂ) : s.Bifit (fun _ => f) 0 :=
  ⟨Grade.const _,Grade.const _⟩

lemma Bifit.meter (h : s.Bifit g q) (σ : Side) (A) (hx : s.Grade p x) :
    s.Meter g σ A x (q+p) :=
  ⟨x,Eventually.of_forall fun _ => Faces.refl _ _, (h.reader σ).mulVec hx⟩

lemma Bifit.meter_const (h : s.Bifit g q) (σ : Side) (A) (x : ι → ℂ) :
    s.Meter g σ A (fun _ => x) q := by
  simpa using h.meter σ A (Grade.const x)

lemma Meter.move {f} {σ A} (hx : s.Meter f σ A x q)
    (hu : ∀ᶠ n in s.u, IsUnit (f n))
    (hc : s.Bifit (fun n => (f n)⁻¹ * g n) 0) :
    s.Meter g σ A x q := by
  obtain ⟨y,hf,hy⟩ := hx
  refine ⟨y,hf, (((hc.reader σ).mulVec hy).eq (zero_add q)).congr ?_⟩
  filter_upwards [hu] with n hn
  rw [mulVec_mulVec, ← Side.reader_mul, ← mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hn), one_mul]

end Schedule
end BSD.P6.POend
end

/-!
# Affine lifting for a split

Stability of lifting constraints under operators preserving the chain
and acting trivially in the middle. And dual creation of row lifts.
-/

@[expose] public noncomputable section

namespace BSD.P6.POend
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Split

/-- Stability with identity middle. -/
structure Still {R : Type*} [Zero R] [One R] (s : Split ι) (g : Matrix ι ι R) :
    Prop extends s.Stable g where
  mid : s.mid g = 1

section Still

variable {R S : Type*} [CommRing R] [CommRing S]
  {s : Split ι} {A : Finset ι} {g k : Matrix ι ι R}

lemma Pres.inv (h : Pres A g) (u : IsUnit g) : Pres A g⁻¹ := by
  let b (i : ι) : ℕ := if i ∈ A then 0 else 1
  have hb : g.BlockTriangular b := by
    intro i j hlt
    unfold b at hlt
    split_ifs at hlt <;> first | exact h ‹_› ‹_› | omega
  let := u.invertible
  intro i j hi hj
  exact blockTriangular_inv_of_blockTriangular hb (by simp [b,hi,hj])

lemma Stable.inv (h : s.Stable g) (u : IsUnit g) : s.Stable g⁻¹ :=
  ⟨h.K.inv u,h.L.inv u⟩

lemma Still.inv (h : s.Still g) (u : IsUnit g) : s.Still g⁻¹ := by
  refine ⟨h.toStable.inv u,?_⟩
  have e := h.toStable.mid_mul (h.toStable.inv u)
  rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u), mid_one,
    h.mid, one_mul] at e
  exact e.symm

lemma Still.mul (h : s.Still g) (h' : s.Still k) : s.Still (g*k) :=
  ⟨h.toStable.mul h'.toStable, by rw [h.toStable.mid_mul h'.toStable,h.mid,h'.mid,one_mul]⟩

lemma Still.pow (h : s.Still g) (n : ℕ) : s.Still (g^n) :=
  ⟨h.toStable.pow n, by rw [h.toStable.mid_pow,h.mid,one_pow]⟩

lemma Still.map (h : s.Still g) (f : R →+* S) :
    s.Still (f.mapMatrix g) := by
  refine ⟨h.toStable.map _ (map_zero f), ?_⟩
  change f.mapMatrix (s.mid g) = 1
  rw [h.mid,map_one]

lemma Still.unmap (f : R →+* S) (hf : Function.Injective f)
    (h : s.Still (f.mapMatrix g)) : s.Still g := by
  refine ⟨Stable.unmap _ hf (map_zero f) h.toStable, ?_⟩
  have : f.mapMatrix (s.mid g) = f.mapMatrix 1 := by rw [map_one]; exact h.mid
  ext i j
  exact hf (congrArg (fun m => m i j) this)

end Still

variable (s : Split ι)

omit [Fintype ι] in
lemma extra_left (j : s.V) : s.K ⊆ s.extras j :=
  fun _ hi => Finset.mem_erase.mpr
    ⟨fun e => s.not_in_K j (e ▸ hi), s.sub hi⟩

omit [Fintype ι] in
lemma extra_right (j : s.V) : s.extras j ⊆ s.L := Finset.erase_subset ..

/-- Admissible freedoms. -/
def Slots (σ : Side) (A : Finset ι) : Prop :=
  match σ with
  | .lower => s.K ⊆ A ∧ A ⊆ s.L
  | .upper => A = s.Lᶜ

lemma slots (σ : Side) : s.Slots σ (σ.free s) := by
  cases σ
  · exact ⟨le_rfl,s.sub⟩
  · rfl

lemma slots_extra (j : s.V) : s.Slots .lower (s.extras j) :=
  ⟨s.extra_left j, s.extra_right j⟩

omit [Fintype ι] in
lemma faces_lower_aux {A : Finset ι} (hL : s.K ⊆ A) (hR : A ⊆ s.L)
    (x : s.V → ℤ) (y : ι → ℂ) :
    Faces A (s.target x) y ↔
      On s.L y ∧ ∀ i : s.V, i.val ∉ A → s.drop y i = x i := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h (fun hm => hi (hR hm))]
      exact s.on_L_embed _ hi
    · rw [drop_apply, h hi, target, embed_apply_self]
  · rintro ⟨h,he⟩ i hi
    by_cases hl : i ∈ s.L
    · have hv := s.is_middle.mpr ⟨hl,fun hk => hi (hL hk)⟩
      simpa only [target,embed_apply,_root_.dite_eq_left hv,drop_apply] using he ⟨i,hv⟩ hi
    · rw [h hl]
      exact (s.on_L_embed _ hl).symm

omit [Fintype ι] in
lemma faces_lower (x : s.V → ℤ) (y : ι → ℂ) :
    Faces s.K (s.target x) y ↔
      On s.L y ∧ s.drop y = fun i => (x i : ℂ) := by
  rw [s.faces_lower_aux le_rfl s.sub]
  simp [not_in_K,funext_iff]

omit [Fintype ι] in
lemma faces_extra (j : s.V) (x : s.V → ℤ) (y : ι → ℂ) :
    Faces (s.extras j) (s.target x) y ↔
      On s.L y ∧ s.drop y j = x j := by
  rw [s.faces_lower_aux (s.extra_left j) (s.extra_right j)]
  simp [extras,in_L]

lemma faces_upper (x : s.V → ℤ) (y : ι → ℂ) :
    Faces (s.Lᶜ) (s.target x) y ↔
      Off s.K y ∧ s.drop y = fun i => (x i : ℂ) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h (by simpa using s.sub hi)]
      exact s.off_K_embed _ hi
    · ext i
      rw [drop_apply, h (by simpa using s.in_L i), target, embed_apply_self]
  · rintro ⟨h,he⟩ i hi
    by_cases hk : i ∈ s.K
    · rw [h hk]
      exact (s.off_K_embed _ hk).symm
    · have hv := s.is_middle.mpr ⟨by simpa using hi,hk⟩
      rw [target,embed_apply,_root_.dite_eq_left hv]
      exact congrFun he ⟨i,hv⟩

lemma Slots.read {s : Split ι} {σ : Side} {A} (ha : s.Slots σ A)
    {g : Matrix ι ι ℂ} (hg : s.Still g) (u : IsUnit g)
    {x y} (h : Faces A (s.target x) y) :
    Faces A (s.target x) (σ.reader g *ᵥ y) := by
  cases σ
  · obtain ⟨hL,hR⟩ := ha
    rw [s.faces_lower_aux hL hR] at h ⊢
    have k := hg.inv u
    simp only [Side.reader, k.toStable.drop_mulVec h.1, k.mid, one_mulVec]
    exact ⟨k.L.mulVec h.1,h.2⟩
  · change A = s.Lᶜ at ha
    subst A
    rw [s.faces_upper] at h ⊢
    rw [Side.reader, mulVec_transpose, hg.toStable.drop_vecMul h.1, hg.mid, vecMul_one]
    exact ⟨hg.K.vecMul h.1,h.2⟩

omit [Fintype ι] in
lemma faces_star {A x y} (h : Faces A (s.target x) y) :
    Faces A (s.target x) (star y) :=
  fun i hi => by rw [Pi.star_apply, h hi, target_cast]; simp

/-! ## Dual creation -/

omit [Fintype ι] [DecidableEq ι] in
def subspace (A : Finset ι) : Submodule ℂ (ι → ℂ) where
  carrier := {x | On A x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx hi,hy hi,zero_add]
  smul_mem' := by
    intro a x hx i hi
    rw [Pi.smul_apply,hx hi,smul_zero]

omit [Fintype ι] in
lemma single_on {A : Finset ι} {i : ι} (hi : i ∈ A) :
    On A (Pi.single i (1:ℂ)) :=
  fun j hj => Pi.single_eq_of_ne (fun e : j = i => hj (e ▸ hi)) _

def dotMap (y : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun z := y ⬝ᵥ z
  map_add' := dotProduct_add y
  map_smul' := by intro; simp

lemma dot_row (f : (ι → ℂ) →ₗ[ℂ] ℂ) (x) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ x = f x := by
  calc
    _ = x ⬝ᵥ (fun i => f (Pi.single i 1)) := dotProduct_comm _ _
    _ = f x := by
      symm
      rw [f.pi_apply_eq_sum_univ x]
      have h (i : ι) : Pi.single i (1:ℂ) = fun j => if i = j then (1:ℂ) else 0 := by
        ext; simp [Pi.single_apply,eq_comm]
      simp [dotProduct,h]

private lemma factor_kernel {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] (f : M →ₗ[ℂ] ℂ) (g : M →ₗ[ℂ] N)
    (h : g.ker ≤ f.ker) :
    ∃ e : N →ₗ[ℂ] ℂ, ∀ x, e (g x) = f x := by
  let k := g.ker.liftQ f h
  obtain ⟨e,he⟩ :=
    (k.comp g.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨e,fun x => (LinearMap.congr_fun he ⟨g x, x, rfl⟩).trans ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe, g.quotKerEquivRange_symm_apply_image]
  rfl

/-- Create the free row lift killing U, given the induced vanishing
on the middle subquotient. -/
lemma carve (U : Submodule ℂ (ι → ℂ)) (e : s.V → ℤ)
    (h : ∀ x ∈ U, On s.L x →
      (fun i => (e i : ℂ)) ⬝ᵥ s.drop x = 0) :
    ∃ y, Faces s.Lᶜ (s.target e) y ∧ ∀ x ∈ U, y ⬝ᵥ x = 0 := by
  let f := dotMap (s.target e) ∘ₗ (subspace s.L).subtype
  let g := U.mkQ ∘ₗ (subspace s.L).subtype
  have hker : g.ker ≤ f.ker := by
    intro x hx
    have hx' : (x : ι→ℂ) ∈ U := (Submodule.Quotient.mk_eq_zero _).mp hx
    change s.target e ⬝ᵥ x.val = 0
    rw [target,s.embed_dot]
    exact h _ hx' x.property
  obtain ⟨k,hk⟩ := factor_kernel f g hker
  let p := k ∘ₗ U.mkQ
  refine ⟨fun i => p (Pi.single i 1), ?_, ?_⟩
  · intro i hi
    have hi : i ∈ s.L := by simpa using hi
    exact (hk ⟨Pi.single i 1,single_on hi⟩).trans
      (show s.target e ⬝ᵥ Pi.single i 1 = _ by simp)
  · intro x hx
    have hx0 : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [dot_row]
    simp [p,hx0]

end Split
end BSD.P6.POend

end
end OAI.NumberTheory.BirchSwinnertonDyer
