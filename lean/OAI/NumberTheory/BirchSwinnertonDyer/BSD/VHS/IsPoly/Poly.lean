module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp

/-!
Elementary vector-valued polynomial API.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {E E' V : Type*}
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup V] [Module ℂ V]
  {f g : ℂ → E}

namespace IsPoly

lemma congr (hf : IsPoly f) (h : ∀ z, f z = g z) : IsPoly g :=
  funext h ▸ hf

lemma const (x : E) : IsPoly (fun _ => x) :=
  ⟨1, fun _ => x, by simp⟩

lemma monomial (n : ℕ) (x : E) : IsPoly (fun z => z ^ n • x) :=
  ⟨n+1, fun i => if i = n then x else 0, by simp [smul_ite]⟩

lemma id : IsPoly (fun z => z) :=
  (monomial 1 (1:ℂ)).congr (by simp)

lemma linear (L : E →ₗ[ℂ] V) (hf : IsPoly f) : IsPoly (fun z => L (f z)) := by
  obtain ⟨n,c,h⟩ := hf
  exact ⟨n, fun i => L (c i), by simp [h]⟩

lemma eventually (hf : IsPoly f) :
    ∀ᶠ n in atTop, ∃ c : ℕ → E, ∀ z, f z = ∑ i ∈ Finset.range n, z ^ i • c i := by
  obtain ⟨n,c,h⟩ := hf
  filter_upwards [eventually_ge_atTop n] with m hm
  refine ⟨fun i => if i < n then c i else 0, fun z => ?_⟩
  dsimp
  rw [h, ← Finset.sum_subset (Finset.range_mono hm)]
  · exact Finset.sum_congr rfl fun i hi => by rw [_root_.ite_eq_left (Finset.mem_range.mp hi)]
  · intro i _ hi
    rw [_root_.ite_eq_right (mt Finset.mem_range.mpr hi), smul_zero]

lemma add (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun z => f z + g z) := by
  obtain ⟨n,⟨c,h⟩,d,h'⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨n, fun i => c i + d i, by simp [h, h', smul_add, Finset.sum_add_distrib]⟩

lemma neg (hf : IsPoly f) : IsPoly (fun z => -f z) :=
  hf.linear (-LinearMap.id)

lemma sub (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun z => f z - g z) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → E} (hf : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    simp_rw [Finset.sum_insert hi]
    exact hf.1.add (ih hf.2)

lemma bilinear (B : E →ₗ[ℂ] E' →ₗ[ℂ] V) {g : ℂ → E'} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun z => B (f z) (g z)) := by
  obtain ⟨n,c,h⟩ := hf
  obtain ⟨m,d,h'⟩ := hg
  simp only [h, h', map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, ← pow_add]
  exact sum _ fun i _ => sum _ fun j _ => monomial ..

lemma smul {p : ℂ → ℂ} (hp : IsPoly p) (hf : IsPoly f) :
    IsPoly (fun z => p z • f z) :=
  bilinear (LinearMap.lsmul ℂ E) hp hf

lemma mul {A : Type*} [Ring A] [Algebra ℂ A] {f g : ℂ → A}
    (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun z => f z * g z) :=
  bilinear (LinearMap.mul ℂ A) hf hg

lemma pow {A : Type*} [Ring A] [Algebra ℂ A] {f : ℂ → A}
    (hf : IsPoly f) (n : ℕ) : IsPoly (fun z => f z ^ n) := by
  induction n with
  | zero => simp_rw [pow_zero]; exact const _
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

lemma div_const {f : ℂ → ℂ} (hf : IsPoly f) (c : ℂ) : IsPoly (fun z => f z / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

lemma comp (hf : IsPoly f) {p : ℂ → ℂ} (hp : IsPoly p) :
    IsPoly (fun z => f (p z)) := by
  obtain ⟨n,c,h⟩ := hf
  simp_rw [h]
  exact sum _ fun i _ => (hp.pow i).smul (const _)

lemma polynomial (p : Polynomial ℂ) : IsPoly (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]
    exact (const _).mul (id.pow n)

lemma to_polynomial {f : ℂ → ℂ} (hf : IsPoly f) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  obtain ⟨n,c,h⟩ := hf
  refine ⟨∑ i ∈ Finset.range n, Polynomial.monomial i (c i), ?_⟩
  simp [h, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]

lemma unique (hf : IsPoly f) (hg : IsPoly g) {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ z ∈ s, f z = g z) (z : ℂ) : f z = g z := by
  let b := Module.Free.chooseBasis ℂ E
  apply b.ext_elem
  intro i
  obtain ⟨p,hp⟩ := (hf.linear (b.coord i)).to_polynomial
  obtain ⟨q,hq⟩ := (hg.linear (b.coord i)).to_polynomial
  have : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro t ht
    show p.eval t = q.eval t
    rw [← hp, ← hq, h t ht]
  change b.coord i (f z) = b.coord i (g z)
  rw [hp,hq,this]

lemma mem (hf : IsPoly f) (U : Submodule ℂ E) {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ z ∈ s, f z ∈ U) (z : ℂ) : f z ∈ U := by
  simpa using (hf.linear U.mkQ).unique (const 0) hs (by simpa) z

lemma infinite_steps {e : ℕ} (he : 0 < e) :
    (range fun n : ℕ => (e : ℂ) * n).Infinite :=
  infinite_range_of_injective fun _ _ h =>
    Nat.cast_injective (mul_left_cancel₀ (by exact_mod_cast he.ne') h)

lemma unique_steps (hf : IsPoly f) (hg : IsPoly g) {e : ℕ} (he : 0 < e)
    (h : ∀ n : ℕ, f (e * n) = g (e * n)) (z : ℂ) : f z = g z :=
  hf.unique hg (infinite_steps he) (by rintro _ ⟨n,rfl⟩; exact h n) z

lemma mem_steps (hf : IsPoly f) (U : Submodule ℂ E) {e : ℕ} (he : 0 < e)
    (h : ∀ n : ℕ, f (e * n) ∈ U) (z : ℂ) : f z ∈ U :=
  hf.mem U (infinite_steps he) (by rintro _ ⟨n,rfl⟩; exact h n) z

lemma analyticAt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : ℂ → D} (hf : IsPoly f) (z : ℂ) : AnalyticAt ℂ f z := by
  obtain ⟨n,c,h⟩ := hf
  rw [funext h]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow i).smul analyticAt_const

lemma bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : ℂ → D} (hf : IsPoly f) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ C * R ^ n := by
  obtain ⟨n,c,h⟩ := hf
  refine ⟨∑ i ∈ Finset.range n, ‖c i‖, n, by positivity, fun R hR z hz => ?_⟩
  rw [h, Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul, norm_pow, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) hz i).trans
    (pow_le_pow_right₀ hR (Finset.mem_range.mp hi).le)

variable {ι κ ν : Type*} {A : ℂ → Matrix ι κ ℂ}

lemma transpose (hA : IsPoly A) : IsPoly (fun z => (A z)ᵀ) :=
  hA.linear (transposeLinearEquiv _ _ _ _).toLinearMap

lemma mulVec [Fintype κ] {x : ℂ → κ → ℂ} (hA : IsPoly A) (hx : IsPoly x) :
    IsPoly (fun z => A z *ᵥ x z) :=
  bilinear (Matrix.mulVecBilin _ _) hA hx

lemma mat_mul [Fintype κ] {B : ℂ → Matrix κ ν ℂ} (hA : IsPoly A) (hB : IsPoly B) :
    IsPoly (fun z => A z * B z) := by
  exact bilinear (LinearMap.mk₂ ℂ (· * ·) Matrix.add_mul Matrix.smul_mul
    Matrix.mul_add (fun _ _ _ => Matrix.mul_smul ..)) hA hB

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.IsPoly
