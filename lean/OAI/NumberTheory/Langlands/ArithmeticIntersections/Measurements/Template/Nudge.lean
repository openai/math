module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Grid.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
# Program correction

To transmit at a nearby parameter, it is possible to specialize the
additional signals just as before after nudging the gate variables.
For sufficiently near parameters the nudge respects the weighted Gauss
bounds. Also a bound on the cost in frequency of the program and plug.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter Oscillator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private lemma near_images {σ τ : Type} (b : σ → ℝ) (c : τ → ℝ)
    (P : Poly p σ) (g : ℝ) :
    ∃ d, ∀ u v : Poly p σ →ₐ[QpBar p] Poly p τ,
      (∀ x, Gauss c (u (X x)) (b x)) → (∀ x, Gauss c (v (X x)) (b x)) →
      (∀ x, Gauss c (v (X x) - u (X x)) d) →
      Gauss c (v P - u P) g := by
  induction P using induction_on generalizing g with
  | C a =>
    refine ⟨0, fun u v _ _ _ => ?_⟩
    simp only [← algebraMap_eq, AlgHom.commutes, sub_self, gauss_zero]
  | add P Q ih jh =>
    obtain ⟨r, hr⟩ := ih g
    obtain ⟨s, hs⟩ := jh g
    refine ⟨max r s, fun u v m n k => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact (hr u v m n fun x => (k x).mono (le_max_left ..)).add
      (hs u v m n fun x => (k x).mono (le_max_right ..))
  | mul_X P x ih =>
    obtain ⟨r, hr⟩ := ih (g - b x)
    obtain ⟨s, hs⟩ := exists_gauss b P
    refine ⟨max r (g - s), fun u v m n k => ?_⟩
    rw [map_mul, map_mul, show v P * v (X x) - u P * u (X x) =
      (v P - u P) * v (X x) + u P * (v (X x) - u (X x)) from by ring]
    apply Gauss.add
    · exact ((hr u v m n fun y => (k y).mono (le_max_left ..)).mul (n x)).mono (by linarith)
    · exact ((hs.map m).mul (k x)).mono (sub_le_iff_le_add'.mp (le_max_right ..))

namespace Cap

variable {s : Scale} {N L H : Type} (c : Cap s p N L)
variable (P : c.Program H)

def nudge (u v : H → QpBar p) : Poly p c.Var →ₐ[QpBar p] Poly p c.Var :=
  aeval (Sum.elim (MvPolynomial.X ∘ Sum.inl)
    (fun y => MvPolynomial.X (Sum.inr y) + rename Sum.inl (c.run P v y - c.run P u y)))

lemma plug_rename (z : c.Signal) (Q : Poly p c.X) :
    c.plug z (rename Sum.inl Q) = Q := by
  have id : (c.plug z).comp (rename Sum.inl) = AlgHom.id _ _ := by
    ext x; simp [plug]
  exact DFunLike.congr_fun id Q

lemma plug_nudge (u v : H → QpBar p) (Q : Poly p c.Var) :
    c.plug (c.run P u) (c.nudge P u v Q) = c.plug (c.run P v) Q := by
  have id : (c.plug (c.run P u)).comp (c.nudge P u v) = c.plug (c.run P v) := by
    ext x
    cases x with
    | inl x => simp [plug, nudge]
    | inr y =>
      rw [AlgHom.comp_apply, nudge, aeval_X, Sum.elim_inr, map_add, plug_rename]
      simp [plug]
  exact DFunLike.congr_fun id Q

lemma nudge_defined {E} (field : ∀ y, Defined E (P y)) {u v : H → QpBar p}
    (hu : ∀ i, u i ∈ E) (hv : ∀ i, v i ∈ E) {Q : Poly p c.Var} (h : Defined E Q) :
    Defined E (c.nudge P u v Q) := by
  have k (w : H → QpBar p) (m : ∀ i, w i ∈ E) (y) : Defined E (c.run P w y) := by
    apply (field y).map
    rintro (x | i)
    · simp
    · rw [aeval_X]
      exact defined_C (m i)
  apply h.map
  rintro (x | y)
  · simp [nudge]
  · rw [nudge, aeval_X, Sum.elim_inr]
    exact defined_X.add (((k v hv y).sub (k u hu y)).rename _)

lemma nudge_gauss (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v : H → QpBar p,
      (∀ i, ‖u i‖ ≤ B) → (∀ i, ‖v i‖ ≤ B) → (∀ i, dist (v i) (u i) ≤ η) →
      ∀ {Q g}, Gauss c.weight Q g → Gauss c.weight (c.nudge P u v Q) g := by
  let b : c.X ⊕ H → ℝ := Sum.elim c.wX fun _ => -B
  choose d hd using fun y => near_images b c.wX (P y) (c.wY y)
  obtain ⟨D, k⟩ := (Set.finite_range d).bddAbove
  let r (w : H → QpBar p) : Poly p (c.X ⊕ H) →ₐ[QpBar p] Poly p c.X :=
    aeval (Sum.elim MvPolynomial.X (C ∘ w))
  have good (w) (m : ∀ i, ‖w i‖ ≤ B) (x) : Gauss c.wX (r w (MvPolynomial.X x)) (b x) := by
    simp only [r, aeval_X]
    cases x with
    | inl x => exact gauss_X x
    | inr i =>
      apply gauss_C
      exact (m i).trans (show B ≤ Real.exp (- -B) by rw [neg_neg]; linarith [Real.add_one_le_exp B])
  refine ⟨Real.exp (-D), Real.exp_pos _, fun u v hu hv hi _ _ h => ?_⟩
  apply h.map
  rintro (x | y)
  · rw [nudge, aeval_X]
    exact gauss_X _
  rw [nudge, aeval_X, Sum.elim_inr]
  apply (gauss_X _).add
  refine Gauss.rename (b := c.wX) ?_ (fun _ => le_rfl)
  apply hd y (r u) (r v) (good u hu) (good v hv)
  rintro (x | i)
  · simp [r]
  apply Gauss.mono _ (k (Set.mem_range_self y))
  simp only [r, aeval_X, Sum.elim_inr, Function.comp_apply, ← map_sub]
  apply gauss_C
  simpa only [dist_eq_norm, Grade] using hi i

/-- A positive bound for program degrees. -/
def size : ℕ :=
  (Classical.choose (Set.finite_range fun y => (P y).totalDegree).bddAbove) + 1

lemma size_pos : 1 ≤ c.size P := Nat.succ_pos _

lemma le_size (y) : (P y).totalDegree ≤ c.size P :=
  (Classical.choose_spec (Set.finite_range fun y => (P y).totalDegree).bddAbove
    (Set.mem_range_self y)).trans (Nat.le_succ _)

lemma plug_band {Ω : Type} {G : Grid (QpBar p) Ω}
    {d : ℕ} {v : Ω → H → QpBar p} (h : ∀ i, (fun t => v t i) ∈ G.band d)
    (Q : Poly p c.Var) :
    G.Band (d * c.size P * Q.totalDegree) (fun t => c.plug (c.run P (v t)) Q) := by
  apply Grid.Band.eval
  rintro (x | y)
  · simp only [plug, aeval_X, Sum.elim_inl]
    exact .const _
  simp only [plug, aeval_X, Sum.elim_inr, run]
  apply Grid.Band.mono _ (Nat.mul_le_mul_left d (c.le_size P y))
  apply Grid.Band.eval
  rintro (x | i)
  · simp only [aeval_X, Sum.elim_inl]
    exact .const _
  simp only [aeval_X, Sum.elim_inr, Function.comp_apply]
  simpa only [Algebra.smul_def, mul_one, algebraMap_eq] using Grid.Band.gen (h i) (1 : Poly p c.X)

private lemma degEval {σ τ : Type} (Q : Poly p σ) {d : ℕ} {u : σ → Poly p τ}
    (h : ∀ x, (u x).totalDegree ≤ d) :
    (aeval u Q).totalDegree ≤ d * Q.totalDegree := by
  rw [Nat.mul_comm]
  exact degree_bind_on uses_univ (fun x _ => h x)

lemma nudge_degree (u v : H → QpBar p) (Q : Poly p c.Var) :
    (c.nudge P u v Q).totalDegree ≤ c.size P * Q.totalDegree := by
  have deg (w) (y) : (c.run P w y).totalDegree ≤ c.size P := by
    refine (degEval _ (d := 1) ?_).trans ?_
    · rintro (x | i) <;> simp
    rw [one_mul]; exact c.le_size ..
  apply degEval
  rintro (x | y)
  · simpa using c.size_pos P
  apply (totalDegree_add ..).trans
  refine max_le (by rw [totalDegree_X]; exact c.size_pos P) ?_
  apply (totalDegree_rename_le ..).trans
  exact (totalDegree_sub ..).trans (max_le (deg ..) (deg ..))

end Cap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
