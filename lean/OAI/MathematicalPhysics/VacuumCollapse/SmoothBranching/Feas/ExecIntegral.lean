module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Box search and integration

For a moderate box with computable endpoints and a function computable there:

* search for a point in the box minimizing the function (up to negligible error);
* compute the integral.

Functions assumed to respect negligibility of differences; e.g. Lipschitz
with moderate constant. For integration, also assume integrability on the box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

open MeasureTheory Set

variable {ι : Type} [Fintype ι]

namespace Quadrature

section
variable {a b : ι → ℝ} {n : ℕ}

private theorem adjacent {x : ℝ} (f : ℕ → ℝ)
    (hn : 0 < n) (l : f 0 ≤ x) (r : x ≤ f n) :
    ∃ i : Fin n, f i ≤ x ∧ x ≤ f (i.val + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, l, r⟩
  | succ n _ ih =>
    rcases le_total (f n) x with h | h
    · exact ⟨Fin.last n, h, r⟩
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩

def mark (x y : ℝ) (n k : ℕ) : ℝ := x + (k / (n : ℝ)) * (y - x)

theorem mark_mono {x y : ℝ} (h : x ≤ y) : Monotone (mark x y n) := by
  intro i j le
  unfold mark
  gcongr

theorem mark_zero (x y : ℝ) (n) : mark x y n 0 = x := by simp [mark]

theorem mark_last (x y : ℝ) (p : 0 < n) : mark x y n n = y := by
  rw [mark, div_self (by positivity)]
  ring

private def digits :
    Fin (n ^ Fintype.card ι) ≃ (ι → Fin n) :=
  ((Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl _)).trans finFunctionFinEquiv).symm

def digit (n k : ℕ) (i : ι) : ℕ :=
  k / n ^ (Fintype.equivFin ι i).val % n

def lower (a b : ι → ℝ) (n k : ℕ) : ι → ℝ :=
  fun i => mark (a i) (b i) n (digit n k i)

def upper (a b : ι → ℝ) (n k : ℕ) : ι → ℝ :=
  fun i => mark (a i) (b i) n (digit n k i + 1)

abbrev tile (a b : ι → ℝ) (n k : ℕ) : Set (ι → ℝ) :=
  Icc (lower a b n k) (upper a b n k)

theorem length_eq (a b : ι → ℝ) (n k) (i) :
    upper a b n k i - lower a b n k i = (b i - a i) / n := by
  unfold lower upper mark
  push_cast
  ring

theorem lower_le (h : a ≤ b) (n k) : lower a b n k ≤ upper a b n k :=
  fun i => mark_mono (h i) (Nat.le_succ _)

theorem tile_subset (h : a ≤ b) (p : 0 < n) (k) : tile a b n k ⊆ Icc a b :=
  Icc_subset_Icc
    (fun i => (mark_zero _ (b i) n).ge.trans (mark_mono (h i) (Nat.zero_le _)))
    (fun i => (mark_mono (h i) (Nat.mod_lt _ p)).trans (mark_last _ (b i) p).le)

theorem lower_mem (h : a ≤ b) (p : 0 < n) (k) : lower a b n k ∈ Icc a b :=
  tile_subset h p k ⟨le_rfl, lower_le h n k⟩

theorem close {k : ℕ} {x : ι → ℝ} (hx : x ∈ tile a b n k) :
    ‖x - lower a b n k‖ ≤ ‖b - a‖ / n := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx.1 i))]
  apply le_trans (sub_le_sub (hx.2 i) le_rfl)
  rw [length_eq]
  exact div_le_div_of_nonneg_right
    ((le_abs_self _).trans (norm_le_pi_norm (b - a) i)) (by positivity)

theorem cover (p : 0 < n) {x} (hx : x ∈ Icc a b) :
    ∃ k : Fin (n ^ Fintype.card ι), x ∈ tile a b n k := by
  choose d l r using fun i => adjacent (mark (a i) (b i) n) p
    ((mark_zero ..).le.trans (hx.1 i)) ((hx.2 i).trans (mark_last _ _ p).ge)
  obtain ⟨k, rfl⟩ := digits.surjective d
  exact ⟨k, l, r⟩

theorem disjoint (h : a ≤ b) :
    Pairwise (fun i j : Fin (n ^ Fintype.card ι) =>
      AEDisjoint volume (tile a b n i) (tile a b n j)) := by
  intro k l ne
  rw [volume_pi]
  refine AEDisjoint.congr (Disjoint.aedisjoint (Set.disjoint_left.mpr ?_))
    Measure.univ_pi_Ioc_ae_eq_Icc.symm Measure.univ_pi_Ioc_ae_eq_Icc.symm
  intro x hk hl
  apply ne
  apply digits.injective
  funext i
  apply Fin.ext
  have e := mem_pi.mp hk i (mem_univ _)
  have f := mem_pi.mp hl i (mem_univ _)
  rcases lt_trichotomy (digit n k i) (digit n l i) with q | q | q
  · exact False.elim (f.1.not_ge (e.2.trans (mark_mono (h i) q)))
  · exact q
  · exact False.elim (e.1.not_ge (f.2.trans (mark_mono (h i) q)))

def mass (a b : ι → ℝ) : ℝ := ∏ i, (b i - a i)

theorem mass_eq (h : a ≤ b) : volume.real (Icc a b) = mass a b := by
  rw [Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))

theorem tile_mass (h : a ≤ b) (n k) :
    volume.real (tile a b n k) = mass a b / ((n ^ Fintype.card ι : ℕ) : ℝ) := by
  rw [mass_eq (lower_le h n k)]
  simp only [mass, length_eq, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def rule (a b : ι → ℝ) (n : ℕ) (f : (ι → ℝ) → X) : X :=
  let N := n ^ Fintype.card ι
  mass a b • (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f (lower a b n k)

theorem error [CompleteSpace X] (h : a ≤ b) (p : 0 < n)
    {f : (ι → ℝ) → X} (hf : IntegrableOn f (Icc a b)) {ε : ℝ}
    (osc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖x - y‖ ≤ ‖b - a‖ / n → ‖f x - f y‖ ≤ ε) :
    ‖(∫ x in Icc a b, f x) - rule a b n f‖ ≤ ε * mass a b := by
  let N := n ^ Fintype.card ι
  have np : 0 < (N : ℝ) := by dsimp [N]; positivity
  have union : ⋃ k : Fin N, tile a b n k = Icc a b :=
    subset_antisymm (iUnion_subset fun k => tile_subset h p k)
      (fun _ hx => mem_iUnion.mpr (cover p hx))
  rw [← union, integral_iUnion_ae (fun _ => measurableSet_Icc.nullMeasurableSet)
    (disjoint h) (by rwa [union]), tsum_fintype]
  unfold rule
  dsimp only
  rw [← Fin.sum_univ_eq_sum_range, smul_smul, ← div_eq_mul_inv,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  have rhs : ∑ _ : Fin N, ε * (mass a b / N) = ε * mass a b := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← rhs]
  refine norm_sum_le_of_le _ fun k _ => ?_
  have fin : volume (tile a b n k) < ⊤ := isCompact_Icc.measure_lt_top
  rw [← tile_mass h n k, ← setIntegral_const,
    ← integral_sub (hf.mono_set (tile_subset h p k)) (integrableOn_const fin.ne)]
  exact norm_setIntegral_le_of_norm_le_const fin fun x hx =>
    osc x (tile_subset h p k hx) _ (lower_mem h p k) (close hx)

end

variable {a b : Var (ι → ℝ)}

theorem there (P : Plan) : Here W (0 < P.D) :=
  here_all pow_pos (by decide) _

theorem count (ι : Type) [Fintype ι] (P : Plan) :
    Safe P W (P.D ^ Fintype.card ι) :=
  Safe.D.pow (.const _)

theorem site (ca : Comp P W a) (cb : Comp P W b) {k : Var ℕ}
    (rk : Runs P W k) (bk : Here W (k < P.D ^ Fintype.card ι)) :
    Comp P W (lower a b P.D k) := by
  have sk := (count ι P).down rk (here_all le_of_lt ¿bk)
  refine .pi_fixed fun i => (ca.app i).add (Comp.mul ?_ ((cb.app i).sub (ca.app i)))
  have sd : Safe P W (digit P.D k i) := (sk.div (Safe.D.pow (.const _))).mod .D
  refine ((ExactRat.nat sd).div .bigD).feasible P fun h => ?_
  have l : Ev ((digit P.D k i : ℝ) < P.D) :=
    filter_all _ => Nat.cast_lt.mpr (Nat.mod_lt _ ¡((there P).ev h))
  have nn : Ev (0 ≤ (digit P.D k i : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [l, nn]

end Quadrature

/-- Stability on an internal domain: respects negligibility of differences. -/
def StableOn (b : Budget) {E F : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedAddCommGroup F]
    (f : Family (E → F)) (s : Family (Set E)) : Prop :=
  ∀ x : Family E, Ev (x ∈ s) → ∀ y : Family E, Ev (y ∈ s) →
    ‖x - y‖ ≺[b] 1 → ‖f x - f y‖ ≺[b] 1

theorem StableOn.lipschitz {b : Budget} {E F : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedAddCommGroup F]
    {f : Family (E → F)} {s : Family (Set E)} {L : Hy NNReal}
    (h : Ev (LipschitzOnWith L f s)) (m : (L : Hy ℝ) ≲[b] 1) :
    StableOn b f s := by
  intro x hx y hy near
  have : Ev (‖f x - f y‖ ≤ L * ‖x - y‖) :=
    filter_all _ => (¡h).norm_sub_le ¡hx ¡hy
  ugrow [this, m, near]

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem stable_jet {b : Budget} {s : Hy (Set X)} (cv : Ev (Convex ℝ s))
    {f : Hy (X → Y)} (h : ∀ x : Hy X, Ev (x ∈ s) → JetAt b 1 1 f x) :
    Ev (ContinuousOn f s) ∧ StableOn b f s := by
  obtain ⟨C, m, _, q⟩ := jetAt_uniform b _ (fun _ => 1) (fun _ => 1) (fun _ => f) id h
  simp only [id, abs_one, mul_one] at q
  constructor
  · exact filter_all _ => fun x hx => ((¡q) x hx).1.continuousAt.continuousWithinAt
  intro x hx y hy near
  have : Ev (‖f x - f y‖ ≤ C * ‖x - y‖) :=
    filter_all _ => (¡cv).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((¡q) z hz).1.differentiableAt (by norm_num))
      (fun z hz => (fderiv_le_jnorm le_rfl).trans ((¡q) z hz).2)
      ¡hy ¡hx
  ugrow [this, m, near]

namespace CoordSpace
variable (X) [Coords X] [CoordSpace X]

theorem finiteDimensional : FiniteDimensional ℝ X := by
  let l : X →ₗ[ℝ] (Option (Coords.Index X) → ℝ) :=
    LinearMap.pi (fun i => (coordL i).toLinearMap)
  refine FiniteDimensional.of_injective l ((injective_iff_map_eq_zero _).mpr ?_)
  intro x h
  obtain ⟨i, q⟩ := exists_bound x
  have : coord0 x i = 0 := congrFun h i
  rw [this, abs_zero, mul_zero] at q
  exact norm_le_zero_iff.mp q

theorem complete : CompleteSpace X :=
  have := finiteDimensional X
  FiniteDimensional.complete ℝ X

end CoordSpace

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

variable [Coords Y] [CoordSpace Y]

open Quadrature

section Box

variable {a b : Var (ι → ℝ)}

/-- Computable integral over a box. -/
theorem Comp.integral_box
    (ca : Comp P W a) (cb : Comp P W b) (h : Here W (a ≤ b))
    (f : Vars ((ι → ℝ) → E))
    (integrable : Here W (IntegrableOn f (Icc a b)))
    (stable : ∀ [Point], Active W → StableOn P.poly f (Icc a b))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var (ι → ℝ), Comp P U x →
      Here U (x ∈ Icc a b) → Comp P U (f x)) :
    Comp P W (∫ x in Icc a b, f x) := by
  have cm : Comp P W (mass a b) := .product _ _ (fun i _ => (cb.app i).sub (ca.app i))
  have cr : Comp P W (rule a b P.D f) := by
    refine cm.smul (mean_range P (count ι P) _ ?_)
    intro U r k rk bk
    exact sample r _ (site (ca.mono r) (cb.mono r) rk bk)
      (here_all lower_mem ¿(h.mono r) ¿(there P) k)
  refine cr.close fun w => P.strict_one.mpr fun m sm => ?_
  let ε : Hy ℝ := P.step m / (1 + |mass a b|)
  have sep : 1 ≲[P.poly] ε := by
    dsimp [ε]
    have : Ev (0 < 1 + |mass a b|) := .of_forall (by intro; positivity)
    ugrow [this, cm.bound w, P.same_step sm]
  have pe : Ev (0 < ε) := filter_all _ => div_pos ¡(P.step_pos m).ev (by positivity)
  have osc : Ev (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖x - y‖ ≤ ‖b - a‖ / P.D → ‖f x - f y‖ ≤ ε) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
    ev_imp.mpr fun le => by
      have d := stable w x hx y hy (by ugrow [le, (cb.sub ca).bound_norm w, P.strict_D])
      ugrow [d, sep, pe]
  exact filter_all _ => by
    let := CoordSpace.complete E
    rw [abs_norm]
    apply (Quadrature.error ¡(h.ev w) ¡((there P).ev w) ¡(integrable.ev w) ¡osc).trans
    calc
      ε * mass a b ≤ ε * (1 + |mass a b|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (mass a b)]) (¡pe).le
      _ = _ := div_mul_cancel₀ _ (by positivity)

theorem Comp.integral_box_jet
    (ca : Comp P W a) (cb : Comp P W b) (h : Here W (a ≤ b))
    (f : Var ((ι → ℝ) → Y))
    (jet : ∀ [Point], Active W → ∀ x : Hy (ι → ℝ), Ev (x ∈ Icc a b) →
      JetAt P.poly 1 1 f x)
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var (ι → ℝ), Comp P U x →
      Here U (x ∈ Icc a b) → Comp P U (f x)) :
    Comp P W (∫ x in Icc a b, f x) := by
  have cv [Point] : Ev (Convex ℝ (Icc a b)) := .of_forall (fun [_] => convex_Icc _ _)
  exact ca.integral_box cb h f (.of fun w =>
    filter_all _ => (¡(stable_jet cv (jet w)).1).integrableOn_compact isCompact_Icc)
    (fun w => (stable_jet cv (jet w)).2) sample

/-- Search for a minimum in a box. Without continuity we still get a
computable point rivaling some nearby competitor for each given competitor. -/
theorem search_box
    (ca : Comp P W a) (cb : Comp P W b) (h : Here W (a ≤ b))
    (f : Var ((ι → ℝ) → ℝ))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var (ι → ℝ), Comp P U x →
      Here U (x ∈ Icc a b) → Comp P U (f x)) :
    ∃ x : Var (ι → ℝ), Comp P W x ∧ Here W (x ∈ Icc a b) ∧
      ∀ [Point], Active W → ∀ z : Hy (ι → ℝ), Ev (z ∈ Icc a b) →
      ∃ (y : Hy (ι → ℝ)) (δ : Hy ℝ), Ev (y ∈ Icc a b) ∧ ‖y - z‖ ≺[P.poly] 1 ∧
        δ ≺[P.poly] 1 ∧ Ev (f x ≤ f y + δ) := by
  have bd := (count (W := W) ι P).run.bound
  have mem (k : Var ℕ) : Here W (lower a b P.D k ∈ Icc a b) :=
    here_all lower_mem ¿h ¿(there P) k
  obtain ⟨i, δ, ri, negl, q⟩ := find_min (W := W) P (· < P.D ^ Fintype.card ι)
    (fun k => f (lower a b P.D k))
    (here_all by
      have p := pow_pos ¿(there P) (Fintype.card ι)
      exact ⟨0, p.trans ¿bd, p⟩)
    (fun _ _ _ rk => rk.lt (count ι P).run)
    (fun _ r k rk bk => sample r _ (site (ca.mono r) (cb.mono r) rk bk) ((mem k).mono r))
  refine ⟨_, site ca cb ri q.left, mem i, ?_⟩
  intro _ w z hz
  have box := h.ev w
  have p := (there P).ev w
  have e : Ev (∃ y ∈ Icc a b,
      ‖y - z‖ ≤ ‖b - a‖ / P.D ∧ f (lower a b P.D i) ≤ f y + δ) :=
    filter_all _ => by
      obtain ⟨k, hk⟩ := cover ¡p ¡hz
      exact ⟨_, lower_mem ¡box ¡p k, (norm_sub_rev ..).trans_le (close hk),
        (¡(q.right.ev w)) k (k.isLt.trans ¡(bd.ev w)) k.isLt⟩
  obtain ⟨y, hy⟩ := ev_exists.mp e
  refine ⟨y, δ, hy.left, ?_, neglig_iff.mp negl w, hy.right.right⟩
  ugrow [hy.right.left, (cb.sub ca).bound_norm w, P.strict_D]

theorem Comp.of_max_box
    (ca : Comp P W a) (cb : Comp P W b)
    (f : Var ((ι → ℝ) → ℝ)) {t : Var ℝ}
    (upper : Here W (∀ x ∈ Icc a b, f x ≤ t))
    (attain : Here W (∃ x ∈ Icc a b, f x = t))
    (stable : ∀ [Point], Active W → StableOn P.poly f (Icc a b))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var (ι → ℝ), Comp P U x →
      Here U (x ∈ Icc a b) → Comp P U (f x)) :
    Comp P W t := by
  have h : Here W (a ≤ b) :=
    here_all by obtain ⟨_, ⟨l, r⟩, _⟩ := (¿attain); exact l.trans r
  obtain ⟨x, cx, mx, q⟩ := search_box ca cb h (fun x => -f x)
    (fun _ r x c m => (sample r x c m).neg)
  refine (sample .rfl x cx mx).close_real fun w => ?_
  obtain ⟨z, hz⟩ := ev_exists.mp (attain.ev w)
  obtain ⟨y, δ, my, d, e, k⟩ := q w z hz.left
  have u : Ev (f x ≤ t) :=
    filter_all _ => (¡(upper.ev w)) x ¡(mx.ev w)
  have : Ev (|t - f x| ≤ δ - (f y - f z)) :=
    filter_all _ => by rw [abs_of_nonneg (sub_nonneg.mpr ¡u), ← ¡hz.right]; linarith [¡k]
  have s := stable w y my z hz.left d
  simp only [Real.norm_eq_abs] at s
  ugrow [this, e, s]

/-- Solve for a point of a box using a scalar residual that tests
negligibility of the error. -/
theorem Comp.root_box
    (ca : Comp P W a) (cb : Comp P W b) {x : Var (ι → ℝ)}
    (mem : Here W (x ∈ Icc a b)) (r : Var ((ι → ℝ) → ℝ))
    (test : ∀ [Point], Active W → ∀ y : Hy (ι → ℝ), Ev (y ∈ Icc a b) →
      (‖y - x‖ ≺[P.poly] 1 ↔ r y ≺[P.poly] 1))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Var (ι → ℝ), Comp P U y →
      Here U (y ∈ Icc a b) → Comp P U (r y)) :
    Comp P W x := by
  have h : Here W (a ≤ b) := here_all (¿mem).1.trans (¿mem).2
  obtain ⟨z, cz, mz, q⟩ := search_box ca cb h (fun y => |r y|)
    (fun _ s y c m => (sample s y c m).abs)
  refine cz.close fun w => ?_
  obtain ⟨y, δ, my, d, e, k⟩ := q w x (mem.ev w)
  have rz : r z ≺[P.poly] 1 := by ugrow [k, e, (test w y my).mp d]
  simpa only [norm_sub_rev] using (test w z (mz.ev w)).mpr rz

end Box

section Interval

private abbrev U₁ := Unit → ℝ

private def vec (x : ℝ) : U₁ := fun _ => x

private theorem inside {a b : ℝ} {x : U₁} :
    x ∈ Icc (vec a) (vec b) ↔ x () ∈ Icc a b :=
  ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

private theorem dist₁ (x y : U₁) : ‖x - y‖ = |x () - y ()| :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ => le_rfl)
    (norm_le_pi_norm (x - y) ())

variable {a b : Var ℝ}

theorem Comp.root_Icc
    (ca : Comp P W a) (cb : Comp P W b) {x : Var ℝ}
    (mem : Here W (x ∈ Icc a b)) (r : Var (ℝ → ℝ))
    (test : ∀ [Point], Active W → ∀ y : Hy ℝ, Ev (y ∈ Icc a b) →
      (y - x ≺[P.poly] 1 ↔ r y ≺[P.poly] 1))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Var ℝ, Comp P U y →
      Here U (y ∈ Icc a b) → Comp P U (r y)) :
    Comp P W x := by
  have ca' : Comp P W (vec a) := .pi_fixed fun _ => ca
  have cb' : Comp P W (vec b) := .pi_fixed fun _ => cb
  refine (ca'.root_box cb' (x := vec x) (here_all inside.mpr ¿mem) (fun y => r (y ()))
    ?_ (fun _ s y c m => sample s _ (c.app ()) (here_all inside.mp ¿m))).app ()
  intro _ w y m
  simp only [dist₁, vec]
  have t := test w (y ()) (filter_all _ => inside.mp ¡m)
  exact (Iff.intro (fun h => by ugrow [h]) (fun h => by ugrow [h])).trans t

theorem Comp.of_max_Icc
    (ca : Comp P W a) (cb : Comp P W b)
    (f : Var (ℝ → ℝ)) {t : Var ℝ}
    (upper : Here W (∀ x ∈ Icc a b, f x ≤ t))
    (attain : Here W (∃ x ∈ Icc a b, f x = t))
    (stable : ∀ [Point], Active W → StableOn P.poly f (Icc a b))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x →
      Here U (x ∈ Icc a b) → Comp P U (f x)) :
    Comp P W t := by
  have ca' : Comp P W (vec a) := .pi_fixed fun _ => ca
  have cb' : Comp P W (vec b) := .pi_fixed fun _ => cb
  refine ca'.of_max_box cb' (fun x => f (x ())) (here_all fun x m => (¿upper) _ (inside.mp m)) ?_
    ?_ (fun _ s y c m => sample s _ (c.app ()) (here_all inside.mp ¿m))
  · exact here_all by obtain ⟨x, m, e⟩ := (¿attain); exact ⟨vec x, inside.mpr m, e⟩
  · intro _ w x mx y my d
    simp only [dist₁] at d
    exact stable w _ (mx.mono inside.mp) _ (my.mono inside.mp) d

private theorem preimage (a b : ℝ) :
    Icc (vec a) (vec b) = MeasurableEquiv.funUnique Unit ℝ ⁻¹' Icc a b :=
  Set.ext fun _ => inside

theorem Comp.integral_Icc
    (ca : Comp P W a) (cb : Comp P W b) (h : Here W (a ≤ b))
    (f : Vars (ℝ → E))
    (integrable : Here W (IntegrableOn f (Icc a b)))
    (stable : ∀ [Point], Active W → StableOn P.poly f (Icc a b))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x →
      Here U (x ∈ Icc a b) → Comp P U (f x)) :
    Comp P W (∫ x in Icc a b, f x) := by
  have ca' : Comp P W (vec a) := .pi_fixed fun _ => ca
  have cb' : Comp P W (vec b) := .pi_fixed fun _ => cb
  have mp := volume_preserving_funUnique Unit ℝ
  have emb := (MeasurableEquiv.funUnique Unit ℝ).measurableEmbedding
  refine (ca'.integral_box cb' (here_all fun _ => ¿h) (fun x => f (x ())) ?_
    ?_ (fun _ s y c m => sample s _ (c.app ()) (here_all inside.mp ¿m))).congr ?_
  · exact here_all by
      dsimp only
      rw [preimage]
      exact (mp.integrableOn_comp_preimage emb).mpr (¿integrable)
  · intro _ w x mx y my d
    simp only [dist₁] at d
    exact stable w _ (mx.mono inside.mp) _ (my.mono inside.mp) d
  · exact here_all by dsimp only; rw [preimage]; exact mp.setIntegral_preimage_emb emb f (Icc a b)

/-- Interval integration. -/
protected theorem Comp.intervalIntegral
    (ca : Comp P W a) (cb : Comp P W b)
    (f : Vars (ℝ → E))
    (integrable : Here W (IntervalIntegrable f volume a b))
    (stable : ∀ [Point], Active W → StableOn P.poly f (uIcc a b))
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x →
      Here U (x ∈ uIcc a b) → Comp P U (f x)) :
    Comp P W (∫ x in a..b, f x) := by
  have aux {c : Var ℝ} (cc : Comp P W c) (m : Here W (c ∈ uIcc a b)) :
      Comp P W (∫ x in Icc c (a ⊔ b), f x) := by
    have sub : Here W (Icc c (a ⊔ b) ⊆ uIcc a b) := here_all Icc_subset_Icc (¿m).1 le_rfl
    refine cc.integral_Icc (ca.max cb) (here_all (¿m).2) f
      (here_all ((intervalIntegrable_iff' (by finiteness)).mp ¿integrable).mono_set ¿sub) ?_ ?_
    · exact fun w x mx y my => stable w x (filter_all _ => (¡(sub.ev w)) ¡mx)
        y (filter_all _ => (¡(sub.ev w)) ¡my)
    · exact fun _ r x cx mx => sample r x cx (here_all (¿(sub.mono r)) ¿mx)
  refine ((aux ca (here_all left_mem_uIcc)).sub
    (aux cb (here_all right_mem_uIcc))).congr ?_
  exact here_all by
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, intervalIntegral]
    rcases le_total a b with h | h <;> simp [h]

theorem Comp.intervalIntegral_jet
    (ca : Comp P W a) (cb : Comp P W b)
    (f : Var (ℝ → Y))
    (jet : ∀ [Point], Active W → ∀ x : Hy ℝ, Ev (x ∈ uIcc a b) →
      JetAt P.poly 1 1 f x)
    (sample : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x →
      Here U (x ∈ uIcc a b) → Comp P U (f x)) :
    Comp P W (∫ x in a..b, f x) := by
  have cv [Point] : Ev (Convex ℝ (uIcc a b)) := .of_forall (fun [_] => convex_uIcc _ _)
  exact ca.intervalIntegral cb f (.of fun w =>
    filter_all _ => (¡(stable_jet cv (jet w)).1).intervalIntegrable)
    (fun w => (stable_jet cv (jet w)).2) sample

end Interval

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
