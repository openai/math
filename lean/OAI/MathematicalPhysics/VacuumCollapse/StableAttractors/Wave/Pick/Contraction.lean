module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# A fixed point principle for wave paths

Use an exponential weight in a path norm. The invariant ball may use
a different weight. This is helpful when a larger ball leads to a larger
Lipschitz constant.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Filter Set
open scoped Topology
open scoped Accelerate FastAdditive

variable {ι : Type} [Fintype ι]

abbrev Y (ι : Type) := YData (ι → ℝ)

/-- Time window with reference slice. -/
structure Win where
  a : ℝ
  b : ℝ
  lt : a < b
  t₀ : ℝ
  mem : t₀ ∈ Icc a b

variable {I : Win} {n : ℕ} {r K : ℝ} {y : ℝ → Y ι}

abbrev Win.set (I : Win) := Icc I.a I.b
abbrev Win.len (I : Win) := I.b - I.a
def Win.w (I : Win) (K t : ℝ) := Real.exp (K * |t - I.t₀|)

/-- The exponential growth envelope. -/
def Env (n : ℕ) (I : Win) (K r : ℝ) (y : ℝ → Y ι) :=
  ∀ t ∈ I.set, ynorm n (y t) ≤ r * I.w K t

/-- Displacement evolves by velocity. -/
def Kin (I : Win) (y : ℝ → Y ι) :=
  ∀ t ∈ I.set, ∀ x, HasDerivWithinAt (fun s => (y s).1 x) ((y t).2 x) I.set t

lemma Win.w_pos {t : ℝ} : 0 < I.w K t := Real.exp_pos _

lemma Win.w_ge (hK : 0 ≤ K) (t) : 1 ≤ I.w K t := Real.one_le_exp (by positivity)

lemma Win.w_cont : Continuous (I.w K) := by unfold Win.w; fun_prop

lemma Env.nonneg (h : Env n I K r y) : 0 ≤ r := by
  simpa [Win.w] using (ynorm_nonneg ..).trans (h _ I.mem)

lemma Env.mono (h : Env n I K r y) {s} (hs : r ≤ s) : Env n I K s y :=
  fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right hs I.w_pos.le)

lemma Win.time {t} (ht : t ∈ I.set) : |t - I.t₀| ≤ I.len := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub ht.2 I.mem.1, sub_le_sub I.mem.2 ht.1⟩

lemma Env.uniform (h : Env n I K r y) (hK : 0 ≤ K) {M} (hM : I.len ≤ M)
    (t) (ht : t ∈ I.set) : ynorm n (y t) ≤ r * Real.exp (K * M) :=
  (h t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((Win.time ht).trans hM) hK)) h.nonneg)

/-- Closedness of the kinematic constraint. -/
private lemma kin_closed {X : Type} [TopologicalSpace X] {y : X → ℝ → Y ι}
    (cf : ∀ x, Continuous (fun p : X × ℝ => (y p.1 p.2).1 x))
    (cs : ∀ x, Continuous (fun p : X × ℝ => (y p.1 p.2).2 x)) :
    IsClosed {p | Kin I (y p)} := by
  have c (x p) : Continuous (fun t => (y p t).2 x) :=
    (cs x).comp (continuous_const.prodMk continuous_id)
  have iff (p) : Kin I (y p) ↔ ∀ t ∈ I.set, ∀ x, (y p t).1 x =
      (∫ s in I.a..t, (y p s).2 x) + (y p I.a).1 x := by
    constructor
    · intro h t ht x
      refine (sub_eq_iff_eq_add).mp (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs => (h s ⟨hs.1, hs.2.trans ht.2⟩ x).continuousWithinAt.mono
          (Icc_subset_Icc le_rfl ht.2))
        (fun s hs => ?_) ((c x p).intervalIntegrable ..)).symm
      have m := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      exact (h s (mem_of_mem_nhds m) x).hasDerivAt m
    · intro h t ht x
      exact (((c x p).integral_hasStrictDerivAt I.a t).hasDerivAt.add_const _).hasDerivWithinAt.congr
        (fun s hs => h s hs x) (h t ht x)
  simp_rw [iff, ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun x => ?_
  have l (s) : Continuous (fun p => (y p s).1 x) :=
    (cf x).comp (continuous_id.prodMk continuous_const)
  exact isClosed_eq (l t) ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p s => (y p s).2 x) (cs x) I.a t).add (l I.a))

/-- A complete metric space presenting the compatible paths
in a closed `K₀`-ball, up to agreement on the interval.
Intrinsic distance comes from the `K` weight instead. -/
private lemma ball_space (hn : 3 ≤ n) {c : ℝ → Y ι} (hc : YPath n I.set c)
    (K K₀ r : ℝ) :
    ∃ (D : Type) (_ : MetricSpace D) (_ : CompleteSpace D) (f : D → ℝ → Y ι),
      (∀ p q e, dist p q ≤ e ↔ Env n I K e (f p - f q)) ∧
      (∀ p, YPath n I.set (f p) ∧ Env n I K₀ r (f p - c) ∧ Kin I (f p)) ∧
      (∀ z, YPath n I.set z → Env n I K₀ r (z - c) → Kin I z → ∃ q, EqOn (f q) z I.set) := by
  have hn' : ((3 : ℕ) : ℝ)/2 < (n - 1 : ℕ) :=
    lt_of_lt_of_le (by norm_num : _ < ((2 : ℕ) : ℝ)) (Nat.cast_le.mpr (by omega))
  have hn'' : ((3 : ℕ) : ℝ)/2 < n := hn'.trans_le (Nat.cast_le.mpr (Nat.sub_le ..))
  have : Fact (((3 : ℕ) : ℝ)/2 < (n-1 : ℕ)) := ⟨hn'⟩
  have : Fact (((3 : ℕ) : ℝ)/2 < n) := ⟨hn''⟩
  have cw := I.w_cont (K := K)

  -- Work on a Banach space of continuous maps on the compact interval.
  let X := C(I.set, YFld n (ι → ℝ))
  let F (p : X) (t) := I.w K t • p (projIcc I.a I.b I.lt.le t)
  let f (p) (t) := (F p t).val
  have CF : Continuous (fun z : X × ℝ => F z.1 z.2) :=
    (cw.comp continuous_snd).smul (continuous_fst.eval (continuous_projIcc.comp continuous_snd))
  have path (p) : YPath n I.set (f p) :=
    .of_field (CF.comp (continuous_const.prodMk continuous_id)).continuousOn

  have : Nonempty I.set := ⟨⟨_, I.mem⟩⟩
  have metric (p q) (e) : dist p q ≤ e ↔ Env n I K e (f p - f q) := by
    rw [dist_eq_norm_sub, ContinuousMap.norm_le_of_nonempty, Subtype.forall]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    change _ ↔ ‖F p t - F q t‖ ≤ _
    unfold F
    rw [← smul_sub, norm_smul, projIcc_of_mem _ ht, Real.norm_of_nonneg I.w_pos.le,
      mul_comm, mul_le_mul_iff_left₀ I.w_pos]
    rfl

  let D := {p | Env n I K₀ r (f p - c) ∧ Kin I (f p)}
  have closed : IsClosed D := by
    change IsClosed ({p | Env n I K₀ r (f p - c)} ∩ {p | Kin I (f p)})
    refine IsClosed.inter ?_ (kin_closed
      (fun x => (Torus.Fld.eval hn'' x).continuous.comp CF.fst)
      (fun x => (Torus.Fld.eval hn' x).continuous.comp CF.snd))
    simp_rw [Env, ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun ht => isClosed_le ?_ continuous_const
    simp only [Pi.sub_apply]
    rw [← (hc.has _ ht).val_bundle]
    change Continuous (fun p => ‖F p t - (c t).bundle n‖)
    exact ((CF.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
  refine ⟨D, inferInstance, closed.completeSpace_coe, fun p => f p,
    fun p q => metric p q, fun p => ⟨path p, p.property⟩, ?_⟩

  -- Every compatible path in the ball has such a representative.
  intro z hz ez kz
  let q : X := ⟨fun t => (I.w K t)⁻¹ • (z t).bundle n,
    ((cw.inv₀ (fun _ => I.w_pos.ne')).comp continuous_subtype_val).smul hz.field.domRestrict⟩
  have eq : EqOn (f q) z I.set := by
    intro t ht
    unfold f F
    rw [projIcc_of_mem _ ht]
    change (I.w K t • (I.w K t)⁻¹ • (z t).bundle n).val = _
    rw [smul_inv_smul₀ I.w_pos.ne', (hz.has t ht).val_bundle]
  refine ⟨⟨q, ?_⟩, eq⟩
  refine ⟨fun t ht => by simpa only [Pi.sub_apply, eq ht] using ez t ht, fun t ht x => ?_⟩
  rw [eq ht]
  exact (kz t ht x).congr (fun s hs => by rw [eq hs]) (by rw [eq ht])

/-- Banach contraction principle in wave path language.

Ask for self-mapping and contraction estimates on kinematically
compatible paths, and for a first iterate starting at the center (which
need not itself satisfy compatibility). The graph `R` needn't respect
agreement on the interval: at the fixed point it relates two paths agreeing
there. This lets the iteration steps carry extra conclusions (such as
higher regularity).
-/
lemma fixed {K₀ : ℝ} {c : ℝ → Y ι} (hn : 3 ≤ n)
    (hc : YPath n I.set c) (hr : 0 ≤ r)
    (K : ℝ) (R : (ℝ → Y ι) → (ℝ → Y ι) → Prop)
    (maps : ∀ y, YPath n I.set y → Env n I K₀ r (y - c) → (Kin I y ∨ y = c) →
      ∃ z, YPath n I.set z ∧ Env n I K₀ r (z - c) ∧ Kin I z ∧ R y z)
    (lip : ∀ y z y' z', R y z → R y' z' →
      ∀ e, Env n I K e (y - y') → Env n I K (e/2) (z - z')) :
    ∃ y z, EqOn y z I.set ∧ Env n I K₀ r (z - c) ∧ R y z := by
  obtain ⟨D, m, complete, f, metric, range, cover⟩ := ball_space hn hc K K₀ r

  have maps' (y) (hy : YPath n I.set y) (he : Env n I K₀ r (y - c)) (hk : Kin I y ∨ y = c) :
      ∃ q : D, ∃ z, EqOn (f q) z I.set ∧ Env n I K₀ r (z - c) ∧ R y z := by
    obtain ⟨z, hz, ez, kz, hR⟩ := maps y hy he hk
    obtain ⟨q, eq⟩ := cover z hz ez kz
    exact ⟨q, z, eq, ez, hR⟩

  obtain ⟨q, -⟩ := maps' c hc (fun t _ => by
    simpa using mul_nonneg hr (I.w_pos (K := K₀) (t := t)).le) (.inr rfl)
  choose g z eq ez rel using fun p => maps' _ (range p).1 (range p).2.1 (.inl (range p).2.2)
  have contract : ContractingWith (1/2) g := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
    have h := lip _ _ _ _ (rel p) (rel p') _ ((metric _ _ _).mp le_rfl)
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div_mul_eq_div, metric]
    intro t ht
    rw [Pi.sub_apply, eq p ht, eq p' ht]
    exact h t ht
  obtain ⟨p, hp, -⟩ := contract.exists_fixedPoint q (edist_ne_top _ _)
  exact ⟨_, _, by simpa only [hp.eq] using eq p, ez p, rel p⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
