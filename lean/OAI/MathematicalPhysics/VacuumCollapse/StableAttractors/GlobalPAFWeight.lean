module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFEnvelope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntComplete -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- internal

/-!
# Weighted Sobolev calculus

The weighted raw spaces are Banach at high order. For bounds we use
`RDom` (`WDom` abbreviation), i.e., ordinary domination of norms along
the ultrafilter, including membership.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open AFWeight Gauge
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {m : Mode} {j : ℕ} {δ δ' : ℝ}

namespace RDom

variable {a b : ℋ ℝ} {f : ℋ (X 3 → E)} {g : ℋ (X 3 → F)}

theorem wmono (h : WDom m j δ f a) {i : ℕ} (hij : i ≤ j) (hd : δ ≤ δ') :
    WDom m i δ' f a := /-impl-/ by
  obtain ⟨p, hp, -, hl⟩ := h.charts
  apply WDom.of_charts hp
  intro k x hx
  refine ((hl k x hx).lower hij).trans (Dom.mul_left ?_ _)
  apply Dom.of_le
  evt []
  rw [Real.norm_of_nonneg (radius_pow_pos _ _).le]
  exact (Real.rpow_le_rpow_of_exponent_le (radius_ge k) hd).trans (le_abs_self _)

theorem wsup (h : WDom m j δ f a) : WDom .sup j δ f a := /-impl-/
  WDom.of_sup (fun _ _ hx => h.wdyad hx)

theorem wloosen {m' : Mode} (h : WDom m j δ f a) (hd : δ < δ') :
    WDom m' j δ' f a := /-impl-/ by
  apply WDom.of_charts (Env.geometric _ a (sub_neg.mpr hd))
  intro k x hx
  apply ((h.wdyad hx).trans (Dom.refl.abs_right.mul_right _)).congr_right
  evt []
  rw [mul_assoc, ← Real.rpow_add (radius_pos _), sub_add_cancel]

theorem wzonal (h : WDom m j δ f a) (i : ℋ ℕ) :
    RDom (hOnSpace j (zone i) E) (piece δ f i) a := /-impl-/
  h.map_le (Ev.all fun hf => bd_zonal ((space ..).bd_size hf) i)

theorem wsup_of (h : ∀ i : ℋ ℕ, RDom (hOnSpace j (zone i) E) (piece δ f i) a) :
    WDom .sup j δ f a := /-impl-/
  wdom_of_env (Env.sup a) (fun i => (h i).trans Dom.refl.abs_right)

theorem wlocal (h : WDom m j δ f a) {s : Set (X 3)} (hs : IsCompact s) :
    RDom (hOnSpace j s E) f a := /-impl-/
  LDom.compact hs (fun x _ => h.wloc x)

/-- Estimate in rescaled coordinates on annuli. -/
theorem wzoom (h : WDom m j δ f a) {D : ℋ ℝ} (hD : Ev (1 ≤ D))
    {s : Set (X 3)} (hs : IsCompact s) (h0 : 0 ∉ s) :
    RDom (hOnSpace j s E) (fun x => f (D • x)) (a * D ^ δ) := /-impl-/
  LDom.compact hs fun _ hx => h.wchart hD (.inl (fun he => h0 (he ▸ hx)))

/-- Global weighted pointwise estimate. -/
theorem weval (h : WDom m j δ f a) (hj : 6 ≤ j) (x : ℋ (X 3)) :
    ordinary.Dom (f x) (a * (Real.sqrt (1 + len x ^ 2)) ^ δ) := /-impl-/ by
  obtain ⟨i, y, hy, hc⟩ := exists_chart x
  have hg := goodPt_zone (hy.mono fun hh => subset_closure hh)
  have hl := hg.like (Ev.all (radius_ge _)) hc
  exact (((h.wdyad hg).eval hc (by omega)).trans ((hl.symm.rpow δ).dom.mul_left a)).congr
    (Ev.all (by intro; rw [smul_inv_smul₀ (radius_pos _).ne']))

theorem wpder (h : WDom m j δ f a) (hj : 8 ≤ j) (i : Fin 3) :
    WDom m (j-1) (δ-1) (pd i f) a := /-impl-/ by
  obtain ⟨p, hp, -, hl⟩ := h.charts
  apply WDom.of_charts hp
  intro k x hx
  refine ((((hl k x hx).pder (by omega) i).smul
    (Dom.refl (a := (radius k)⁻¹))).congr ?_).congr_right ?_
  · evt []
    funext y
    rw [Pi.smul_apply, pd_comp_smul, inv_smul_smul₀ (radius_pos _).ne']
  · evt []
    rw [mul_left_comm, Real.rpow_sub_one (radius_pos _).ne', div_eq_inv_mul]

theorem wclm (h : WDom m j δ f a) (L : E →L[ℝ] F) :
    WDom m j δ (fun x => L (f x)) a := /-impl-/ by
  obtain ⟨p, hp, -, hl⟩ := h.charts
  exact WDom.of_charts hp (fun i x hx => (hl i x hx).clm L)

theorem wpair (h : WDom m j δ f a) (h' : WDom m j δ g a) :
    WDom m j δ (fun x => (f x, g x)) a := /-impl-/ by
  refine ((h.wclm (.inl ℝ E F)).add (h'.wclm (.inr ℝ E F))).congr ?_
  evt []
  funext x
  exact Prod.ext (add_zero _) (zero_add _)

theorem wpi {ι : Type} [Fintype ι] {f : ℋ (X 3 → ι → E)}
    (h : ∀ i : ι, WDom m j δ (fun x => f x i) a) : WDom m j δ f a := /-impl-/ by
  classical
  apply (RDom.sum Finset.univ (fun i _ => (h i).wclm (.single ℝ (fun _ => E) i))).congr
  evt []
  ext x i
  simp [Pi.single_apply]

theorem wconst {v : ℋ E} (h : ordinary.Dom v a) (j : ℕ) :
    WDom .sup j 0 (fun _ => v) a := /-impl-/
  WDom.of_sup_zero (fun _ _ _ => LDom.constant h)

theorem wbil (h : WDom m j δ f a) (h' : WDom .sup j δ' g b)
    (hj : 12 ≤ j) (B : E →L[ℝ] F →L[ℝ] H) :
    WDom m j (δ + δ') (fun x => B (f x) (g x)) (a * b) := /-impl-/ by
  obtain ⟨p, hp, -, hl⟩ := h.charts
  apply WDom.of_charts (hp.mul_right b)
  intro i x hx
  apply ((hl i x hx).bil ((h'.wdyad hx).trans
    (Dom.refl.abs_right.mul_right _)) (by omega) B).congr_right
  evt []
  rw [Real.rpow_add (radius_pos _)]
  exact (mul_mul_mul_comm ..).trans (by rw [mul_comm _ |b|])

theorem wcomp (h : WDom .sup j 0 f 1) (hj : 12 ≤ j)
    {p : E → F} (hp : ContDiff ℝ ∞ p) :
    WDom .sup j 0 (fun x => p (f x)) 1 := /-impl-/
  WDom.of_sup_zero fun _ _ hx =>
    (h.wdyad_zero hx).comp (by omega) (hp.of_le (WithTop.coe_le_coe.mpr le_top))

/-- Thus multiplication by powers of ⟨x⟩ shifts weights (apply `wbil`). -/
theorem wbracket (j : ℕ) (δ : ℝ) :
    WDom .sup j δ (fun x => (Real.sqrt (1 + len x ^ 2)) ^ δ) 1 := /-impl-/ by
  apply WDom.of_sup
  intro i x hx
  obtain ⟨a, hc, ha⟩ := hx.cv_inv (Ev.all (radius_ge _))
  have hpos : 0 < a ^ 2 + len x ^ 2 := by
    rcases ha with h | h
    · have := len_pos.mpr h
      positivity
    · positivity
  have hs : CAt ((max 4 j : ℕ) : ℕ∞)
      (fun z : ℝ × X 3 => (Real.sqrt (z.1 ^ 2 + len z.2 ^ 2)) ^ δ) (a, x) :=
    ((((contDiffAt_fst.pow 2).add
      (contDiff_len_sq.contDiffAt.comp (a, x) contDiffAt_snd)).sqrt hpos.ne').rpow contDiffAt_const
      (Real.sqrt_pos.mpr hpos).ne')
  refine ((((LDom.param (by omega) hc hs).lower (le_max_right ..)).smul
    (Dom.refl (a := radius i ^ δ))).congr ?_).congr_right (Ev.all (mul_comm ..))
  evt []
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← bracket_smul (radius_pos i),
    ← Real.mul_rpow (radius_pos _).le
      (div_nonneg (bracket_pos _).le (radius_pos _).le), mul_div_cancel₀ _ (radius_pos _).ne']
  rfl

end RDom

namespace AFWeight

theorem space_hAt {f : X 3 → E} (h : (space m j δ E).Has f) (x) :
    HAt j f x := /-impl-/ by
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  exact ((RDom.const h).wlocal (isCompact_closedBall ..)).has_std

instance sep : (space m j δ E).Sep := /-impl-/ by
  constructor
  intro f hf h0
  funext x
  obtain ⟨i, hi⟩ := exists_zone x
  have hn := ((bd_seq ((space m j δ E).bd_size hf)).le i).trans h0.le
  have he := ((space_zonal hf i).norm_eq_zero (by
    rw [(isOpen_zone i).interior_eq]; exact subset_closure)).mp
      (le_antisymm hn (hNorm_nonneg ..)) hi
  rw [piece, smul_inv_smul₀ (radius_pos _).ne', Pi.zero_apply] at he
  exact (smul_eq_zero.mp he).resolve_left (radius_pow_pos _ _).ne'

open Filter Topology

-- begin internal

private theorem local_fatou {s : Set (X 3)} (hs : IsOpen s) (hj : 6 ≤ j)
    {u : ℕ → X 3 → E} {f : X 3 → E} {b : ℕ → ℝ} {r : ℝ}
    (h : ∀ n, HOn j (u n) s) (hb : ∀ n, hNorm j (u n) s ≤ b n)
    (ht : Tendsto b atTop (𝓝 r))
    (hf : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    (hOnSpace j s E).Bd r f := by
  obtain ⟨hm, hn⟩ := memH_fatou (fun n => (h n).mem) hb ht (Eventually.of_forall hf)
  refine ⟨show HOn j f s from ⟨hm, fun x hx => ?_⟩, hn⟩
  obtain ⟨a, ha, hsub⟩ := Metric.isOpen_iff.mp hs x hx
  obtain ⟨L, hL⟩ := exists_hGeom_ball x ha
  have hl := (hOn_fatou hL (by omega : 3 < 2*j) (fun n => (h n).mono hsub)
    (fun n => ((h n).mem.norm_mono hsub).trans (hb n)) ht (fun y _ => hf y)).1
  exact (hl.continuousOn.continuousAt (Metric.ball_mem_nhds x ha)).continuousWithinAt

private theorem fatou (hj : 6 ≤ j) {u : ℕ → X 3 → E} {f : X 3 → E} {r : ℝ}
    (h : ∀ n, (space m j δ E).Bd r (u n))
    (hf : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    (space m j δ E).Bd r f := by
  let p n := pieceNorm j δ (u n)
  have hp n : SeqLe m (p n) r := bd_seq (h n)
  obtain ⟨q, hq, φ, hφ, hv⟩ :=
    (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := 0) (b := r)).tendsto_subseq
      (x := p) (fun n i _ => ⟨(hp n).nn i, (hp n).le i⟩)
  have ht (i) := tendsto_pi_nhds.mp hv i
  apply bd_of_seq (p := q)
  · refine ⟨fun i => (hq i trivial).1, fun i => (hq i trivial).2, fun e s => ?_⟩
    exact le_of_tendsto' (tendsto_finsetSum s fun i _ => (ht i).pow 2)
      (fun n => (hp (φ n)).sum e s)
  · exact fun i => local_fatou (isOpen_zone _) hj (fun n => space_zonal (h (φ n)).has i)
      (fun _ => le_rfl) (ht i) (fun _ => ((hf _).comp hφ.tendsto_atTop).const_smul _)

-- end internal

/-- Completeness (use `haveI : ... := AFWeight.complete hj`). -/
theorem complete (hj : 6 ≤ j) : (space m j δ E).Complete := /-impl-/ by
  constructor
  let S := space m j δ E
  intro u hu hc
  have hx (x) : CauchySeq (fun n => u n x) := by
    have hc' : Tendsto (fun n : ℕ × ℕ => S.size (u n.1 - u n.2)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      refine ⟨(N, N), fun n hn => ?_⟩
      rw [dist_zero_right, Real.norm_of_nonneg (S.nonneg (S.sub (hu _) (hu _)))]
      exact hN _ hn.1 _ hn.2
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [dist_eq_norm]
    apply tendsto_of_follows
    intro ij hij
    have hb : Cv (S.size (u ij.1 - u ij.2)) 0 := hc'.comp hij
    have hd : WDom m j δ (u ij.1 - u ij.2) (S.size (u ij.1 - u ij.2)) :=
      RDom.self (Ev.all (S.sub (hu _) (hu _)))
    apply (hd.weval hj x).norm.cv_zero
    simpa only [zero_mul] using hb.mul_const ((Real.sqrt (1 + len x ^ 2)) ^ δ)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hx x)
  have hb (ε) (hε : 0 < ε) : ∃ N, ∀ i ≥ N, S.Bd ε (u i - f) := by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i hi => fatou (u := fun n => u i - u (n+N)) hj
      (fun n => ⟨S.sub (hu _) (hu _), (hN _ hi _ (Nat.le_add_left ..)).le⟩)
      (fun x => tendsto_const_nhds.sub ((hf x).comp (tendsto_add_atTop_nat N)))⟩
  refine ⟨f, ?_, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  · obtain ⟨n, hn⟩ := hb 1 zero_lt_one
    simpa only [sub_sub_cancel] using S.sub (hu n) (hn n le_rfl).has
  · obtain ⟨N, hN⟩ := hb (ε/2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    change dist (S.size (u n - f)) 0 < ε
    rw [dist_zero_right, Real.norm_of_nonneg (S.nonneg (hN n hn).has)]
    exact (hN n hn).le.trans_lt (half_lt_self hε)

end AFWeight

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
