module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Defs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open scoped unitInterval

variable {P : ℂ → ℝ} {L : ℂ → ℂ} {ρ : ℝ} {r : ℕ} {B : ℝ} {z : ℂ}
  {s : Set ℂ} {f g : ℂ → ℂ}

/-- Local analytic element realizing a potential by log modulus. -/
structure Represents (P : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ f z
  nonzero : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0
  germ : P =ᶠ[𝓝 z ⊓ ae volume] fun w => log ‖f w‖

namespace Represents

lemma congr (h : Represents P f z) (he : f =ᶠ[𝓝 z] g) :
    Represents P g z where
  analytic := h.analytic.congr he
  nonzero := by
    filter_upwards [h.nonzero, he.filter_mono nhdsWithin_le_nhds] using by grind
  germ := h.germ.trans <| by
    filter_upwards [he.filter_mono inf_le_left] with w hw
    simp [hw]

lemma norm (h : Represents P f z) (hne : f z ≠ 0) :
    ‖f z‖ = exp (regular P z) := by
  rw [(AtomicAt.of_harmonic_eq (h.analytic.harmonicAt_log_norm hne) h.germ).2.2,
    exp_log (norm_pos_iff.mpr hne)]

lemma propagate (h : Represents P f z) (ha : Atomic P) (hs : IsOpen s)
    (hc : IsPreconnected s) (hf : AnalyticOnNhd ℂ f s) (hz : z ∈ s) {w : ℂ} (hw : w ∈ s) :
    Represents P f w where
  analytic := hf w hw
  nonzero := by
    refine (hf w hw).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h' => ?_
    have he := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hw h'
    obtain ⟨x, hx, hx'⟩ := (h.nonzero.and
      (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz))).exists
    exact hx (he hx')
  germ := ((ha.mono (subset_univ s)).identity_germ
    (atomicOn_log_norm hf.meromorphicOn) hs hc hz h.germ).germ hs hw

lemma eventually (h : Represents P f z) (ha : Atomic P) :
    ∀ᶠ w in 𝓝 z, Represents P f w := by
  obtain ⟨ε,hε,hf⟩ := Metric.mem_nhds_iff.mp h.analytic.eventually_analyticAt
  filter_upwards [ball_mem_nhds z hε] with w hw
  exact h.propagate ha isOpen_ball (convex_ball z ε).isPreconnected
    (fun _ h => hf h) (mem_ball_self hε) hw

lemma rotate (h : Represents P f z) {c : ℂ} (hc : ‖c‖ = 1) :
    Represents P (fun w => c * f w) z where
  analytic := analyticAt_const.mul h.analytic
  nonzero := h.nonzero.mono fun _ => mul_ne_zero (norm_ne_zero_iff.mp (by simp [hc]))
  germ := by simpa only [norm_mul, hc, one_mul] using h.germ

lemma phase (h : Represents P f z) (h' : Represents P g z) (ha : Atomic P) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ f =ᶠ[𝓝 z] fun w => c * g w := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((h.eventually ha).and (h'.eventually ha))
  obtain ⟨x,hx,hx1,hx2⟩ : ∃ x ∈ ball z ε, f x ≠ 0 ∧ g x ≠ 0 :=
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hε))
      (h.nonzero.and h'.nonzero)).exists
  have hx' : ‖f x / g x‖ = 1 := by
    rw [norm_div, (he hx).1.norm hx1, (he hx).2.norm hx2, div_self (exp_ne_zero _)]
  have hf : AnalyticOnNhd ℂ f (ball z ε) := fun _ hw => (he hw).1.analytic
  have hg : AnalyticOnNhd ℂ g (ball z ε) := fun _ hw => (he hw).2.analytic
  have hq : AnalyticAt ℂ (fun w => f w / g w) x := (hf x hx).div (hg x hx) hx2
  have hne := (hg x hx).continuousAt.eventually_ne hx2
  have hm : IsLocalMax (fun w => ‖f w / g w‖) x := by
    filter_upwards [hne, (hf x hx).continuousAt.eventually_ne hx1, isOpen_ball.mem_nhds hx]
      with w hw2 hw1 hw
    rw [hx', norm_div, (he hw).1.norm hw1, (he hw).2.norm hw2, div_self (exp_ne_zero _)]
  have heq := Complex.eventually_eq_of_isLocalMax_norm
    (hq.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hm
  have heq' : f =ᶠ[𝓝 x] fun w => (f x / g x) * g w := by
    filter_upwards [heq, hne] with w hw hn
    exact (div_eq_iff hn).mp hw
  have e := hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hg)
    (convex_ball z ε).isPreconnected hx heq'
  exact ⟨_, hx', e.eventuallyEq_of_mem (ball_mem_nhds z hε)⟩

end Represents

lemma exists_represents_at (hz : AtomicAt P z) (hr : residue P z = r) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ ‖u z‖ = exp (regular P z) ∧
      Represents P (fun w => (w-z)^r * u w) z := by
  obtain ⟨h, hh, hh', he⟩ := hz.exists_model
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hh.eventually
  obtain ⟨H,hH,hre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := h) (z := z) (R := ε) (fun _ hw => hb hw)
  change ∀ ⦃w⦄, w ∈ ball z ε → (H w).re = h w at hre
  have hz' := mem_ball_self (x := z) hε
  refine ⟨fun w => Complex.exp (H w), (hH z hz').cexp, ?_,
    ⟨by have := hH z hz'; fun_prop, ?_, he.trans ?_⟩⟩
  · rw [Complex.norm_exp, hre hz', hh']
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hw)) (Complex.exp_ne_zero _)
  · refine EventuallyEq.filter_mono ?_ (nhds_ae_le_nhdsNE z)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hε)] with w hw hb
    rw [norm_mul, norm_pow, Complex.norm_exp, log_mul _ (exp_ne_zero _),
      log_pow, log_exp, hr, hre hb]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))

lemma Represents.modulus (hf : Represents P f z) (ha : Atomic P) (hz : residue P z = 0) :
    ∀ᶠ w in 𝓝 z, ‖f w‖ = exp (regular P w) := by
  obtain ⟨u,_,hu,hu'⟩ := exists_represents_at (r := 0) (ha.at_point z) (by simp [hz])
  obtain ⟨c,hc,he⟩ := hf.phase hu' ha
  have hn : f z ≠ 0 := by
    rw [← norm_pos_iff,he.eq_of_nhds]
    simp [hc,hu,exp_pos]
  filter_upwards [hf.eventually ha, hf.analytic.continuousAt.eventually_ne hn]
    with w hw using hw.norm

variable {a b : ℂ} {γ : Path a b} {F : I → ℂ → ℂ}

lemma Branch.represents (h : Branch L γ F) (ha : Atomic P) (h₀ : Represents P L a)
    (t : I) : Represents P (F t) (γ t) := by
  let S := {t : I | Represents P (F t) (γ t)}
  have he (x : I) : ∀ᶠ y in 𝓝 x, x ∈ S ↔ y ∈ S := by
    obtain ⟨ε,hε,hf⟩ := Metric.mem_nhds_iff.mp (h.analytic x).eventually_analyticAt
    filter_upwards [γ.continuous.continuousAt (ball_mem_nhds (γ x) hε),
      h.coherent x] with y hy he
    constructor
    · intro hx
      exact (Represents.propagate hx ha isOpen_ball
        (convex_ball (γ x) ε).isPreconnected (fun _ h => hf h)
        (mem_ball_self hε) hy).congr he
    · intro h'
      exact (Represents.congr h' he.symm).propagate ha isOpen_ball
        (convex_ball (γ x) ε).isPreconnected (fun _ h => hf h) hy (mem_ball_self hε)
  have hS : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_,
      isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ h => h.mp hx⟩
    exact isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ h => h.not.mp hx
  have h0 : Represents P (F 0) (γ 0) := by
    rw [γ.source]
    exact h₀.congr h.start.symm
  exact (hS.eq_univ ⟨0,h0⟩).symm.subset (mem_univ t)

private def Reaches (P : ℂ → ℝ) (L : ℂ → ℂ) (γ : Path a b) (x : I) : Prop :=
  ∃ F : I → ℂ → ℂ, F 0 =ᶠ[𝓝 a] L ∧
    (∀ t ≤ x, Represents P (F t) (γ t)) ∧
    (∀ t ≤ x, ∀ᶠ u in 𝓝 t, u ≤ x → F t =ᶠ[𝓝 (γ u)] F u)

private lemma reaches_step (ha : Atomic P) {x y : I} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, Represents P f (γ t))
    (hx : Reaches P L γ x) : Reaches P L γ y := by
  obtain ⟨F,h0,hF,hco⟩ := hx
  obtain ⟨c,hc,he⟩ := (hF x le_rfl).phase (hf x ⟨le_rfl,hxy⟩) ha
  refine ⟨fun t => if t ≤ x then F t else (fun w => c * f w), ?_, ?_, ?_⟩
  all_goals dsimp only
  · rw [_root_.ite_eq_left (show (0:I) ≤ x from x.prop.1)]
    exact h0
  · intro t ht
    split
    · exact hF t ‹_›
    · exact (hf t ⟨by order, ht⟩).rotate hc
  intro t _
  rcases lt_trichotomy t x with h|rfl|h
  · filter_upwards [gt_mem_nhds h, hco t h.le] with u hu he _
    rw [_root_.ite_eq_left h.le, _root_.ite_eq_left (le_of_lt hu)]
    exact he (le_of_lt hu)
  · filter_upwards [hco t le_rfl,
      γ.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr he)] with u hc hu _
    rw [_root_.ite_eq_left le_rfl]
    split
    · exact hc ‹_›
    · exact hu
  · filter_upwards [lt_mem_nhds h] with u hu _
    rw [_root_.ite_eq_right (not_le.mpr h), _root_.ite_eq_right (not_le.mpr hu)]

/-- Transport by local primitives, allowing zeros along the path. -/
lemma branch_of_residues (ha : Atomic P) (γ : Path a b)
    (h₀ : Represents P L a) (hr : ∀ t, ∃ n : ℕ, residue P (γ t) = n) :
    ∃ F, Branch L γ F := by
  let U (f : ℂ → ℂ) := {t : I | Represents P f (γ t)}
  obtain ⟨t, ht, hmon, ⟨n,h1⟩, h⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval (c := U)
        (fun _ => isOpen_iff_mem_nhds.mpr fun _ h =>
          γ.continuous.continuousAt.eventually (Represents.eventually h ha)) (by
          intro t _
          obtain ⟨_,hr⟩ := hr t
          obtain ⟨_,_,_,hre⟩ := exists_represents_at (ha.at_point _) hr
          exact mem_iUnion.mpr ⟨_,hre⟩)
  have hreach (k : ℕ) : Reaches P L γ (t k) := by
    induction k with
    | zero =>
      rw [ht]
      refine ⟨fun _ => L, EventuallyEq.rfl, ?_, by simp⟩
      intro t ht
      rw [le_antisymm ht (show (0:I) ≤ t from t.prop.1), γ.source]
      exact h₀
    | succ k ih =>
      obtain ⟨f,hf⟩ := h k
      exact reaches_step (f := f) ha (hmon k.le_succ) (fun _ hx => hf hx) ih
  obtain ⟨F,h0,hF,hco⟩ := (h1 n le_rfl) ▸ hreach n
  exact ⟨F,h0,fun t => (hF t t.prop.2).analytic,
    fun t => (hco t t.prop.2).mono fun u h => h u.prop.2⟩

open Chart in
private lemma path_chart {E : Set ℂ} (hE : E.Finite) (h0 : 0 ∉ E) (ρ : ℝ) :
    ∃ (a : ℂ) (γ : Path a 0), ρ < a.re ∧ ∀ t, γ t ∈ region (1/2) \ E := by
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  have hfin : {z : ℂ | 1/2 < z.re ∧ phi z ∈ E}.Finite :=
    Set.Finite.of_finite_image (hE.subset (image_subset_iff.mpr fun _ h => h.2))
      ((injOn_phi hhalf).mono fun _ h => h.1)
  obtain ⟨m,hm⟩ := (hfin.image (fun z => z.im / (z.re - 1))).exists_notMem
  let d (t : I) := (1-(t : ℝ)) * (|ρ| + 4)
  let p (t : I) : ℂ := ⟨1+d t, m*d t⟩
  have hp (t : I) : 1/2 < (p t).re := by
    have hd : 0 ≤ d t := mul_nonneg (sub_nonneg.mpr t.prop.2) (by positivity)
    change 1/2 < 1 + d t; linarith
  have cont : Continuous p := by
    change Continuous (fun t => Complex.equivRealProdCLM.symm (1+d t,m*d t))
    unfold d; fun_prop
  let γ : Path (phi (p 0)) 0 :=
    ⟨⟨phi ∘ p, (analyticOnNhd_phi hhalf).continuousOn.comp_continuous cont hp⟩,
      rfl, by change phi (p 1) = 0; rw [show p 1 = 1 by apply Complex.ext <;> simp [p,d], phi_one]⟩
  refine ⟨_, γ, lt_of_lt_of_le ?_ (re_phi_lower _), fun t => ⟨phi_mem (hp t), ?_⟩⟩
  · simp only [p, d, show ((0:I):ℝ) = 0 by rfl, sub_zero, one_mul]
    linarith [le_abs_self ρ]
  · intro he
    change phi (p t) ∈ E at he
    by_cases h : d t = 0
    · rw [show p t = 1 by apply Complex.ext <;> simp [p,h], phi_one] at he
      exact h0 he
    · exact hm ⟨p t, ⟨hp t, he⟩, by simp [p, h]⟩

namespace Base

variable (h : Base P L ρ r B)

include h

lemma germ (hz : ρ < z.re) :
    P =ᶠ[𝓝 z ⊓ ae volume] fun w => log ‖L w‖ :=
  h.match_ae.germ (Chart.isOpen_half _) hz

lemma represents (hz : ρ < z.re) : Represents P L z where
  analytic := h.analytic _ hz
  nonzero := ((h.analytic _ hz).continuousAt.eventually_ne
    (h.nonzero _ hz)).filter_mono nhdsWithin_le_nhds
  germ := h.germ hz

lemma logDeriv_eq (hz : ρ < z.re) : Q P z = logDeriv L z :=
  Q_eq_logDeriv (h.analytic _ hz) (h.nonzero _ hz) (h.germ hz)

lemma mem_poles : z ∈ poles P ↔ residue P z ≠ 0 :=
  Q_pole_iff (h.atomic.at_point z)

lemma poles_eq : poles P = support (residue P) := Set.ext fun _ => h.mem_poles

lemma re_le (hz : z ∈ poles P) : z.re ≤ ρ := by
  by_contra! hz'
  exact h.mem_poles.mp hz (AtomicAt.of_harmonic_eq
    ((h.analytic _ hz').harmonicAt_log_norm (h.nonzero _ hz')) (h.germ hz')).2.1

lemma finite_translate (w : ℂ) :
    (poles P ∩ {z | z - w ∈ Chart.region (1/2)}).Finite := by
  obtain ⟨R,hR⟩ := (Chart.bounded_region_left (by norm_num : (0:ℝ) ≤ 1/2)
    (ρ-w.re)).subset_closedBall 0
  apply (h.atomic.finite_residues (isCompact_closedBall w R) (subset_univ _)).subset
  rintro z ⟨hz,hz'⟩
  refine ⟨?_, h.mem_poles.mp hz⟩
  have hr : (z-w).re ≤ ρ-w.re := by simpa using h.re_le hz
  simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hR ⟨hz',hr⟩

lemma continues_plane (γ : Path a b) (ha : ρ < a.re) (hp : ∀ t, γ t ∉ poles P) :
    ∃ F, Branch L γ F :=
  branch_of_residues h.atomic γ (h.represents ha) fun t =>
    ⟨0, (not_not.mp (mt h.mem_poles.mpr (hp t))).trans (Nat.cast_zero).symm⟩

lemma modulus (ha : ρ < a.re) (hf : Branch L γ F) (t : I) (ht : γ t ∉ poles P) :
    ∀ᶠ w in 𝓝 (γ t), ‖F t w‖ = exp (regular P w) := by
  have hr : residue P (γ t) = 0 := not_not.mp (mt h.mem_poles.mpr ht)
  exact (hf.represents h.atomic (h.represents ha) t).modulus h.atomic hr

lemma arriving_proof : Arriving L ρ r B := by
  let E := (poles P ∩ Chart.region (1/2)) \ {0}
  have hE : E.Finite := (show (poles P ∩ Chart.region (1/2)).Finite from
    by simpa using h.finite_translate 0).subset sdiff_subset
  have h0 : 0 ∉ E := by simp [E]
  have main {a b : ℂ} (γ : Path a b) (ha : ρ < a.re)
      (hp : ∀ t, γ t ∈ Chart.region (1/2) \ E) : ∃ F, Branch L γ F := by
    refine branch_of_residues h.atomic γ (h.represents ha) fun t => ?_
    by_cases hz : γ t = 0
    · exact ⟨r, hz ▸ h.residue_zero⟩
    refine ⟨0, ?_⟩
    rw [Nat.cast_zero]
    by_contra hn
    exact (hp t).2 ⟨⟨h.mem_poles.mpr hn,(hp t).1⟩,hz⟩
  refine ⟨⟨E,hE,h0,main⟩, ?_, ?_⟩
  · obtain ⟨a,γ,ha,hp⟩ := path_chart hE h0 ρ
    obtain ⟨F,hf⟩ := main γ ha hp
    exact ⟨a,γ,F,ha,fun t => (hp t).1,hf⟩
  obtain ⟨u,hu,hu0,hrep⟩ := exists_represents_at (h.atomic.at_point 0) h.residue_zero
  rw [h.regular_zero, exp_log h.pos] at hu0
  have hne : u 0 ≠ 0 := norm_pos_iff.mp (hu0.symm ▸ h.pos)
  simp only [sub_zero] at hrep
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hu.eventually_analyticAt.and
    ((hu.continuousAt.eventually_ne hne).and (hrep.eventually h.atomic)))
  refine ⟨ε,hε,fun {a b} γ F ha hb hf => ?_⟩
  have h1 := hf.represents h.atomic (h.represents ha) 1
  rw [γ.target] at h1
  obtain ⟨c,hc,he⟩ := h1.phase (hball hb).2.2 h.atomic
  refine ⟨fun w => c * u w, fun _ hw => analyticAt_const.mul (hball hw).1,
    fun _ hw => mul_ne_zero (norm_ne_zero_iff.mp (by simp [hc])) (hball hw).2.1,
    by rw [norm_mul, hc, hu0, one_mul], ?_⟩
  filter_upwards [he] with w hw
  rw [hw, mul_left_comm]

end Base

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
