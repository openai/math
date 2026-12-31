module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamCompact
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Solid
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTrim
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Splitting a signed-null gain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Minus

open Real Multiplicative Set Filter Window
open scoped Topology

private theorem pad {c : ℝ} (hc : 0 < c) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, x ≤ u x) ∧
      ∀ x, c ≤ x → u x = x := by
  let T (x : ℝ) := smoothTransition (x/c)
  have d : ContDiff ℝ ∞ T := smoothTransition.contDiff.comp (by fun_prop)
  have hi {x} (h : c ≤ x) : T x = 1 := smoothTransition.one_of_one_le ((one_le_div hc).mpr h)
  have lo {x} (h : x ≤ 0) : T x = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hc.le)
  have p (x) : 0 ≤ 1-T x := sub_nonneg.mpr (smoothTransition.le_one _)
  refine ⟨fun x => (1 - T x)*c + T x*x, by fun_prop, fun x => ?_, fun x => ?_,
    fun x h => by dsimp only; rw [hi h]; ring⟩
  · rcases le_total x 0 with h|h
    · dsimp only; rw [lo h]; linarith
    exact add_nonneg (mul_nonneg (p x) hc.le) (mul_nonneg (smoothTransition.nonneg _) h)
  · rcases le_total c x with h|h
    · dsimp only; rw [hi h]; linarith
    nlinarith [mul_nonneg (p x) (sub_nonneg.mpr h)]

private theorem split {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (tail : ∀ x, 0.541 ≤ |x| → f x ≤ 0) (pos : ∃ x, 0 < f x) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, 0 ≤ u x) ∧ f ≤ u ∧
      (∀ x, u x ≠ 0 → |x| ≤ 0.542) ∧
      ∃ l r c, l < r ∧ 0 < c ∧ ∀ x ∈ Icc l r, c ≤ f x ∧ u x = f x := by
  obtain ⟨x,hx⟩ := pos
  obtain ⟨c,hc,hcx⟩ := exists_between hx
  obtain ⟨ε,he,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.continuous.continuousAt.eventually (le_mem_nhds hcx))
  obtain ⟨u,d,p,le,eq⟩ := pad hc
  let b := shade 1000 (-0.542) 0.541
  have bp : ∀ x, 0 ≤ b x := shade_nonneg (by norm_num) (by norm_num)
  have bh {y} (hy : 0 < f y) : b y = 1 := by
    have := abs_lt.mp (lt_of_not_ge (fun h => hy.not_ge (tail y h)))
    exact shade_one (by norm_num) ⟨by linarith,by linarith⟩
  refine ⟨fun y => b y * u (f y), (shade_rapid _ _ _).smooth.mul (d.comp hf),
    fun y => mul_nonneg (bp y) (p _), fun y => ?_, fun y hy => ?_,
    x-ε, x+ε, c, by linarith, hc, fun y hy => ?_⟩
  · rcases le_or_gt (f y) 0 with h|h
    · exact h.trans (mul_nonneg (bp y) (p _))
    dsimp only
    rw [bh h,one_mul]; exact le _
  · have h := shade_support (by norm_num) (by norm_num) (left_ne_zero_of_mul hy)
    exact abs_le.mpr ⟨h.1.le, by linarith [h.2]⟩
  · have p : c ≤ f y := hr (by rwa [Real.closedBall_eq_Icc])
    dsimp only
    rw [bh (hc.trans_le p), one_mul, eq _ p]
    exact ⟨p,rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {P : Packets G} {K : OpenNormalSubgroup G} {g : G} {p : Seam G}

private theorem gainCompact (kv : p.Level K)
    (mono : ∀ z, p z ≠ 0 → g⁻¹ * z.2 ∈ K)
    (sign : ∀ z : TimeGroup G, 0.541 ≤ |z.1.toAdd| → p z ≤ 0)
    (cp : HasCompactSupport p)
    {d} (hd : P.Allows p d d) (mp : d < p.mass) (mq : d < p.flip.mass) :
    P.Hinge K g (log 3) := by
  let f x := p (ofAdd x,g)
  have same {z : TimeGroup G} (hz : g⁻¹ * z.2 ∈ K) : p z = f z.1.toAdd :=
    (kv.same hz _).symm
  have df : ContDiff ℝ ∞ f := by
    rw [show f = fun x => exp (-(x/2)) * traceAt g p.bal x by
          funext x; exact p.via_bal _]
    exact (show ContDiff ℝ ∞ (fun x => exp (-(x/2))) by fun_prop).mul (p.rapid g).smooth
  have pos : ∃ x, 0 < f x := by
    by_contra! h
    have np : p ≤ 0 := by
      intro z
      rw [Seam.zero_apply]
      by_cases e : p z = 0
      · exact e.le
      rw [same (mono z e)]
      exact h _
    exact (hd.nonneg.trans_lt mp).not_ge (by simpa using Seam.mass_mono np)
  obtain ⟨u,du,pu,le,tail,l,r,c,lr,hc,hi⟩ := split df (fun x => sign (ofAdd x,g)) pos
  obtain ⟨a,ha,eq⟩ := Seam.place K g pu du
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx => abs_le.mp (tail x hx)))
  have pa : p ≤ a := by
    intro z
    by_cases h : p z = 0
    · rw [h]; exact ha.nonneg z
    rw [same (mono z h),eq z (mono z h)]
    exact le _
  refine ⟨a,a-p,ha, ⟨sub_nonneg.mpr pa, ha.compact.sub cp, ha.level.sub kv, ?_⟩,
    ⟨-0.542,0.542,by linarith [Real.log_three_gt_d9],?_⟩, ?_, l,r,c,lr,hc,?_⟩
  · intro z hz
    by_cases h : p z = 0
    · rw [Seam.sub_apply,h,sub_zero] at hz
      exact ha.mono z hz
    exact mono z h
  · intro z hz
    rw [eq z (ha.mono z hz)] at hz
    exact abs_le.mp (tail _ hz)
  · rw [sub_sub_cancel, show a-p-a = -p by abel]
    exact ⟨d,d,hd.neg,mp,mq⟩
  · intro z hz hk
    obtain ⟨m,e⟩ := hi _ hz
    rw [Seam.sub_apply,eq z hk,same hk,e]
    exact ⟨m,sub_self _⟩

theorem gain (kv : p.Level K)
    (mono : ∀ z, p z ≠ 0 → g⁻¹ * z.2 ∈ K)
    (sign : ∀ z : TimeGroup G, 0.541 ≤ |z.1.toAdd| → p z ≤ 0)
    (hp : p ∈ P.null) (mp : 0 < p.mass) (mq : 0 < p.flip.mass) :
    P.Hinge K g (log 3) := by
  obtain ⟨k,C,_,D⟩ := P.quantitative K
  let d T := C * (p.trim T - p).size (1/4) k
  have td : Tendsto d atTop (𝓝 0) := by
    simpa only [d,mul_zero] using
      (p.size_trim_tendsto (a := 1/4) (by norm_num) k).const_mul C
  obtain ⟨T,hT,h,k'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((td.eventually_lt p.mass_trim_tendsto mp).and
      (td.eventually_lt p.flip.mass_trim_tendsto mq))).exists
  have allow : P.Allows (p.trim T-p) (d T) (d T) := by
    simpa only [div_one,one_pow,one_mul] using D 1 le_rfl _ ((kv.trim T).sub kv)
  refine gainCompact (kv.trim T) ?_ ?_ (p.trim_box hT).compact
    (allow.change (by rwa [sub_sub_cancel])) h (by rwa [Seam.flip_trim])
  · intro z hz
    rw [Seam.trim_apply] at hz
    exact mono z (right_ne_zero_of_mul hz)
  · intro z hz
    rw [Seam.trim_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (lamp_nonneg hT _) (sign z hz)

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
