module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Drive
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

/-!
Monodromy of loops: finite residues and continuous logarithms.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
open scoped unitInterval

variable {x y z w : ℂ} {γ : Path x x} {n : ℤ}

lemma index_exists (γ : Path x x) (w : ℂ) : ∃! n, Index γ w n := by
  by_cases h : ∃ t, γ t = w
  · obtain ⟨t,rfl⟩ := h
    refine ⟨0,.inl ⟨⟨_,rfl⟩,rfl⟩,fun n hn => ?_⟩
    rcases hn with h|⟨_,_,hl,_⟩
    · exact h.2
    simpa using hl t
  have hn (t) : γ t - w ≠ 0 := sub_ne_zero.mpr (fun e => h ⟨_,e⟩)
  let p : C(I,{z : ℂ // z ≠ 0}) := ⟨fun t => ⟨γ t - w,hn t⟩,by fun_prop⟩
  have e := Complex.isCoveringMap_exp.liftPath_lifts p (Complex.log (γ 0 - w))
    (Subtype.ext (Complex.exp_log (hn 0)).symm)
  generalize Complex.isCoveringMap_exp.liftPath _ _ _ = l at e
  have he (t) : Complex.exp (l t) = γ t - w :=
    congrArg Subtype.val (congrFun e t)
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp (l 1 - l 0) = 1 by rw [Complex.exp_sub,div_eq_one_iff_eq
      (Complex.exp_ne_zero _),he,he,γ.target,γ.source])
  rw [mul_comm] at hn
  refine ⟨_, .inr ⟨l,l.continuous,he,hn⟩, fun m hm => ?_⟩
  rcases hm with hm|⟨g,hg,hg',hm⟩
  · exact (h hm.1).elim
  have : (fun t => g t-g 0) = fun t => l t-l 0 := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0 (by simp)
    funext t
    simp [Complex.exp_sub,he,hg']
  have e' : g 1 - g 0 = l 1 - l 0 := congrFun this 1
  rw [hm,hn] at e'
  simpa [Real.pi_ne_zero] using e'

/-- A germ of the continued logarithm. -/
def liftLog (w l z : ℂ) : ℂ :=
  Complex.log ((z-w) / Complex.exp l) + l

lemma lift_exp (h : z ≠ w) (l) : Complex.exp (liftLog w l z) = z-w := by
  rw [liftLog, Complex.exp_add, Complex.exp_log, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  exact div_ne_zero (sub_ne_zero.mpr h) (Complex.exp_ne_zero _)

lemma index_zero (hi : Index γ w n) (h : ∀ t, dist (γ t) z < dist w z) : n = 0 := by
  have hn (t) : γ t ≠ w := fun e => (h t).ne (by rw [e])
  have hz : z-w ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp (dist_nonneg.trans_lt (h 0))).symm
  refine (index_exists _ _).unique hi (.inr
    ⟨fun t => liftLog w (Complex.log (z-w)) (γ t),?_,fun t => lift_exp (hn t) _,by simp⟩)
  simp only [liftLog,Complex.exp_log hz]
  apply Continuous.add (Continuous.clog (by fun_prop) ?_) continuous_const
  intro t
  apply Complex.ball_one_subset_slitPlane
  rw [mem_ball, dist_eq_norm, div_sub_one hz, sub_sub_sub_cancel_right, norm_div,
    div_lt_one (norm_pos_iff.mpr hz), ← dist_eq_norm, ← dist_eq_norm, dist_comm z]
  exact h t

lemma lift_analytic {l} (h : Complex.exp l = z-w) :
    AnalyticAt ℂ (liftLog w l) z := by
  have : (z-w) / Complex.exp l ∈ Complex.slitPlane := by
    rw [← h,div_self (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  unfold liftLog
  fun_prop (disch := positivity)

lemma lift_eq {l} (h : Complex.exp l = z-w) : liftLog w l z = l := by
  simp [liftLog,← h]

lemma lift_coherent {l : I → ℂ} (hl : Continuous l)
    (h : ∀ t, Complex.exp (l t) = γ t - w) (t) :
    ∀ᶠ u in 𝓝 t, liftLog w (l t) =ᶠ[𝓝 (γ u)] liftLog w (l u) := by
  obtain ⟨U,ho,ht,hi⟩ :=
    Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (l t)
  filter_upwards [hl.continuousAt (ho.mem_nhds ht),
    γ.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr
      ((lift_analytic (h t)).continuousAt (ho.mem_nhds ((lift_eq (h t)).symm ▸ ht))))]
    with u hu hu'
  have hn : γ u ≠ w := sub_ne_zero.mp ((h u) ▸ Complex.exp_ne_zero _)
  filter_upwards [hu',(lift_analytic (h u)).continuousAt
    (ho.mem_nhds ((lift_eq (h u)).symm ▸ hu)),eventually_ne_nhds hn] with z hz hz' hne
  exact hi hz hz' (Subtype.ext ((lift_exp hne _).trans (lift_exp hne _).symm))

lemma Returns.pole {a : ℝ} (hi : Index γ w n) (hx : x ≠ w)
    (ha : ∀ t, γ t = w → ∃ k : ℕ, a = k) :
    Returns γ (fun z => a * log ‖z-w‖) (a*n) := by
  rcases hi with ⟨⟨t,ht⟩,rfl⟩|⟨l,hc,hl,hl'⟩
  · rw [Int.cast_zero,mul_zero]
    obtain ⟨k,rfl⟩ := ha t ht
    refine single (f := fun z => (z-w)^k) ⟨by fun_prop,?_⟩ (by fun_prop)
    filter_upwards [eventually_ne_nhds hx] with z hz
    rw [norm_pow,exp_nat_mul,exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]
  let F (t) (z) := Complex.exp (a * liftLog w (l t) z)
  have hf (t) : AnalyticAt ℂ (F t) (γ t) :=
    (analyticAt_const.mul (lift_analytic (hl t))).cexp
  refine ⟨F 0,⟨by simpa using hf 0,?_⟩, F, ⟨EventuallyEq.rfl,hf,?_⟩,?_⟩
  · filter_upwards [eventually_ne_nhds hx] with z hz
    rw [← lift_exp hz (l 0)]
    simp [F,Complex.norm_exp]
  · intro t
    filter_upwards [lift_coherent hc hl t] with u hu
    filter_upwards [hu] with z hz
    simp [F,hz]
  · filter_upwards with z
    dsimp [F,turn,liftLog]
    rw [hl,hl,γ.source,γ.target,← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (a:ℂ) * hl'

namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P) {f : ℂ → ℂ}

include h

lemma travel (hf : UnitGerm (regular P) f x) :
    Travel (regular P) (residue P) f x := by
  have hr := represents_of_unit h.atomic hf
  constructor
  · intro y γ hγ
    obtain ⟨_,H⟩ := branch_of_residues h.atomic γ hr (fun t => ⟨0,by simp [hγ]⟩)
    exact ⟨_,branch_iff.mp H⟩
  · intro y γ F H t ht
    exact ((branch_iff.mpr H).represents h.atomic hr t).unit h.atomic ht
  · intro γ
    refine ⟨fun w => (index_exists γ w).exists.choose,
      fun w => (index_exists γ w).exists.choose_spec,fun n hn => funext fun w =>
      (index_exists γ w).unique (hn w) (index_exists γ w).exists.choose_spec⟩
  intro γ n hn
  obtain ⟨R,hR⟩ := (isCompact_range γ.continuous).isBounded.subset_ball x
  let s := h.diskAtoms x R
  have hγ (t) : γ t ∈ ball x R := hR ⟨_,rfl⟩
  have hs : support (fun w => residue P w * n w) ⊆ ↑s := by
    intro w hw
    simp only [mem_support,mul_ne_zero_iff,Int.cast_ne_zero] at hw
    apply h.mem_diskAtoms.mpr
    refine ⟨?_,hw.1⟩
    by_contra hw'
    exact hw.2 (index_zero (hn w) (fun t => (mem_ball.mp (hγ t)).trans (not_le.mp hw')))
  refine ⟨s.finite_toSet.subset hs,?_⟩
  intro F H
  rw [← branch_iff] at H
  refine H.drive.unique (Returns.drive ?_ h.atomic hf)
  have hp : Returns γ (peel P s) 0 := by
    have hp : HarmonicOnNhd (peel P s) (ball x R) :=
      fun _ hz => h.peel_harmonic x R _ (ball_subset_closedBall hz)
    obtain ⟨g,hg,e⟩ := hp.exists_analyticOnNhd_ball_re_eq
    have hx : x ∈ ball x R := by simpa using hγ 0
    refine Returns.single (f := fun z => Complex.exp (g z)) ⟨(hg _ hx).cexp,?_⟩
      (fun t => (hg _ (hγ t)).cexp)
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    rw [Complex.norm_exp,show (g z).re = _ from e hz]
  rw [regular_eq P s,finsum_eq_sum_of_support_subset _ hs,← zero_add (∑ _ ∈ s, _)]
  refine hp.add (Returns.sum fun w hw => Returns.pole (hn w) ?_ ?_)
  · rintro rfl
    exact (h.mem_diskAtoms.mp hw).2 (residue_of_unit h.atomic hf)
  · rintro t rfl
    exact (H.represents h.atomic hr t).nat h.atomic

omit h in
lemma turn_sum {b : ℂ → ℝ} {n : ℂ → ℤ}
    (hs : (support (fun w => b w * n w)).Finite) :
    ∃ u ∈ phases b, (u : ℂ) = turn (∑ᶠ w, b w * n w) := by
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset) (by simp)]
  let v (w : ℂ) := Units.mk0 _ (turn_ne (b w))
  refine ⟨∏ w ∈ hs.toFinset, v w ^ n w,
    (phases b).prod_mem fun w _ =>
      (phases b).zpow_mem (Subgroup.subset_closure ⟨w,rfl⟩) _,?_⟩
  have val : (((∏ w ∈ hs.toFinset, v w ^ n w):ℂˣ):ℂ) = (∏ w ∈ hs.toFinset, ((v w ^ n w:ℂˣ):ℂ))
    := map_prod (Units.coeHom ℂ) _ _
  rw [val]
  simp only [Units.val_zpow_eq_zpow_val,v,Units.val_mk0,turn,
    Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma compare (hf : UnitGerm (regular P) f x) {γ δ : Path x y} {g k : ℂ → ℂ}
    (hg : Drive f γ g) (hk : Drive f δ k) :
    ∃ u ∈ phases (residue P), g =ᶠ[𝓝 y] fun z => (u : ℂ) * k z := by
  have hr := represents_of_unit h.atomic hf
  obtain ⟨c,_,e⟩ := (hg.represents h.atomic hr).phase (hk.represents h.atomic hr) h.atomic
  obtain ⟨F,hF,hc⟩ := (hg.congr₂ e).trans (hk.symm.scale c)
  obtain ⟨n,hn,_⟩ := (h.travel hf).index (γ.trans δ.symm)
  obtain ⟨hs,hm⟩ := (h.travel hf).multiplier _ n hn
  obtain ⟨u,hu,he⟩ := turn_sum hs
  have eq := (hm _ (branch_iff.mp hF)).symm.trans hc
  have : (u : ℂ) = c := he.trans (mul_right_cancel₀ (unit_nonzero hf) eq.eq_of_nhds)
  exact ⟨u,hu,by rwa [this]⟩

omit h in
lemma avoids_trans {γ : Path x y} {δ : Path y z}
    (hγ : ∀ t, residue P (γ t) = 0) (hδ : ∀ t, residue P (δ t) = 0) (t) :
    residue P (γ.trans δ t) = 0 := by
  rw [Path.trans_apply]
  split
  · exact hγ _
  · exact hδ _

lemma loop_gen (hf : UnitGerm (regular P) f x) (w : ℂ) :
    ∃ γ : Path x x, (∀ t, residue P (γ t) = 0) ∧
      Drive f γ (fun z => turn (residue P w) * f z) := by
  obtain ⟨r,hr,hw⟩ := nhds_basis_closedBall.eventually_iff.mp
    (eventually_nhdsWithin_iff.mp ((h.atomic.at_point w).eventually_residue))
  let l (t : I) : ℂ := log r + 2 * π * Complex.I * (t : ℝ)
  let y := w + (r : ℂ)
  let δ : Path y y :=
    ⟨⟨fun t => w + Complex.exp (l t),by unfold l; fun_prop⟩,
      by simp [l,y,← Complex.ofReal_exp,exp_log hr],
      by simp [l,y,Complex.exp_add,← Complex.ofReal_exp,exp_log hr]⟩
  have hd (t) : dist (δ t) w = r := by
    simp [δ,dist_eq_norm,Complex.norm_exp,l,exp_log hr]
  have hδ (t) : residue P (δ t) = 0 :=
    hw ((hd t).le) (dist_pos.mp ((hd t).symm ▸ hr))
  have hy : residue P y = 0 := by simpa using hδ 1
  obtain ⟨γ,hγ⟩ : JoinedIn {z | residue P z = 0} x y := by
    have : (support (residue P)).Countable := by
      refine (countable_iUnion (fun n : ℕ => (h.atoms n).countable_toSet)).mono ?_
      intro z hz
      exact mem_iUnion.mpr ⟨_,h.mem_atoms.mpr ⟨Nat.le_ceil _,hz⟩⟩
    have hp := this.isPathConnected_compl_of_one_lt_rank (by norm_num [Complex.rank_real_complex])
    rw [show (support (residue P))ᶜ = {z | residue P z = 0} by ext; simp] at hp
    exact hp.joinedIn x (residue_of_unit h.atomic hf) y hy
  obtain ⟨F,hF⟩ := (h.travel hf).continues _ γ hγ
  have hdγ := (branch_iff.mpr hF).drive
  have tg := h.travel (show UnitGerm (regular P) (F 1) y by
    simpa using (h.travel hf).modulus _ _ _ hF 1 (hγ 1))
  obtain ⟨G,hG⟩ := tg.continues _ δ hδ
  obtain ⟨n,hn,_⟩ := tg.index δ
  have he := (tg.multiplier _ _ hn).2 G hG
  have one : n w = 1 := (index_exists δ w).unique (hn w)
    (.inr ⟨l,by unfold l; fun_prop,by simp [δ],by simp [l]⟩)
  have gap (z) (hz : z ≠ w) : residue P z * n z = 0 := by
    by_cases h : dist z w ≤ r
    · rw [hw h hz,zero_mul]
    · rw [index_zero (hn z) (fun t => (hd t).trans_lt (not_le.mp h))]
      simp
  rw [finsum_eq_single _ w gap, one, Int.cast_one, mul_one] at he
  exact ⟨(γ.trans δ).trans γ.symm,avoids_trans (avoids_trans hγ hδ) (fun t => hγ _),
    (hdγ.trans ((branch_iff.mpr hG).drive.congr₂ he)).trans (hdγ.symm.scale _)⟩

lemma loop (hf : UnitGerm (regular P) f x) {u : ℂˣ} (hu : u ∈ phases (residue P)) :
    ∃ γ : Path x x, (∀ t, residue P (γ t) = 0) ∧ Drive f γ (fun z => (u:ℂ) * f z) := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨w,hw⟩ := hu
    rw [hw]
    exact h.loop_gen hf w
  | one =>
    simp only [Units.val_one,one_mul]
    exact ⟨Path.refl _, fun _ => residue_of_unit h.atomic hf, Drive.single fun _ => hf.1⟩
  | mul u v _ _ h k =>
    obtain ⟨_,ha,hb⟩ := h
    obtain ⟨_,hc,hd⟩ := k
    simp only [Units.val_mul,mul_assoc]
    exact ⟨_,avoids_trans ha hc,hb.trans (hd.scale _)⟩
  | inv u _ h =>
    obtain ⟨γ,ha,hb⟩ := h
    refine ⟨γ.symm,fun t => ha _,?_⟩
    simpa using hb.symm.scale ((u⁻¹:ℂˣ):ℂ)

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
