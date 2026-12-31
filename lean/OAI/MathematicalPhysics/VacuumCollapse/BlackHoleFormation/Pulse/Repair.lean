module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Post
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkConv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.ShellProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# A late pulse to repair mass fluctuations

Vertex chopping may change the mass bill by a small angle-dependent
amount. We don't need to steer this change during chopping. Instead
we use one extra, small pulse, common across the parameter family.
Its energy offsets the change, plus a small angle-independent constant.
Choose this constant tending to zero sufficiently slowly to have a
small smooth square root.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter AP AP.Scri
open scoped _root_.ContDiff Topology

open Post

/-- Shape and effect of the repair; the mass `m` includes the repair offset. -/
public structure Repair (L : Tilt) (S : Beam) (bill : Q → Bill) (m : ℝ) : Prop where
  quiet (v) : v ∉ Ioo 0.4 0.6 → ∀ q, S (v,q) = 0
  pos : 0 < m
  mass (q) : q ≠ 0 → (bill q).mass + energy L S q = m

variable {k : ℕ}

/-- We may divide a Null-sequence by a still sufficiently slow
positive scale squared. A compact exhaustion diagonal. -/
lemma dilute {u : ℕ → Q → ℝ}
    (h : ∀ q : Q, q ≠ 0 → TendsCAt k atTop u 0 q) :
    ∃ d : ℕ → ℝ, (∀ i, 0 < d i) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ q : Q, q ≠ 0 → TendsCAt k atTop (fun i x => u i x / d i ^ 2) 0 q := by
  classical
  let a (n : ℕ) : ℝ := 1 / (n+1)
  have ha (n) : 0 < a n := by unfold a; positivity
  let P (i n : ℕ) := ∀ q : Q, ‖q‖ ∈ Icc (a n) (n+1) →
    Chest.JetNear k (fun x => u i x / a n ^ 2) 0 q (a n)
  have hp n : ∀ᶠ i in atTop, P i n := by
    have K : IsCompact {q : Q | ‖q‖ ∈ Icc (a n) (n+1)} :=
      (isCompact_closedBall (0 : Q) (n+1)).of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm)
        (fun q h => by rw [Metric.mem_closedBall, dist_zero_right]; exact h.2)
    refine Chest.JetNear.of_tends ?_ K (ha n)
    intro q hq
    have hu := (h q (norm_pos_iff.mp ((ha n).trans_le hq.1))).div
      (tendsCAt_const (c₀ := a n ^ 2) tendsto_const_nhds) (pow_ne_zero _ (ha n).ne')
    simpa using! hu
  let N i := Nat.findGreatest (P i) i
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop n, hp n] with i hi hpi
    exact Nat.le_findGreatest hi hpi
  have hP : ∀ᶠ i in atTop, P i (N i) :=
    (hp 0).mono fun _ hi => Nat.findGreatest_spec (Nat.zero_le _) hi
  let d i := a (N i)
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  have ht : Tendsto (fun i => (N i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨d, fun _ => ha _, hd, fun q hq => ?_⟩
  let g i x := u i x / d i ^ 2
  have he : ∀ᶠ z in atTop ×ˢ 𝓝 q, ContDiffAt ℝ k (g z.1) z.2 ∧ jnorm k (g z.1) z.2 ≤ d z.1 := by
    have lo := half_pos (norm_pos_iff.mpr hq)
    filter_upwards [tendsto_fst.eventually hP,
      (hd.comp tendsto_fst).eventually (ge_mem_nhds lo),
      (ht.comp tendsto_fst).eventually (eventually_ge_atTop (‖q‖+1)),
      tendsto_snd.norm.eventually (Icc_mem_nhds
        (half_lt_self (norm_pos_iff.mpr hq)) (lt_add_one _))]
      with z hp hl hr h
    have J : Chest.JetNear k (g z.1) 0 z.2 _ :=
      hp _ ⟨hl.trans h.1, h.2.trans hr⟩
    simpa [Chest.JetNear] using J
  refine ⟨contDiffAt_const, fun hj _ => he.mono fun _ h => h.1.of_le hj, fun j hj => ?_⟩
  have hj' : j ≤ k := by exact_mod_cast hj
  simp only [iteratedFDeriv_zero, Pi.zero_apply]
  exact squeeze_zero_norm' (he.mono fun _ h => (iteratedFDeriv_le_jnorm hj').trans h.2)
    (hd.comp tendsto_fst)

def Scalar (f : Q → ℝ) : Prop :=
  SpinZero f ∧ ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ f q

lemma pay_error {u : ℕ → Q → ℝ} (h : ∀ᶠ i in atTop, Scalar (u i))
    (ht : ∀ q : Q, q ≠ 0 → TendsCAt k atTop u 0 q) :
    ∃ f : ℕ → Q → ℝ, (∀ q : Q, q ≠ 0 → TendsCAt k atTop f 0 q) ∧
      ∀ᶠ i in atTop, Scalar (f i) ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ q : Q, q ≠ 0 → f i q ^ 2 = δ + u i q := by
  obtain ⟨d, hd, hd', hg⟩ := dilute ht
  let r i (q : Q) := 1 + u i q / d i ^ 2
  have hr q (hq : q ≠ 0) : TendsCAt k atTop r (fun _ => 1) q := by
    simpa using! (tendsCAt_const (c₀ := (1 : ℝ)) tendsto_const_nhds).add (hg q hq)
  refine ⟨fun i q => d i * √(r i q), fun q hq => ?_, ?_⟩
  · simpa using! (tendsCAt_const hd').mul ((hr q hq).post (Real.contDiffAt_sqrt one_ne_zero))
  have pos : ∀ᶠ i in atTop, ∀ q ∈ Metric.sphere (0 : Q) 1, 0 < r i q := by
    refine (isCompact_sphere _ _).eventually_all fun q hq => ?_
    exact (hr q (by rintro rfl; simp at hq)).tendsto.eventually (lt_mem_nhds one_pos)
  filter_upwards [h, pos] with i hu pos
  have spin : SpinZero (r i) := fun c q hc hq => by
    simp only [r, hu.1 c q hc hq]
  have hp q (hq : q ≠ 0) : 0 < r i q := by
    let c : ℂ := (‖q‖ : ℂ)⁻¹
    have hc : c ≠ 0 := by simp [c, hq]
    rw [←spin c q hc hq]
    apply pos
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    simp [c, hq]
  refine ⟨⟨?_, fun q hq => contDiffAt_const.mul ((contDiffAt_const.add
    ((hu.2 q hq).div_const _)).sqrt (hp q hq).ne')⟩,
    d i ^ 2, pow_pos (hd i) _, fun q hq => ?_⟩
  · intro c q hc hq
    dsimp only
    rw [spin c q hc hq]
  · rw [mul_pow, Real.sq_sqrt (hp q hq).le]
    dsimp only [r]
    field_simp [(hd i).ne']

def pulse (H : Beam) (f : Q → ℝ) : Beam := fun p => f p.2 • H p

lemma pulse_small {H : Beam} (h : Profile H) {f : ℕ → Q → ℝ}
    (hf : ∀ᶠ i in atTop, Scalar (f i))
    (ht : ∀ q : Q, q ≠ 0 → TendsCAt k atTop f 0 q) :
    Small k (fun i _ => pulse H (f i)) := by
  let ending (i : ℕ) (z : Param × Sky) := tail (pulse H (f i)) z.2
  have zero (x : Param × Sky) (hx : x.2.1 ∈ Icc 0 1) :
      ∀ᶠ y in 𝓝 x, ∀ i, ending i y = 0 := by
    have hx' : x.2.1 < 1.5 := hx.2.trans_lt (by norm_num)
    filter_upwards [continuousAt_snd.fst.eventually (gt_mem_nhds hx')] with y hy i
    refine Chest.tail_zero_of hy fun v hv => ?_
    rw [pulse, h.quiet v (fun h => (hv.trans_lt h.2).not_ge (by norm_num)), smul_zero]
  refine ⟨?_, fun z p hp => ?_, fun z p hp _ => ?_⟩
  · filter_upwards [hf] with i hi
    refine ⟨?_, fun z p hp => ((hi.2 _ hp).comp (f := fun z : Param × Sky => z.2.2)
      (z,p) contDiffAt_snd.snd).smul ((h.cd p hp).comp _ contDiffAt_snd),
      fun z p hp _ => contDiffAt_const.congr_of_eventuallyEq
        ((zero (z,p) hp).mono fun _ hz => hz i)⟩
    intro _ v c q hc hq
    have he := h.weight v c q hc hq
    dsimp only [pulse] at he ⊢
    rw [hi.1 c q hc hq, he]
    simp only [Complex.real_smul]; ring
  · have high : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    simpa only [Pi.zero_apply, zero_smul] using!
      ((contDiffAt_snd.snd (x := (z,p))).tendsCAt.andThen (ht p.2 hp)).smul
        (((h.cd p hp).of_le high).comp (z,p) contDiffAt_snd).tendsCAt
  · exact contDiffAt_const.tendsCAt.congr
      ((tendsto_snd.eventually (zero (z,p) hp)).mono fun _ h => (h _).symm) .rfl

public lemma repair [ProfileTheory] {a r r' : ℝ} {n : ℕ}
    {e : Embark} {E : ℕ → Embark} (he : e.Good n a r)
    (hc : e.toCargo.Composed) (hE : ∀ᶠ i in atTop, (E i).Good n a r')
    (ht : Embark.Conv n a E e) (hk : k+2 ≤ n)
    {L : Tilt} (hl : EqOn L level (Ioi 0)) :
    ∃ S : ℕ → Beam, Small k (fun i _ => S i) ∧
      ∀ᶠ i in atTop, ∃ m, Repair L (S i) (E i).inlet.bill m := by
  let u i q := e.ε - ((E i).inlet.bill q).mass
  have hu : ∀ᶠ i in atTop, Scalar (u i) := by
    filter_upwards [hE] with i hi
    have hc := hi.cargo.inlet.cash
    exact ⟨fun c q hc' hq => congrArg (e.ε - ·) (hc.mass c q hc' hq),
      fun _ hq => contDiffAt_const.sub (hc.cd hq).fst⟩
  have tu q (hq : q ≠ 0) : TendsCAt k atTop u 0 q := by
    have h := (tendsCAt_const (c₀ := e.ε) tendsto_const_nhds).sub
      (ht.bill he hE hk hq).fst
    simp only [hc.bill, sub_self] at h
    exact h
  obtain ⟨f, tf, hf⟩ := pay_error hu tu
  obtain ⟨H, hH, unit⟩ := ProfileTheory.unit
  refine ⟨_, pulse_small hH (hf.mono fun _ h => h.1) tf, ?_⟩
  filter_upwards [hf] with i ⟨_,δ,hδ,pay⟩
  refine ⟨δ + e.ε, fun v hv q => ?_, add_pos hδ he.cargo.pos, fun q hq => ?_⟩
  · rw [pulse, hH.quiet v hv, smul_zero]
  · have bill : energy L (pulse H (f i)) q = f i q ^ 2 := by
      unfold pulse; simp only [Complex.real_smul]
      exact unit L (fun _ hv => hl (lt_of_lt_of_le (by norm_num) hv.1)) (f i) q
    rw [bill, pay q hq]
    dsimp only [u]
    ring

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
