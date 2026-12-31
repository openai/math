module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.ConstructionOnSequenceOfRegimes
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.DescendJet

/-!
# Predicting eligible diagnostics for the arbitrary-input Col rule

The Col solver needs a response command even at abstract trial inputs,
where the real user rule need not even make sense. We need to *extend*
the rule to such inputs, retaining Lipschitz control. Two simplifications:

1. For the **return** diagnostic we can just use a fixed input
   (`forecast`). This is due to the trims built into the Col rule, giving
   very good return alignment (see the `Trims` directory).
2. For the **field** diagnostic, we need only a fixed (very high) precision.
   Thus we can snap to a nearby eligible input **before** executing the
   rule. A simple ultrametric point-selection works; we don't need to take
   limits of commands at points of distance zero to the eligible set.

In Listen selection `Spotted b w r` says that a real input sequence w for the field
diagnostic is consistent with Col trial input b to sharp-norm error r.
`peek b` is the eligible input sequence selected.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative Harmonic.SolidHarmonic
open NormEstimates VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.PhysicalTransfer
open AsymptoticField TwoRegionControl Program Transfer Set Metric Function
open Real (exp)
open scoped FastCol ContDiff Topology

/-! ## Rule encoding -/

section

variable [Scale] [p : Params] [Capacity]

class UserResponse where
  addition : Wind → Wave degree
export UserResponse (addition)

variable [UserResponse]

/-- Col admissibility, for the user-command component alone. -/
class UserLaw [Nominal] : Prop where
  active (b) : Active 0.022 tPlace (addition b) (e 140)
  suppress (b) : ∀ t, Nominal.launch ≤ t → ∀ x, ‖x‖ ≤ scalePowerNorm (0.75 * Ex.ap) →
    ‖VJet.ceval (addition b t) (Rc⁻¹ • x)‖ ≤ Real.exp (-(p.B 1030))
  lip {b b' δ} : DeckDist b b' δ →
    ∀ t, ‖addition b t - addition b' t‖ ≤ pe 5 * δ

class UserPlay where
  played : Wave degree
export UserPlay (played)

variable [Event] [UserPlay]
  [Spec] [PreludeSeq] [TauSeq] [VelSeq] [RuleSeq] [KeySeq]

/-- Comparison to exact real command, after solving. -/
class UserPlayLaw : Prop where
  active : Active 0.022 tPlace played (e 140)
  rep : SMRep cmd played
  near (t) : ‖played t - addition Event.wind t‖ ≤ Real.exp (-(p.B 1015))

end

/-! ## Diagnostic input consistency -/

/-- The pair induces a potential off the material region. -/
theorem Layer.BiotLaw.pot_combo [Params] [Capacity] [HarmTheory]
    {u : Regime} {m : Prelude} {v : Vel} (h : Layer.BiotLaw u m v)
    {t} (ht : t ∈ Icc m.launch u.last) (τ : ℝ) {y}
    (hy : ∀ᶠ z in 𝓝 y, ¬Layer.region u t z) :
    IsPotentialAt (v.combo τ t) y := by
  have p : IsPotentialAt (v.b t) y :=
    ⟨(h.smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by decide),
      .of_forall (h.div t), hy.mono (h.vortex t ht)⟩
  have q : IsPotentialAt (v.b1 t) y :=
    ⟨(h.smooth1.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by decide),
      .of_forall (h.div1 t), hy.mono (h.vortex1 t ht)⟩
  exact p.add (q.smul τ)

namespace Listen

section
variable [Scale] [p : Params]

/-- Eligible field diagnostic input. -/
def Fair (w : ℕ → Air) : Prop := Ev i, (tempos i).Light (w i)

theorem fair_zero [HarmTheory] : Fair 0 := by
  refine holds_of_all fun i => ?_
  have hp : 0 ≤ (tempos i).T ^ (-1e38 : ℝ) :=
    Real.rpow_nonneg ((show (0 : ℝ) ≤ 2 by norm_num).trans (tempos i).two) _
  change (tempos i).Light (fun _ _ => 0)
  refine ⟨contDiff_const, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ => .const ..
  · intros; rwa [norm_zero]
  · intros; rwa [deriv_const, norm_zero]

def Spotted (b : Wind) (w : ℕ → Air) (r : ℝ) : Prop :=
  ∀ (t : ℕ → ℝ), (Ev i, t i ∈ (tempos i).viewing) →
  ∀ (x : ℕ → R3), (Ev i, x i ∈ stage) →
  ∃ s ∈ swTime, ∃ y : CEu 3, y.toVc ∈ deck ∧ Represents t s ∧ Represents x y ∧
    ∃ z : CEu 3, Represents (fun i => w i (t i) (x i)) z ∧ ‖b s y.toVc - z.toVc‖ ≤ r

variable {b b' : Wind} {w w' : ℕ → Air} {δ r : ℝ}

theorem Spotted.mono (h : Spotted b w δ) (hr : δ ≤ r) : Spotted b w r := by
  intro t ht x hx
  obtain ⟨s, hs, y, hy, ts, xy, z, hz, le⟩ := h t ht x hx
  exact ⟨s, hs, y, hy, ts, xy, z, hz, le.trans hr⟩

private theorem symm (h : DeckDist b b' δ) : DeckDist b' b δ :=
  fun t ht x hx => (norm_sub_rev ..).trans_le (h t ht x hx)

theorem Spotted.changed (h : Spotted b w r) (d : DeckDist b b' δ) (hr : δ ≤ r) :
    Spotted b' w r := by
  intro t ht x hx
  obtain ⟨s, hs, y, hy, ts, xy, z, hz, le⟩ := h t ht x hx
  refine ⟨s, hs, y, hy, ts, xy, z, hz, ?_⟩
  rw [← sub_add_sub_cancel (b' s y.toVc) (b s y.toVc)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le ((symm d s hs _ hy).trans hr) le)

/-- If both inputs are consistent within r, then eventually they are uniformly
close on the observational region (even though only point values matter here). -/
theorem Spotted.close (h : Spotted b w r) (h' : Spotted b w' r) {c : ℝ} (hr : r < exp c) :
    Ev i, ∀ t ∈ (tempos i).viewing, ∀ x ∈ stage, ‖w i t x - w' i t x‖ ≤ scalePower c i := by
  refine holds_all.mpr fun t => holds_imp.mpr fun ht =>
    holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
  obtain ⟨s, _, y, _, ts, xy, z, hz, hle⟩ := h t ht x hx
  obtain ⟨s', _, y', _, ts', xy', z', hz', hle'⟩ := h' t ht x hx
  cases ts.eq ts'
  cases xy.eq xy'
  have le : ‖z - z'‖ ≤ r := by
    change ‖z.toVc - z'.toVc‖ ≤ r
    rw [← sub_add_sub_cancel z.toVc (b s y.toVc)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((norm_sub_rev ..).trans_le hle) hle')
  exact ((hz.sub hz').eventually_lt (le.trans_lt hr)).mono fun _ hi => hi.le

/-! ### Selection -/

/-- Floor on approximation radius. -/
def floorRad := exp (-p.B 1020)

/-- Sharp-norm radii at which one can match to an eligible input. -/
def Hit (b : Wind) (r : ℝ) : Prop :=
  floorRad ≤ r ∧ ∃ w, Fair w ∧ Spotted b w r

private theorem Hit.positive (h : Hit b r) : 0 < r :=
  (Real.exp_pos _).trans_le h.1

private theorem Hit.mono (h : Hit b δ) (hr : δ ≤ r) : Hit b r := by
  obtain ⟨l, w, f, s⟩ := h
  exact ⟨l.trans hr, w, f, s.mono hr⟩

private theorem Hit.changed (h : Hit b r) (d : DeckDist b b' δ) (hr : δ ≤ r) : Hit b' r := by
  obtain ⟨l, w, f, s⟩ := h
  exact ⟨l, w, f, s.changed d hr⟩

/-- Near-best match. Always exists, since we don't require exact minimization,
and our radii stay away from zero. We select using just this set (peek), so if
the set doesn't change the selection must agree. -/
def Candidate (b : Wind) (w : ℕ → Air) : Prop :=
  Fair w ∧ ∀ r, Hit b r → Spotted b w (2 * r)

def peek (b : Wind) : ℕ → Air := Classical.epsilon (Candidate b)

private theorem chosen [HarmTheory] (b : Wind) : Candidate b (peek b) := by
  apply Classical.epsilon_spec
  by_cases ne : ∃ r, Hit b r
  · obtain ⟨r, ⟨_, w, f, ws⟩, lt⟩ :=
      exists_near_min (show 0 < floorRad from Real.exp_pos _) ne (fun _ h => h.1)
    exact ⟨w, f, fun _ h => ws.mono ((lt _ h).le.trans (by rw [two_mul]; gcongr; exact h.1))⟩
  · exact ⟨0, fair_zero, fun r h => (ne ⟨r, h⟩).elim⟩

theorem peek_fair [HarmTheory] (b : Wind) : Fair (peek b) := (chosen b).1

theorem peek_agrees [HarmTheory] (hw : Fair w) (h : Spotted b w floorRad) :
    Spotted b (peek b) (2 * floorRad) :=
  (chosen b).2 _ ⟨le_rfl, w, hw, h⟩

-- Two trials can at least share all matches at any radius ≥ their distance δ.
-- If we're forced to use these or larger radii, the candidate sets agree.
private theorem share (h : DeckDist b b' δ) (nh : ¬Hit b' δ)
    (c : Candidate b w) : Candidate b' w := by
  refine ⟨c.1, fun r u => ?_⟩
  have hr : δ ≤ r := le_of_not_ge fun hr => nh (u.mono hr)
  exact (c.2 _ (u.changed (symm h) hr)).changed h (hr.trans (lt_two_mul_self u.positive).le)

/-- Nearby guesses either lead to the very same input sequence,
or both selected inputs are themselves close. -/
theorem peek_pair [HarmTheory] (h : DeckDist b b' δ) :
    peek b = peek b' ∨
      (0 < δ ∧ Spotted b (peek b) (2 * δ) ∧ Spotted b (peek b') (2 * δ)) := by
  by_cases u : Hit b δ
  · have u' := u.changed h le_rfl
    exact Or.inr ⟨u.positive, (chosen b).2 _ u,
      ((chosen b').2 _ u').changed (symm h) (lt_two_mul_self u.positive).le⟩
  have u' : ¬Hit b' δ := fun v => u (v.changed (symm h) le_rfl)
  exact Or.inl (congrArg Classical.epsilon
    (funext fun _ => propext ⟨share h u', share (symm h) u⟩))

end

/-!
## Moving the user command to Col

For each sequence of eligible diagnostic inputs, make a command
in Col. Transfer its rates, suppression, and Lipschitz properties.
-/

section
variable [Scale] [p : Params] [Capacity]

section Pulse
variable [PreludeSeq] {u : ℕ → Waveform}

private theorem growth [FarApart]
    (h : Ev i, Pulse (plans i).K 0.022 (tempos i).tPlace (u i) ((tempos i).e 142))
    (t : ℕ → ℝ) (j : ℕ) :
    (fun i => iteratedFDeriv ℝ j (u i) (t i)) ≼ scalePower (p.S 140 - (-p.S 140) * j) := by
  apply Growth.of_le_scalePower
  filter_upwards [h, PreludeSeq.big j] with i hi big
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show p.S 140 - (-p.S 140) * j = p.S 140 * ((1 + j : ℕ) : ℝ) by push_cast; ring,
    scalePower_mul_natCast, Pi.pow_apply]
  exact (hi.rate j big _).trans (pow_le_pow_left₀ (scalePower_pos ..).le
    (scalePower_mono (by separate) i) _)

private theorem tame [FarApart]
    (h : Ev i, Pulse (plans i).K 0.022 (tempos i).tPlace (u i) ((tempos i).e 142)) :
    ∃ f : Wave degree, SMRep u f := by
  have hu : TameOn u (Set.univ : Set 𝓡) := by
    intro t _ _ _
    constructor
    · exact fun k => h.mono fun _ hi => hi.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    · exact fun k => (growth h _ k).polyGrowth
  exact hu.exists_sMRepOn _

private theorem active [FarApart] {f : Wave degree}
    (h : Ev i, Pulse (plans i).K 0.022 (tempos i).tPlace (u i) ((tempos i).e 142))
    (hr : SMRep u f) :
    Active 0.022 tPlace f (e 140) where
  reg := hr.regOn
  jet t := by
    rw [show closedBall (0 : 𝓡) (e 140)⁻¹ = {v | ‖v‖ ≤ exp (-p.S 140)} by
      ext; simp [e, Real.exp_neg]]
    exact SMRep.cjet_of_growth hr (represents_reprSeq t) (growth h _)
  supp {t} nz := by
    constructor
    · by_contra! le
      apply nz
      have a : Represents (fun _ => 0.022) (0.022 : 𝓡) := Represents.ofScientific ..
      have rt := (represents_reprSeq t).min a
      rw [min_eq_left le] at rt
      refine (hr.repOn (mem_univ _) rt).eq_of_eq Represents.zero ?_
      filter_upwards [h] with i hi
      exact of_not_not fun ne => (hi.supp ne).1.not_ge (min_le_right ..)
    · by_contra! le
      apply nz
      have rt := (represents_reprSeq t).max represents_tPlace
      rw [max_eq_left le] at rt
      refine (hr.repOn (mem_univ _) rt).eq_of_eq Represents.zero ?_
      filter_upwards [h] with i hi
      exact of_not_not fun ne => (hi.supp ne).2.not_ge (le_max_right ..)

end Pulse

variable [Spec] [RuleSeq]

/-- Real command moved to Col. -/
structure Follows (w : ℕ → Air) (k : ℕ → RKey) (f : Wave degree) : Prop where
  fair : Fair w
  allowed : Ev i, k i ∈ (tempos i).keys
  rep : SMRep (fun i => rules i (w i) (k i)) f

variable {w w' : ℕ → Air} {k k' : ℕ → RKey} {f f' : Wave degree}

theorem Follows.unique (h : Follows w k f) (h' : Follows w k f') : f = f' :=
  funext fun t => (h.rep.repOn (mem_univ _) (represents_reprSeq t)).eq
    (h'.rep.repOn (mem_univ _) (represents_reprSeq t))

variable [PreludeSeq] [EligibleLaw]

private theorem evPulse (hw : Fair w) (hk : Ev i, k i ∈ (tempos i).keys) :
    Ev i, Pulse (plans i).K 0.022 (tempos i).tPlace (rules i (w i) (k i)) ((tempos i).e 142) := by
  filter_upwards [EligibleLaw.good, hw, hk] with i he hw hk
  exact he.pulse hw hk

theorem follows [FarApart] (hw : Fair w) (hk : Ev i, k i ∈ (tempos i).keys) :
    ∃ f, Follows w k f := by
  obtain ⟨f, hf⟩ := tame (evPulse hw hk)
  exact ⟨f, hw, hk, hf⟩

variable [FarApart]

theorem Follows.active (h : Follows w k f) : Active 0.022 tPlace f (e 140) :=
  Listen.active (evPulse h.fair h.allowed) h.rep

theorem Follows.suppress [Nominal] [PreludeRep] [HarmEvalTheory] (h : Follows w k f)
    (t : 𝓡) (ht : Nominal.launch ≤ t)
    (x : AsymptoticVector3) (hx : ‖x‖ ≤ scalePowerNorm (0.75 * Ex.ap)) :
    ‖VJet.ceval (f t) (Rc⁻¹ • x)‖ ≤ exp (-p.B 1030) := by
  have rx := represents_reprSeq (CEu.ofVc x)
  have small := rx.eventually_lt (r := Ex.Rc * 0.76)
    (hx.trans_lt (Real.exp_lt_exp.mpr (by separate)))
  have rt := PreludeRep.launch.max (represents_reprSeq t)
  rw [max_eq_right ht] at rt
  have r := repEval.repOn (mem_univ _) ((h.rep.repOn (mem_univ _) rt).prod rx)
  refine (norm_mono_cmag (r.cmag.le ((represents_P 1031).inv (cpowN_pos _).ne') ?_)).trans ?_
  · filter_upwards [EligibleLaw.good, h.fair, h.allowed, small] with i he hw hk sm
    refine he.suppress hw hk _ (le_max_left ..) _ (sm.le.trans ?_)
    exact le_of_eq (Real.rpow_mul
      ((show (0 : ℝ) ≤ 2 by norm_num).trans (tempos i).two) ..)
  · rw [norm_inv, norm_cpowN, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by separate)

theorem Follows.air (h : Follows w k f) (h' : Follows w' k f')
    {b : Wind} {δ : ℝ} (hd : 0 < δ)
    (s : Spotted b w (2 * δ)) (s' : Spotted b w' (2 * δ)) (t : 𝓡) :
    ‖f t - f' t‖ ≤ pe 5 * δ := by
  let c := 1 + Real.log δ
  have cl : exp c = exp 1 * δ := by dsimp [c]; rw [Real.exp_add, Real.exp_log hd]
  have two : (2 : ℝ) < exp 1 :=
    (show (2 : ℝ) = 1 + 1 by norm_num).trans_lt (Real.add_one_lt_exp (by norm_num))
  have close := s.close s' (c := c)
    (by rw [cl]; exact mul_lt_mul_of_pos_right two hd)
  have r := (h.rep.repOn (mem_univ _) (represents_reprSeq t)).sub
    (h'.rep.repOn (mem_univ _) (represents_reprSeq t))
  refine (norm_mono_cmag (r.cmag.le ((represents_P 248).mul (represents_cpowN c)) ?_)).trans ?_
  · filter_upwards [EligibleLaw.good, h.fair, h'.fair, h.allowed, close] with i he hw hw' hk hc
    exact he.lip_air hw hw' hk (scalePower_pos ..).le hc _
  · rw [norm_mul, norm_cpowN, norm_cpowN, cl, ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by separate)) hd.le

theorem Follows.key (h : Follows w k f) (h' : Follows w k' f')
    (hk : Ev i, dist (k i) (k' i) ≤ ((tempos i).P 1020)⁻¹) (t : 𝓡) :
    ‖f t - f' t‖ ≤ exp (-p.B 1015) := by
  have r := (h.rep.repOn (mem_univ _) (represents_reprSeq t)).sub
    (h'.rep.repOn (mem_univ _) (represents_reprSeq t))
  have rp := (represents_P 1012).mul ((represents_P 1020).inv (cpowN_pos _).ne')
  refine (norm_mono_cmag (r.cmag.le rp ?_)).trans ?_
  · filter_upwards [EligibleLaw.good, h.fair, h.allowed, h'.allowed, hk] with i he hw hk hk' hc
    exact (he.lip_key hw hk hk' _).trans (mul_le_mul_of_nonneg_left hc (scalePower_pos ..).le)
  · rw [norm_mul, norm_inv, norm_cpowN, norm_cpowN, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by separate)

/-! ### Supplying the user-command component to the Col solver -/

def predicted (i : ℕ) := (tempos i).forecast

/-- Link of Col rule to real rule via selected diagnostic inputs. -/
class Tracks [UserResponse] : Prop where
  follows (b : Wind) : Follows (peek b) predicted (addition b)

private theorem predicted_follows (hw : Fair w) : ∃ f, Follows w predicted f :=
  follows hw (holds_of_all fun _ => Regime.forecast_mem _)

end

theorem response [HarmTheory] [HarmEvalTheory] :
    WStep (EligibleLaw PreludeRep FarApart) (UserResponse UserLaw : Tracks) := by
  filter_upwards with p
  intros
  choose a ha using fun b => predicted_follows (peek_fair b)
  let r : UserResponse := ⟨a⟩
  have law : UserLaw := by
    refine ⟨fun b => (ha b).active, fun b => (ha b).suppress, ?_⟩
    intro b b' δ d t
    rcases peek_pair d with e | ⟨pos, h, h'⟩
    · have eq := Follows.unique (ha b) (e.symm ▸ ha b')
      change ‖a b t - a b' t‖ ≤ _
      rw [eq, sub_self, norm_zero]
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact (norm_nonneg _).trans
        (d _ (left_mem_Icc.mpr turn_lt_back.le) _
          (swBall_sub (mem_ball_self (by norm_num))))
    · exact (ha b).air (ha b') pos h h' t
  exact ⟨r, law, ⟨ha⟩⟩

/-! ### Reading back the actual command -/

section
wvariable SceneRep

def observed (i : ℕ) := (tempos i).air (plans i) (taus i) (vels i)

end

/-! ### Observed field is eligible and consistent -/

private theorem region [Params] (u : Regime) (x : R3) (hx : ‖x‖ < 0.5) :
    u.rSide / 2 < ‖u.ofSide x‖ ∧ ‖u.ofSide x‖ ≤ 2 * u.rSide := by
  have pos := u.rSide_pos
  have small : ‖u.rSide • x‖ < u.rSide * 0.5 := by
    rw [norm_smul, Real.norm_of_nonneg pos.le]
    exact mul_lt_mul_of_pos_left hx pos
  have eq : ‖u.pSide‖ = u.rSide := by simp [Regime.pSide, abs_of_pos pos]
  constructor
  · rw [Regime.ofSide, ← sub_neg_eq_add]
    refine lt_of_lt_of_le ?_ (norm_sub_norm_le u.pSide (-(u.rSide • x)))
    rw [eq, norm_neg]
    linarith only [small]
  · refine (norm_add_le ..).trans ?_
    rw [eq]
    linarith only [pos, small]

private theorem view [Scale] [Params] {t : ℕ → ℝ}
    (ht : Ev i, t i ∈ (tempos i).viewing) :
    ∃ s ∈ swTime, Represents t s := by
  have poly : PolyGrowth t := by
    refine represents_tPlace.poly.mono ?_
    filter_upwards [ht] with i hi
    rw [Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 0.1).trans hi.1)]
    exact hi.2.trans (le_abs_self _)
  obtain ⟨s, hs⟩ := (poly_iff_represents (X := 𝓡)).mp poly
  exact ⟨s, ⟨(Represents.ofScientific ..).le hs (ht.mono fun _ hi => hi.1),
    (hs.le represents_tPlace (ht.mono fun _ hi => hi.2)).trans place_lt_back.le⟩, hs⟩

-- Observation points lie on the deck.
private theorem see [Scale] [Params] {x : ℕ → R3} (hx : Ev i, x i ∈ stage) :
    ∃ y : CEu 3, y.toVc ∈ deck ∧ Represents x y := by
  have hx : Ev i, ‖x i‖ < 0.5 :=
    hx.mono fun _ hi => (mem_closedBall_zero_iff.mp hi).trans_lt (by norm_num)
  have poly : PolyGrowth x :=
    (PolyGrowth.const (0.5 : ℝ)).mono (hx.mono fun _ h => h.le.trans (le_abs_self _))
  obtain ⟨y, hy⟩ := (poly_iff_represents (X := CEu 3)).mp poly
  refine ⟨y, ?_, hy⟩
  have hr := (sm_ofSide.repOn (mem_univ _) hy).cmag
  have two : Represents (fun _ => 2) (2 : 𝓡) := Represents.natCast 2
  have lo := (represents_rSide.div two (by norm_num)).le hr
    (hx.mono fun _ h => (region _ _ h).1.le)
  have hi := hr.le (two.mul represents_rSide) (hx.mono fun _ h => (region _ _ h).2)
  have lo := AsymptoticField.norm_mono (div_nonneg (cpowN_pos _).le (by norm_num)) lo
  have hi := AsymptoticField.norm_mono (cmag_nonneg _) hi
  rw [norm_cmag, norm_div, norm_ofNat_col, div_one] at lo
  rw [norm_cmag, norm_mul, norm_ofNat_col, one_mul] at hi
  exact le_antisymm hi lo

section

wvariable SceneRep Foundation

private theorem seeRep {x : ℕ → R3} {y : CEu 3} (hy : y.toVc ∈ deck) (xy : Represents x y) :
    SMRepOn (fun i t => observed i t (x i))
      (fun s => CEu.ofVc (Event.wind s y.toVc)) swTime := by
  have map : MapsTo (fun s => (s, CEu.ofVc (ofSide y.toVc)))
      swTime (Iic Slot.last ×ˢ univ) := fun s hs =>
    ⟨hs.2.trans (watch.back_one.trans Slot.one_lt_last).le, trivial⟩
  have h := SceneRep.source.comp
    (SMRepOn.id.prodMk (.const (sm_ofSide.repOn (mem_univ _) xy))) map
  refine ((SMRepOn.const (represents_rSide.inv (cpowN_pos _).ne')).smul h).congr ?_
  exact fun _ hs => Foundation.observation _ hs _ hy

private theorem spotted : Spotted Event.wind observed floorRad := by
  intro t ht x hx
  obtain ⟨s, hs, ts⟩ := view ht
  obtain ⟨y, hy, xy⟩ := see hx
  refine ⟨s, hs, y, hy, ts, xy, _, (seeRep hy xy).repOn hs ts, ?_⟩
  rw [CEu.toVc_ofVc, sub_self, norm_zero]
  exact (Real.exp_pos _).le

variable [Gentle]

private theorem calm : Ev i, ∀ t ∈ (tempos i).viewing, ∀ x ∈ stage,
    ‖observed i t x‖ ≤ scalePower (-1e38) i ∧
    ‖deriv (observed i · x) t‖ ≤ scalePower (-1e38) i := by
  refine holds_all.mpr fun t => holds_imp.mpr fun ht =>
    holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
  obtain ⟨s, hs, ts⟩ := view ht
  obtain ⟨y, hy, xy⟩ := see hx
  have cj := Gentle.calm s hs y.toVc hy
  have hu := col_uniqueDiffOn_Icc turn_lt_back _ hs
  have rep := seeRep hy xy
  refine holds_and.mpr ⟨?_, ?_⟩
  · have lt := (cj.bound [] (by simp)).trans_lt
      (show mist < exp (-1e38) from Real.exp_lt_exp.mpr (by norm_num))
    exact ((rep.repOn hs ts).eventually_lt lt).mono fun _ h => h.le
  have le := cj.bound [cpowN (-1)] (by simp)
  rw [cds_cons, cds_nil, dirDerivWithin, fderivWithin_univ] at le
  have d := rep.fderiv_apply hs ts hu Represents.one
  refine (d.eventually_lt (r := -1e38) ?_).mono fun _ h => h.le
  change ‖fderivWithin 𝓡 (Event.wind · y.toVc) swTime s 1‖ < _
  rw [fderivWithin_eq_fderiv hu cj.reg.diff]
  rw [show (1 : 𝓡) = (cpowN 1) • cpowN (-1) by
    rw [smul_eq_mul, ← cpowN_add, add_neg_cancel, cpowN_zero], map_smul, norm_smul, norm_cpowN]
  refine (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le).trans_lt ?_
  rw [mist, ← Real.exp_add]
  exact Real.exp_lt_exp.mpr (by norm_num)

end

section
variable [Params] [Capacity]
  {u : Regime} {m : Prelude} {τ : ℝ} {v : Vel}

-- Since the measurement is on a fixed side ball, larger in Col than the
-- small region of some solver estimates, we note directly why it's harmonic:
-- vorticity confinement and separation of the measurement points.
private theorem potential [HarmTheory] (rad : u.readRad ≤ u.rSide)
    (early : ∀ t, t ≤ m.launch → m.fade t = 0)
    (h : Layer.BiotLaw u m v) {t : ℝ} (ht : t ≤ u.last) :
    IsPotentialOn (u.air m τ v t) stage := by
  intro x hx
  suffices IsPotentialAt (v.source m τ t) (u.pSide + u.rSide • x) from this.rescale.smul _
  rcases le_total t m.launch with le | le
  · have eq : v.source m τ t = fun _ => 0 := funext fun _ => by
      rw [Vel.source, early _ le, zero_smul]
    rw [eq]
    exact .const ..
  · have hx : ‖x‖ < 0.5 := (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
    have near := continuous_norm.continuousAt.eventually (lt_mem_nhds (region u x hx).1)
    refine (h.pot_combo ⟨le, ht⟩ τ ?_).smul _
    exact near.mono fun _ hy hc => not_lt_of_ge (hc.1.trans (by gcongr)) hy

end

section

wvariable SceneRep Layer.Law PreludeRep Foundation Gentle FarApart

private theorem eligible [HarmTheory] : Fair observed := by
  filter_upwards [calm, Layer.Law.result, SceneRep.smooth_source, PreludeRep.early,
    represents_tBack.lt Represents.one watch.back_one] with i small law smooth early back
  let u := tempos i
  have rad : u.readRad ≤ u.rSide := scalePower_mono (by separate) i
  have sm : ContDiff ℝ ∞ (uncurry (observed i)) :=
    (contDiff_const (c := u.rSide⁻¹)).smul
      (smooth.comp (contDiff_fst.prodMk (u.ofSide_cd.comp contDiff_snd)))
  refine ⟨sm, ?_, fun _ h _ g => (small _ h _ g).1, fun _ h _ g => (small _ h _ g).2⟩
  intro t ht
  have le : t ≤ u.last :=
    ht.2.trans ((u.place_lt_back.trans back).trans u.one_lt_last).le
  exact potential rad early law.toBiotLaw le

end

/-! ### Comparison to solver -/

theorem playback [HarmTheory] :
    WStep (SceneRep Layer.Law PreludeRep Foundation Gentle FarApart
      EligibleLaw Tracks DiagnosesLaw) (LightLaw UserPlay : UserPlayLaw) := by
  filter_upwards with p
  intros
  have fair := eligible
  obtain ⟨f, hf⟩ := follows fair (DiagnosesLaw.diagnoses.mono fun _ hi => hi.allowed)
  let play : UserPlay := ⟨f⟩
  refine ⟨⟨fair⟩, play, hf.active, hf.rep, fun t => ?_⟩
  obtain ⟨g, hg⟩ := predicted_follows fair
  have s := spotted
  have pos : 0 < floorRad := Real.exp_pos _
  have key := hf.key hg DiagnosesLaw.close t
  have air := hg.air (Tracks.follows _) pos
    (s.mono (lt_two_mul_self pos).le) (peek_agrees fair s) t
  rw [← sub_add_sub_cancel (played t) (g t)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le key (air.trans (by
    rw [pe, floorRad, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by separate))))

end Listen

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
