module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntFieldDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGeneratorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustGain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestPoly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak

/-!
# Ancient upgrade on a torus

The regularity gain mechanism of [V] E5.3, for a solution of a quasilinear
wave equation on an ancient chain of time blocks. No boundary, core a
domain in the torus. Allows weights (used to prove exponential tracking).

Main result: `Chain.tracked`. Assume control of the environment (centered
to allow tracking), localization modulo controlled errors, and decay of
transport for the limiting linearized wave equation on rays from the
core. Then low regularity bounds yield high ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Persistence

set_option autoImplicit false
open scoped Accelerate

noncomputable section

@[expose] public section

open Wave Set Torus

variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Weight (σ : ℋ (ℕ → ℝ)) : Prop where
  size : Ev (∀ j, σ j ∈ Icc 0 1)
  anti : Ev (Antitone σ)

/-- Fixed reference for the gain argument. HF transport
through repeated blocks decays for rays staying over D; by outflow the
rays of interest do stay there. We express decay using the FIR language
with no channels, and with L itself as the one-block equation. -/
structure Anchor [DecidableEq ι] (L : LinearEq ι) (a b : ℝ) (D : Set (X 3)) (s : ℝ) : Prop
    extends LinearBlock.TorDecay ⟨L, []⟩ L s D a b where
  out (t u : ℝ) : Outflow L.prin (Icc t u) (fun _ => outside D)
  domain : CylDomain D

/-- Cauchy pair O(r) at the indicated level on the torus. -/
def DataBd (i : ℕ) (y : ℋ (YData (ι → ℝ))) (r : ℋ ℝ) : Prop :=
  TDom i y.1 r ∧ TDom (i-1 : ℕ) y.2 r

theorem DataBd.has {i : ℕ} {y : ℋ (YData (ι → ℝ))} {r : ℋ ℝ}
    (h : DataBd i y r) : Ev (YHas i y) :=
  h.1.tHas.and h.2.tHas

structure Tracked (I : Set ℝ) (u : ℋ (X 4 → ι → ℝ)) (r : ℋ ℝ) (i : ℕ) : Prop where
  path : Ev (YPath i I (ydata u))
  sliceBd (t : ℋ ℝ) : Ev (t ∈ I) → DataBd i (ydata u t) r

/-- Environment regularity hypothesis on a spatial slice. -/
def Centered (Q : QSym ι P) (s : ℝ) (e : ℋ (X 3 → P)) (r : ℋ ℝ) : Prop :=
  ∃ v : ℋ (X 3 → P), TDom s v 1 ∧ TDom s (e - v) r ∧ Ev (∀ x, Q.rhs (v x) 0 = 0)

/-- Convergence of the linearized coefficients in a low (C¹⁰⁰!) norm. -/
structure Limit (I : Set ℝ) (l : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop where
  left : Ev (l.Backdrop 100 I)
  right : L.Backdrop 100 I
  jets : JetsCv 100 (slab I) l L

/-- Data agree outside the core with a controlled term. -/
def Trimmed (D : Set (X 3)) (i : ℕ) (x : ℋ (YData (ι → ℝ))) (r : ℋ ℝ) : Prop :=
  ∃ y : ℋ (YData (ι → ℝ)), DataBd i y r ∧
    Ev (EqOn x.1 y.1 (outside D) ∧ EqOn x.2 y.2 (outside D))

/-- A family of ancient chains satisfying the torus persistence
hypotheses with one common anchor, up to level J. See `Chain.tracked`.
Here `e` is the environment, `u` the solution, on each block.
Index `j` increasing to the past, block times `[a,b]`. -/
structure Chain [DecidableEq ι] (J : ℕ) (Q : QSym ι P)
    (L : LinearEq ι) (a b : ℝ) (D : Set (X 3))
    (σ : ℋ (ℕ → ℝ)) (e : ℋ (ℕ → X 4 → P)) (u : ℋ (ℕ → X 4 → ι → ℝ)) : Prop where
  nice : Q.Nice
  decay (i : ℕ) : 300 ≤ i → i ≤ J → Anchor L a b D i
  weight : Weight σ
  solves (j : ℋ ℕ) : Ev (QSol 300 (Icc a b) (Q.rebase (e j)) 0 (u j))
  low (j : ℋ ℕ) (t : ℋ ℝ) : Ev (t ∈ Icc a b) → DataBd 300 (ydata (u j) t) (σ j)
  center (j : ℋ ℕ) (t : ℋ ℝ) : Ev (t ∈ Icc a b) →
    Centered Q (J-1 : ℕ) (slice (e j) t) (σ j)
  lim (j : ℋ ℕ) : Limit (Icc a b) ((Q.rebase (e j)).linear (u j)) L
  seam (j : ℋ ℕ) : Ev (ydata (u j) a = ydata (u (j+1)) b)
  loc (j : ℋ ℕ) : Trimmed D J (ydata (u j) b) (σ j)

end

/-!
## Gain of regularity for ancient sequences

The two-space argument at the heart of [V] E5.3. We use it also with
an exponential weight in the Launch (full-order tracking). Just two
levels at a time here.

Consider
`x_j = T_j x_{j+1} + error_j`
on full-torus wave states (past index j ≥ 0), with:

* limiting HF propagation by one period of a fixed torus equation L;
* decay for L on rays launched over D, the periodic core;
* bounded x in the low space;
* errors bounded in the high space;
* localization: x supported on D modulo errors bounded in the high space.

Get bounded x in the high space (`upgrade`). No localization
assumption on the actual operators T. We insert localization (support
projection P) only at the input of a multi-block product, for which we
remove low input frequencies (tail W). The product composed with PW now
contracts in **both** spaces and this replacement adds only errors bounded
in the high space.

This is a uniform result (`ℋ` family of chains). Big-O bounds tested
at arbitrary sequences of seams. Thus "limiting HF" can use just the HF
relation for a single arbitrary such choice of block; all products in
that part of the argument have fixed standard length.
-/

section
open Wave Set Filter Torus
open scoped Topology

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E}
  {ι : Type} [Fintype ι]
  {L : LinearEq ι} {a b s t : ℝ} {D : Set (X 3)}

/-- Actual propagation bounded and transporting as the anchor on weak sequences. -/
structure Push [DecidableEq ι] (L : LinearEq ι) (s a b : ℝ) (f : ℋ (State ι → State ι)) : Prop where
  bounded : ∃ C, Ev ((Y ι).Op s (Y ι) s f C)
  hf {x : ℋ (State ι)} : HF.Weak (Y ι) s x → HF L s a b x (f x)

/-- Localization modulo a controlled term. -/
def Core (D : Set (X 3)) (t : ℝ) (x : ℋ (State ι)) (r : ℋ ℝ) : Prop :=
  ∃ e : ℋ (State ι), Ev ((x - e).SuppIn D) ∧ ordinary.Control (Y ι) t e r

/-! ### Two-space lemma -/

/-- The two-space argument of V E5.3. Here we use closedness of balls for
strong convergence at a lower level. `d` blocks per contraction; from seam `k`. -/
theorem two_space {d : ℕ} {A : ℕ → E → E} {x : ℕ → E} {B C : ℝ}
    (hst : s ≤ t)
    (hs : ∀ j, S.Op s S s (A j) (1/2)) (ht : ∀ j, S.Op t S t (A j) (1/2))
    {k : ℕ} (hx : ∀ j ≥ k, S.Bd s (x j) B)
    (herr : ∀ j ≥ k, S.Bd t (x j - A j (x (j+d))) C) :
    S.Bd t (x k) (2*C) := by
  have app (m : ℕ) (j : ℕ) (hj : k ≤ j) :
      ∃ y, S.Bd t y (2*C) ∧ S.Bd s (y - x j) ((1/2)^m * B) := by
    induction m generalizing j with
    | zero =>
      exact ⟨0, (S.bd_zero t).mono (mul_nonneg (by norm_num) (herr j hj).nonneg),
        by simpa using (hx j hj).neg⟩
    | succ m ih =>
      have h := hj.trans (Nat.le_add_right j d)
      obtain ⟨y, hy, he⟩ := ih (j+d) h
      refine ⟨_, ((herr j hj).add ((ht j).bd hy)).mono (by apply le_of_eq; ring), ?_⟩
      rw [add_comm _ (A j y), add_sub_assoc, sub_right_comm, sub_self, zero_sub,
          ← sub_eq_add_neg, ← (hs j).sub (hy.lower hst).has (hx _ h).has,
          pow_succ', mul_assoc]
      exact (hs j).bd he
  choose y hy he using fun m => app m k le_rfl
  have lim : S.Lim s y atTop (x k) := by
    apply (hx k le_rfl).has.lim_const.of_close (Eventually.of_forall he)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const B
  exact HScale.bd_of_tendsto (Eventually.of_forall hy) lim.read

variable {σ : ℋ (ℕ → ℝ)}

theorem Weight.mono {j k : ℋ ℕ} (hw : Weight σ) (h : Ev (j ≤ k)) :
    ordinary.Dom (σ k) (σ j) := by
  apply Gauge.Dom.of_le
  evt [hw.size, hw.anti, h] with hs ha h
  rw [Real.norm_eq_abs, abs_of_nonneg (hs _).1]
  exact (ha h).trans (le_abs_self _)

theorem Weight.next (hw : Weight σ) (j : ℋ ℕ) :
    ordinary.Dom (σ (j+1)) (σ j) :=
  hw.mono (Ev.all (Nat.le_succ _))

/-- Big-O norm estimates can be uniformly realized. -/
theorem uniform {ι : Type} [Nonempty ι] {p : ℋ (ι → Prop)} {x : ℋ (ι → E)} {r : ℋ ℝ}
    (h : ∀ i : ℋ ι, Ev (p i) → ordinary.Control S s (x i) r) :
    ∃ R : ℋ ℝ, ordinary.Dom R r ∧ Ev (∀ i, p i → S.Bd s (x i) R) := by
  obtain ⟨C, hC, bound⟩ := Gauge.Dom.uniform (x := fun i => S.norm s (x i))
    (p := p) (a := fun _ => r) (fun i hi => (h i hi).dom)
  have hR : ordinary.Dom (C * |r|) r :=
    (hC.mul_real Gauge.Dom.refl.abs_left).congr_right (Ev.all (one_mul _))
  refine ⟨_, hR, Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => ?_⟩
  evt [(h i hi).bd, bound, hi] with hx b hi
  exact hx.mono ((le_abs_self _).trans (b.2 i hi))

theorem two_space_ev (hw : Weight σ) (hst : s ≤ t)
    {x : ℋ (ℕ → E)} {A : ℋ (ℕ → E → E)} {d : ℕ}
    (hs : Ev (∀ j, S.Op s S s (A j) (1/2))) (ht : Ev (∀ j, S.Op t S t (A j) (1/2)))
    (hx : ∀ j : ℋ ℕ, ordinary.Control S s (x j) (σ j))
    (herr : ∀ j : ℋ ℕ, ordinary.Control S t (x j - A j (x (j+d))) (σ j)) (k : ℋ ℕ) :
    ordinary.Control S t (x k) (σ k) := by
  obtain ⟨_, _, h⟩ := uniform (p := fun i => k ≤ i) (x := x)
    fun i hi => (hx i).mono (hw.mono hi)
  obtain ⟨_, hC, he⟩ := uniform (p := fun i => k ≤ i) (x := fun i => x i - A i (x (i+d)))
    fun i hi => (herr i).mono (hw.mono hi)
  refine .of_bd ?_ (hC.const_mul 2)
  evt [hs, ht, h, he]
  exact two_space hst hs ht h he

/-! ### HF contraction with input high-pass & spatial support projection -/

abbrev P (D : Set (X 3)) : State ι → State ι := Boundary.supp.cut D

theorem proj_bound (hd : CylDomain D) (s : ℝ) :
    ∃ C, (Y ι).Op s (Y ι) s (P D) C :=
  (Boundary.supp.isProj ι hd.cover).bounded s

abbrev high (D : Set (X 3)) (K : ℝ) : State ι → State ι :=
  P D ∘ (Y ι).tail K

theorem high_bound (hd : CylDomain D) (s : ℝ) :
    ∃ C, ∀ K, (Y ι).Op s (Y ι) s (high D K) C := by
  obtain ⟨_, h⟩ := proj_bound (ι := ι) hd s
  exact ⟨_, fun K => h.comp ((Y ι).op_tail s K)⟩

theorem high_test (hd : CylDomain D)
    {K : ℋ ℝ} (hk : Follows K atTop)
    {x : ℋ (State ι)} (hx : Ev ((Y ι).Bd s x 1)) :
    HF.Weak (Y ι) s (high D K x) ∧ Ev ((high D K x).SuppIn D) := by
  have hw : HF.Weak (Y ι) s ((Y ι).tail K x) :=
    HF.Weak.of_read (Y.proper _) ⟨_, hx.mono fun h => ((Y ι).op_tail _ _).bd h⟩
      (HScale.tendsto_read_tail hk hx)
  obtain ⟨_, hs⟩ := proj_bound (ι := ι) hd s
  obtain ⟨_, hl⟩ := proj_bound (ι := ι) hd (s-1)
  exact ⟨hw.op (Ev.all hs) (Ev.all hl),
    hw.has.mono fun h => Boundary.supp_supp hd.cover h.reg⟩

abbrev future (a b : ℝ) (n : ℕ) := a + n * (b-a)

/-- Long enough window gives HF contraction: uniformly for high enough
cutoff in `high`, on every starting block. -/
theorem Anchor.contract [DecidableEq ι] (h : Anchor L a b D s)
    (R : ℋ (ℕ → ℕ → State ι → State ι))
    (hR : ∀ n (j : ℋ ℕ), Push L s a (future a b n) (R n j)) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop, Ev (∀ j,
      (Y ι).Op s (Y ι) s (R n j ∘ high D K) (1/2)) := by
  obtain ⟨C, hC⟩ := high_bound (ι := ι) h.domain s
  obtain ⟨ε, hε, hCε⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) C
  filter_upwards [h.gain hε] with n hn
  have hle : a ≤ future a b n := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr h.lt.le))
  have stays {z} := (h.ready.mono (subset_univ _)).ray_forward (D := fun _ => D) hle
    (h.out _ _) true (z := z)
  apply Spillover.standard
  intro K hk
  refine Ev.forall_iff.mpr fun j => ?_
  have test : Ev (∀ x, (Y ι).Bd s x 1 →
      (Y ι).norm s (R n j (high D K x)) ≤ 1/2) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨hw, hs⟩ := high_test h.domain hk hx
    have hf := (hR n j).hf hw
    refine hf.right.cv_norm.eventually (eventually_le_nhds ?_)
    have hb : HF.std ((Y ι).norm s (high D K x)) ≤ C := by
      apply le_of_tendsto hw.cv_norm
      exact hx.mono fun hx => ((hC K).bd hx).norm_le.trans_eq (mul_one C)
    rw [mul_comm] at hCε
    exact lt_of_le_of_lt (HF.supp hf hε.le (fun z hz h0 =>
        hn z hz (stays hz ((HF.cluster_const D).subset h0))) hs)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hε.le) hCε)
  obtain ⟨_, hR'⟩ := (hR n j).bounded
  evt [hR', test]
  have ho := hR'.comp (hC K)
  refine HScale.op_of_clm ho.clm ?_ ho.clm_val
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
    (fun x hx => test _ (x.bd.mono hx.le))

/-! ### Algebra on error terms -/

theorem map_control {x : ℋ E} {r : ℋ ℝ}
    {f : ℋ (E → E)} (hf : ∃ C, Ev (S.Op s S t f C))
    (hx : ordinary.Control S s x r) : ordinary.Control S t (f x) r := by
  obtain ⟨_, h⟩ := hf
  exact .of_bd ((h.and hx.bd).mono fun w => w.1.bd w.2) (hx.dom.const_mul _)

theorem adjust {x y z : ℋ E} {r : ℋ ℝ}
    {f : ℋ (E → E)} (hst : s ≤ t)
    (hs : ∃ C, Ev (S.Op s S s f C)) (ht : ∃ C, Ev (S.Op t S t f C))
    (hy : Ev (S.Has s y))
    (he : ordinary.Control S t (x - f y) r) (hd : ordinary.Control S t (y - z) r) :
    ordinary.Control S t (x - f z) r := by
  apply (he.add (map_control ht hd)).congr
  obtain ⟨_, hf⟩ := hs
  evt [hf, hy, (hd.lower hst).has] with hf hy hyz
  have hz : S.Has s z := sub_sub_cancel y z ▸ hy.sub hyz
  rw [hf.sub hy hz, ← add_sub_assoc, sub_add_cancel]

theorem Core.lower {x : ℋ (State ι)} {r : ℋ ℝ} (h : Core D t x r)
    (hst : s ≤ t) : Core D s x r :=
  let ⟨_, hd, he⟩ := h
  ⟨_, hd, he.lower hst⟩

theorem Core.remove {x : ℋ (State ι)} {r : ℋ ℝ} (h : Core D t x r)
    (hd : CylDomain D) (hst : s ≤ t) (hx : ordinary.Control (Y ι) s x r)
    {K : ℝ} (hk : 0 ≤ K) :
    ordinary.Control (Y ι) t (x - high D K x) r := by
  obtain ⟨e, hD, he⟩ := h
  obtain ⟨_, ht⟩ := proj_bound (ι := ι) hd t
  have hc := map_control ⟨_, Ev.all ((Y ι).op_cut_up hk hst)⟩ hx
  apply (he.add (map_control ⟨_, Ev.all ht⟩ (hc.sub he))).congr
  obtain ⟨_, hs⟩ := proj_bound (ι := ι) hd s
  evt [hD, hx.has, (he.lower hst).has] with hD hx he
  have hfix : P D (x - e) = x - e :=
    (Boundary.supp_eq_iff hd.cover (hx.sub he).reg).mpr hD
  have heq : (Y ι).cut K x - e = x - e - (Y ι).tail K x := by
    rw [sub_right_comm x, ← eq_sub_iff_add_eq.mpr (hx.cut_add_tail K)]
  rw [heq, hs.sub (hx.sub he) (hx.tail K), hfix, ← add_sub_assoc, add_sub_cancel]
  rfl

def unroll (T : ℕ → State ι → State ι) :
    ℕ → ℕ → State ι → State ι
  | 0, _ => id
  | n+1, j => T j ∘ unroll T n (j+1)

variable [DecidableEq ι]

theorem Anchor.unroll_push (h : Anchor L a b D s)
    {T : ℋ (ℕ → State ι → State ι)}
    (hT : ∀ j : ℋ ℕ, Push L s a b (T j)) (n : ℕ) (j : ℋ ℕ) :
    Push L s a (future a b n) (unroll T n j) := by
  induction n generalizing j with
  | zero =>
    rw [show future a b 0 = a by simp [future]]
    exact ⟨⟨_, Ev.all ((Y ι).op_lower le_rfl)⟩,
      fun hx => HF.refl (h.ready.mono (subset_univ _)) hx⟩
  | succ n ih =>
    have hh := ih (j+1)
    constructor
    · obtain ⟨_, h₁⟩ := (hT j).bounded
      obtain ⟨_, h₂⟩ := hh.bounded
      exact ⟨_, (h₁.and h₂).mono fun w => w.1.comp w.2⟩
    · intro x hx
      have h₁ := hh.hf hx
      have h₂ := (hT j).hf h₁.right
      rw [show future a b (n+1) = b + n*(b-a) by unfold future; push_cast; ring]
      exact HF.trans h₁ (HF.translate h₂ _ (h.ready.mono (subset_univ _))
        (fun r _ => h.slice_n n r))

/-! ### Upgrade -/

/-- Gain high regularity on the ancient sequence with weights,
from low bounds, high bounds on one-block errors, and localization. -/
theorem upgrade
    (hst : s ≤ t) (hs : Anchor L a b D s) (ht : Anchor L a b D t)
    (hw : Weight σ)
    {T : ℋ (ℕ → State ι → State ι)} {x : ℋ (ℕ → State ι)}
    (low : ∀ j : ℋ ℕ, Push L s a b (T j)) (top : ∀ j : ℋ ℕ, Push L t a b (T j))
    (hx : ∀ j : ℋ ℕ, ordinary.Control (Y ι) s (x j) (σ j))
    (err : ∀ j : ℋ ℕ, ordinary.Control (Y ι) t (x j - T j (x (j+1))) (σ j))
    (loc : ∀ j : ℋ ℕ, Core D t (x j) (σ j)) :
    ∀ j : ℋ ℕ, ordinary.Control (Y ι) t (x j) (σ j) := by
  -- First choose a common many-period length, then a common high-pass.
  obtain ⟨d, hs', ht'⟩ := ((hs.contract (unroll T) (hs.unroll_push low)).and
    (ht.contract (unroll T) (ht.unroll_push top))).exists
  obtain ⟨K, hK, h₁, h₂⟩ := ((eventually_ge_atTop 0).and (hs'.and ht')).exists
  suffices multi : ∀ n (j : ℋ ℕ),
      ordinary.Control (Y ι) t (x j - unroll T n j (high D K (x (j+n)))) (σ j) from
    two_space_ev hw hst (A := fun j => unroll T d j ∘ high D K) h₁ h₂ hx (multi d)
  intro n j
  induction n generalizing j with
  | zero => exact (loc j).remove hs.domain hst (hx j) hK
  | succ n ih =>
    apply (adjust hst (low j).bounded (top j).bounded (hx (j+1)).has
      (err j) ((ih (j+1)).mono (hw.next j))).congr
    evt []
    rw [Nat.add_right_comm j 1 n]
    rfl

end

/-!
## Ancient upgrade on a full torus

Apply the high frequency gain argument `upgrade` successively.
To get good errors in each seam transfer, we:

* Paralinearize the equation for the actual field. This gives a remainder
  controlled one order higher than the current level.
* Keep a weight per block (its target tracking size). Decompose the
  environment into a bounded neutral reference (one for which zero solves)
  and an offset of the tracking size; use uniform Lipschitz control of the
  remainder map.
* Use Duhamel for the para-generator, at both the current and next level.

No assumption here that the solution already has finite norm at the high
level. No time-continuity assumption in high norms on the inputs. For the
remainder forcing, measurability falls out of the equation itself.
-/

open Wave Set Filter MeasureTheory Torus

variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : QSym ι P} {a b s : ℝ} {I : Set ℝ} {r : ℋ ℝ}

abbrev tracePair (u : X 4 → ι → ℝ) (t : ℝ) := (ydata u t).realState

/-! ### Bundling bounds -/

theorem field_pack {x : ℋ (X 3 → P)} :
    TDom s x r ↔ ∃ v : ℋ (Fld 3 s P), ordinary.Dom v r ∧ Ev (v.val = x) := by
  constructor
  · intro h
    have he := h.tHas.mono (fun h => Fld.val_bundle h)
    exact ⟨_, .of_norm (h.tNorm.congr (he.mono fun e => congrArg (hnorm s) e.symm)), he⟩
  · rintro ⟨v, hv, he⟩
    exact RDom.congr (show TDom s v.val r from ⟨Ev.all v.has, hv.norm⟩) he

theorem state_pack {x : ℋ (State ι)} :
    ordinary.Control (Y ι) s x r ↔
    ∃ v : ℋ ((Y ι).Space s), ordinary.Dom v r ∧ Ev (v.val = x) := by
  constructor
  · intro h
    have he := h.has.mono (fun h => h.pack_val)
    exact ⟨_, .of_norm (h.dom.congr (he.mono fun e => congrArg ((Y ι).norm s) e.symm)), he⟩
  · rintro ⟨v, hv, he⟩
    exact Gauge.Control.congr (show ordinary.Control (Y ι) s v.val r from
      ⟨Ev.all v.property, hv.norm⟩) he

theorem DataBd.control {i : ℕ} {y : ℋ (YData (ι → ℝ))}
    (h : DataBd i y r) (hi : 1 ≤ i) :
    ordinary.Control (Y ι) i y.realState r := by
  unfold DataBd at h
  rw [Nat.cast_sub hi, Nat.cast_one, field_pack, field_pack] at h
  obtain ⟨⟨v, hv, e⟩, w, hw, e'⟩ := h
  refine state_pack.mpr ⟨_, (hv.prodMk hw).clm Y.ofPhys, ?_⟩
  evt [e, e']
  rw [Y.val_ofPhys, e, e']

structure Path (I : Set ℝ) (v : ℋ (ℝ → State ι)) (r : ℋ ℝ) (s : ℝ) : Prop where
  cont : Ev ((Y ι).ContOn s v I)
  control (t : ℋ ℝ) : Ev (t ∈ I) → ordinary.Control (Y ι) s (v t) r

theorem phys_tr {u : X 4 → ι → ℝ} {t : ℝ}
    (h : YHas 300 (ydata u t)) : (tracePair u t).phys = ydata u t :=
  YData.phys_realState h.1 (by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by decide : 1 ≤ 300)]
    exact h.2) (by norm_num)

theorem Path.tracked {i : ℕ} {u : ℋ (X 4 → ι → ℝ)}
    (h : Path I (tracePair u) r i) (hi : 300 ≤ i)
    (hp : Ev (YPath 300 I (ydata u))) : Tracked I u r i where
  path := by
    evt [h.cont, hp] with hc hp
    exact ((State.path_fields hc (by omega)).mapVal Complex.reCLM).congr
      (fun _ ht => (phys_tr (hp.has _ ht)).symm)
  sliceBd t ht := by
    obtain ⟨v, hv, he⟩ := state_pack.mp (h.control t ht)
    have hi' : (2.5 : ℝ) < i := (by norm_num : (2.5 : ℝ) < 300).trans_le (by exact_mod_cast hi)
    have hy := hv.clm (Y.toPhys hi')
    have hy' : Ev (v.val.phys = ydata u t) := by
      evt [he, hp, ht]
      rw [he, phys_tr (hp.has _ ht)]
    unfold DataBd
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, field_pack, field_pack]
    exact ⟨⟨_, hy.clm (.fst ..), hy'.mono fun e => congrArg Prod.fst e⟩,
      ⟨_, hy.clm (.snd ..), hy'.mono fun e => congrArg Prod.snd e⟩⟩

theorem field_pair {D : Set (X 3)} {t : ℝ} {f g : X 3 → ι → ℝ} (hf : Has s f) (hg : Has t g)
    (he : EqOn f g D) (i) :
    EqIn (fcr (fun y => f y i) - fcr (fun y => g y i)) 0 D :=
  (eqIn_sub_zero (slow_fc _) (slow_fc _)).mpr
    ((eqIn_fcr_pi_iff hf.per hf.cont hg.per hg.cont).mpr (he.mono interior_subset) i)

theorem Trimmed.core {D : Set (X 3)} {i : ℕ} {x : ℋ (YData (ι → ℝ))}
    (h : Trimmed D i x r) (hi : 1 ≤ i) (hx : DataBd 300 x r) :
    Core D i x.realState r := by
  obtain ⟨y, hy, he⟩ := h
  refine ⟨_, ?_, hy.control hi⟩
  evt [hx.has, hy.has, he] with hx hy he
  exact ⟨field_pair hx.1 hy.1 he.1, field_pair hx.2 hy.2 he.2⟩

/-! ### The remainder -/

-- Poly growth in particular gives uniform Lipschitz on bounded sets.

theorem poly_dom {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : GPoly f) {y z : ℋ E} (hy : ordinary.Dom y 1) (hz : ordinary.Dom z r)
    (hr : ordinary.Dom r 1) : ordinary.Dom (f (y+z) - f y) r := by
  obtain ⟨X, hx⟩ := hy.add (hz.trans hr)
  obtain ⟨Y, hy⟩ := hy
  obtain ⟨d, hd⟩ := hf.jet 1
  have h : ∀ w ∈ Metric.closedBall (0 : E) (max X Y),
      ‖fderiv ℝ f w‖ ≤ (d + max X Y)^d := by
    intro w hw
    rw [← norm_iteratedFDeriv_one]
    exact (hd w).trans (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mem_closedBall_zero_iff.mp hw)) _)
  apply (hz.norm.const_mul ((d + max X Y)^d)).mono_left
  evt [hx, hy]
  rw [abs_one, mul_one] at hx hy
  have h' := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hf.smooth.differentiable (by simp) _) h (convex_closedBall ..)
    (mem_closedBall_zero_iff.mpr (le_max_of_le_right hy))
    (mem_closedBall_zero_iff.mpr (le_max_of_le_left hx))
  rw [add_sub_cancel_left] at h'
  exact h'.trans (le_abs_self _)

theorem fcrPi_zero : fcrPi (0 : X 3 → ι → ℝ) = 0 :=
  congrArg (fun y => y.val)
    (map_zero (fcrPiCLM (s := 0) (d := 3) (ι := ι)))

-- Any fixed para scheme (we need no spatial locality here).

abbrev c : ConeCover 3 := grid ∅ 0
abbrev m : Mode := .para c 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem rest_zero {v : X 3 → P} (hv : ∀ x, Q.rhs (v x) 0 = 0) :
    Q.rest c 0 v 0 = 0 := by
  have hs : (0 : State ι).phys.slots = 0 := congrArg (fun z => z.val) <|
    map_zero <| Y.slots (ι := ι) (s := 4) (by norm_num) le_rfl
  have ha : Q.act v 0 = 0 := funext fun x => by
    unfold QSym.act
    rw [hs]
    exact hv x
  rw [QSym.rest, ha, fcrPi_zero, HScale.re_of_bar ((Y ι).bar_zero), Mode.acc_zero, sub_zero]

/-- Weighted remainder bound: compare to the neutral configuration,
using polynomial growth for `restMap`. Taking `t = l+1` is key. -/
theorem Centered.rest [FiniteDimensional ℝ P] {l s' h t : ℝ}
    (hQ : Q.Nice) (gain : QSym.Gain h l s' l) (ht : t-1 ≤ l)
    {e : ℋ (X 3 → P)} (he : Centered Q h e r)
    {x : ℋ (State ι)} (hx : ordinary.Control (Y ι) l x r) (hr : ordinary.Dom r 1) :
    ordinary.Control (Y ι) t (0, Q.rest c 0 e x) r := by
  obtain ⟨v, hv, hd, h0⟩ := he
  obtain ⟨V, hV, hVv⟩ := field_pack.mp hv
  obtain ⟨D, hD, hDd⟩ := field_pack.mp hd
  obtain ⟨X, hX, hXx⟩ := state_pack.mp hx
  let f := Q.restMap c 0 h l l
  let p : ℋ (QSym.Input ι P h l) := (V, 0)
  let w : ℋ (QSym.Input ι P h l) := (D, X)
  have hf : GPoly f := fun K _ => hQ.poly_restMap gain K
    (fun _ => (K.const_bd _).modt) (K.const_bd _).modt
  have hp : ordinary.Dom p 1 := hV.prodMk .zero
  have hw : ordinary.Dom w r := hD.prodMk hX
  have hb := poly_dom hf hp hw hr
  refine state_pack.mpr ⟨_, hb.clm ((Y.inVel ht).restrictScalars ℝ), ?_⟩
  evt [hVv, hDd, hXx, h0]
  refine Prod.ext rfl ?_
  change (f (p+w)).val - (f p).val = Q.rest c 0 e x
  rw [hQ.val_restMap _ _ gain, hQ.val_restMap _ _ gain]
  change Q.rest _ _ (V.val + D.val) (0 + X.val) - Q.rest _ _ V.val 0 = _
  rw [hVv, hDd, hXx, zero_add, add_sub_cancel, rest_zero h0, sub_zero]

abbrev lin (Q : QSym ι P) (e : X 4 → P) (u : X 4 → ι → ℝ) :=
  (Q.rebase e).linear u

abbrev forcing (Q : QSym ι P) (e : X 4 → P) (u : X 4 → ι → ℝ)
    (t : ℝ) : State ι :=
  (0, Q.rest c 0 (slice e t) (tracePair u t))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem solves {e : X 4 → P} {u : X 4 → ι → ℝ} (hab : a < b)
    (h : QSol 300 (Icc a b) (Q.rebase e) 0 u) :
    (lin Q e u).Solves m (Icc a b) (tracePair u) (forcing Q e u) := by
  let f := (Q.rebase e).acc u
  have h' := LinearEq.solves_real_of_classical (A := 0) (f := f) hab
    continuousOn_const (fun _ _ _ _ => rfl) h.smooth (fun t ht => (h.path.has t ht).1.per)
    (fun x hx => by rw [Pi.zero_apply, Coeff.zero_acc, zero_add, h.eqn x hx,
                          Pi.zero_apply, add_zero])
  apply HScale.Prim.congr h' ordConnected_Icc (fun _ _ => rfl)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let x := tracePair u t
  have hs (z) : x.phys.slots z = slots u (pd 0 u) (X.cons t z) := by
    rw [phys_tr (h.path.has t ht)]
    exact slot_slice (h.smooth _ (by simpa [slab]))
  have ha : Q.act (slice e t) x = slice f t :=
    funext fun z => by rw [QSym.act, hs]; exact (Q.rebase e).rhs_slots ..
  have hl : Q.lin (slice e t) x = slice (lin Q e u) t :=
    funext fun z => by rw [QSym.lin, hs]; rfl
  apply Prod.ext
  · change x.2 + 0 = x.2 + fcrPi 0
    rw [fcrPi_zero]
  · have xr : (Y ι).re x = x := HScale.re_of_bar (YData.bar_realState _)
    change m.acc _ x + Q.rest c 0 (slice e t) x = Mode.raw.acc 0 x + fcrPi (slice f t)
    rw [Mode.zero_acc, QSym.rest, ha, hl, xr, zero_add, add_sub_cancel]

/-! ### Duhamel and propagation -/

section
variable {l : ℋ (LinearEq ι)} {L : LinearEq ι}
  (h : Limit (Icc a b) l L) (hab : a < b)
include h hab

theorem Limit.low : ∃ M, Ev (l.Low (Icc a b) M) :=
  h.jets.low_event (by decide) hab (h.left.mono fun h => ⟨h.reg, h.per, h.good⟩)
    h.right.good

theorem Limit.valid (s : ℝ) : Ev (l.Valid m (Icc a b) s) := by
  obtain ⟨_, hM⟩ := h.low hab
  exact hM.mono fun h => (h.bounds_para ordConnected_Icc isCompact_Icc c 0 s).valid

theorem Limit.op (s : ℝ) :
    ∃ C, Ev (∀ t ∈ Icc a b, ∀ r ∈ Icc a b, (Y ι).Op s (Y ι) s (l.U m t r) C) := by
  obtain ⟨M, hM⟩ := h.low hab
  obtain ⟨n, C, hC, hU⟩ := LinearEq.op_U_para ι s
  let K := C * m.cost n ^ n * M ^ 100
  refine ⟨K * Real.exp (K * (b-a)), ?_⟩
  evt [hM]
  intro t ht r hr
  have ho := hU (c := c) (b := 0) ordConnected_Icc isCompact_Icc hM ht hr
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ho.nonneg (Real.exp_pos _)
  have htr : |t-r| ≤ b-a :=
    abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_sub ht.1 hr.2, sub_le_sub ht.2 hr.1⟩
  exact ho.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left htr hK)) hK)

theorem Limit.push [DecidableEq ι] (s : ℝ) (hL : HF.Ready L univ) :
    Push L s a b (l.U m b a) where
  bounded := by
    obtain ⟨_, hC⟩ := h.op hab s
    exact ⟨_, hC.mono fun hc => hc b (right_mem_Icc.mpr hab.le) a (left_mem_Icc.mpr hab.le)⟩
  hf := by
    intro x hx
    have hcv : HF.Approx l a b L a b := by
      refine HF.Approx.of_cv cv_const cv_const (fun y z hyz hy => ?_)
      rw [uIcc_of_le hab.le] at hy
      exact h.jets y hy z (Cv.mem_closed hyz
        (isClosed_Icc.preimage (continuous_apply _)) hy) hyz
    obtain ⟨M, hM⟩ := h.low hab
    refine HF.evolve (M := M) (N := 0) (m := m) (hL.mono (subset_univ _)) hcv ?_
      (fun _ => .const _) (Ev.all (by intro _ he; cases he)) hx
    evt [hM]
    rw [uIcc_of_le hab.le]
    exact hM.bounds_para ordConnected_Icc isCompact_Icc c 0 s

theorem Limit.free {x : ℋ (State ι)} (hx : ordinary.Control (Y ι) s x r) :
    Path (Icc a b) (fun t => l.U m t a x) r s where
  cont := by
    evt [h.valid hab s, hx.has] with hv hx
    exact hv.cont_U (left_mem_Icc.mpr hab.le) hx
  control t ht := by
    obtain ⟨C, hC⟩ := h.op hab s
    refine .of_bd ?_ (hx.dom.const_mul C)
    evt [hC, ht, hx.bd] with hC ht hx
    exact (hC t ht a (left_mem_Icc.mpr hab.le)).bd hx

variable {q : ℝ} {x f : ℋ (ℝ → State ι)}
  (hc : Ev ((Y ι).ContOn s x (Icc a b)))
  (he : Ev (l.Solves m (Icc a b) x f))
  (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc a b) → ordinary.Control (Y ι) q (f t) r)
include hc he hf

theorem Limit.mass :
    ∃ R : ℋ ℝ, ordinary.Dom R r ∧ Ev ((Y ι).Mass q f (volume.restrict (Icc a b)) R) := by
  obtain ⟨_, hR, hb⟩ := uniform hf
  refine ⟨_, hR.const_mul |b-a|, ?_⟩
  evt [hc, he, h.valid hab s, hb] with hc he hv hb
  have hm : (Y ι).Mble q f (volume.restrict (Icc a b)) := by
    refine ⟨(ae_restrict_mem measurableSet_Icc).mono (fun t ht => (hb t ht).has), fun k => ?_⟩
    have hg := ((hv.cont_gen hc).mble (μ := volume) measurableSet_Icc).meas k
    have ht := (he k a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le)).1
    rw [intervalIntegrable_iff', uIcc_of_le hab.le] at ht
    refine (ht.aemeasurable.sub hg).congr (.of_forall fun t => ?_)
    rw [Pi.sub_apply, HScale.read_add, Pi.add_apply, add_sub_cancel_left]
  rw [← uIcc_of_le hab.le] at hm hb ⊢
  exact hm.mass_const ((ae_restrict_mem measurableSet_uIcc).mono fun t ht =>
    (hb t ht).norm_le)

/-- Duhamel, with the Duhamel term at the high level. -/
theorem Limit.variation (hs : s ≤ q) :
    Path (Icc a b) (fun t => x t - l.U m t a (x a)) r q := by
  obtain ⟨R, hR, hm⟩ := h.mass hab hc he hf
  have ha := left_mem_Icc.mpr hab.le
  have hid : Ev (∀ t ∈ Icc a b, x t - l.U m t a (x a) = l.run m a 0 f t) := by
    evt [h.valid hab s, hc, he, hm] with hv hc he hm
    obtain ⟨_, ho⟩ := hv.op_U
    intro t ht
    rw [hv.duhamel hc he (hm.lower hs).intble ha ht]
    unfold LinearEq.run
    rw [add_sub_cancel_left, (ho t ht a ha).zero, zero_add]
  constructor
  · evt [hid, h.valid hab q, hm] with hid hv hm
    exact (hv.cont_run ha ((Y ι).has_zero q) hm.intble).congr (fun t => hid t)
  · intro t ht
    obtain ⟨C, hC⟩ := h.op hab q
    refine .of_bd ?_ (hR.const_mul C)
    evt [hid, h.valid hab q, hm, hC, ht] with hid hv hm hC ht
    have hsub := hv.interval.uIcc_subset ha ht
    rw [hid t ht]
    simpa only [zero_add] using hv.bd_run ha ht (fun p hp => hC t ht p (hsub hp))
      ((Y ι).bd_zero q) (hm.subset hsub)

end

theorem Path.reassemble {x y : ℋ (ℝ → State ι)}
    (hd : Path I (fun t => x t - y t) r s)
    (hy : Path I y r s) : Path I x r s where
  cont := by
    evt [hd.cont, hy.cont] with hd hy
    exact (hd.add hy).congr (fun _ _ => (sub_add_cancel ..).symm)
  control t ht :=
    ((hd.control t ht).add (hy.control t ht)).congr (Ev.all (sub_add_cancel ..))

/-! ### Put together -/

variable [DecidableEq ι] [FiniteDimensional ℝ P]
  {J : ℕ} {L : LinearEq ι} {D : Set (X 3)} {σ : ℋ (ℕ → ℝ)}
  {e : ℋ (ℕ → X 4 → P)} {u : ℋ (ℕ → X 4 → ι → ℝ)}
  (h : Chain J Q L a b D σ e u)
include h

theorem Chain.level (i : ℕ) (hi : 300 ≤ i) (hJ : i ≤ J) :
    ∀ j : ℋ ℕ, Path (Icc a b) (tracePair (u j)) (σ j) i := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro j
    exact ⟨(h.solves j).mono fun h => h.path.realState (by decide),
      fun t ht => (h.low j t ht).control (by decide)⟩
  | succ i hi ih =>
    replace ih := ih (by omega)
    have fromHere := h.decay i hi (by omega)
    have toNext := h.decay (i+1) (by omega) hJ
    have hab := fromHere.lt
    have hb := right_mem_Icc.mpr hab.le
    let q : ℝ := (i+1 : ℕ)
    have hiq : (i : ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_succ i)
    have hg : QSym.Gain (J-1 : ℕ) i (i-2) i := by
      have hg : (300 : ℝ) ≤ i := by exact_mod_cast hi
      have hj : (i : ℝ) ≤ ↑(J-1 : ℕ) := Nat.cast_le.mpr (by omega)
      exact ⟨⟨by linarith only [hg], by linarith only [hj], le_rfl⟩, hj, by linarith only [hg]⟩
    let l : ℋ (ℕ → LinearEq ι) := fun j => lin Q (e j) (u j)
    let x : ℋ (ℕ → ℝ → State ι) := fun j => tracePair (u j)
    have seam (j : ℋ ℕ) : Ev (x j a = x (j+1) b) :=
      (h.seam j).mono (fun h => congrArg YData.realState h)
    -- Duhamel puts the whole block, modulo the free transfer, at the next level.
    have var (j : ℋ ℕ) :
        Path (Icc a b) (fun t => x j t - (l j).U m t a (x j a)) (σ j) q := by
      refine (h.lim j).variation hab (ih j).cont
        ((h.solves j).mono fun h => Persistence.solves hab h) ?_ hiq
      have hr : ordinary.Dom (σ j) 1 := by
        refine .of_le ?_
        evt [h.weight.size] with hs
        rw [Real.norm_of_nonneg (hs j).1, abs_one]
        exact (hs j).2
      intro t ht
      exact (h.center j t ht).rest h.nice hg (by simp [q]) ((ih j).control t ht) hr
    -- Now upgrade at seams.
    have at_end : ∀ j : ℋ ℕ, ordinary.Control (Y ι) q (x j b) (σ j) := by
      refine upgrade (T := fun j => (l j).U m b a) (x := fun j => x j b)
        hiq fromHere toNext h.weight
        (fun j => (h.lim j).push hab _ fromHere.ready)
        (fun j => (h.lim j).push hab _ toNext.ready)
        (fun j => (ih j).control b (Ev.all hb)) ?_
        (fun j => Core.lower ((h.loc j).core (by omega) (h.low _ _ (Ev.all hb)))
          (Nat.cast_le.mpr hJ))
      intro j
      apply ((var j).control b (Ev.all hb)).congr
      evt [seam j] with he
      rw [he]
    intro j
    refine (var j).reassemble ((h.lim j).free hab ?_)
    exact ((at_end (j+1)).mono (h.weight.next j)).congr ((seam j).mono Eq.symm)

/-- Gain all the way through J. -/
public theorem Chain.tracked (hJ : 300 ≤ J) (j : ℋ ℕ) :
    Tracked (Icc a b) (u j) (σ j) J :=
  (h.level J hJ le_rfl j).tracked hJ ((h.solves j).mono fun h => h.path)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Persistence
