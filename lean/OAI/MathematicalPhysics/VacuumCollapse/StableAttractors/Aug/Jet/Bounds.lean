module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement

/-!
# Bounds for linear matching

Part of implementation of Seam and TangencyAPI.

For a moderate linearized solution with negligible snapshot we want
to follow the same scheme as the nonlinear exact seam proof; we need
polynomial bounds to pass negligibility up this chain. Here we give
general jet rules, and in particular work out the bounds for the
tangent to alignment and cusp subtraction.

A convenient way to handle moderate jets at scale K with the symbol
calculus is to test for zero-cost symbol bounds at all scales L
making K subpower. This also handles negligible jets: we test for
such symbol bounds with some fixed K-negligible amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Source.Config

open Set Cyl ER Gauge
open scoped Accelerate FastAdditive
open JointModel

/-! ## Moderate and negligible jets -/

inductive Mode | modt | neg
open Mode

variable {E F H ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Axes E ι]
  {K L : Scale} {μ : Mode} {n : ℕ} {x : ℋ E} {f g : ℋ (E → F)}

def Goal (K : Scale) : Mode → ℋ ℝ → Prop
  | modt => K.Modt
  | neg => K.Negl

/-- Moderate (`JM`) or negligible (`JN`) n-jet: boosted test. -/
def J (K : Scale) (μ : Mode) (n : ℕ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  ∃ s, Goal K μ s ∧ ∀ L : Scale, L.Bd 0 K.val → L.g.Sym n f x 1 s

open Filter Topology

/-- Moderate cost of drift, i.e. all derivatives, excluding value. -/
def D (K : Scale) (n : ℕ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  ∀ L : Scale, L.Bd 0 K.val → L.g.Drift n f x 1 1

abbrev JM (K : Scale) := @J E F ι _ _ _ _ _ K modt
abbrev JN (K : Scale) := @J E F ι _ _ _ _ _ K neg

namespace J

lemma mods (hf : ∀ L : Scale, L.Bd 0 K.val → L.g.Sym n f x 1 1) : JM K n f x :=
  ⟨_, (K.const_bd 1).modt, hf⟩

lemma zero : J K μ n (fun _ => (0 : F)) x := by
  refine ⟨0, ?_, fun _ _ => .const (.of_le (.all (by intro; simp)))⟩
  cases μ
  · exact Scale.Negl.zero.modt
  · exact Scale.Negl.zero

lemma sym (hf : J K μ n f x) (hL : L.Bd 0 K.val) : L.g.Sym n f x 1 1 := by
  obtain ⟨s, hs, hf⟩ := hf
  have hm : K.Modt s := by
    cases μ
    · exact hs
    · exact Scale.Negl.modt hs
  exact (hf L hL).mono (Scale.Bd.zero_iff.mp (hm.boost hL))

lemma drift (hf : J K μ n f x) : D K n f x :=
  fun _ h => (sym hf h).drift

lemma lower (hf : J K μ n f x) {m} (hm : m ≤ n) : J K μ m f x := by
  obtain ⟨s, hs, hf⟩ := hf
  exact ⟨_, hs, fun _ h => (hf _ h).lower (Nat.cast_le.mpr hm)⟩

lemma congr (hf : J K μ n f x) (he : Ev (g =ᶠ[𝓝 x] f)) : J K μ n g x := by
  obtain ⟨s, hs, hf⟩ := hf
  exact ⟨_, hs, fun _ h => (hf _ h).congr he⟩

lemma move (hf : J K μ n f x) {y : ℋ E} (he : Ev (y = x)) : J K μ n f y := by
  obtain ⟨s, hs, hf⟩ := hf
  refine ⟨_, hs, fun L h => ⟨fun i hi => ?_, fun w hw _ => ?_⟩⟩
  · evt [he, (hf L h).uc i hi] with he hr
    rwa [he]
  · exact ((hf L h).bound w hw).congr (he.mono fun e => congrArg _ e.symm)

lemma pd' (hf : J K μ n f x) (i : ι) {m} (hm : m+1 ≤ n) : J K μ m (pd i f) x := by
  obtain ⟨s, hs, hf⟩ := hf
  exact ⟨_, hs, fun _ h => by simpa using (hf _ h).pd i (l := m) (by exact_mod_cast hm)⟩

lemma clm (hf : J K μ n f x) (T : F →L[ℝ] H) : J K μ n (fun y => T (f y)) x := by
  obtain ⟨s, hs, hf⟩ := hf
  exact ⟨_, hs, fun _ h => (hf _ h).clm T⟩

lemma common {s t} (hs : Goal K μ s) (ht : Goal K μ t) :
    ∃ v, Goal K μ v ∧ (∀ G : Gauge, G.Dom s v) ∧ ∀ G : Gauge, G.Dom t v := by
  refine ⟨‖s‖ + ‖t‖, ?_, fun _ => ?_, fun _ => ?_⟩
  · cases μ
    · exact (Scale.Modt.norm hs).add (Scale.Modt.norm ht)
    · exact (Scale.Negl.norm hs).add (Scale.Negl.norm ht)
  · exact .of_le (.all ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)))
  · exact .of_le (.all ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _)))

lemma prod (hf : J K μ n f x) {u : ℋ (E → H)} (hu : J K μ n u x) :
    J K μ n (fun y => (f y, u y)) x := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hu⟩ := hu
  obtain ⟨_, hv, a, b⟩ := common hs ht
  exact ⟨_, hv, fun _ h => ((hf _ h).mono (a _)).prodMk ((hu _ h).mono (b _))⟩

lemma add (hf : J K μ n f x) (hg : J K μ n g x) : J K μ n (fun y => f y + g y) x :=
  (hf.prod hg).clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

lemma sub (hf : J K μ n f x) (hg : J K μ n g x) : J K μ n (fun y => f y - g y) x :=
  (hf.prod hg).clm (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

lemma eval (hf : J K μ n f x) {u : ℋ (E → F →L[ℝ] H)} (hu : JM K n u x) :
    J K μ n (fun y => u y (f y)) x := by
  obtain ⟨s, hs, hf⟩ := hf
  exact ⟨_, hs, fun _ h => by simpa using (hu.sym h).eval (hf _ h)⟩

lemma reg (hf : J K μ n f x) : Ev (CAt n f x) := by
  obtain ⟨L, hL, _⟩ := K.exists_bigger_negl (E := ℝ) (fun _ : Unit => (0 : ℋ ℝ))
    (fun _ => Scale.Negl.zero)
  exact (hf.sym hL).uc n le_rfl

lemma of_sym (hf : Ev (CAt n f x)) {s : ℋ ℝ} (hs : Goal K μ s)
    (h : ∀ L : Scale, L.Bd 0 K.val →
      ∀ w : List ι, w.length ≤ n → L.g.Dom (pds w f x) s) :
    J K μ n f x :=
  ⟨_, hs, fun _ hL => .of_one_cost (fun _ hi => hf.mono fun a => a.lower hi)
    (fun w hw _ => h _ hL w (Nat.cast_le.mp hw))⟩

lemma of_mod (hf : Ev (CAt n f x))
    (h : ∀ w : List ι, w.length ≤ n → K.Modt (pds w f x)) : JM K n f x :=
  of_sym hf (s := 1) (K.const_bd _).modt fun _ hL _ hw =>
    Scale.Bd.zero_iff.mp ((h _ hw).boost hL)

lemma of_neg [Fintype ι] (hf : Ev (CAt n f x)) (hn : K.Negl (tape n f x)) : JN K n f x :=
  of_sym hf (s := ‖tape n f x‖) hn.norm fun _ _ w hw =>
    .of_le (.all ((norm_le_pi_norm (tape n f x) ⟨w, hw⟩).trans (le_abs_self _)))

lemma mod (hf : J K μ n f x) (w : List ι) (hw : w.length ≤ n) :
    K.Modt (pds w f x) := by
  refine Scale.modt_iff.mpr fun L hL => Scale.Bd.zero_iff.mpr ?_
  exact (hf.sym hL).bound_one w (Nat.cast_le.mpr hw)

lemma small (hf : JN K n f x) (w : List ι) (hw : w.length ≤ n) :
    K.Negl (pds w f x) := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨L, hL, h⟩ := K.exists_bigger_negl (E := ℝ) (fun _ : Unit => s) (fun _ => hs)
  refine Scale.Negl.of_boost hL (Scale.of_dom_bd ?_ (h () (-1))) (by norm_num)
  exact (hf L hL).bound_one w (Nat.cast_le.mpr hw)

lemma val (hf : JN K n f x) : K.Negl (f x) := hf.small [] (by simp)

lemma ntape [Fintype ι] (hf : JN K n f x) : K.Negl (tape n f x) :=
  Scale.Negl.of_pi fun w => hf.small _ w.2

lemma tiny [Fintype ι] (hf : Ev (CAt 0 f x)) (h : K.Negl (f x)) : JN K 0 f x := by
  refine of_neg (by simpa) (Scale.Negl.of_pi ?_)
  rintro ⟨(_|_), hw⟩
  · exact h
  · simp at hw

lemma nfirst [Fintype ι] (hf : Ev (CAt 1 f x)) (h : K.Negl (f x))
    (hd : ∀ i : ι, K.Negl (pd i f x)) : JN K 1 f x := by
  refine of_neg (by simpa) (Scale.Negl.of_pi ?_)
  rintro ⟨(_|⟨i, _|w⟩), hw⟩
  · exact h
  · exact hd i
  · simp at hw

lemma flat [Fintype ι] (hf : Ev (JEq x n f 0)) : JN K n f x :=
  of_neg (hf.mono fun a => a.left) (Scale.Negl.zero.congr (hf.mono fun a =>
    ((a.tape le_rfl).trans tape_zero).symm))

end J

namespace D

lemma prod (hf : D K n f x) {u : ℋ (E → H)} (hu : D K n u x) :
    D K n (fun y => (f y, u y)) x :=
  fun _ h => (hf _ h).prodMk (hu _ h)

lemma id : D K n (fun y => y) x := fun _ _ => .id

lemma const (a : ℋ F) : D K n (fun _ => a) x := fun _ _ => .const _

lemma lower (hf : D K n f x) {m} (hm : m ≤ n) : D K m f x :=
  fun _ h => (hf _ h).lower (Nat.cast_le.mpr hm)

lemma clm (hf : D K n f x) (T : F →L[ℝ] H) : D K n (fun y => T (f y)) x :=
  fun _ h => (hf _ h).clm T

lemma comp [Axes F κ] [Fintype κ] (hf : D K n f x) {u : ℋ (F → H)}
    (hu : D K n u (f x)) : D K n (fun y => u (f y)) x :=
  fun _ h => (hu _ h).comp (hf _ h).fits_one

lemma chain [Axes F κ] [Fintype κ] (hf : D K n f x) {u : ℋ (F → H)}
    (hu : J K μ n u (f x)) : J K μ n (fun y => u (f y)) x := by
  obtain ⟨s, hs, hu⟩ := hu
  exact ⟨_, hs, fun _ h => (hu _ h).comp (hf _ h).fits_one⟩

end D

lemma D.fd [Fintype ι] (h : D K n f x) {m : ℕ} (hm : m+1 ≤ n) :
    JM K m (fderiv ℝ f) x :=
  J.mods fun _ hL => (h _ hL).fderiv_one (by exact_mod_cast hm)

lemma dcons {a : ℋ (E → ℝ)} {b : ℋ (E → X 3)}
    (ha : D K n a x) (hb : D K n b x) : D K n (fun y => X.cons (a y) (b y)) x :=
  (ha.prod hb).clm (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap

lemma boost {F : Type} [NormedAddCommGroup F] {y : ℋ F} (h : ordinary.Dom y 1) :
    K.Modt y := (Scale.Bd.zero_iff.mpr h.of_ordinary).modt

/-! ## Polynomial background: observation -/

open Source (Config Slots Pose)

variable {c : Config} {s : Stage} {p : ℋ (Play c)} {t : ℋ ℝ} {z : ℋ (X 4)}

/-- Polynomial background. -/
abbrev Back (K : Scale) (s : Stage) (p : ℋ (Play c)) := PolyBase K s p

namespace Back

variable (b : Back K s p)
include b

lemma front : Ev p.Valid := by
  evt [b.stage] with e
  rw [e]
  exact b.valid

lemma focus_metric :
    ∃ g, Cv (p.G (X.cons t focus)) g ∧ Temporal (unpack g) :=
  b.metric _ (.all (b.valid.ray _))

variable [c.Ready]

lemma jc (z : ℋ (X 4)) : JM K (c.W+1) (C p.L p.profile) (A p z) := by
  exact J.mods fun _ h => b.joint_cusp h z (by budget c []) (.inl (by budget c []))

lemma base (I : ℋ (Set ℝ)) : Ev (Base p I (mid c)) := by
  evt [b.candidate, b.front, b.feed] with hc hs hf
  exact Base.mono ⟨hs, hf, hc.solves.sol.ok, hc.solves.reg, c.W_mid, le_rfl⟩ (subset_univ _)

omit b in
lemma wle (c : Config) [c.Ready] : ↑c.W + 1 ≤ (watch c : ℕ∞) := by
  budget c []

lemma slot (t : ℋ ℝ) : JM K (c.W+1) p.slots t :=
  J.mods fun _ h => (b.slots_sym h t).lower (by simpa using wle c)

lemma field (hz : Ev (z ∈ p.domain)) : JM K (c.W+1) p.g z :=
  J.mods fun _ h => (b.g_sym h hz).lower (by simpa using wle c)

lemma chart (z : ℋ (X 4)) : D K c.W p.phi z :=
  fun _ h => (b.phi_drift h z).lower (le_self_add.trans (wle c))

lemma inverse (z : ℋ (X 4)) : D K c.W p.psi z :=
  fun _ h => (b.psi_drift h z).lower (le_self_add.trans (wle c))

end Back

lemma dtime (z : ℋ (X 4)) : D K n (fun y => y 0) z := (D.id (x := z)).clm (.proj 0)

lemma dfocus (z : ℋ (X 4)) : D K n (fun y => X.cons (y 0) focus) z :=
  dcons (dtime _) (D.const _)

def part (x : Run c ℝ) (t : ℝ) : Pose c := (x.slots t).1.1
/-- Correction to the lab field to vary the aligned field. -/
def transport (p : Play c) (x : Run c ℝ) (z : X 4) :=
  fderiv ℝ p.g (p.phi z) (LP p x z)

namespace Back

variable (b : Back K s p) [c.Ready] {r : ℋ (Run c ℝ)}
include b

omit [c.Ready] in
lemma focused : Ev (X.cons t focus ∈ p.D) :=
  b.front.mono fun h => h.ray _

lemma args (z : ℋ (X 4)) : D K c.W (A p) z :=
  let hg := b.field (z := p.phi (X.cons (z 0) focus))
    (b.focused.mono fun h => mem_image_of_mem _ h)
  (((dfocus z).comp ((b.chart _).comp (hg.drift.lower (by omega)))).prod
    (((dtime z).comp ((b.slot _).drift.lower (by omega))).prod (D.const p.rates))).prod D.id

omit [c.Ready] in
lemma dp : D K (c.W+1) P (p.pose (z 0), z) := by
  intro L _
  have hd : L.g.Drift (↑(c.W+1 : ℕ)) id (p.pose (z 0), z) 1 1 := .id
  obtain ⟨_, hs, hv⟩ := b.slots (z 0)
  have hb : L.g.Safe {y : Pose c | y.Valid} (p.pose (z 0)) :=
    (hs.post continuous_fst.fst.continuousAt).safe hv.eventually
  simpa using! (Source.ChartWay.fwd.single hd.snd (fun a _ => a.1)
    (hd.fst.sym hb.dom) hb).drift.add hd.snd

lemma carry (hn : n ≤ c.W) (hz : Ev (z ∈ p.D))
    (hp : J K μ n (part r) (z 0)) :
    J K μ n (transport p r) z := by
  have hpose : D K n p.pose (z 0) :=
    (((b.slot _).clm (poseL c)).lower (by omega)).drift
  have ha := ((dtime z).comp hpose).prod D.id
  have hl : J K μ n (LP p r) z :=
    (((dtime z).chain hp).prod J.zero).eval (ha.chain (b.dp.fd (by omega)))
  exact hl.eval (((b.chart z).lower hn).chain
    ((b.field (hz.mono fun h => mem_image_of_mem _ h)).drift.fd (by omega)))

lemma lg (hn : n ≤ c.W) (hz : Ev (z ∈ p.D))
    (hf : J K μ n r.g (p.phi z)) (hs : J K μ n r.slots (z 0)) :
    J K μ n (LG p r) z :=
  (((b.chart z).lower hn).chain hf).add (b.carry hn hz (hs.clm (poseL c)))

lemma lc (hn : n ≤ c.W) (hf : J K μ n (LG p r) (X.cons (z 0) focus))
    (hs : J K μ n r.slots (z 0)) :
    J K μ n (LC p 0 r) z := by
  have ha : J K μ n (LA p 0 r) z :=
    (((dfocus z).chain hf).prod (((dtime z).chain hs).prod J.zero)).prod J.zero
  refine (ha.eval (((b.args z).lower hn).chain
    ((b.jc z).drift.fd (by omega)))).add (J.zero.congr ?_)
  exact .all (Eventually.of_forall fun _ => C_zero _ _)

lemma lt (hn : n ≤ c.W) (hz : Ev (z ∈ p.D))
    (hzf : J K μ n r.g (p.phi z)) (hrf : J K μ n r.g (p.ray (z 0)))
    (hs : J K μ n r.slots (z 0)) :
    J K μ n (LT p 0 r) z :=
  (b.lg hn hz hzf hs).sub (b.lc hn (b.lg hn b.focused hrf hs) hs)

end Back

lemma J.slice {u : ℋ (X 4 → F)} (h : J K μ n u z) :
    J K μ n (u ∘ X.cons (z 0)) z.tail :=
  (dcons (D.const (z 0)) D.id).chain (h.move (.all (X.cons_tail z)))

lemma dtail (z : ℋ (X 4)) : D K n X.tail z :=
  (D.id (x := z)).clm (X.tailL 3)

lemma J.held {u : ℋ (X 4 → F)} (h : J K μ n (u ∘ X.cons t) z.tail) :
    J K μ n (hold t u) z :=
  (dtail z).chain h

namespace Back

variable (b : Back K s p) [c.Ready]
include b

/-! ## Polynomial background: wave equation -/

lemma tube (hz : Ev (z ∈ p.domain)) : Ev (z ∈ Cyl.tube 1) := by
  evt [hz, b.base univ] with hz hb
  exact hb.small ((Play.Charts.lab _).mpr ⟨hz, trivial⟩)

omit [c.Ready] in
lemma adm (hz : Ev (z ∈ p.domain)) {G : Gauge} : G.Adm (p.tensor z) :=
  ⟨b.temporal hz, (b.size hz).of_ordinary⟩

lemma data (hz : Ev (z ∈ p.domain)) : JM K n p.frozen.data z :=
  J.mods fun _ h => (b.frozen_sym h (b.tube hz)).lower le_top

lemma oper (hn : n + 2 ≤ c.W) (hz : Ev (z ∈ p.domain))
    {u : ℋ TenF} (h : JM K (n+2) u z) : JM K n (op p u) z := by
  refine J.mods fun L hL => ?_
  have h0 : L.g.Sym n (0 : Frozen).data z 1 1 := by
    rw [Frozen.data_zero]
    exact .const (.const (0 : Data ℝ))
  exact Frozen.varF_sym (Frozen.input_sym
    (((b.field hz).sym hL).lower (by exact_mod_cast Nat.le_succ_of_le hn))
    ((b.data hz).sym hL)) (b.adm hz) (Frozen.input_sym (by simpa using h.sym hL) h0)

lemma coeff (hn : n + 2 ≤ c.W) (hz : Ev (z ∈ p.domain)) :
    JM K n (p.frozen.eWave p.g) z :=
  J.mods fun _ hL => (Inp.eCoeff_twin (Frozen.input_sym (k := n)
    (((b.field hz).sym hL).lower (by exact_mod_cast Nat.le_succ_of_le hn))
    ((b.data hz).sym hL)).twin (b.adm hz) (b.adm hz)).left

/-- Propagate negligible Cauchy data to a full jet, using the wave equation. -/
lemma recover (hn : n + 2 ≤ c.W) (hz : Ev (z ∈ p.domain)) {u : ℋ TenF}
    (hu : JM K (n+2) u z)
    (hs : JN K (n+2) (u ∘ X.cons (z 0)) z.tail)
    (hv : JN K (n+1) (pd 0 u ∘ X.cons (z 0)) z.tail)
    (hf : K.Negl (tape n (op p u) z)) : JN K (n+2) u z := by
  obtain ⟨r, hr, hf⟩ := J.of_neg (b.oper hn hz hu).reg hf
  obtain ⟨s, hs, hs'⟩ := hs
  obtain ⟨v, hv, hv'⟩ := hv
  obtain ⟨_, hb, hs, hv⟩ := J.common hs hv
  obtain ⟨_, ha, hr, hb⟩ := J.common hr hb
  refine ⟨_, ha, fun L hL => ?_⟩
  refine Wave.TimeMask.linear_reach (L := 1) ?_ ?_ ((b.coeff hn hz).sym hL)
    ((hf L hL).mono (hr _)) .refl
  · refine Wave.TimeMask.start (hu.sym hL).uc
      ((hs' L hL).mono ((hs _).trans (hb _))) fun _ => ?_
    simpa only [mul_one] using! (hv' L hL).mono ((hv _).trans (hb _))
  · evt [(b.field hz).reg, b.temporal hz, hu.reg] with hg ht hu
    exact subset_closure (mem_interior_iff_mem_nhds.mpr
      (p.frozen.linF_germ hg.continuousAt ht (hu.lower (by simp))))

omit [c.Ready] in
lemma ray_in (t : ℋ ℝ) : Ev (p.ray t ∈ p.domain) :=
  b.focused.mono fun h => mem_image_of_mem _ h

/-! ## Polynomial background: ordinary bounds for motion -/

lemma setting (t : ℋ ℝ) : ordinary.Dom (tape n p.par.base.data (p.ray t)) 1 := by
  obtain ⟨_, _, h⟩ := b.panel
  exact .pi fun w => (h.base (b.tube (b.ray_in t))).bound_one w.1 le_top

lemma ray_sym (t : ℋ ℝ) : ordinary.Sym (c.arity+1 : ℕ) p.g (p.ray t) 1 1 := by
  have h := ((b.field (b.ray_in t)).lower (show c.arity+1 ≤ _ by budget c [])).reg
  exact .of_one_cost (fun _ hi => h.mono fun a => a.lower hi)
    fun w hw _ => b.ray t w ((Nat.cast_le.mp hw).trans (by budget c []))

lemma hold_sym (t : ℋ ℝ) : ordinary.Sym (c.arity+1 : ℕ) (hold t p.g) (p.ray t) 1 1 := by
  have hd : ordinary.Drift (c.arity+1 : ℕ) (X.cons t ∘ X.tail) (p.ray t) 1 1 :=
    ((Drift.const t).prodMk (Drift.id.clm (X.tailL 3))).clm
      (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap
  refine Sym.comp ?_ hd.fits_one
  convert b.ray_sym t using 1
  · exact funext fun _ => by simpa using X.cons_tail (p.ray t)

lemma jac_bound {u : ℋ TenF} (h : ordinary.Sym (c.arity+1 : ℕ) u (p.ray t) 1 1)
    (he : Ev (p.g (p.ray t) = u (p.ray t))) :
    ordinary.Dom
      (Source.velJac (tape _ p.par.base.data (p.ray t))
        (tape _ u (p.ray t)) p.rates (p.slots t) : ℋ (MotionJac c)) 1 := by
  have hm : ordinary.Dom (tape (c.arity+1) u (p.ray t)) 1 :=
    .pi fun w => h.bound_one _ (Nat.cast_le.mpr w.2)
  obtain ⟨g, hg, ht⟩ := b.focus_metric (t := t)
  obtain ⟨a, ha⟩ := (b.setting (n := c.arity+1) t).exists_cv
  obtain ⟨d, hd⟩ := hm.exists_cv
  obtain ⟨_, hr, hv, _⟩ := b.rates
  obtain ⟨_, hs, hp⟩ := b.slots t
  have he' : g = d.value := tendsto_nhds_unique (hg.congr_ev he)
    (hd.post (Tape.cAt_value (k := ⊤) d).continuousAt)
  have hc := Source.smooth_velJac (b := d) a hv (he' ▸ ht) hp
  exact (Cv.post (ha.prodMk_nhds (hd.prodMk_nhds (hr.prodMk_nhds hs))) hc.continuousAt).dom

lemma dv (t : ℋ ℝ) : ordinary.Dom (dV p t) 1 :=
  b.jac_bound (b.ray_sym t) (.all rfl)

lemma dh (t : ℋ ℝ) : ordinary.Dom (dHold p t) 1 :=
  b.jac_bound (b.hold_sym t) (.all (by
    intro; exact congrArg p.g (by simpa using (X.cons_tail (p.ray t)).symm)))

end Back

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet
