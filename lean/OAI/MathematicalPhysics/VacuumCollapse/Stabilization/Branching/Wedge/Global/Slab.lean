module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global

open scoped Names

open_stabilization_methods

/-!
# Telescope on moving dips

Linear theory on slabs of bounded length, localized to dips.
Spatial estimates, including an estimate of a one-slab increment when the forcing has a
two-scale split. Uses paradifferential propagation, and a Duhamel argument to localize
**after** integration (no need for good compatibility of extensions or of splits in time).

With `Bridge.Ready`, thereby gain regularity by telescoping (`Attempt.upgrade`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Wedge
open _root_.Set _root_.Filter Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ

open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

variable {θ : Turf}

open Branching.Micro SmoothBranching.Micro
open scoped Topology

local notation "O" => OBall Budget.base
local notation "B" => OBd Budget.base
local notation "w" => waveWt

variable {I : Type} [Fintype I]

/-! ## Spatial slice extensions and jet bookkeeping -/

def slice (D : Set (V 4)) (t : ℝ) : Set (V 3) := tx t ⁻¹' D

lemma slice_open {D : Set (V 4)} (h : IsOpen D) (t : ℝ) : IsOpen (slice D t) :=
  h.preimage (continuous_const.tx continuous_id)

lemma rep_eqOn {E : Type} {f g : V 3 → E} (hf : TPer f) (hg : TPer g)
    {D : Set (V 4)} {t : ℝ} (h : EqOn f g (slice D t)) :
    EqOn f g (replicate D t) := by
  rintro x hx
  obtain ⟨k, hk⟩ := mem_replicate.mp hx
  simpa only [hf x k, hg x k] using h hk

def tube (D : Set (V 4)) (t : ℝ) := sp ⁻¹' slice D t

private lemma roomy_tube {ε : ℝ} {D : Set (V 4)} (h : Roomy ε D) (t : ℝ) :
    Roomy ε (tube D t) := by
  have H : closure (tube D t) ⊆ (fun z => tx t (sp z)) ⁻¹' closure D :=
    closure_minimal (fun _ hx => subset_closure hx)
      (isClosed_closure.preimage (continuous_const.tx continuous_sp))
  refine ⟨(slice_open h.isOpen t).preimage continuous_sp, fun {x} hx => ?_, ?_⟩
  · simpa using h.small (H hx)
  · intro x hx v hv a ha
    change tx t (sp (x + a • v)) ∈ D
    have : ‖sp v + sp x‖ ≤ ε := by simpa [sp_add] using (norm_sp_le _).trans hv
    have H' := h.cone (H hx) (v := tx 0 (sp v))
      (by simpa [← tx_add, norm_tx] using this) ha
    simpa [sp_add, sp_smul, ← tx_smul, ← tx_add] using H'

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {k : ℕ} {A : Hy ℝ}

lemma jet_linear {f : Hy (F → G)} {x : Hy E}
    (L : E →L[ℝ] F) {g : Hy (E → F)} (hg : Ev (∀ y z, g y - g z = L y - L z))
    (h : JetAt b k A f (g x)) : JetAt b k A (fun y => f (g y)) x := by
  refine JetAt.comp_centered h ?_ (.const k)
  refine JetAt.congr (f := fun y => L y - L x) ?_
    (hg.mono fun hg => Eventually.of_forall fun _ => hg ..)
  refine (JetAt.of_hasFDerivAt (g := fun _ => L) (k := k) (.const (.const _)) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]; exact .const _
  · exact .of_forall <| Eventually.of_forall fun _ => L.hasFDerivAt.sub_const _

def txRight : V 3 →L[ℝ] V 4 where
  toFun := tx 0
  map_add' := by simp [←tx_add]
  map_smul' := by simp [←tx_smul]
  cont := continuous_const.tx continuous_id

lemma jet_slice {f : Hy (V 4 → E)} {x : Hy (V 3)} {t : Hy ℝ}
    (h : JetAt b k A f (tx t x)) : JetAt b k A (fun y => f (tx t y)) x :=
  jet_linear txRight (.of_forall (fun _ _ => by
    change tx _ _ - tx _ _ = tx 0 _ - tx 0 _
    simp only [← tx_sub, sub_self])) h

/-- External spatial jet estimate, with base budget. -/
def Jets (k : ℕ) (A : Hy ℝ) (s : Hy (Set E)) (f : Hy (E → F)) : Prop :=
  ∀ x : Hy E, Ev (x ∈ s) → JetAt .base k A f x

namespace Jets

variable {s : Hy (Set E)} {f g : Hy (E → F)}

lemma all (h : Jets k A univ f) (x : Hy E) : JetAt .base k A f x :=
  h x (.of_forall trivial)

lemma mono (h : Jets k A s f) {A' : Hy ℝ} (hA : A ≲[.base] A') : Jets k A' s f :=
  fun _ hx => (h _ hx).mono hA

lemma of_le (h : Jets k A s f) {k'} (hk : k' ≤ k) : Jets k' A s f :=
  fun _ hx => (h _ hx).of_le (.of_forall hk)

lemma subset (h : Jets k A s f) {s' : Hy (Set E)} (hs : Ev (s' ⊆ s)) : Jets k A s' f :=
  fun _ hx => h _ (filter_all _ => (¡hs) ¡hx)

lemma restrict (h : Jets k A univ f) : Jets k A s f := fun _ _ => h.all _

lemma congr (h : Jets k A s f) (ho : Ev (IsOpen s)) (he : Ev (EqOn f g s)) :
    Jets k A s g :=
  fun _ hx => (h _ hx).congr (filter_all _ => ((¡ho).eventually_mem ¡hx).mono
    (fun _ hy => ((¡he) hy).symm))

lemma zero : Jets k A s (0 : Hy (E → F)) := fun _ _ => .zero

lemma add (h : Jets k A s f) (hg : Jets k A s g) : Jets k A s (f + g) :=
  fun _ hx => (h _ hx).add (hg _ hx)

lemma sub (h : Jets k A s f) (hg : Jets k A s g) : Jets k A s (f - g) :=
  fun _ hx => (h _ hx).sub (hg _ hx)

end Jets

variable [FiniteDimensional ℝ E]

def wrap (ε : ℝ) (D : Set (V 4)) (t : ℝ) (f : V 3 → E) (x : V 3) : E :=
  dress ε 1 (tube D t) (fun z => f (sp z)) (tx 0 x)

variable [MoldStencilAPI] {ε : ℝ}

lemma wrap_per (hε : 0 < ε) {D} (h : Roomy ε D) (t : ℝ) (f : V 3 → E) :
    TPer (wrap ε D t f) :=
  ((roomy_tube h t).dress_stats hε zero_lt_one).per _ 0

lemma wrap_eq (hε : 0 < ε) {D} (h : Roomy ε D) (t : ℝ) (f : V 3 → E) :
    EqOn (wrap ε D t f) f (slice D t) := by
  intro x hx
  have hx' : tx 0 x ∈ tube D t := by simpa [tube] using hx
  simpa using! ((roomy_tube h t).dress_stats hε zero_lt_one).eqOn (fun z => f (sp z)) hx'

variable {D : Hy (Set (V 4))} {t : Hy ℝ} {f : Hy (V 3 → E)}

lemma Jets.wrap (hε : 0 < ε) (h : Ev (Roomy ε D)) (hf : Jets (k+8) A (slice D t) f) :
    Jets k A univ (Global.wrap ε D t f) := by
  intro x _
  exact jet_slice (jet_dress hε zero_lt_one (.of_forall le_rfl)
    (h.mono fun h => roomy_tube h t) fun z hz =>
      jet_linear (spCLM _) (.of_forall fun _ _ => rfl) (hf _ (hz.mono fun hz => hz.1)))

lemma Jets.wrap_tor [TorBoxAPI] (hε : 0 < ε) (h : Ev (Roomy ε D))
    (hf : Jets (k+8) A (slice D t) f) :
    Global.wrap ε D t f ≲g[.base, torGauge (sob k)] A :=
  GBound.tor_of_jetAt (h.mono fun h => wrap_per hε h _ _) (hf.wrap hε h).all

end

/-! ## Restriction and wave levels -/

abbrev Tape (I : Type) := Arr (WaveIdx 3 I)
abbrev DeckOp (I : Type) := Op (WaveIdx 3 I) (WaveIdx 3 I)

section
omit [Fintype I]

lemma bd_wave {L : Op (Λ 3) (Λ 3)} {s t C D : ℝ}
    (h₀ : Bd (vsob s) (vsob t) (componentOp (K := I) L) C)
    (h₁ : Bd (vsob (s-1)) (vsob (t-1)) (componentOp (K := I) L) D) :
    Bd (w s) (w t) (componentOp (K := Bool × I) L) (C + D) := by
  refine ⟨add_nonneg h₀.nonneg h₁.nonneg, fun {x _} hx => ?_⟩
  rw [add_mul, ← joinWave_bpr (componentOp _ x)]
  exact Ball.joinWave (h₀.ap hx.wave_bpr_false) (h₁.ap hx.wave_bpr_true)

lemma distrib {x : Tape I} {s : ℝ} (hx : Fits (w s) x) : VDistr x :=
  ⟨_, hx.wmono (vsob_le_waveWt s)⟩

variable [ParaAPI] (st : Stencil 3)

private lemma bd_extend (s : ℝ) :
    ∃ C, ∀ Ω : Set (V 3), IsOpen Ω → Bd (w s) (w s) (st.extend Ω : DeckOp I) C :=
  let ⟨_, _, h₀⟩ := st.bd_extend s
  let ⟨_, _, h₁⟩ := st.bd_extend (s-1)
  ⟨_, fun _ ho => bd_wave (h₀ I _ ho) (h₁ I _ ho)⟩

variable (I)

lemma extend_maps (s : ℝ) {Ω : Set (V 3)} (ho : IsOpen Ω) :
    Maps (w s) (w s) (st.extend Ω : DeckOp I) :=
  let ⟨_, h⟩ := bd_extend (I := I) st s
  ⟨_, h Ω ho⟩

lemma extend_ob (s : ℝ) {Ω : Hy (Set (V 3))} (ho : Ev (IsOpen Ω)) :
    B (w s) (w s) (st.extend (I := Bool × I) Ω) 1 :=
  let ⟨_, h⟩ := bd_extend (I := I) st s
  ⟨_, ho.mono (fun ho => h Ω ho), .const _⟩

variable {I} {st : Stencil 3}

lemma drop_piece {Ω : Set (V 3)} (hi : st.Inward Ω) {s : ℝ} {x : Tape I} (hx : Fits (w s) x) :
    Vanish Ω (st.extend Ω x - x) := by
  have hd := distrib (((extend_maps I st s hi.torOpen.isOpen).ap hx).sub hx)
  rw [← hi.extend_eq_zero_iff hd, map_sub, hi.extend_extend (distrib hx), sub_self]

end

open Branching.Ground SmoothBranching.Ground
abbrev Pair (I : Type) := Phase (I → ℝ)

lemma slice_rep (D) (t) : slice D t ⊆ replicate D t :=
  fun _ hx => mem_replicate.mpr ⟨0, by simpa using! hx⟩

lemma cp_sub {x y : Pair I} (hx : PhaseCP x) (hy : PhaseCP y) :
    PhaseCP (x-y) :=
  ⟨⟨hx.1.1.sub hy.1.1, hx.1.2.sub hy.1.2⟩, hx.2.1.sub hy.2.1, hx.2.2.sub hy.2.2⟩

lemma vanish_iff [PhaseAPI] {x y : Pair I} (hx : PhaseCP x) (hy : PhaseCP y)
    {D t} (hr : TorOpen (replicate D t)) :
    Vanish (replicate D t) (analyzePhase x - analyzePhase y) ↔
      EqOn x.1 y.1 (slice D t) ∧ EqOn x.2 y.2 (slice D t) := by
  rw [← map_sub, PhaseAPI.vanish (cp_sub hx hy) hr]
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_eq_zero]
  exact ⟨fun h => ⟨fun _ hz => (h _ (slice_rep _ _ hz)).1, fun _ hz => (h _ (slice_rep _ _ hz)).2⟩,
    fun h _ hz => ⟨rep_eqOn hx.1.2 hy.1.2 h.1 hz, rep_eqOn hx.2.2 hy.2.2 h.2 hz⟩⟩

abbrev Sheets (k : ℕ) (A : Hy ℝ) (s : Hy (Set (V 3))) (x : Hy (Pair I)) :=
  Jets k A s x.1 ∧ Jets k A s x.2

section
variable [PhaseAPI] [ParaAPI] [TorBoxAPI] {k : ℕ} {A : Hy ℝ} {x : Hy (Pair I)}
  {ε : ℝ} {D : Hy (Set (V 4))} {t : Hy ℝ} {st : Stencil 3}
omit [ParaAPI] in
lemma Sheets.patch [MoldStencilAPI] (hε : 0 < ε) (hr : Ev (Roomy ε D))
    (hx : Sheets (k+8) A (slice D t) x) :
    ∃ y : Hy (Pair I),
      Ev (PhaseCP y ∧ EqOn y.1 x.1 (slice D t) ∧ EqOn y.2 x.2 (slice D t)) ∧
      O (w k) (analyzePhase y) A := by
  let y : Hy (Pair I) := (wrap ε D t x.1, wrap ε D t x.2)
  have hy : y ≲g[.base, Phase.gauge k] A :=
    ((torGauge_evValid _).prod_iff (torGauge_evValid _)).mpr
      ⟨hx.1.wrap_tor hε hr, (hx.2.wrap_tor hε hr).tor_of_le (by linarith)⟩
  exact ⟨y, filter_all _ =>
    ⟨phaseCP_of_mem ¡hy.mem, wrap_eq hε ¡hr _ _, wrap_eq hε ¡hr _ _⟩, r_analyzePhase hy⟩

lemma Sheets.into [MoldStencilAPI] (hε : 0 < ε) (hr : Ev (Roomy ε D))
    (hi : Ev (st.Inward (replicate D t))) (hc : Ev (PhaseCP x))
    (hx : Sheets (k+8) A (slice D t) x) :
    O (w k) (st.extend (replicate D t) (analyzePhase x)) A := by
  obtain ⟨y, he, hy⟩ := hx.patch hε hr
  apply ((extend_ob I st k (hi.mono fun h => h.torOpen.isOpen)).ap₁ hy).congr
  filter_upwards [he, hc, hi] with _ he hc hi
  rw [← sub_eq_zero, ← map_sub]
  exact hi.extend_zero ((vanish_iff he.1 hc hi.torOpen).mpr he.2)

lemma out {s : ℝ} (hs : k + (3 : ℝ) ≤ s) (ho : Ev (IsOpen D))
    (hi : Ev (st.Inward (replicate D t))) (hc : Ev ((Phase.gauge 20).mem x))
    (hy : O (w s) (st.extend (replicate D t) (analyzePhase x)) A) :
    Sheets k A (slice D t) x := by
  let v : Hy (Tape I) := st.extend (replicate D t) (analyzePhase x)
  let y : Hy (Pair I) := synthPhase ℝ v
  have hv : Ev (Fits (w 20) v) := filter_all _ =>
    (extend_maps I st _ (¡hi).torOpen.isOpen).ap (fits_analyzePhase ¡hc)
  have hg : y ≲g[.base, Phase.gauge s] A := hy.synthPhase hv
  have he : Ev (EqOn y.1 x.1 (slice D t) ∧ EqOn y.2 x.2 (slice D t)) := by
    filter_upwards [hg.mem, hc, hi, hv] with _ hg hc hi hv
    have ha := phaseCP_of_mem hc
    have hv' : vflipConj v = v := by
      unfold v
      rw [st.flip_extend, PhaseAPI.analyze_real ha]
    rw [← vanish_iff (phaseCP_of_mem hg) ha hi.torOpen]
    unfold y
    rw [analyze_synth_real hv hv']
    exact drop_piece hi (fits_analyzePhase hc)
  obtain ⟨hf, hg⟩ := ((torGauge_evValid _).prod_iff (torGauge_evValid _)).mp hg
  have op := ho.mono fun h => slice_open h t
  exact ⟨Jets.congr (fun _ _ => hf.tor_jetAt (by linarith) _) op (ev_and.mp he).1,
    Jets.congr (fun _ _ => hg.tor_jetAt (by linarith) _) op (ev_and.mp he).2⟩

end

/-! ## Wave setup and propagation -/

structure Rig (θ : Turf) where
  s : Show θ
  M : Mold
  st : Stencil 3
  ε : ℝ
  C : ℝ
  κmax : ℝ
  level : ℝ
  cost : ℝ

abbrev LCField (I : Type) := Ground (LC I ℝ)
abbrev Field (I : Type) := Ground (I → ℝ)
abbrev UField := Ground (Ten ℝ)

namespace Rig

variable (D : Rig θ)

abbrev P := D.s.P
abbrev cfg : ParaCfg 3 := ⟨D.st, 0, true⟩

abbrev choice : WaveChoice 3 := .para D.cfg D.cfg

abbrev wave (l : LCField I) := He.wave D.choice 0 0 (lcWave l)

lemma good : D.choice.Good := rfl
lemma allows (s) : D.choice.Allows D.level s := by intro h; cases h

def flow (l : LCField I) (a b : ℝ) := wpFlow (waveQ 0) a b (D.wave l)

def source (l : LCField I) (u : Field I) : Field I := D.choice.op l u

structure OK (τ : Take θ) (l : LCField I) : Prop extends Shape D.s τ D.M D.ε D.C where
  P_pos : 0 < D.P
  κ_le : τ.rates.κ ≤ D.κmax
  fans : Fans τ D.M (waveMetric (lcWave l))
  inward_all {U} : Roomy D.ε U → ∀ t, D.st.Inward (replicate U t)
  reg : WC.WaveReg univ D.level D.cost (lcWave l)
  repeats : Function.Periodic (lcWave l) D.P

abbrev band := scales D.M
abbrev total := Icc (0:ℝ) D.M.d₀

abbrev dip (τ : Take θ) := high τ D.M

def zone (τ : Take θ) (t d : ℝ) := replicate (D.dip τ d) t

def cut (τ : Take θ) (t d : ℝ) : DeckOp I := D.st.extend (D.zone τ t d)

lemma dip_zero (τ : Take θ) : D.dip τ 0 = full τ D.M := D.M.dip_zero ..

variable {D}
namespace OK

variable {τ : Take θ} {l : LCField I} {d : ℝ} (h : D.OK τ l) {s a b : ℝ} {x : Tape I}
include h

lemma zero : (0:ℝ) ∈ D.total := ⟨le_rfl, h.dp.le⟩

lemma roomy_dip (hd : d ∈ D.total) : Roomy D.ε (D.dip τ d) := by
  rcases hd.1.eq_or_lt with rfl | h'
  · rw [dip_zero]; exact h.roomy
  · exact h.roomy_high ⟨h', hd.2⟩

lemma inward (hd : d ∈ D.total) (t) : D.st.Inward (D.zone τ t d) :=
  h.inward_all (h.roomy_dip hd) _

lemma open_zone (hd : d ∈ D.total) (t) : IsOpen (D.zone τ t d) :=
  (h.inward hd t).torOpen.isOpen

lemma zone_anti (t) : Antitone (D.zone τ t) :=
  fun _ _ hd => replicate_mono (h.anti_high hd) _

lemma zone_shift (t d : ℝ) (m : ℤ) :
    D.zone τ (t + m * D.P) d = D.zone τ t d := by
  ext
  simp only [zone, dip, mem_replicate, P, h.high_periodic]

lemma earlier (hd : d ∈ D.total) (hab : a ≤ b) : back τ d (b-a) ∈ D.total :=
  ⟨back_nonneg hd.1, (h.back_le hd.1 (by linarith)).trans hd.2⟩

lemma cut_maps [ParaAPI] (hd : d ∈ D.total) (t s : ℝ) :
    Maps (w s) (w s) (D.cut τ t d : DeckOp I) :=
  extend_maps I D.st s (h.open_zone hd _)

lemma regOn (T) : WC.WaveReg T D.level D.cost (lcWave l) :=
  h.reg.restrict (subset_univ _)

variable [WaveWPAPI] [WaveGenAPI]

lemma pair (a b : ℝ) :
    PairWP (Icc a b) (w 1) (w 0) (He.generator D.choice 0 0 (lcWave l)) := by
  simpa using (h.regOn (Icc a b)).wave_pair D.good .zero le_rfl (D.allows 1)

lemma wp (hab : a ≤ b) (s : ℝ) : ∃ C, WP (waveQ s) a b (D.wave l) C :=
  (h.regOn _).wave_wp hab D.good .zero le_rfl (D.allows s)

lemma flow_self (a : ℝ) (hx : Fits (w 0) x) : D.flow l a a x = x :=
  let ⟨_, h'⟩ := (h.pair a a).low
  h'.flow_self ⟨le_rfl, le_rfl⟩ hx

lemma flow_eq (hab : a ≤ b) (hs : 0 ≤ s) (hx : Fits (w s) x) :
    D.flow l a b x = wpFlow (waveQ s) a b (D.wave l) x :=
  let ⟨_, hl⟩ := h.wp hab 0
  let ⟨_, hh⟩ := h.wp hab s
  hh.flow_eq_of_le hl (waveWt_mono hs) hx

lemma flow_bd (hab : a ≤ b) (hs : 0 ≤ s) {C}
    (hp : WP (waveQ s) a b (D.wave l) C) :
    Bd (w s) (w s) (D.flow l a b) C :=
  hp.flow_bd.congr fun _ hx => (h.flow_eq hab hs hx).symm

lemma flow_maps (hab : a ≤ b) (hs : 0 ≤ s) :
    Maps (w s) (w s) (D.flow l a b) :=
  let ⟨_, hp⟩ := h.wp hab s; ⟨_, h.flow_bd hab hs hp⟩

lemma flow_shift (hab : a ≤ b) (n : ℤ) (hx : Fits (w 0) x) :
    D.flow l (a + n * D.P) (b + n * D.P) x = D.flow l a b x := by
  obtain ⟨_, he⟩ := (h.pair (a + n * D.P) (b + n * D.P)).low
  have hy := (he.flow_sol (by linarith) (Subset.refl _) hx).shift
  let G := He.generator D.choice 0 0 (lcWave l)
  have hp : (fun t => G (t + n * D.P)) = G := by
    funext t
    simp only [G, He.generator_off, h.repeats.int_mul n t]
  rw [hp] at hy
  obtain ⟨_, hj⟩ := h.wp hab 0
  exact (hj.flow_eq hy).symm

variable [WavePhysicalAPI] [MoldStencilAPI]

lemma cone (hab : a ≤ b) (hd : d ∈ D.total) (hx : Fits (w 0) x)
    (hv : Vanish (D.zone τ a (back τ d (b-a))) x) :
    Vanish (D.zone τ b d) (D.flow l a b x) := by
  have hs := h.roomy_fan (b := b) hd.1
  have hp : WavePast (Icc a b) (replicate (fan τ D.M d b)) D.choice 0 0 (lcWave l) := by
    constructor
    · intro t _
      have hi := h.inward_all hs t
      exact ⟨⟨_, hi⟩, fun _ _ he => by cases he; exact ⟨hi, hi⟩, fun hh => (hh rfl).elim⟩
    · refine MoldStencilAPI.past hs h.pos ?_ (fun x hx ht => h.fans d hd b x hx ht.2)
      intro t _ y k
      simpa only [waveMetric, Ground.uncurry, sp_tx, tx_zero] using
        congrArg (fun z => z.1⁻¹) ((h.reg.tor t trivial).per y k)
  have hl := WavePhysicalAPI.localSol (h.regOn _) hab D.good .zero le_rfl (D.allows 0) hp
  obtain ⟨_, hg⟩ := h.wp hab 0
  have he {t : ℝ} (ht : t ≤ b) :
      replicate (fan τ D.M d b) t = D.zone τ t (back τ d (b-t)) := by
    ext
    simp only [zone, dip, mem_replicate, h.mem_fan hd ht]
  have hh := hl.flow hg (fun _ _ => Vanish.zero) hx (by simpa only [he hab] using hv)
  simpa only [he le_rfl, sub_self, back_zero] using! hh

lemma insert [ParaAPI] (hab : a ≤ b) (hd : d ∈ D.total) (hx : Fits (w 0) x) :
    D.cut τ b d (D.flow l a b (D.cut τ a (back τ d (b-a)) x)) =
      D.cut τ b d (D.flow l a b x) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have hd' := h.earlier hd hab
  exact (h.inward hd b).extend_zero (h.cone hab hd
    (((h.cut_maps hd' _ _).ap hx).sub hx) (drop_piece (h.inward hd' a) hx))

end OK

/-- External version of rig conditions. -/
def On (D : Rig θ) (τ : Hy (Take θ)) (l : Hy (LCField I)) : Prop := Ev (D.OK τ l)

namespace On

variable {τ : Hy (Take θ)} {l : Hy (LCField I)} (h : D.On τ l)
include h

lemma ok : Ev (D.OK τ l) := h

lemma pos : 0 < D.ε := ev_const.mp (h.ok.mono fun h => h.pos)

lemma P_pos : 0 < D.P := ev_const.mp (h.ok.mono fun h => h.P_pos)

lemma dp : 0 < D.M.d₀ := ev_const.mp (h.ok.mono fun h => h.dp)

lemma small : D.M.d₀ < 1 := ev_const.mp (h.ok.mono fun h => h.small)

variable {d : Hy ℝ}

lemma roomy (hd : Ev (d ∈ D.total)) : Ev (Roomy D.ε (D.dip τ d)) :=
  filter_all _ => (¡h.ok).roomy_dip ¡hd

lemma inward (hd : Ev (d ∈ D.total)) (t : Hy ℝ) : Ev (D.st.Inward (D.zone τ t d)) :=
  filter_all _ => (¡h.ok).inward ¡hd _

lemma cut_ob [ParaAPI] (hd : Ev (d ∈ D.total)) (t : Hy ℝ) (s : ℝ) :
    B (w s) (w s) (D.cut (I := I) τ t d) 1 :=
  extend_ob I D.st s ((h.inward hd t).mono fun h => h.torOpen.isOpen)

variable [WaveWPAPI] [WaveGenAPI]
variable {a b : Hy ℝ} {s : ℝ}

lemma flow_ob (hab : Ev (b-a ∈ Icc 0 D.P)) (hs : 0 ≤ s) :
    B (w s) (w s) (D.flow l a b) 1 :=
  let ⟨_, _, hp⟩ := wave_wpOn_uniform I D.good .zero (.inl (D.allows s)) D.cost D.P
  ⟨_, filter_all _ =>
    (¡h.ok).flow_bd (sub_nonneg.mp (¡hab).1) hs
      ((hp (¡hab).2 le_rfl ((¡h.ok).regOn _)).wp (sub_nonneg.mp (¡hab).1) (Subset.refl _)),
    .const _⟩

lemma send [WavePhysicalAPI] [MoldStencilAPI] [ParaAPI]
    (hab : Ev (b-a ∈ Icc 0 D.P)) (hd : Ev (d ∈ D.total)) (hs : 0 ≤ s)
    {x : Hy (Tape I)} {A : Hy ℝ} (hx : Ev (Fits (w 0) x))
    (hb : O (w s) (D.cut τ a (back τ d (b-a)) x) A) :
    O (w s) (D.cut τ b d (D.flow l a b x)) A :=
  ((h.cut_ob hd b s).ap₁ ((h.flow_ob hab hs).ap₁ hb)).congr (filter_all _ =>
    (¡h.ok).insert (sub_nonneg.mp (¡hab).1) ¡hd ¡hx)

end On

/-! ## Duhamel -/

/-- Low regularity on the torus. -/
structure Playable (u : Field I) : Prop where
  classical : Ground.Class u 2 univ
  spatial (a b : ℝ) : (Wave 20 (Icc a b)).mem u

lemma Playable.mem {u : Field I} (hu : Playable u) (t) :
    (Phase.gauge 20).mem (u.pair t) :=
  let ⟨_, h⟩ := hu.spatial t t; ⟨_, h.pair _ ⟨le_rfl, le_rfl⟩⟩

lemma phase_low [PhaseAPI] {x : Pair I} (h : (Phase.gauge 20).mem x) :
    Fits (w 0) (analyzePhase x) :=
  (fits_analyzePhase h).wmono (waveWt_mono (by norm_num))

variable [WavePhysicalAPI] {τ : Take θ} {l : LCField I} {u : Field I}

lemma OK.facts (h : D.OK τ l) (hu : Playable u) {a b : ℝ} (hab : a < b) :
    WaveFacts a b l D.choice 0 0 (D.source l u) u :=
  WavePhysicalAPI.bridge (h.regOn _) hab D.good .zero le_rfl (hu.spatial a b)
    (hu.classical.mono (subset_univ _)) (by simp [source, EqOn])

variable [WaveWPAPI] [WaveGenAPI] [ParaAPI]

lemma OK.deriv (h : D.OK τ l) (hu : Playable u) {a b d : ℝ} (hab : a < b) (hd : d ∈ D.total) :
    PathDerivOn (Icc a b)
      (fun t => D.cut τ b d (D.flow l t b (phasePath u t)))
      (fun t => D.cut τ b d (D.flow l t b (forcePath (D.source l u) t))) := by
  have hu' := h.facts hu hab
  have hp := h.pair a b
  obtain ⟨_, hw⟩ := hp.low
  refine (h.cut_maps hd b 0).path (hw.duhamel hp.compact hp.maps hp.cont (Subset.refl _)
    (hu'.traj.wmono hp.le) hu'.force) (convex_Icc _ _) ?_
  obtain ⟨_, hf⟩ := hu'.force
  exact ⟨_, fun t ht => (hw.wp ht.2 (Icc_subset_Icc ht.1 le_rfl)).flow_bd.ap
    (Ball.wmono (hf.bound t ht) hp.le)⟩

variable [PhaseAPI]

private lemma On.integrate {τ : Hy (Take θ)} {l : Hy (LCField I)} {u : Hy (Field I)}
    (h : D.On τ l) (hu : Ev (Playable u))
    {a b d A : Hy ℝ} (hab : Ev (b-a ∈ Ioc 0 D.P)) (hd : Ev (d ∈ D.total))
    {v : Hy (Wt (WaveIdx 3 I))}
    (hf : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
      O v (D.cut τ b d (D.flow l t b (forcePath (D.source l u) t))) A) :
    O v (D.cut τ b d (phasePath u b - D.flow l a b (phasePath u a))) A := by
  obtain ⟨_, hr, hr₀, he⟩ := (wg_evValid v).uniform_const (· ∈ Icc a b)
    (fun t => D.cut τ b d (D.flow l t b (forcePath (D.source l u) t))) A hf
  refine ⟨_, ?_, hr.mul_right (.const D.P)⟩
  filter_upwards [h.ok, hu, hab, hd, he, hr₀] with _ h hu hab hd he hr₀
  have hs := sub_pos.mp hab.1
  have hg := (h.deriv hu hs hd).mean (convex_Icc _ _) he (left_mem_Icc.mpr hs.le)
    (right_mem_Icc.mpr hs.le)
  rw [h.flow_self b (show Fits _ (phasePath u b) from phase_low (hu.mem b)),
    ← map_sub, abs_of_pos hab.1] at hg
  exact hg.mono (mul_le_mul_of_nonneg_left hab.2 hr₀)

end Rig

/-! ## The increment -/

namespace Bridge

open Rig

/-- Whether to charge dip losses (`true`: Step I). -/
def debt (charge : Bool) (n : ℕ) := if charge then n else 0

private def scale (charge : Bool) (d : ℝ) := if charge then d else 1

private lemma price (charge : Bool) (d : ℝ) (n : ℕ) :
    d^debt charge n = scale charge d ^ n := by cases charge <;> simp [scale, debt]

/-- Tape of the remainder. -/
def track (u : Field I) (c : ℝ → Pair I) (t : ℝ) : Tape I :=
  analyzePhase (u.pair t - c t)

/-- Input to the global regularity upgrade `Attempt.upgrade`.
`base` gives the remainder a fixed regularity margin over `k`.
`crude` gives arbitrary regularity of the comparison profile at high cost.
`split` gives source estimates at the target precision plus an arbitrary-regularity term.
If `charge` is false there are no dip losses, otherwise we charge only `d⁻(ʲ⁻ᵏ)` at target `j`.
-/
structure Attempt (D : Rig θ) (τ : Hy (Take θ)) (l : Hy (LCField I)) (A : Hy (ℝ → ℝ))
    (u : Hy (Field I)) (c : Hy (ℝ → Pair I)) (charge : Bool) (k j : ℕ) : Prop where
  rig : D.On τ l
  breath : Breath τ.rates.κ A
  lt : k < j
  play : Ev (Playable u)
  cp (t : Hy ℝ) : Ev ((Phase.gauge 20).mem (c t))
  base (t : Hy ℝ) : Sheets (k+21) (A t) (slice (full τ D.M) t) (u.pair t - c t)
  crude (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (t : Hy ℝ) (n : ℕ) (hn : j ≤ n) :
    Sheets (n+8) (A t / d ^ debt charge (n+200)) (slice (D.dip τ d) t) (c t)
  split (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (t : Hy ℝ) (n : ℕ) (hn : j ≤ n) :
    ∃ f g : Hy (V 3 → I → ℝ),
      Ev (EqOn (D.source l u t) (f+g) (slice (D.dip τ d) t)) ∧
      Jets (j+20) (A t / d ^ debt charge (j-k)) (slice (D.dip τ d) t) f ∧
      Jets (n+8) (A t / d ^ debt charge (n+200)) (slice (D.dip τ d) t) g

def Goal (D : Rig θ) (τ : Hy (Take θ)) (A : Hy (ℝ → ℝ))
    (u : Hy (Field I)) (c : Hy (ℝ → Pair I)) (charge : Bool) (k j : ℕ) : Prop :=
  ∀ d : Hy ℝ, Ev (d ∈ D.band) → ∀ t : Hy ℝ,
    Sheets j (A t / d ^ debt charge (j-k)) (slice (D.dip τ d) t) (u.pair t - c t)

namespace Attempt

variable {D : Rig θ} {τ : Hy (Take θ)} {l : Hy (LCField I)} {A : Hy (ℝ → ℝ)}
  {u : Hy (Field I)} {c : Hy (ℝ → Pair I)} {charge : Bool} {k j : ℕ}
  (h : Attempt D τ l A u c charge k j) {a b d : Hy ℝ}

omit [Fintype I] in
lemma total (hd : Ev (d ∈ D.band)) : Ev (d ∈ D.total) :=
  hd.mono fun hd => ⟨hd.1.le,hd.2⟩

include h

lemma lag (hab : Ev (b-a ∈ Icc 0 D.P)) : A a ≲[.base] A b := by
  refine Budget.bound_base.mpr (h.breath.ratio _ _ (Bound.trans (Bound.of_abs_le ?_) (.const D.P)))
  exact hab.mono fun hab => abs_le.mpr (by
    have := hab.1; have := hab.2; constructor <;> linarith [le_abs_self D.P])

lemma lag_cost (hab : Ev (b-a ∈ Icc 0 D.P)) (d : Hy ℝ) (q : ℕ) :
    A a / back τ d (b-a) ^ q ≲[.base] A b / d ^ q := by
  have he : Real.exp (τ.rates.κ * (b-a)) ≲[.base] 1 :=
    Budget.Bound.trans (Budget.Bound.of_le (.of_forall (Real.exp_pos _).le)
      (filter_all _ => Real.exp_le_exp.mpr
        (mul_le_mul (¡h.rig.ok).κ_le (¡hab).2 (¡hab).1 ((¡h.rig.ok).κ.le.trans (¡h.rig.ok).κ_le))))
      (.const _)
  simp only [div_eq_mul_inv, ← inv_pow, back, mul_inv_rev, ← Real.exp_neg, neg_mul, neg_neg]
  exact (h.lag hab).mul ((Budget.Bound.mul_left he (.refl _)).pow q)

lemma mem (t : Hy ℝ) : Ev ((Phase.gauge 20).mem (u.pair t - c t)) :=
  filter_all _ => Phase.gauge_valid.sub_mem ((¡h.play).mem _) ¡(h.cp t)

lemma back_band (hab : Ev (a ≤ b)) (hd : Ev (d ∈ D.band)) :
    Ev (back τ d (b-a) ∈ D.band) :=
  filter_all _ => (¡h.rig.ok).back_mem ¡hd (sub_nonneg.mpr ¡hab)

variable [PhaseAPI]

lemma low (t : Hy ℝ) : Ev (Fits (w 20) (track u c t)) :=
  (h.mem t).mono fun ht => fits_analyzePhase ht

lemma low' (t : Hy ℝ) : Ev (Fits (w 0) (track u c t)) :=
  (h.mem t).mono fun ht => phase_low ht

variable [TorBoxAPI] [MoldStencilAPI]

/-! ### Increment estimate -/

variable [ParaAPI]

lemma primed (hd : Ev (d ∈ D.total)) (t : Hy ℝ) :
    O (w (Nat.cast (k+13))) (D.cut τ t d (track u c t)) (A t) := by
  have hs : Ev (slice (D.dip τ d) t ⊆ slice (full τ D.M) t) :=
    filter_all _ => fun _ hx => (¡h.rig.ok).high_full hx
  exact Sheets.into h.rig.pos (h.rig.roomy hd) (h.rig.inward hd t)
    ((h.mem t).mono fun ht => phaseCP_of_mem ht)
    ⟨(h.base t).1.subset hs, (h.base t).2.subset hs⟩

variable {n : ℕ}

private lemma cusp (hn : j ≤ n) (hd : Ev (d ∈ D.band)) (t : Hy ℝ) :
    O (w n) (D.cut τ t d (analyzePhase (c t))) (A t / d ^ debt charge (n+200)) :=
  (h.crude d hd t n hn).into h.rig.pos (h.rig.roomy (total hd))
    (h.rig.inward (total hd) _) ((h.cp t).mono fun ht => phaseCP_of_mem ht)

variable [WavePhysicalAPI]

private lemma split_force (hn : j ≤ n) (hd : Ev (d ∈ D.band)) (t : Hy ℝ) :
    ∃ x y : Hy (Tape I),
      Ev (forcePath (D.source l u) t = x + y ∧ Fits (w 0) y) ∧
      O (w (Nat.cast (j+12))) x (A t / d ^ debt charge (j-k)) ∧
      O (w n) (D.cut τ t d y) (A t / d ^ debt charge (n+200)) := by
  let p : Hy (Pair I) := (0, D.source l u t)
  have hp : Ev (PhaseCP p ∧ Fits (w 0) (analyzePhase p)) := by
    filter_upwards [h.rig.ok, h.play] with _ hh hu
    have ht : t ∈ Icc t (t+1) := by simp
    have hb := hh.facts hu (show t < t+1 by linarith)
    refine ⟨⟨⟨continuous_const, fun _ _ => rfl⟩, hb.cp _ ht⟩, ?_⟩
    obtain ⟨_, hf⟩ := hb.force
    unfold p
    rw [← analyzeForce_eq]
    exact (Ball.fits (hf.bound t ht)).wmono (waveWt_mono (by norm_num))
  have hr := h.rig.roomy (total hd)
  have ho := hr.mono fun hh => slice_open hh.isOpen t
  obtain ⟨f, g, he, hf, hg⟩ := h.split d hd t n hn
  obtain ⟨z, hz, hx⟩ := Sheets.patch (x := (0, f)) (k := j+12) h.rig.pos hr ⟨.zero, hf⟩
  refine ⟨analyzePhase z, analyzePhase (p-z), ?_, hx,
    Sheets.into h.rig.pos hr (h.rig.inward (total hd) t)
      (filter_all _ => cp_sub (¡hp).1 (¡hz).1) ?_⟩
  · filter_upwards [hx.fits, hp] with _ hh hp
    rw [map_sub, add_sub_cancel, forcePath, analyzeForce_eq]
    exact ⟨rfl, hp.2.sub (hh.wmono (waveWt_mono (by positivity)))⟩
  · refine ⟨Jets.zero.congr ho ?_, hg.congr ho ?_⟩
    · exact filter_all _ => fun _ ha => by
        change (0 : I → ℝ) = 0 - _
        rw [(¡hz).2.1 ha]
        exact (sub_self _).symm
    · exact filter_all _ => fun _ ha => by
        change _ = D.source _ _ _ _ - _
        rw [(¡hz).2.2 ha, (¡he) ha, Pi.add_apply, add_sub_cancel_left]

variable [WaveWPAPI] [WaveGenAPI]

private lemma mixed_field (hn : j ≤ n) {q : ℕ} (hq : j-k = q+1)
    (hab : Ev (b-a ∈ Ioc 0 D.P)) (hd : Ev (d ∈ D.band)) :
    O (Mixed.weight (j+12) q n 199 (scale charge d))
      (D.cut τ b d (phasePath u b - D.flow l a b (phasePath u a))) (A b) := by
  refine h.rig.integrate h.play hab (total hd) (fun t ht => ?_)
  have hp : Ev (0 < scale charge d) := hd.mono fun hd => by
    cases charge <;> simp [scale, hd.1]
  have htb : Ev (b-t ∈ Icc 0 D.P) :=
    filter_all _ => ⟨sub_nonneg.mpr (¡ht).2, (sub_le_sub_left (¡ht).1 b).trans (¡hab).2⟩
  obtain ⟨x, y, he, hx, hy⟩ := h.split_force hn (h.back_band (ht.mono fun ht => ht.2) hd) t
  have hx' := ((h.rig.cut_ob (total hd) b _).ap₁ ((h.rig.flow_ob htb (by positivity)).ap₁ hx)).trans
    (h.lag_cost htb d _)
  have hy' := (h.rig.send htb (total hd) (by positivity) (ev_and.mp he).2 hy).trans
    (h.lag_cost htb d _)
  simp only [price, hq] at hx' hy'
  exact ((Mixed.fine hp hx').add (Mixed.crude hp hy')).congr
    (filter_all _ => by rw [(¡he).1, map_add, map_add])

/-- One-slab increment, gaining over the base regularity. -/
lemma increment (hab : Ev (b-a ∈ Ioc 0 D.P)) (hd : Ev (d ∈ D.band)) :
    O (w (Nat.cast (j+12)))
      (D.cut τ b d (track u c b - D.flow l a b (track u c a))) (A b / d ^ debt charge (j-k)) := by
  have hj := h.lt
  obtain ⟨q, hq⟩ : ∃ q, j-k = q+1 := ⟨j-k-1, by omega⟩
  have hj' : j+12 = k+13+q := by omega
  let n := Mixed.level (k+13) q 199
  have hn : j ≤ n := (show j ≤ k+13+q by omega).trans (Mixed.target_le_level ..)
  have hab' := hab.mono fun h => Ioc_subset_Icc_self h
  have hd' := h.back_band (hab'.mono fun h => sub_nonneg.mp h.1) hd
  have hp : Ev (0 < scale charge d) := hd.mono fun hd => by
    cases charge <;> simp [scale, hd.1]
  simp only [price, hq]
  refine Mixed.gain (r := 199) hp hj' rfl ?_ ?_
  · have g := (h.rig.send hab' (total hd) (by positivity) (h.low' a)
      (h.primed (total hd') a)).trans (h.lag hab')
    simpa only [map_sub] using (h.primed (total hd) b).sub g
  · have ha := (h.rig.send hab' (total hd) (by positivity)
      ((h.cp a).mono fun ht => phase_low ht) (h.cusp hn hd' a)).trans (h.lag_cost hab' d _)
    have hc := (h.cusp hn hd b).sub ha
    simp only [price] at hc
    refine ((h.mixed_field hn hq hab hd).sub (Mixed.crude hp hc)).congr (.of_forall ?_)
    intro
    simp only [track, phasePath, map_sub]
    exact sub_sub_sub_comm ..

end Attempt

/-! ## Iteration between seams -/

def shrink (D : Rig θ) (τ : Take θ) :=
  Real.exp (-τ.rates.κ * D.P)

def start (k : ℕ) : ℝ := Nat.cast (k+13)
def finish (j : ℕ) : ℝ := Nat.cast (j+12)

lemma start_pos (k : ℕ) : 0 < start k := by unfold start; positivity

lemma finish_high (j : ℕ) : j + (3 : ℝ) ≤ finish j - 0.01 := by
  unfold finish; push_cast; linarith

/-- Inputs to telescope iteration: hot and cold operators, giving prices with locality on
dips, and an error that smooths modulo the dip kernel. -/
structure Lock (D : Rig θ) (τ : Hy (Take θ)) (l : Hy (LCField I)) (k j q : ℕ)
    (a b : ℝ) (T S : Hy (DeckOp I)) : Prop where
  gap : a*b ∈ Ioo 0 1
  breath : Ev (Real.exp (0.1 * τ.rates.κ * D.P) ≤ b)
  prices : Discrete.Prices D.M.d₀ (shrink D τ) q a (w 20)
    (w (start k)) (w (start k - 0.01))
    (w (finish j)) (w (finish j - 0.01)) (D.cut τ 0) T S
  error (d : Hy ℝ) (hd : Ev (d ∈ D.band)) :
    B (w (start k)) (w (finish j))
      (D.cut τ 0 d ∘ₗ (D.flow l 0 D.P - T)) 1

/-- The rig supports iteration starting above level `k`. -/
def Ready (D : Rig θ) (τ : Hy (Take θ)) (l : Hy (LCField I)) (k : ℕ) : Prop :=
  ∀ j, k < j → ∀ q ≤ j-k, ∃ a b : ℝ, ∃ T S : Hy (DeckOp I), Lock D τ l k j q a b T S

variable {D : Rig θ}

def seam (D : Rig θ) (m : ℤ) : ℝ := m * D.P

lemma seam_gap (D : Rig θ) (m : ℤ) : seam D m - seam D (m-1) = D.P := by
  unfold seam; push_cast; ring

lemma cut_seam {τ : Take θ} {l : LCField I} (h : D.OK τ l) (m : ℤ) (d : ℝ) :
    D.cut (I := I) τ (seam D m) d = D.cut τ 0 d := by
  unfold cut seam
  rw [← zero_add (↑m * D.P), h.zone_shift]

variable [WaveWPAPI] [WaveGenAPI]

private lemma flow_seam {τ : Take θ} {l : LCField I} (h : D.OK τ l)
    {x : Tape I} (hx : Fits (w 0) x) (m : ℤ) :
    D.flow l (seam D (m-1)) (seam D m) x = D.flow l 0 D.P x := by
  convert h.flow_shift h.P_pos.le (m-1) hx using 3
  · rw [zero_add]; rfl
  · exact sub_eq_iff_eq_add.mp (seam_gap _ _)

variable [ParaAPI] [WavePhysicalAPI] [MoldStencilAPI]

private lemma correction_insert {τ : Take θ} {l : LCField I} (h : D.OK τ l)
    {T S : DeckOp I} {η : ℝ}
    (hr : Discrete.Local D.M.d₀ (shrink D τ) η (w 20) (D.cut τ 0) T S)
    {x : Tape I} (hx : Fits (w 20) x) {d : ℝ} (hd : d ∈ D.band) :
    D.cut τ 0 d ((D.flow l 0 D.P - T) (D.cut τ 0 0 x)) =
      D.cut τ 0 d ((D.flow l 0 D.P - T) x) := by
  have ht := hr.hot_insert hx hd 1
  rw [pow_one] at ht
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, ht]
  have ha := h.insert h.P_pos.le h.zero (hx.wmono (waveWt_mono (show (0:ℝ) ≤ 20 by norm_num)))
  have he : D.cut (I := I) τ D.P 0 = D.cut τ 0 0 := by simpa [seam] using cut_seam h 1 0
  rw [he, show back τ 0 (D.P-0) = 0 by simp [back]] at ha
  rw [sub_left_inj, ← sub_eq_zero, ← map_sub]
  have hf := h.flow_maps h.P_pos.le (show (0:ℝ) ≤ 20 by norm_num)
  exact hr.rest ⟨hd.1.le,hd.2⟩
    ((hf.ap (hr.project h.zero hx).1).sub (hf.ap hx)) (by rw [map_sub, ha, sub_self])

variable [PhaseAPI] [TorBoxAPI]

namespace Attempt

variable {τ : Hy (Take θ)} {l : Hy (LCField I)} {A : Hy (ℝ → ℝ)}
  {u : Hy (Field I)} {c : Hy (ℝ → Pair I)} {charge : Bool} {k j : ℕ}
  (h : Attempt D τ l A u c charge k j)
  {a b : ℝ} {T S : Hy (DeckOp I)} (r : Lock D τ l k j (debt charge (j-k)) a b T S)
  {d : Hy ℝ}
include h

omit [WaveWPAPI] [WaveGenAPI] [WavePhysicalAPI] in
private lemma seam_primed (m : Hy ℤ) :
    O (w (start k)) (D.cut τ 0 0 (track u c (seam D m))) (A (seam D m)) :=
  (h.primed (h.rig.ok.mono fun hh => hh.zero) (seam D m)).congr
    (filter_all _ => by rw [cut_seam ¡h.rig.ok])

include r

private lemma seam_increment (m : Hy ℤ) (hd : Ev (d ∈ D.band)) :
    O (w (finish j)) (D.cut τ 0 d (track u c (seam D m) - T (track u c (seam D (m-1)))))
      (A (seam D m) / d^debt charge (j-k)) := by
  let t : Hy ℝ := seam D m
  let t' : Hy ℝ := seam D (m-1)
  have he := (r.error d hd).ap₁ (h.seam_primed (m-1))
  have hp : Ev (t-t' ∈ Ioc 0 D.P) := .of_forall (by
    intro; rw [show t-t' = D.P from seam_gap _ _]; exact ⟨h.rig.P_pos, le_rfl⟩)
  have hb : A t' ≲[.base] A t / d^debt charge (j-k) :=
    (h.lag (hp.mono fun hh => Ioc_subset_Icc_self hh)).trans
      (.of_le (h.breath.pos.mono fun hh => (hh t).le)
        (filter_all _ => le_div_self ((¡h.breath.pos) t).le
          (pow_pos (¡hd).1 _) (pow_le_one₀ (¡hd).1.le ((¡hd).2.trans h.rig.small.le))))
  refine ((h.increment hp hd).add (he.trans hb)).congr ?_
  obtain ⟨_, hr⟩ := r.prices.locality
  filter_upwards [h.rig.ok, hd, hr, h.low t', h.low' t'] with _ ho hd hr hx hx'
  rw [LinearMap.comp_apply, correction_insert ho hr hx hd, cut_seam ho, flow_seam ho hx',
    ← map_add, LinearMap.sub_apply, sub_add_sub_cancel]

omit [PhaseAPI] [ParaAPI] [TorBoxAPI] [MoldStencilAPI] [WaveWPAPI] [WaveGenAPI]
  [WavePhysicalAPI] in
private lemma past_cost (m : Hy ℤ) (n : Hy ℕ) :
    A (seam D (m-n)) ≲[.base] b^n * A (seam D m) := by
  have he : Ev (seam D m - seam D (m-n) = n * D.P) :=
    .of_forall (by intro; unfold seam; push_cast; ring)
  have hp : Ev (seam D (m-n) ≤ seam D m) := he.mono fun he => sub_nonneg.mp
    (he.symm ▸ mul_nonneg (Nat.cast_nonneg _) h.rig.P_pos.le)
  rw [Budget.bound_base]
  refine (h.breath.past _ _ hp).trans (.of_abs_le ?_)
  filter_upwards [he, r.breath] with _ he hr
  rw [mul_comm (b^n), abs_mul, Real.abs_exp, abs_mul, he, mul_left_comm, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Real.exp_pos _).le hr n).trans (le_abs_self _)) (abs_nonneg _)

private lemma seam_gain (m : Hy ℤ) (hd : Ev (d ∈ D.band)) :
    O (w (finish j - 0.01)) (D.cut τ 0 d (track u c (seam D m)))
      (A (seam D m) / d^debt charge (j-k)) := by
  refine (Discrete.upgrade r.prices (y := fun n => track u c (seam D (m-n))) r.gap
    (fun n => h.low _)
    (fun n => (h.seam_primed (m-n)).trans (h.past_cost r m n))
    (fun n d hd => ?_) d hd).congr (.of_forall (by intro; simp))
  simp only [Nat.cast_add, Nat.cast_one, ← sub_sub]
  refine (h.seam_increment r (m-n) hd).trans ?_
  simp only [div_eq_mul_inv]
  exact (h.past_cost r m n).mul (.refl _)

private lemma finish_gain (t : Hy ℝ) (hd : Ev (d ∈ D.band)) :
    O (w (finish j - 0.01)) (D.cut τ t d (track u c t)) (A t / d^debt charge (j-k)) := by
  let m : Hy ℤ := ⌈t / D.P⌉ - 1
  have hp : Ev (t - seam D m ∈ Ioc 0 D.P) := .of_forall (by
    intro
    unfold seam m
    have ha := (div_le_iff₀ h.rig.P_pos).mp (Int.le_ceil (t / D.P))
    have hb := (lt_div_iff₀ h.rig.P_pos).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (t / D.P)))
    push_cast; constructor <;> linarith)
  have he := hp.mono fun hp => Ioc_subset_Icc_self hp
  have hd' := h.back_band (he.mono fun he => sub_nonneg.mp he.1) hd
  have hs : 0 ≤ finish j - 0.01 := by unfold finish; push_cast; linarith
  have hs' : finish j - 0.01 ≤ finish j := sub_le_self _ (by norm_num)
  have hy := h.rig.send he (total hd) hs (h.low' _) (((h.seam_gain r m hd').trans
    (h.lag_cost he d _)).congr (filter_all _ => by rw [cut_seam ¡h.rig.ok]))
  have hx := reduce (h.increment hp hd) (.of_forall (waveWt_mono hs'))
  exact (hx.add hy).congr (.of_forall (by intro; rw [map_sub, sub_add_cancel]))

omit r in
theorem upgrade (hr : Ready D τ l k) : Goal D τ A u c charge k j := by
  obtain ⟨_, _, _, _, r⟩ := hr j h.lt (debt charge (j-k)) (by cases charge <;> simp [debt])
  intro d hd t
  exact out (finish_high j) ((h.rig.roomy (total hd)).mono fun hh => hh.isOpen)
    (h.rig.inward (total hd) _) (h.mem t) (h.finish_gain r t hd)

end Attempt
end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global
