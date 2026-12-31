module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.RealmsOfAngularSymbols
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.Integral


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Band

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

/-! ## Real and disk evaluations -/

variable [Scale] [par : Params]

/-- Single workspace and high band, with the witness from
`Mount` (the leading geometry realized in an apron).
All standing hypotheses bundled up front for convenience, even
before use (in particular the geometry and `PressureFeedback.Geo.SpanTheory` for the
[certification](../../CertifyingPrincipalInversion.lean)). -/
structure Problem [Separated par] where
  b : Banner KP 5
  w : Wind KP
  I : Set 𝓡
  h : ℝ
  /-- Input packet. Used only in the solve itself. -/
  input : Packet
  high : High h I
  rig : w.Rigged b
  filed : w.Ready b
  span : Geo.SpanTheory
  kit : P.Facts b
  world : World KP
  frame : DifferentialLayer.Frame world.Sym 5
  fits : b.Fits world
  rates (j) : ‖world.dx j‖ ≤ Wind.pitch Wind.cut j
  times : w.c.dom ⊆ world.U
  steps : Steps b frame
  grade : (ladder frame.F).Grade b w.c
  matches' : w.Matches (ladder frame.F)

namespace Problem

variable [Separated par]
  (r : Problem)

/-- Highest vertical log rate in joint use. The leading geometry may need
this rate. Ultimately we want only `width`, a lower bandwidth also
recognizable inside our algebra. -/
def tall := max Wind.cut (width r.h)

abbrev Ledger := r.w.ledger r.tall

lemma tall_ge : Wind.hLog ≤ r.tall :=
  le_trans (by unfold Wind.hLog Wind.cut; separate) (le_max_left ..)

lemma ok : r.Ledger.OK := r.rig.ok r.tall_ge

/-- Carrier and label. -/
structure Port where
  ξ : 𝓡
  x : AsymptoticVector3
  mem : ξ ∈ r.I
  site : x ∈ r.w.W

/-- Parameter for the symbol algebra: carrier, real time, label, arc,
and position on arc. Angles not included. -/
structure Point extends port : r.Port where
  t : 𝓡
  v : 𝓡
  z : 𝓒
  time : t ∈ r.w.c.dom
  width : v ∈ r.w.c.width t
  disk : z ∈ MovingDomain.disk

variable {r}

def Point.read (y : r.Point) (θ : Θ KP) (ζ : 𝓡) : Pt KP := (y.t + ζ * y.v, y.x, θ)

variable (r)

/-- Candidate scalar amplitude on real parameters, carrier variable first. -/
abbrev Signal := 𝓡 → Pt KP → 𝓒

/-- The RX (scalar) amplitudes at the high rate. -/
structure IsAmp (f : Signal) : Prop where
  ni : NearlyInternalOn (Function.uncurry f) (r.I ×ˢ r.w.sky)
  ledger : ∃ B, ∀ ξ ∈ r.I, MovingDomain.LineExtensionBound r.Ledger (f ξ) B
  cycle : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ i, f ξ (p + (0, 0, Pi.single i 1)) = f ξ p
  gate : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ u, p.2 ∈ r.w.gate u → f ξ (p + (0, 0, u)) = f ξ p

variable {r} {ξ s : 𝓡} {p : Pt KP} {f g : Signal}

/-- Real evaluation point (width and offset zero). -/
def basePoint (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) : r.Point :=
  ⟨⟨ξ, _, hξ, hp.2.1⟩, p.1, 0, 0, hp.1, r.rig.clock.zero hp.1, MovingDomain.zero_mem_disk⟩

theorem Point.read_mem (y : r.Point) (θ) (hs : s ∈ MovingDomain.slit) :
    y.read θ s ∈ r.w.sky :=
  ⟨(r.ok.clock.sheet.ray y.time y.width).stays _ hs, y.site, trivial⟩

/-- Holomorphic extension of a symbol. -/
def glow (f : 𝓡 → Pt KP → 𝓒) (y : r.Point) (θ) :=
  MovingDomain.carc (fun s => f y.ξ (y.read θ s)) y.z

theorem read_fare (y : r.Point) (θ) {u : Pt KP → 𝓒} {B}
    (hf : MovingDomain.LineExtensionBound r.Ledger u B) : Fare (fun s => u (y.read θ s)) B :=
  hf.time_fare (p := (y.t, y.x, θ)) r.ok ⟨y.time, y.site, trivial⟩ y.width

theorem IsAmp.filed (hf : r.IsAmp f) (hξ : ξ ∈ r.I) :
    MovingDomain.HasLineExtensionBound r.Ledger (f ξ) :=
  (hf.ledger.choose_spec ξ hξ).filed

theorem IsAmp.real (hf : r.IsAmp f) (y : r.Point) (θ) (hz : y.z = 0) :
    glow f y θ = f y.ξ (y.t, y.x, θ) := by
  simpa [glow, hz, Point.read] using
    (read_fare y θ (hf.filed y.mem).loan).carc_real MovingDomain.zero_mem_slit

theorem IsAmp.glow_congr (hf : r.IsAmp f)
    (h : ∀ ξ ∈ r.I, EqOn (g ξ) (f ξ) r.w.sky) :
    (glow g : r.Point → _) = glow f := by
  funext y θ
  exact (read_fare y θ (hf.filed y.mem).loan).carc_congr
    (fun _ hs => h _ y.mem (y.read_mem _ hs)) y.disk

/-- It suffices to pay for complex time extensions. -/
theorem IsAmp.price (hf : r.IsAmp f) {B} (hn : 0 ≤ B) :
    (∀ ξ ∈ r.I, MovingDomain.LineExtensionBound r.Ledger (f ξ) B) ↔
      ∀ (y : r.Point) θ, ‖glow f y θ‖ ≤ B := by
  refine ⟨fun h y θ => (read_fare y θ (h _ y.mem)).norm_carc y.disk, fun h ξ hξ => ?_⟩
  apply (hf.filed hξ).improve r.ok hn
  intro q hq v hv
  have a := (hf.filed hξ).loan.time_fare r.ok hq hv
  exact a.chol.cfare (fun _ hx => a.carc_real hx)
    (fun z hz => h ⟨⟨ξ, q.2.1, hξ, hq.2.1⟩, q.1, v, z, hq.1, hv, hz⟩ _)

/-! ## The subalgebra -/

theorem IsAmp.const (c : 𝓒) : r.IsAmp (fun _ _ => c) where
  ni := .const _
  ledger := ⟨_, fun _ _ => .const ..⟩
  cycle _ _ _ _ _ := rfl
  gate _ _ _ _ _ _ := rfl

theorem IsAmp.add (hf : r.IsAmp f) (hg : r.IsAmp g) : r.IsAmp (f + g) where
  ni := hf.ni.add hg.ni
  ledger := ⟨_, fun ξ h => (hf.ledger.choose_spec ξ h).add (hg.ledger.choose_spec ξ h)⟩
  cycle ξ h p k i := congrArg₂ (· + ·) (hf.cycle ξ h p k i) (hg.cycle ξ h p k i)
  gate ξ h p k u s := congrArg₂ (· + ·) (hf.gate ξ h p k u s) (hg.gate ξ h p k u s)

theorem IsAmp.mul (hf : r.IsAmp f) (hg : r.IsAmp g) : r.IsAmp (f * g) where
  ni := hf.ni.mul hg.ni
  ledger := ⟨_, fun ξ h => (hf.ledger.choose_spec ξ h).mul (hg.ledger.choose_spec ξ h)⟩
  cycle ξ h p k i := congrArg₂ (· * ·) (hf.cycle ξ h p k i) (hg.cycle ξ h p k i)
  gate ξ h p k u s := congrArg₂ (· * ·) (hf.gate ξ h p k u s) (hg.gate ξ h p k u s)

theorem IsAmp.arc (hf : r.IsAmp f) (y : r.Point) (θ) :
    Fare (fun s => f y.ξ (y.read θ s)) hf.ledger.choose :=
  read_fare y θ (hf.ledger.choose_spec _ y.mem)

/-- The subalgebra for `R` in `Tubes`. -/
def algebra (r : Problem) : Subalgebra 𝓒 (r.Point → Θ KP → 𝓒) where
  carrier := {g | ∃ f, r.IsAmp f ∧ glow f = g}
  algebraMap_mem' c := ⟨_, IsAmp.const c,
    funext fun y => funext fun _ => MovingDomain.carc_const c y.disk⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, funext fun y => funext fun θ =>
      (hf.arc y θ).carc_add (hg.arc y θ) y.disk⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.mul hg, funext fun y => funext fun θ =>
      (hf.arc y θ).carc_mul (hg.arc y θ) y.disk⟩

theorem Point.ni_read (y : r.Point) (θ) : NearlyInternal (y.read θ) :=
  .prod (.add (.const _) (.mul .id (.const _))) (.const _)

/-! ## Integral closure

Recover joint NI of real evaluations by testing at zero offset;
then use disk evaluation of integrals. -/

private theorem joint_real {S : Set 𝓡} {G : 𝓡 → r.Point → Θ KP → 𝓒}
    (hG : Joint r.algebra G S) {f : 𝓡 → Signal} (hf : ∀ t ∈ S, r.IsAmp (f t))
    (he : ∀ t ∈ S, glow (f t) = G t) :
    NearlyInternalOn (fun p => f p.2 p.1.1 p.1.2) ((r.I ×ˢ r.w.sky) ×ˢ S) := by
  classical
  let D := r.I ×ˢ r.w.sky
  by_cases good : D.Nonempty
  swap; · exact (NearlyInternalOn.const (0 : 𝓒)).congr fun _ hp => (good ⟨_, hp.1⟩).elim
  obtain ⟨p₀, h₀⟩ := good
  let i (p : 𝓡 × Pt KP) := if hp : p ∈ D then basePoint hp.1 hp.2
    else basePoint h₀.1 h₀.2
  have eq {g} (hg : r.IsAmp g) {p} (hp : p ∈ D) (θ) :
      glow g (i p) θ = g p.1 (p.2.1, p.2.2.1, θ) := by
    rw [show i p = _ from dite_eq_left hp]
    exact hg.real (basePoint hp.1 hp.2) θ rfl
  have test : Tests r.algebra i D := by
    rintro _ ⟨g, hg, rfl⟩
    exact (hg.ni.comp (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.fst.prod
      (NearlyInternalOn.id.fst.snd.snd.fst.prod NearlyInternalOn.id.snd)))
      (fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, trivial⟩)).congr fun _ hp => eq hg hp.1 _
  refine ((hG test).comp (NearlyInternalOn.id.snd.prod
    (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.fst.snd.snd.snd))
    (fun _ hp => ⟨hp.2, hp.1, trivial⟩)).congr fun p hp => ?_
  dsimp only
  rw [← he _ hp.2, eq (hf _ hp.2) hp.1]

theorem closed_intervalIntegral (G : 𝓡 → r.Point → Θ KP → 𝓒)
    (hm : ∀ t ∈ Icc 0 1, G t ∈ r.algebra)
    (hb : ∃ B, ∀ t ∈ Icc 0 1, ∀ y θ, ‖G t y θ‖ ≤ B)
    (hn : Joint r.algebra G (Icc 0 1)) :
    (fun y θ => intervalIntegral 0 1 (G · y θ)) ∈ r.algebra := by
  rw [← uIcc_of_le zero_le_one] at hm hb hn
  change ∀ _, _ → ∃ f, _ at hm
  choose! f hf he using hm
  have n := joint_real hn hf he
  obtain ⟨B, hB⟩ := hb
  have loan t ht := ((hf t ht).price (le_max_left 0 B)).mpr fun y θ => by
    rw [he t ht]
    exact (hB t ht y θ).trans (le_max_right ..)
  refine ⟨fun ξ p => intervalIntegral 0 1 (f · ξ p), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact n.intervalIntegral_const
  · exact ⟨_, fun ξ hξ => LineExtensionBound.ci
      (n.comp (.prod (.prod (.const _) (.fst .id)) (.snd .id)) (fun _ hp => ⟨⟨hξ, hp.1⟩, hp.2⟩))
      (fun t ht => loan t ht ξ hξ)⟩
  · exact fun ξ hξ p hp i => intervalIntegral_congr fun _ ht => (hf _ ht).cycle ξ hξ p hp i
  · exact fun ξ hξ p hp u hu => intervalIntegral_congr fun _ ht => (hf _ ht).gate ξ hξ p hp u hu
  funext y θ
  unfold glow
  refine (MovingDomain.carc_intervalIntegral (n.comp (.prod
    (.prod (.const y.ξ) ((y.ni_read θ).after NearlyInternalOn.id.fst)) NearlyInternalOn.id.snd)
    (fun _ hp => ⟨⟨y.mem, y.read_mem _ hp.1⟩, hp.2⟩))
    (fun t ht => read_fare y θ (loan t ht _ y.mem)) y.disk).trans ?_
  exact intervalIntegral_congr fun _ ht => congrFun (congrFun (he _ ht) y) θ

/-! ## Shifts -/

/-- Translate angles. -/
def turn (u : Θ KP) (p : Pt KP) : Pt KP := (p.1, p.2.1, p.2.2 + u)

omit par [Separated par] in
theorem turn_eq (u : Θ KP) (p : Pt KP) : turn u p = p + (0, 0, u) := by
  rcases p with ⟨a, b, c⟩; simp [turn]

theorem turn_maps (r : Problem) (u) : r.Ledger.sheet.Maps r.Ledger.sheet (turn u) where
  ni := .prod (.fst .id) (.prod (.fst (.snd .id)) (.add (.snd (.snd .id)) (.const _)))
  maps _ hp := ⟨hp.1, hp.2.1, trivial⟩
  dir _ v hv := ⟨v, hv.dir, fun _ _ => by rw [turn_eq, turn_eq, add_right_comm]⟩

theorem periodic {G} (hm : G ∈ r.algebra) (y : r.Point) (i) :
    Function.Periodic (G y) (axis i) := by
  obtain ⟨f, hf, rfl⟩ := hm
  intro θ
  refine (hf.arc y θ).carc_congr (fun s hs => ?_) y.disk
  change f _ (turn (axis i) (y.read θ s)) = _
  rw [turn_eq]
  exact hf.cycle _ y.mem _ (y.read_mem _ hs) i

/-- Room for blank slots at 0,1; physical slots placed at 2,…,7. -/
def lev (r : Problem) (i : KP) := (r.b.slot i).val + 2

/-- Shifts allowed at the top active level. -/
theorem closed_shift {G} (hm : G ∈ r.algebra)
    (i : KP) (hs : Skips r.lev (r.lev i + 1) G) (t : 𝓡) :
    (fun y θ => G y (θ + t • axis i)) ∈ r.algebra := by
  obtain ⟨f, hf, rfl⟩ := hm
  let d := t • axis i
  have m := r.turn_maps d
  refine ⟨fun ξ p => f ξ (turn d p), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · exact hf.ni.comp (.prod (.fst .id) (m.ni.comp (.snd .id) (fun _ h => h.2)))
      (fun _ h => ⟨h.1, m.maps h.2⟩)
  · exact ⟨_, fun ξ hξ => (hf.ledger.choose_spec ξ hξ).comp m⟩
  · intro ξ hξ p hp k
    rw [turn_eq, add_right_comm, ← turn_eq]
    exact hf.cycle ξ hξ _ (m.maps hp) k
  intro ξ hξ p hp u hu
  rw [turn_eq, add_right_comm, ← turn_eq, ← turn_eq]
  rw [r.rig.gates] at hu
  obtain ⟨j, hj⟩ := mem_iUnion.mp hu
  have hx : p.2.1 ∈ r.b.W := r.rig.space ▸ hp.2.1
  by_cases hy : j ≤ r.b.slot i
  · -- Shift preserves this invariance window.
    rw [turn_eq]
    apply hf.gate _ hξ _ (m.maps hp)
    rw [r.rig.gates]
    apply mem_iUnion.mpr
    refine ⟨j, r.rig.surface.gates.cylinder hx hj (fun k hk => ?_)⟩
    have : k ≠ i := fun e => (hk.trans_le hy).ne (congrArg _ e)
    simp [d, axis, this]
  · -- Automatic invariance higher up.
    let y := basePoint hξ hp
    have e := hs y (p.2.2 + d + u) (p.2.2 + d) (fun k hk => by
      have : r.b.slot k ≠ j := by unfold lev at hk; omega
      rw [Pi.add_apply, r.rig.surface.gates.shift hx hj k this, add_zero])
    rw [hf.real y _ rfl, hf.real y _ rfl] at e
    exact e

/-! ## Spatial derivatives -/

open Filter
open scoped Topology

theorem gate_local {p} (hp : p ∈ r.w.sky) {u} (hu : p.2 ∈ r.w.gate u) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ r.w.gate u := by
  rw [r.rig.gates] at hu ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  have hx : p.2 ∈ r.b.S := ⟨r.rig.space ▸ hp.2.1, trivial⟩
  filter_upwards [continuous_snd.continuousAt
    ((r.rig.surface.gates.gate i u).mem_nhds ⟨hi, hx⟩)] with _ hq
  exact mem_iUnion.mpr ⟨i, hq.1⟩

theorem dirDerivWithin_price (r : Problem) {z} (hz : Wind.hLog ≤ z)
    {B} {f : Pt KP → 𝓒} (hf : MovingDomain.LineExtensionBound (r.w.ledger z) f B) (v : Bus.Space) :
    MovingDomain.LineExtensionBound (r.w.ledger z)
      (dirDerivWithin univ (0, v) f) (B * ‖(r.w.ledger z).cap 0 v‖) := by
  refine hf.dirDerivWithin_price (r.rig.ok hz).sheet (norm_nonneg _) (fun c hc p _ => ?_)
  refine .inr ⟨by simp, ?_⟩
  change ‖(r.w.ledger z).cap 0 (c • v)‖ < 1
  rw [Wind.cap_linear.map_smul, norm_smul]
  exact hc

def diff (v : Bus.Space) (f : Signal) : Signal :=
  fun ξ => dirDerivWithin univ (0, v) (f ξ)

theorem IsAmp.diff (hf : r.IsAmp f) (v) : r.IsAmp (diff v f) := by
  have turn_rule ξ (p : Pt KP) d (e : (fun q => f ξ (q + d)) =ᶠ[𝓝 p] f ξ) :
      Problem.diff v f ξ (p + d) = Problem.diff v f ξ p := by
    rw [Problem.diff, dirDerivWithin_univ, dirDerivWithin_univ, ← fderiv_comp_add_right, e.fderiv_eq]
  exact {
    ni := Bus.ni_dirDerivWithin r.ok.sheet hf.ni (fun _ => hf.filed) _
    ledger := ⟨_, fun ξ hx => dirDerivWithin_price r r.tall_ge (hf.ledger.choose_spec ξ hx) v⟩
    cycle ξ hx p hp i := turn_rule ξ p _
      ((r.rig.sky_open.eventually_mem hp).mono fun q hq => hf.cycle ξ hx q hq i)
    gate ξ hx p hp u hu := turn_rule ξ p _ (by
      filter_upwards [r.rig.sky_open.eventually_mem hp, gate_local hp hu] with q hq hu
      exact hf.gate ξ hx q hq u hu)
  }

/-! ## Angular derivatives throughout disks -/

theorem IsAmp.scan (hf : r.IsAmp f) (y : r.Point) :
    NearlyInternalOn (fun p => MovingDomain.carc (fun s => f y.ξ (y.read p.1 s)) p.2)
      (univ ×ˢ MovingDomain.disk) :=
  MovingDomain.niOn_carc (f := fun p => f y.ξ (y.read p.1 p.2))
    ((hf.filed y.mem).ni.comp
      (.prod (.add (.const _) (.mul NearlyInternalOn.id.snd (.const _)))
        (.prod (.const _) NearlyInternalOn.id.fst))
      (fun _ hp => y.read_mem _ hp.2))
    (fun _ _ => hf.arc y _)

theorem IsAmp.ni_glow (hf : r.IsAmp f) (y : r.Point) : NearlyInternal (glow f y) :=
  (hf.scan y).comp (.prod .id (.const _)) (fun _ _ => ⟨trivial, y.disk⟩)

private theorem linear (hf : r.IsAmp f) (y : r.Point) (θ) :
    IsLinearMap 𝓡 (fun v => glow (diff (0, v) f) y θ) := by
  have a v := (hf.diff (0, v)).arc y θ
  constructor
  · intro v w
    unfold glow
    rw [← (a v).carc_add (a w) y.disk]
    congr; funext
    simp only [diff, dirDerivWithin]
    rw [← map_add]
    simp
  · intro c v
    unfold glow
    conv_rhs => rw [Algebra.smul_def]
    rw [← MovingDomain.carc_const (c : 𝓒) y.disk,
        ← (LineExtensionBound.const MovingDomain.solo (c : 𝓒)).carc_mul (a v) y.disk]
    congr; funext
    rw [← Algebra.smul_def]
    simp only [diff, dirDerivWithin]
    rw [← map_smul]
    simp

/-- Angular fundamental theorem survives disk evaluation: first on the real
slit, then pass evaluation through integration. -/
private theorem segment (hf : r.IsAmp f) (y : r.Point) (θ v) :
    intervalIntegral 0 1 (fun t : 𝓡 => glow (diff (0, v) f) y (θ + t • v)) =
      glow f y (θ + v) - glow f y θ := by
  let F θ s := f y.ξ (y.read θ s)
  let D s (t : 𝓡) := diff (0, v) f y.ξ (y.read (θ + t • v) s)
  have d := hf.diff (0, v)
  have ni : NearlyInternalOn (Function.uncurry D) (MovingDomain.slit ×ˢ uIcc 0 1) :=
    (d.filed y.mem).ni.comp
      (.prod (.add (.const _) (.mul NearlyInternalOn.id.fst (.const _))) (.prod (.const _)
        (.add (.const _) (.smul NearlyInternalOn.id.snd (.const _)))))
      (fun _ hp => y.read_mem _ hp.1)
  have eq s (hs : s ∈ MovingDomain.slit) : intervalIntegral 0 1 (D s) = F (θ + v) s - F θ s := by
    have reg : RegularOn (f y.ξ) r.w.sky := (hf.filed y.mem).reg r.ok.sheet
    have e u : y.read (θ + u) s = y.read θ s + (0, 0, u) := turn_eq u (y.read θ s)
    have e' (t : 𝓡) : y.read θ s + t • ((0, 0, v) : Pt KP) = y.read (θ + t • v) s := by
      simp [e]
    unfold F
    rw [e, ← intervalIntegral_dirDerivWithin_segment reg.ni reg.diff (fun t _ => by
      dsimp only; rw [e']; exact y.read_mem _ hs)]
    refine intervalIntegral_congr fun t _ => ?_
    rw [e' t]
    exact (cds_of_mem_nhds (r.rig.sky_open.mem_nhds (y.read_mem _ hs)) [_]).symm
  refine (MovingDomain.carc_intervalIntegral ni (fun _ _ => d.arc y _) y.disk).symm.trans ?_
  have a θ : Fare (F θ) _ := hf.arc y θ
  have b := ((a (θ + v)).sub (a θ)).congr (fun _ hs => eq _ hs)
  change _ = MovingDomain.carc (F (θ + v)) _ - MovingDomain.carc (F θ) _
  rw [eq_sub_iff_add_eq, ← b.carc_add (a θ) y.disk]
  exact (a (θ + v)).carc_congr (fun s hs => by rw [eq s hs, sub_add_cancel]) y.disk

private theorem IsAmp.deriv_glow (hf : r.IsAmp f) (y : r.Point) (θ) :
    DifferentiableAt 𝓡 (glow f y) θ ∧
      ∀ v, dirDerivWithin univ v (glow f y) θ = glow (Problem.diff (0, v) f) y θ := by
  let d (θ) := ((linear hf y θ).mk' _).toContinuousLinearMap
  have u := hasFDerivWithinAt_of_intervalIntegral_segment (.of_isOpen isOpen_univ) (D := d)
    (fun v => (hf.diff _).ni_glow y) (fun θ v _ => segment hf y θ v)
    (mem_univ θ) |>.hasFDerivAt univ_mem
  exact ⟨u.differentiableAt, fun v => by rw [dirDerivWithin_univ, u.fderiv]; rfl⟩

theorem IsAmp.dirDerivWithin_glow (hf : r.IsAmp f) (y : r.Point) (v) :
    dirDerivWithin univ v (glow f y) = glow (Problem.diff (0, v) f) y :=
  funext fun θ => (hf.deriv_glow y θ).2 v

theorem IsAmp.regular_glow (hf : r.IsAmp f) (y : r.Point) : Regular (glow f y) := by
  rw [Regular, regularOn_iff_cds uniqueDiffOn_univ]
  intro vs
  have : ∃ g, r.IsAmp g ∧ cds univ vs (glow f y) = glow g y := by
    induction vs with
    | nil => exact ⟨f, hf, rfl⟩
    | cons v _ ih =>
      obtain ⟨g, hg, e⟩ := ih
      rw [cds_cons, e, hg.dirDerivWithin_glow]
      exact ⟨_, hg.diff _, rfl⟩
  obtain ⟨g, hg, e⟩ := this
  rw [e]
  exact ⟨hg.ni_glow y, fun _ _ => (hg.deriv_glow y _).1.differentiableWithinAt⟩

def rate (_ : ℕ) := exp Wind.aLog

private theorem angle {v} (hv : v ∈ dirs r.lev rate) : ‖r.Ledger.cap 0 (0, v)‖ ≤ 1 := by
  rw [Wind.cap_le_iff zero_le_one]
  refine ⟨by simp, ?_⟩
  rwa [← le_inv_mul_iff₀ (Real.exp_pos _), mul_one, pi_norm_le_iff_of_nonneg (by positivity)]

/-- Angular jets on disks at realm rates. -/
theorem IsAmp.jet (hf : r.IsAmp f) :
    ∃ B, ∀ y : r.Point, ∀ θ, JetBound (dirs r.lev rate) (glow f y) θ B := by
  obtain ⟨B, b⟩ := hf.ledger
  refine ⟨B, fun y θ => ⟨(hf.regular_glow y).regAt univ_mem, fun vs hv => ?_⟩⟩
  replace b := b y.ξ y.mem
  induction vs using List.reverseRecOn generalizing f with
  | nil => exact (read_fare y θ b).norm_carc y.disk
  | append_singleton vs v ih =>
    rw [cds_append, cds_singleton, hf.dirDerivWithin_glow]
    exact ih (hf.diff _) (fun v h => hv v (by simp [h]))
      ((dirDerivWithin_price r r.tall_ge b _).mono
        (mul_le_of_le_one_right b.nonneg (angle (hv v (by simp)))))

end Problem
end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
