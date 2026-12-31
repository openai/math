module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.FrameEstimatesForStrongStrokes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.EReserve
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Weave
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve.Replay

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix
open Journey Pulse NonlinearStack Geo Material

/-! ## Replay interface -/

section
variable [Scale] [p : Params] [Farm] [Plan]

/-- The seat matches the shear and has clearance at its input frame. -/
structure License (S : Signal) (c : Seat) (s : Shear) (F : History) : Prop where
  wave : ∀ x ∈ Journey.W, S.k c x = s.key.k x
  launch : ∀ x ∈ Journey.W, S.amp c x = s.a x
  good : s.key.Good
  track : Track long true F
  clear : ∀ x ∈ Journey.W, OpenKey long F x s.key

/-- Cost conventions at latch and weak slots. Marker is
a latch, and can use the strong shear zero amplitude. -/
structure Fees (i : ES) (s : Shear) : Prop where
  strong : latch i → Strong s
  weak : ¬ latch i → ∀ x ∈ Journey.W, ‖s.a x‖ * s.key.fee 1 ≤ (pr 366)⁻¹

/-- Previous slots of a seat: skip weak, use latches,
and pull back any later stress. A marker (zero amplitude)
can be skipped, though still licensed. -/
inductive Trail (S : ES → Signal) (c : Seat) :
    ES → History → (History → History) → Prop where
  | root : Trail S c 0 long.F id
  | skip {k i F P} :
      Trail S c k F P → k.val + 1 = i.val → ¬ latch k →
      Trail S c i F P
  | latch {k i F P} (s) :
      Trail S c k F P → k.val + 1 = i.val → latch k →
      License (S k) (prior k c) s F →
      Trail S c i (s.advance long F) (fun T => P (s.pass long F T))
  | idle {k i F P} (s) :
      Trail S c k F P → k.val + 1 = i.val → Reserve.latch k →
      License (S k) (prior k c) s F → s.a = 0 →
      Trail S c i F P

/-- Individual stress script using transport through a trail. -/
def Script (S : ES → Signal) (i : ES) (c : Seat) (T : History) : Prop :=
  ∃ F P s, Trail S c i F P ∧ License (S i) c s F ∧ Fees i s ∧ T = P (unitProbe F s.key)

variable [StageGeometry] [Calendar] [BufferedCylinder.Day] [BufferedCylinder.Hall]
variable (l : Layout) (g : Paver) (S : ES → Signal) (T : ES → Strip Path)

/-- Woven apertures and stress prescriptions with scripts. -/
structure Cast : Prop where
  paver : l.Paves g
  heard (s i) : g.Heard l S (flag s) i
  script (i) : ∀ c ∈ l.seats i, Script S i c (T i c)

/-- Deployed island billing as prescribed. -/
structure Show (u : Isle world 16) : Prop extends Deployment u where
  weak (i) : (u.jar (embE i)).reed.weak = !latch i
  bill (i) {x q a} :
    x ∈ Journey.W → banner.Nice q → g.Pays l S i x q a →
    u.Bill (embE i) x (fun θ => q (x, θ))
      (fun t => (l.table i).total fun c => g.share S i x a c • T i c x t)

end

/-! ## Following an E aperture

Once we have chamber processions up through some slot, we know frames there:
on the buffer of a seat, the history is scripted. This same induction
also lets us pull a stress back through that prefix (for billing).
-/

abbrev pre (i : ES) := (embE i).castSucc
abbrev post (i : ES) := (embE i).succ

theorem post_le (i) : post i ≤ cut := i.isLt

theorem below_cut {i : Slot 16} (h : i.succ ≤ cut) : ∃ k, i = embE k :=
  ⟨⟨i, h⟩, Fin.ext rfl⟩

def index (i : Slot 16) : ES :=
  if h : i.val < 11 then ⟨i, h⟩ else 0

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke (Match child_idle)

/-! ### Sweep setup -/

variable [Scale] [p : Params]

wvariable Calendar StageGeometry Farm Plan

/-- Data including the script. -/
structure Play where
  l : Layout
  g : Paver
  S : ES → Signal
  T : ES → Strip Pulse.Path
  cast : Cast l g S T

namespace Play
variable (r : Play)
abbrev booth := r.g.band r.l r.S
abbrev Here := r.g.Here r.l

def rig : Chamber world 16 where
  start := 0
  shore := yard 6.05
  base := A
  booth := r.booth ∘ index

theorem rig_booth (i) : r.rig.booth (embE i) = r.booth i := by
  change r.booth (index (embE i)) = _
  rw [index, dite_eq_left (show (embE i).val < 11 from i.isLt)]
  rfl

abbrev isle := r.rig.isle

end Play

/-- Certificate at a site, through the node n. -/
structure Run (r : Play) (d : Stage) (x : Rack K 16) (n : Node 16) (z : Venue K) : Prop where
  procession : r.rig.Procession (flag d) (pantry d) 0 x n
  mem : z.1 ∈ Journey.W

variable {r : Play} {d : Stage} {x : Rack K 16} {n : Node 16} {z : Venue K}

namespace Run

variable (h : Run r d x n z)
include h
variable {m : Node 16} {i : ES} {c : Seat}

section
variable [HasStageBounds]

theorem site : z ∈ (flag d).S :=
  ⟨by change z.1 ∈ banner.W; rw [HasStageBounds.W]; exact h.mem, trivial⟩

theorem hears (a : r.Here i c z) : r.g.Hears r.l r.S (flag d) i c z :=
  (r.cast.heard d i).here h.site a

end

wvariable Datebook

theorem yard : z.1 ∈ world.W := Datebook.W.symm ▸ h.mem

theorem stride (hi : post i ≤ n) : r.rig.Advance (flag d) x (embE i) z (r.rig.swipe x (embE i) z) :=
  h.procession.stride _ (Fin.zero_le _) hi z h.yard

theorem speed (hm : m ≤ n) :
    EqOn (r.rig.speed x m z) (dirDerivWithin world.U 1 (r.rig.path x m z)) world.U := by
  intro t ht
  have e := (h.procession.follows m (Fin.zero_le _) hm).speed (t, z) ⟨ht, h.yard, trivial⟩
  rw [Pi.zero_apply, zero_mul, add_zero] at e
  exact e.symm

wvariable Tracks
variable {F : History}

omit [Datebook] in
theorem base : EqOn (r.rig.path x 0 z) (long.F z.1) world.U := by
  change EqOn (world.pathM z (r.isle.ref x r.isle.start).1) _ _
  rw [Isle.ref_start, Tracks.U]
  exact fun _ => Tracks.anchor _ h.mem z.2 _

theorem slope (hm : m ≤ n) (e : EqOn (r.rig.path x m z) (F z.1) world.U) :
    EqOn (r.rig.speed x m z) (long.rate F z.1) world.U := by
  intro t ht
  rw [h.speed hm ht]
  unfold Journey.rate
  rw [← Tracks.U]
  exact cds_congr e ht [1]

theorem identifies (hm : m ≤ n) (e : EqOn (r.rig.path x m z) (F z.1) world.U) :
    EqOn (world.pathF z (r.isle.ref x m)) (fun t => (F z.1 t, long.rate F z.1 t)) world.U :=
  fun _ ht => Prod.ext (e ht) (h.slope hm e ht)

wvariable Anchored

omit [Tracks] in
theorem idle (hi : post i ≤ n) (silent : EqOn (r.rig.swipe x (embE i) z).n 0 world.U) :
    EqOn (r.rig.path x (post i) z) (r.rig.path x (pre i) z) world.U :=
  (h.stride hi).child.trans (Stroke.child_idle silent Anchored.world_ok.ord Anchored.world_ok.start)

theorem forward (hi : post i ≤ n) {s : Shear}
    (e : Stroke.Match world.U (r.rig.swipe x (embE i) z) (s.stroke F z.1)) :
    EqOn (r.rig.path x (post i) z) (s.advance long F z.1) world.U := by
  unfold Shear.advance
  rw [← Tracks.start]
  exact (h.stride hi).child.trans (e.child Anchored.world_ok.ord Anchored.world_ok.start)

end Run

/-- For reading a stress bill at slot i. Available in an
unadjusted (dial-zero) walk. -/
structure Audit (r : Play) (d : Stage) (x : Rack K 16) (z : Venue K) (i : ES) : Prop where
  chain : r.isle.Chain (embE i) (flag d) z
  stroke (k) : r.isle.stroke (embE k) z = r.rig.swipe x (embE k) z
  speed (k) : r.isle.rate (embE k) z = r.rig.speed x (pre k) z

variable {i k : ES} {m : Node 16} {F : History} {P : History → History}
  {s : Shear} {c : Seat}

namespace Audit
variable (ha : Audit r d x z i)
include ha

theorem flat (hf : (r.rig.swipe x (embE k) z).Flat world.U (r.rig.speed x (pre k) z)) :
    (r.isle.stroke (embE k) z).Flat world.U (r.isle.rate (embE k) z) := by
  rw [ha.stroke, ha.speed]
  exact hf

theorem blank (lt : k < i) (idle : EqOn (r.rig.swipe x (embE k) z).n 0 world.U)
    {M} (paid : r.isle.Pays (embE i) z (post k) M) : r.isle.Pays (embE i) z (pre k) M := by
  apply ha.chain.blank (Fin.zero_le _) lt (.inr _) paid
  rw [ha.stroke]
  exact fun _ ht => idle ht

wvariable Tracks Anchored

theorem send (lt : k < i) (active : (flag d).Active (embE k) z)
    (hf : (r.rig.swipe x (embE k) z).Flat world.U (r.rig.speed x (pre k) z))
    (e : Stroke.Match world.U (r.rig.swipe x (embE k) z) (s.stroke F z.1)) {M : History}
    (paid : r.isle.Pays (embE i) z (post k) (M z.1)) :
    r.isle.Pays (embE i) z (pre k) (s.pass long F M z.1) := by
  refine ha.chain.congr (ha.chain.pass (Fin.zero_le _) lt active (ha.flat hf) paid) ?_
  unfold Shear.pass
  rw [ha.stroke, ← Tracks.start]
  exact e.pass Anchored.world_ok.ord Anchored.world_ok.start _

end Audit

/-! ### Induction on the script -/

section
variable (r d x z i m F P)

/-- At a node along the script of slot i: the path there
is prescribed. Under an audit, any stress paid there is also
paid at the root, after applying the prescribed transports. -/
structure OnScript : Prop where
  path : EqOn (r.rig.path x m z) (F z.1) world.U
  pull : Audit r d x z i →
    ∀ M : History, r.isle.Pays (embE i) z m (M z.1) → r.isle.Pays (embE i) z 0 (P M z.1)

end

namespace Run
variable (h : Run r d x n z)
include h

wvariable HasStageBounds

theorem wave (a : r.Here k c z) (l : License (r.S k) c s F) :
    (r.booth k).k z = s.key.k z.1 :=
  (h.hears a).k.trans (l.wave _ h.mem)

omit h [HasStageBounds] in
theorem no_turn (lat : latch k) : (r.booth k).reed.turn (x (embE k)) z = 1 := by
  have hw : ¬ (r.booth k).reed.weak := by change ¬ (!latch k) = true; simp [lat]
  rw [Reed.turn, ite_eq_right hw]
  rfl

wvariable Datebook

theorem covector (hk : post k ≤ n) (a : r.Here k c z) (l : License (r.S k) c s F) :
    (r.rig.swipe x (embE k) z).k = s.key.k z.1 := by
  rw [(h.stride hk).k, r.rig_booth]
  exact h.wave a l

wvariable Anchored

omit [HasStageBounds] in
theorem blank (hk : post k ≤ n) (lt : k < i)
    (hs : OnScript r d x z i (pre k) F P) (e : EqOn (r.rig.swipe x (embE k) z).n 0 world.U) :
    OnScript r d x z i (post k) F P :=
  ⟨(h.idle hk e).trans hs.path, fun ha M hp => hs.pull ha M (ha.blank lt e hp)⟩

wvariable HarmonicTransfer.FarApart Planned Tracks
variable [Kit]

section
variable (hk : post k ≤ n) (a : r.Here k c z) (l : License (r.S k) c s F)
    (e : EqOn (r.rig.path x (pre k) z) (F z.1) world.U)
include hk a l e

omit [Anchored] in
theorem flat : (r.rig.swipe x (embE k) z).Flat world.U (r.rig.speed x (pre k) z) := by
  intro t ht u v hu hv
  rw [h.covector hk a l] at hu hv
  change u ⬝ᵥ (DifferentialLayer.beta (r.rig.path x (pre k) z t, r.rig.speed x (pre k) z t) *ᵥ v) = 0
  rw [e ht, h.slope (Fin.castSucc_lt_succ.le.trans hk) e ht]
  exact (l.clear _ h.mem).flat h.mem l.good (Tracks.U ▸ ht) hu hv

/-- The step matches the flash, with the actual launch
amplitude (including its dial and angular shape). -/
theorem flash {b : 𝓡}
    (hb : (r.booth k).reed.turn (x (embE k)) z * (r.booth k).dv z = b) :
    Stroke.Match world.U (r.rig.swipe x (embE k) z) (light F s.key z.1 b) := by
  refine Match.flash e (h.covector hk a l) ?_ (Stroke.flash_flash _ _ _ _)
  apply ((h.flat hk a l e).tangent_n_iff (h.stride hk).good Anchored.world_ok.start _).mp
  rw [kx_eq h.mem]
  have ht := (h.stride hk).tangent
  rw [r.rig_booth, Booth.g, hb] at ht
  exact ht

end

/-- Being on the later buffer forces *exact* launch now. This is where
nesting and full latch slopes on plateaus enter. -/
theorem plateau (a : r.Here i c z)
    (hk : post k ≤ n) (lt : k < i) (lat : latch k)
    (l : License (r.S k) (prior k c) s F) (e : EqOn (r.rig.path x (pre k) z) (F z.1) world.U) :
    (flag d).Active (embE k) z ∧ (r.rig.swipe x (embE k) z).Flat world.U (r.rig.speed x (pre k) z) ∧
      Stroke.Match world.U (r.rig.swipe x (embE k) z) (s.stroke F z.1) := by
  obtain ⟨earlier, active, dv⟩ := (h.hears a).prior k lt lat
  refine ⟨active, h.flat hk earlier l e, h.flash hk earlier l e ?_⟩
  rw [no_turn lat, one_mul]
  exact dv.trans (l.launch _ h.mem)

/-- With the later seat fixed, run through the prefix,
simultaneously forwards on frames and (conditionally under Audit)
backwards on bills. -/
theorem follows_script (a : r.Here i c z) (hi : pre i ≤ n)
    (script : Trail r.S c i F P) : OnScript r d x z i (pre i) F P := by
  suffices ∀ {k F' P'}, Trail r.S c k F' P' → k ≤ i →
      OnScript r d x z i (pre k) F' P' from this script le_rfl
  have bounds {k j : ES} (e : k.val + 1 = j.val) (hj : j ≤ i) :
      pre j = post k ∧ k < i ∧ post k ≤ n := by
    have lt : k < i := e.trans_le hj
    exact ⟨Fin.ext e.symm, lt, le_trans lt hi⟩
  intro k F' P' t
  induction t with
  | root => exact fun _ => ⟨h.base, fun _ _ hp => hp⟩
  | skip _ step weak ih =>
    intro hj
    obtain ⟨eq, lt, hk⟩ := bounds step hj
    rw [eq]
    exact h.blank hk lt (ih lt.le) ((h.stride hk).dormant ((h.hears a).apart _ lt weak)).1
  | latch s _ step lat l ih =>
    intro hj
    obtain ⟨eq, lt, hk⟩ := bounds step hj
    rw [eq]
    have hs := ih lt.le
    obtain ⟨act, hf, e⟩ := h.plateau a hk lt lat l hs.path
    exact ⟨h.forward hk e, fun ha M paid => hs.pull ha _ (ha.send lt act hf e paid)⟩
  | idle s _ step lat l zero ih =>
    intro hj
    obtain ⟨eq, lt, hk⟩ := bounds step hj
    rw [eq]
    have hs := ih lt.le
    refine h.blank hk lt hs ((h.plateau a hk lt lat l hs.path).2.2.n.trans ?_)
    intro t _
    simp [Shear.stroke, light_n, zero]

/-- The terminal probe itself agrees: it only sees the key
and incoming frame; exact amplitude isn't needed here. -/
theorem delivers (a : r.Here i c z) (hi : post i ≤ n) (ha : Audit r d x z i) :
    r.isle.Pays (embE i) z 0 (r.T i c z.1) := by
  obtain ⟨F, P, s, t, l, _, eq⟩ := r.cast.script i c a.1
  rw [eq]
  have hs := h.follows_script a (Fin.castSucc_lt_succ.le.trans hi) t
  refine hs.pull ha _ (ha.chain.congr
    (ha.chain.terminal (ha.flat (h.flat hi a l hs.path))) ?_)
  rw [ha.stroke]
  intro u hu
  unfold Isle.unit
  simp only [Stroke.L, Stroke.K, h.covector hi a l,
    show (r.rig.swipe x (embE i) z).F u = _ from hs.path hu,
    ← show (E.frame z.1).kx = asymptoticUnitVec 2 from kx_eq h.mem]
  rfl

end Run

theorem Play.amp : r.isle.amp (embE i) = (r.booth i).reed.v :=
  congrArg (fun b => b.reed.v) (r.rig_booth i)

theorem Play.weak : (r.isle.jar (embE i)).reed.weak = !latch i :=
  congrArg (fun b => b.reed.weak) (r.rig_booth i)

theorem audit (walk : r.rig.Walk (flag d) (pantry d) 0 0 cut)
    (chain : r.isle.Chain (embE i) (flag d) z) : Audit r d 0 z i := by
  refine ⟨chain, fun k => (walk.swipe_eq _ (Fin.zero_le _) (post_le k) z).symm,
    fun k => ?_⟩
  change world.pathM z (r.rig.rest (pre k)).2 = _
  rw [walk.rest _ (Fin.zero_le _) (post_le k)]

wvariable HarmonicTransfer.FarApart Planned HasStageBounds Anchored Datebook Tracks
variable [Kit]

/-- Combine these unit bills using the paver's share accounting. -/
theorem Play.bill [Isle.Theory]
    (ready : r.isle.Ready banner (pantry .duo) terms (p.B 330) cut)
    (walk : r.rig.Walk (flag .duo) (pantry .duo) 0 0 cut)
    (i) {y q a} (hy : y ∈ Journey.W) (nice : banner.Nice q)
    (pays : r.g.Pays r.l r.S i y q a) :
    r.isle.Bill (embE i) y (fun θ => q (y, θ))
      (fun t => (r.l.table i).total fun c => r.g.share r.S i y a c • r.T i c y t) := by
  have book := ready.book (Fin.zero_le _) (post_le i)
    (show y ∈ world.W from Datebook.W.symm ▸ hy)
  have hw : y ∈ banner.W := HasStageBounds.W.symm ▸ hy
  refine (r.cast.heard .duo i).holds hw book r.amp nice pays ?_
  intro c θ hc _ hv
  have h : Run r .duo 0 cut (y, θ) := ⟨walk.toProcession, hy⟩
  refine h.delivers hc (post_le i) (audit walk (book.chain θ ?_))
  rw [Play.amp]
  exact hv

end PressureFeedback.CoupledStages.Reserve.Replay

end

end OAI.MathematicalPhysics.NavierStokes
