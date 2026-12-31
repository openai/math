module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Segment response implies oscillator inversion

Reduction step for calibration. First, path decomposition by ruling branches:
a liftability test on each branch suffices for the joint path requirements.
Then `Prepared` and `Prelude`: for the main law it will suffice to check
geometric, liftability and tracking conditions mode by mode. This uses
the coupling between segment responses and window inversion formulas in
`Axis.RingTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Path decomposition -/

section

open Axis ZoomCalc

variable [Zoom]

namespace Pathed

variable {i : Type} [Finite i] {u v : Kernel i}

theorem zero : Pathed (0 : Kernel i) := by
  refine ⟨Empty, inferInstance, Empty.elim, fun _ _ _ _ => ?_⟩
  simp

theorem add (h : Pathed u) (j : Pathed v) : Pathed (u + v) := by
  obtain ⟨ι, _, p, hp⟩ := h
  obtain ⟨κ, _, q, hq⟩ := j
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim p q, fun k hk f hf => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, hp hk hf, hq hk hf, Fintype.sum_sum_type]
  rfl

theorem sum {ι : Type} [Fintype ι] {f : ι → Kernel i}
    (h : ∀ j, Pathed (f j)) : Pathed (∑ j, f j) :=
  Finset.sum_induction f Pathed (fun _ _ => add) zero (fun j _ => h j)

theorem point {g : Clock i → K4 → K4} {l : Clock i → K4 → KM → KM}
    (hg : Clock.LiftsSeq g) (hl : Clock.LiftsSeq (fun k => Function.uncurry (l k)))
    (lin : ∀ k x, IsLinearMap KC (l k x)) :
    Pathed (fun k f x => l k x (f (g k x))) := by
  let p : Path i := {
    move := fun k x _ => g k x
    b := fun k x _ => l k x
    lin := fun k _ x _ => lin k x
    lifts := hg.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ h => h)
    field := hl.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd))
      (fun _ h => h)
  }
  refine ⟨Unit, inferInstance, fun _ => p, fun k _ f _ => ?_⟩
  funext x
  simp only [Fintype.sum_unique, Path.op, Kernel.path, p, integralZ_const,
    boxZ_mass_k, sub_zero, one_smul]

theorem stroke [IntegrationTheory] {a b : Clock i → K4 → K}
    {g : Clock i → K4 × K → K4} {l : Clock i → K4 → K → KM → KM}
    (ha : Clock.LiftsSeq a) (hb : Clock.LiftsSeq b) (hg : Clock.LiftsSeq g)
    (hl : Clock.LiftsSeq (fun k (z : K4 × K × KM) => l k z.1 z.2.1 z.2.2))
    (lin : ∀ k x t, IsLinearMap KC (l k x t)) :
    Pathed (fun k f x => ∫ᶻ t in (a k x).. (b k x), l k x t (f (g k (x, t)))) := by
  let m k x := Cart.boxMap (a k x) (b k x)
  have d : Clock.LiftsSeq (fun k x => b k x - a k x) := hb.sub ha
  have hm : Clock.LiftsSeq (fun k (z : K4 × K) => m k z.1 z.2) :=
    (ha.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ h => h)).add
      ((d.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ h => h)).mul LiftsOn.id.snd.snd)
  let p : Path i := {
    move := fun k x t => g k (x, m k x t)
    b := fun k x t y => (b k x - a k x) • l k x (m k x t) y
    lin := fun k _ x t => ⟨
      fun u v => by rw [(lin ..).map_add, smul_add],
      fun c u => by rw [(lin ..).map_smul, smul_comm]⟩
    lifts := hg.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair hm)) (fun _ h => h)
    field := (d.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ h => h)).smul
      (hl.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        ((hm.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.fst))
          (fun _ h => h)).pair LiftsOn.id.snd.snd.snd))) (fun _ h => h))
  }
  refine ⟨Unit, inferInstance, fun _ => p, fun k hk f hf => ?_⟩
  funext x
  simp only [Fintype.sum_unique, Path.op, Kernel.path, p, integralZ_smul]
  rw [boxZ_eq_unitZ, Cart.content_k]
  · rfl
  · exact hl.comp ((LiftsOn.const k).pair ((LiftsOn.const x).pair (LiftsOn.id.pair
      (hf.comp (hg.comp ((LiftsOn.const k).pair ((LiftsOn.const x).pair LiftsOn.id)) (fun _ _ => hk))
        (fun _ _ => Set.mem_univ _))))) (fun _ _ => hk)

end Pathed

open DSL Head

/-- A segment selected for given frequency and point. -/
structure Dock extends Window.Segment where
  atRoot : K
  coef : KC

namespace Dock

variable (d : Dock)

def point (o : Use) (y : KM) : KM := d.coef • (d.pulse d.atRoot).point o y

def ink (o : Use) (c : K) (t : K) (y : KM) : KM :=
  d.coef • (d.pulse d.atRoot).emit ((c : KC) • (d.pulse t).send o y)

def low := d.wing.low d.l
def high := d.wing.high d.l
def red (t) := d.ink .C (-d.wing.tick d.l t) t
def blue (t) := d.ink .T (d.wing.latch d.l t) t
def green (t) := d.ink .T (1 - d.wing.latch d.l t) t

def op (o : Use) (f : MF) : KM := d.coef • d.eval o f d.atRoot

variable (h : ∀ t, (d.pulse t).Linear)
include h

theorem point_linear (o) : IsLinearMap KC (d.point o) :=
  linear_smul ((h _).point o) _

theorem ink_linear (o c t) : IsLinearMap KC (d.ink o c t) :=
  linear_smul (linear_comp (h _).emit (linear_smul ((h t).send o) (c : KC))) _

private theorem paint (a b : K) (o) (c : K → K) (f : MF) :
    ∫ᶻ t in a..b, d.ink o (c t) t (f (d.pos t)) =
      d.coef • (d.pulse d.atRoot).emit
        (∫ᶻ t in a..b, (c t) • (d.pulse t).send o (f (d.pos t))) := by
  have r (x : K) (v : SW.Lane KC) : (x : KC) • v = x • v := algebraMap_smul KC x v
  simp only [ink, r]
  exact (map_integralZ _ _ (((linear_smul (h d.atRoot).emit d.coef).mk' _).restrictScalars K)).symm

theorem opC (f) :
    d.op .C f = d.point .C (f (d.pos d.atRoot)) +
      ∫ᶻ t in d.low..d.high, d.red t (f (d.pos t)) := by
  have r (v : K → SW.Lane KC) :
      d.wing.carry d.l .C v d.atRoot =
      ∫ᶻ t in d.low..d.high, d.wing.tick d.l t • v t := by
    funext i; rw [integralZ_apply]; rfl
  simp only [op, point, red, Window.Segment.eval, Pulse.eval, r]
  rw [d.paint h _ _ _ (fun t => -d.wing.tick d.l t)]
  simp only [neg_smul, integralZ_neg, (h _).emit.map_neg, smul_neg, smul_add,
    Function.comp_apply, sub_eq_add_neg]

theorem opT (f) :
    d.op .T f = d.point .T (f (d.pos d.atRoot)) +
      ((∫ᶻ t in d.low..d.atRoot, d.blue t (f (d.pos t))) +
       (∫ᶻ t in d.high..d.atRoot, d.green t (f (d.pos t)))) := by
  have r (v : K → SW.Lane KC) :
      d.wing.carry d.l .T v d.atRoot =
      (∫ᶻ t in d.low..d.atRoot, d.wing.latch d.l t • v t) +
      (∫ᶻ t in d.high..d.atRoot, (1 - d.wing.latch d.l t) • v t) := by
    funext i
    rw [Pi.add_apply, integralZ_apply, integralZ_apply]
    rfl
  simp only [op, point, blue, green, Window.Segment.eval, Pulse.eval, r, Function.comp_apply]
  rw [d.paint h, d.paint h _ _ _ (fun t => 1 - d.wing.latch d.l t),
    (h _).emit.map_add, smul_add, smul_add]

omit h

variable {i : Type} [Finite i]

structure Sings (r : Clock i → K4 → Dock) : Prop where
  root : Clock.LiftsSeq (fun k x => (r k x).atRoot)
  low : Clock.LiftsSeq (fun k x => (r k x).low)
  high : Clock.LiftsSeq (fun k x => (r k x).high)
  pos : Clock.LiftsSeq (fun k (z : K4 × K) => (r k z.1).pos z.2)
  point (o) : Clock.LiftsSeq (fun k (z : K4 × KM) => (r k z.1).point o z.2)
  red : Clock.LiftsSeq (fun k (z : K4 × K × KM) => (r k z.1).red z.2.1 z.2.2)
  blue : Clock.LiftsSeq (fun k (z : K4 × K × KM) => (r k z.1).blue z.2.1 z.2.2)
  green : Clock.LiftsSeq (fun k (z : K4 × K × KM) => (r k z.1).green z.2.1 z.2.2)

theorem Sings.pathed [IntegrationTheory] {r : Clock i → K4 → Dock}
    (s : Sings r) (lin : ∀ k x t, ((r k x).pulse t).Linear) (o) :
    Pathed (fun k f x => (r k x).op o f) := by
  have p := Pathed.point (g := fun k x => (r k x).pos (r k x).atRoot)
    (s.pos.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair s.root)) (fun _ h => h))
    (l := fun k x => (r k x).point o) (s.point o)
    (fun k x => (r k x).point_linear (lin k x) _)
  cases o with
  | C =>
    simp only [opC _ (lin _ _)]
    have r₀ := Pathed.stroke s.low s.high s.pos
      (l := fun k x => (r k x).red) s.red (fun k x t => (r k x).ink_linear (lin k x) ..)
    have h := p.add r₀
    exact h
  | T =>
    simp only [opT _ (lin _ _)]
    have b := Pathed.stroke s.low s.root s.pos
      (l := fun k x => (r k x).blue) s.blue (fun k x t => (r k x).ink_linear (lin k x) ..)
    have g := Pathed.stroke s.high s.root s.pos
      (l := fun k x => (r k x).green) s.green (fun k x t => (r k x).ink_linear (lin k x) ..)
    have h := p.add (b.add g)
    exact h

end Dock

namespace Kit

variable [Request] [Design] [Forecast] {m : Menu} [E.Size] (k : Kit m K)

def dock (j : Branch) (i : Mode m K) (x : K4) : Dock :=
  let r := score i
  let c := (k.wing r).chart
  let a := c.back j x
  { k.segment r (whistle i) a.1 with
    atRoot := a.2
    coef := k.cut x * flare 1 (c.pad x) * c.share j x * k.shade r a }

def buzzMat (i : Mode m K) (x : K4) : KM → KM :=
  if pure (score i) (whistle i) then k.ttOp (score i) x else 0

theorem linear_buzzMat (i x) : IsLinearMap KC (k.buzzMat i x) := by
  unfold buzzMat
  split
  · exact k.linear_ttOp _ _
  · exact linear_zero

theorem buzz_eq : k.buzz = Kernel.localOp k.buzzMat := by
  funext i y x
  simp only [buzz, buzzMat, Kernel.localOp]
  split <;> rfl

theorem linear_buzz (i) : IsLinearMap KC (k.buzz i) := by
  rw [buzz_eq]
  exact ⟨fun _ _ => funext fun x => (k.linear_buzzMat i x).map_add ..,
    fun _ _ => funext fun x => (k.linear_buzzMat i x).map_smul ..⟩

/-- Liftability tests for decomposition. -/
structure Tune : Prop where
  sings (j) : Dock.Sings (k.dock j)
  buzz : Clock.LiftsSeq (fun i => Function.uncurry (k.buzzMat i))

variable {k} (h : k.Tune)
include h

theorem Tune.pathBuzz : Pathed k.buzz := by
  rw [buzz_eq]
  exact Pathed.point (g := fun _ x => x) LiftsOn.id.snd h.buzz k.linear_buzzMat

variable [IntegrationTheory]

theorem Tune.path (o) : Pathed (fun i => k.op (score i) (whistle i) o) := by
  let f (j) : Kernel (Fin (dim m)) := fun i y x => (k.dock j i x).op o y
  have e : (fun i => k.op (score i) (whistle i) o) = ∑ j, f j := by
    funext i y x
    simp only [op, Finset.sum_apply, f, Dock.op, dock, mul_smul, Finset.smul_sum]
  rw [e]
  exact .sum (fun j => (h.sings j).pathed (fun _ _ _ => k.linear_pulse ..) _)

variable [GenericTheory]

theorem Tune.nylonBuzz : Nylon k.buzz :=
  h.pathBuzz.nylon (fun _ _ => k.linear_buzz _)

theorem Tune.nylon (o) : Nylon (fun i => k.op (score i) (whistle i) o) :=
  (h.path o).nylon (fun _ _ => k.linear_op ..)

end Kit

end

/-! ## Per-mode checks -/

namespace Skin

open DSL Axis ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} [E.Size]

/-- Data for the calibration proof at one mode. -/
structure Prepared (s : Skin m) (i : Mode m K) : Prop extends Responsive s i where
  good : (s.window i).Good
  anchor : ((score i) (score i).anchor).play
  lined (z) :
    Kit.pure (score i) (whistle i) → z ∈ (s.window i).S →
      let a := s.boost (score i) z
      (s.kit.wing (score i)).Lined a.1 (s.rail (score i) (whistle i) z)
  send (l o y) : Lifts y →
    let g := s.kit.segment (score i) (whistle i) l
    Lifts (fun t => (g.pulse t).send o (y (g.pos t)))
  support {y} : (∀ x, x ∉ s.plan.face i → y x = 0) →
    ∀ x, x ∉ s.plan.face i → ∀ o, s.kit.op (score i) (whistle i) o y x = 0

namespace Prepared

variable {s : Skin m} {i : Mode m K}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "k" => s.kit
local notation "rail₀" => s.rail r η

variable (h : s.Prepared i)
include h

theorem cover {x} (hx : x ∈ s.plan.face i) :
    ∃ z ∈ (w).S, (w).chart z = x := by
  obtain ⟨a, ha, rfl⟩ := hx.2.2 _ h.anchor
  obtain ⟨z, rfl⟩ := h.boost.2 a
  exact ⟨z, ⟨ha, hx⟩, rfl⟩

theorem respects {y} (hy : s.plan.OnFace i y) (o) :
    s.plan.OnFace i ((k).op r η o y) := by
  intro x hx
  refine ⟨s.width r η, ?_⟩
  intro x' hx'
  have hn : x' ∉ s.plan.face i := fun hx'' => hx (h.face hx'' (mem_disc.mp hx').sub_symm)
  exact h.support (fun _ hy' => (hy _ hy').mem) x' hn o

variable {z : K4}

omit h in
private theorem rail_yes (hp : Kit.pure r η) :
    (w).rail z = some (rail₀ z) :=
  ite_eq_left hp

omit h in
private theorem slide (u) :
    s.boost r ((rail₀ z).curve u) = ((s.boost r z).1, u) :=
  boost_slide ..

theorem tuned (hp : Kit.pure r η) (hz : z ∈ (w).S) :
    (w).Tuned (rail₀ z) ((k).segment r η (s.boost r z).1) where
  channel := (h.channel hp _ hz).1
  lined := h.lined z hp hz
  pos t _ := by
    change _ = (s.b.chart (r).anchor).pos (s.boost r ((rail₀ z).curve t))
    rw [slide]; rfl
  send := h.send _
  tone := by
    refine ⟨1, one_ne_zero, ?_⟩
    intro t ht
    have ht' := (h.good.rail (pure_sec hp) _ hz _ (rail_yes hp)).maps ht
    change (k).pulse r η ((s.boost r z).1, t) = _
    rw [← slide, (k).pulse_along _ _ _ hp]
    dsimp only
    rw [Window.toned, h.phase hp _ ht', ← h.pixel _ ht', div_one, one_div]
    have e (a : K) : star (KC.phase a) = (KC.phase a)⁻¹ :=
      (KC.conj_phase a).trans (KC.phase_neg a)
    rw [show ∀ a, star (s.b.sing r true (r).anchor a) = _ from fun _ => e _]
    rfl

variable {y f : MF} (hy : Lifts y) (hf : Lifts f)
include hy hf

local notation "ans" => (s.kit.harp.C i y - s.kit.harp.T i f)

private theorem usesLocal (hz : z ∈ (w).S) (hp : Kit.pure r η = false) :
    (w).UsesLocal z ((k).pulse r η (s.boost r z)) y f ans := by
  change (k).op r η .C y ((s.b.chart (r).anchor).pos (s.boost r z)) -
    (k).op r η .T f ((s.b.chart (r).anchor).pos (s.boost r z)) = _
  rw [h.response _ hz hy, h.response _ hz hf,
    (k).segment_local _ _ _ hp, (k).segment_local _ _ _ hp, ← smul_sub]
  rfl

private theorem usesSegment (hz : z ∈ (w).S) (hp : Kit.pure r η) :
    (w).UsesSegment (rail₀ z) ((k).segment r η (s.boost r z).1) y f ans := by
  refine (h.good.rail (pure_sec hp) _ hz _ (rail_yes hp)).near.mono ?_
  intro t ht
  let x := (s.b.chart (r).anchor).pos ((s.boost r z).1, t)
  have e : (w).taper ((rail₀ z).curve t) = (k).cut x := by
    change (((k).cut ((s.b.chart (r).anchor).pos
      (s.boost r ((rail₀ z).curve t)))) : KC) = _
    rw [slide]
  change (k).op r η .C y x - (k).op r η .T f x = _
  rw [e, h.response _ ht hy, h.response _ ht hf, ← smul_sub]

theorem answers [RingTheory] : (w).Answers y f ans where
  virtual hs z hz := by
    apply RingTheory.virtual h.good hs hz
    change (r).sec = false at hs
    have hu := h.usesLocal hy hf hz (by simp [Kit.pure, hs])
    rw [(k).pulse_virtual _ _ _ hs] at hu
    rw [← h.pixel _ hz]
    exact hu
  plugged hs z hz hr := by
    apply RingTheory.plugged h.good hs hz
    change (r).sec = true at hs
    have hp : Kit.pure r η = false := by
      cases hp : Kit.pure r η with
      | false => rfl
      | true => rw [rail_yes hp] at hr; contradiction
    have hu := h.usesLocal hy hf hz hp
    rw [(k).pulse_plugged _ _ _ hs hp] at hu
    rw [← h.pixel _ hz]
    exact hu
  along hs z hz p hr := by
    change (if Kit.pure r η then some (rail₀ z) else none) = _ at hr
    split at hr
    · rename_i hp
      obtain rfl := Option.some.inj hr
      exact RingTheory.along h.good hs hz (rail_yes hp) (h.tuned hp hz) hy hf
        (h.usesSegment hy hf hz hp)
    · contradiction

end Prepared

open T.Glide

/-- Internal ledger collected to prove Armor. -/
structure Prelude (s : Skin m) (a : Ann K) : Prop where
  prepared (i) : s.plan.Has i → s.Prepared i
  tune : s.kit.Tune
  cost : 0 ≤ s.cost
  fee : 0 < s.fee
  width (r η) : s.width r η ≤ s.baseWidth
  bounded : Clock.Bounded s.plan.range
  entropy : Clock.Weight s.plan.range s.cost
  weather {g} : s.Weather a g → ∀ i, s.plan.Has i →
    ∀ l ∈ s.Λ, (s.window i).Fits l g

variable [IntegrationTheory] [GenericTheory] [Theory] [RingTheory]

theorem Prelude.armor {s : Skin m} {a d}
    (h : s.Prelude a) (b : s.Setting a d) : s.Armor a where
  pathC := h.tune.path _
  pathT := h.tune.path _
  pathBuzz := h.tune.pathBuzz
  nylonC := h.tune.nylon _
  nylonT := h.tune.nylon _
  nylonBuzz := h.tune.nylonBuzz
  weather hw := ⟨hw.regular, hw.symm, hw.negative, by
    intro i hi w hw'
    change w = _ at hw'
    subst w
    exact h.weather hw i hi⟩
  issued := {
    entropy := h.entropy
    cost := h.cost
    fee := h.fee
    width := h.width
    responds := fun i hi => (h.prepared i hi).toResponsive
    zero := b.zero
    C := (h.tune.nylon _).toGood
    T := (h.tune.nylon _).toGood
    buzz := h.tune.nylonBuzz.toGood
    calibrated := {
      nonempty := b.lambda.1
      bounded := h.bounded
      good := by
        intro i hi w hw
        change w = _ at hw
        subst w
        exact (h.prepared i hi).good
      cover := fun i hi _ hx => ⟨_, rfl, (h.prepared i hi).cover hx⟩
      C_safe := Theory.good_safe (h.tune.nylon _).toGood
      T_safe := Theory.good_safe (h.tune.nylon _).toGood
      respects := by
        intro i hi y hy _
        exact ⟨(h.prepared i hi).respects hy _, (h.prepared i hi).respects hy _⟩
      answers := by
        intro i hi y f _ hy _ hf w hw
        change w = _ at hw
        subst w
        exact (h.prepared i hi).answers hy hf
      extra_zero := by
        intro i _ _ x _
        rw [Clock.mode_zero]
        unfold strip
        simp only [Pi.zero_apply, mul_zero]
        exact .const _
      extra_sub := by
        intro f g hf hg i hi m x hx
        rw [Clock.mode_sub]
        unfold strip
        simp only [Pi.sub_apply, mul_sub]
        exact (hf.extra i hi m x hx).sub (hg.extra i hi m x hx)
    }
  }

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
