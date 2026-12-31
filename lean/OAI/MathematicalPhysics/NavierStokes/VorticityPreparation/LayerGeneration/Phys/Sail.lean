module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Ledger
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.SplittingAndLaunch
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Sonar
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.TransportBoundsAndLocalization

/-!
# After release

Continuing the physical simulation from release up to candidate end times.
This file sets up the fields, solvability predicates, high order estimates
and outer (real) continuation/bootstrap criterion. In later modules (in
particular `Cruise`) we will exploit a tiny complex disk parametrizing
simulations, and use derivatives in closing the bootstrap.

* `blanket` — upper bounds a transport if the drift is mild (`Calm`).
  Local-frame propagation at low order, plus tame estimates for high orders.
* `Tour.Sail` — classical solvability past release at an individual (real or
  complex) parameter. All three component impulses Lie transported;
  total vorticity their sum (of curls).
* `Tour.Coast` adds low-order mildness bounds. Implies high bounds on the drift
  (`air`) and all three impulses and curls (`level`).
* `Tour.Harbor.run` — real bootstrap.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

open Chamber

section Coarse
/-! ## Coarse transport estimates -/

open LP

variable {d : Rigging} {s : Segment} {p : TierBudgets}
  {K : Type} [RCLike K] {ν : K} {v : VF K} {k j : ℕ} {A : ℝ}

/-- Drift error relative to reference. -/
def error (d : Rigging) (v : VF K) (t : ℝ) :=
  v t - ofRealVec K ∘ d.H t

/-- The low-order control needed for crude high derivative bounds. -/
structure Calm (d : Rigging) (I : Set ℝ) (v : VF K) : Prop where
  div : ∀ t ∈ I, coordDivergence (v t) = 0
  diff : ∀ t ∈ I, JetBoundOn 1 1 1 (error d v t) univ (d.p.tierBudget 117200)⁻¹
  imag : ∀ t ∈ I, ∀ x, ‖imVec K (v t x)‖ ≤ d.p.V⁻¹ / d.p.tierBudget 0

lemma Calm.mono {I J} (h : Calm d I v) (hs : J ⊆ I) : Calm d J v :=
  ⟨fun _ ht => h.div _ (hs ht), fun _ ht => h.diff _ (hs ht), fun _ ht => h.imag _ (hs ht)⟩

lemma Baking.all (h : Baking p K k j) (q : Kind) :
    Chamber.TameTr (q.lie (K := K)) k (p.tierBudget j) := by
  cases q
  · exact h.impulse
  · exact h.vorts
  · exact h.passive

/-- Crude bounds beyond release on scalar, impulse, and vorticity. -/
lemma blanket (q : Kind) (i : ℕ) (r : Runway d s)
    (wet : Wet d.p ν) (calm : Calm d s.I v)
    (hv : Band false d.L s.I k v (d.p.tierBudget i)) {F f}
    (hf : CxPer k d.L f s.I)
    (he : TransportEquation q.lie (fun _ => ν) v F f s.I)
    (hF : Band false d.L s.I k F (d.p.tierBudget i))
    (hi : bcNorm k (f s.a) ≤ d.p.tierBudget i) (oven : Baking d.p K k (i + 1))
    (lo : 251000 ≤ i := by omega) (up : i < 300000 := by omega) :
    Band true d.L s.I k f (d.p.tierBudget (i + 2)) := by
  have b : d.p.tierBudget i ≤ d.p.tierBudget (i + 1) := cashMono _ (by omega)
  have c : d.p.tierBudget (i + 2) < d.p.bond 155000 :=
    lt_of_le_of_lt (cashMono d.p (j := 300002) (by omega)) (by payfund [])
  have b' : d.p.tierBudget i ≤ d.p.bond 155000 := cashMono _ (by omega)
  refine Band.ofBc hv.clip isCompact_Icc hf ?_
  have := oven.order
  -- Bootstrap. The tame estimate runs off a sup bound; to get one from
  -- `Cover.coarse` we do need a (large) prior high derivative bound.
  refine (Buffer.le (hf.continuousOn_bcNorm hv.pos) continuousOn_const continuousOn_const
    (fun _ _ => c)).boot (hi.trans b') ?_
  intro t ht hf'
  let s' := s.stop t
  have hs : s'.I ⊆ s.I := Icc_subset_Icc_right ht.2
  have r' := r.mono ht.1 hs
  have f₂ := (Band.ofBc hv.clip isCompact_Icc (hf.mono hs) hf').down 2
  let a := Air.one d.p (fun _ => ν) v
  have o : Office d.p (arena d) s' a :=
    ⟨r'.good, r.ok.arena _, Air.Good.one (hv.mono hs).one (calm.mono hs).div
      (continuousOnR_of_continuousOn continuousOn_const) (fun _ _ => wet)⟩
  have g : (Load.one (k := q) f F).Good d.p (arena d) s' a :=
    .one f₂.two (fun _ => f₂.small le_rfl) (he.mono hs)
  have cover : Cover d.p (arena d) s' a (fun _ _ => True) (fun _ _ => True) :=
    cover_unit (fun _ hw x => ⟨calm.imag _ (hs hw) x, by simp [a]; pay []⟩)
  have coarse := cover.coarse o g r'.ground (fun _ hw x _ =>
      have j := calm.diff _ (hs hw) x trivial
      MildAt.of_small rfl (j.norm_le.trans (by payfund []))
        ((j.fderiv_le one_pos le_rfl).trans (by payfund [])))
    (A := d.p.tierBudget i) (.inl (by pay []))
    (fun x _ => Load.one_bound (((hf.slice s.a ⟨le_rfl, r.le⟩).jetOn hv.pos
      x trivial).norm_le.trans hi))
    (fun _ hw x _ => Load.one_force (hF.sup (hs hw) x))
  refine (bake oven (oven.all q) (by omega) wet ((hv.mono hs).weaken b)
    ((hF.mono hs).weaken b) (hf.mono hs) (he.mono hs) (hi.trans b) ?_).bc ⟨ht.1, le_rfl⟩
  intro w hw x
  refine (coarse w hw x trivial).2.trans ?_
  have d1 := r'.ground.range w hw
  have d2 := (r'.ground.range s'.a ⟨le_rfl, r'.le⟩).1
  pay [d1.1, d1.2, d2, cashMono d.p lo, cashMono d.p (by decide : 117100 ≤ 251000),
    show d.p.tierBudget i ^ (1e30 : ℝ) ≤ d.p.tierBudget (i + 1) from d.p.guaranty.steep (by omega)]

/-- A specialization: scalar transport with given forcing. -/
lemma blanketScalar [Chamber.ViscousTheory] (i : ℕ) (r : Runway d s)
    (wet : Wet d.p ν) (calm : Calm d s.I v)
    (hv : Band false d.L s.I k v (d.p.tierBudget i)) {F : LP.Field K} {f}
    (hF : Band false d.L s.I k F (d.p.tierBudget i))
    (hp : IsPer d.L f)
    (hi : JetBoundOn k 1 1 f univ (d.p.tierBudget i)) (oven : Baking d.p K k (i + 1))
    (lo : 251000 ≤ i := by omega) (up : i < 300000 := by omega) :
    let u := passive d.L (fun _ => ν) v F s.a f
    Band true d.L s.I k u (d.p.tierBudget (i + 2)) ∧ Passive (fun _ => ν) v F u s.I := by
  have := oven.order
  obtain ⟨hf, he⟩ := Chamber.solve_passive
    (by ordfee) (by per_order) hv.pos r.le wet.visc hv.reg hF.reg
    ⟨hi.contDiff, hp⟩
  have init : bcNorm k (passive d.L (fun _ => ν) v F s.a f s.a) ≤ d.p.tierBudget i := by
    rw [passive_initial]
    exact (Band.still (c := true) hv.clip hp hi).bc (mem_univ 0)
  exact ⟨blanket .scalar i r wet calm hv hf he hF init oven, he⟩

end Coarse

section Impulses
/-! ## Impulses and solvability

After Purify we use the actual impulse stack at release to seed
a new chamber, with all three impulse components now Lie-transported.
Their curls will recombine to the chamber vorticity by uniqueness.
-/

/-- Indexing the stack: active packet, stored data, pilot. -/
inductive Tag where
  | A | S | P

variable {K : Type}

def Stack.get (c : Stack K) : Tag → Cargo K
  | .A => c.A
  | .S => c.S
  | .P => c.P

variable [RCLike K]

/-- Coarse bound with regularity, on both impulse and vorticity. -/
structure Cargo.Level (c : Cargo K) (L : ℝ) (I : Set ℝ) (n : ℕ) (C : ℝ) : Prop where
  m : Band true L I n c.m C
  w : Band true L I n c.w C
  curl : ∀ t ∈ I, curl (c.m t) = c.w t

section

variable {L A : ℝ} {n : ℕ} {I : Set ℝ}

lemma Cargo.Level.reg {c : Cargo K} (h : c.Level L I n A) : c.Reg n L I :=
  ⟨h.m.cont, h.w.cont, h.curl⟩

lemma Stack.reg {c : Stack K} (h : ∀ i, (c.get i).Reg n L I) (hn : 1 ≤ n) :
    c.total.Reg n L I := by
  have ab := (h .A).m.add (h .S).m
  refine ⟨ab.add (h .P).m, ((h .A).w.add (h .S).w).add (h .P).w, fun t ht => funext fun x => ?_⟩
  have d i := ((h i).m.slice _ ht).smooth.differentiable (by ordfee) x
  refine (curl_op.add ((d .A).fun_add (d .S)) (d .P)).trans ?_
  rw [curl_op.add (d .A) (d .S), (h .A).curl_eq _ ht, (h .S).curl_eq _ ht,
    (h .P).curl_eq _ ht]
  rfl

lemma Stack.level {c : Stack K} (h : ∀ i, (c.get i).Level L I n A)
    {B} (hb : A + A + A ≤ B) (hn : 1 ≤ n) :
    c.total.Level L I n B :=
  ⟨(((h .A).m.add (h .S).m).add (h .P).m).trim hb,
    (((h .A).w.add (h .S).w).add (h .P).w).trim hb,
    (Stack.reg (fun i => (h i).reg) hn).curl_eq⟩

private lemma trsum {B : (R3 → V 3 K) → (R3 → V 3 K) → R3 → V 3 K}
    (hb : IsTransport B) {ν : ℝ → K} {v : VF K} (f : Tag → VF K)
    (reg : ∀ i, CxPer 2 L (f i) I) (h : ∀ i, TransportEquation B ν v 0 (f i) I) :
    TransportEquation B ν v 0 (f .A + f .S + f .P) I := by
  have s i t ht := ((reg i).slice t ht).smooth
  exact (((h .A).add (h .S) hb (s _) (s _)).add (h .P) hb
    (fun _ ht => (s _ _ ht).add (s _ _ ht)) (s _)).congr_F
      (fun _ _ => funext fun _ => by simp)

lemma Stack.lie {c : Stack K} {ν v} (reg : ∀ i, (c.get i).Reg n L I)
    (h : ∀ i, (c.get i).Lie ν v I) (hn : 2 ≤ n) :
    c.total.Lie ν v I := by
  constructor
  · change TransportEquation lieOne ..
    exact trsum .lieOne (fun i => (c.get i).m)
      (fun i => (reg i).m.of_le (by ordfee)) (fun i => (h i).m)
  · change TransportEquation lieTwo ..
    exact trsum .lieTwo (fun i => (c.get i).w)
      (fun i => (reg i).w.of_le (by ordfee)) (fun i => (h i).w)

end

namespace Tour

variable {d : Rigging} {k : ℕ} (w : Tour d k)

/-- Input for the **post-release** chamber. -/
def land (z : K) : Feed K d.L release :=
  ⟨(w.post z).stack.m release, (w.feed z).q, (w.feed z).ν⟩

/-- Splice at release. -/
def both (c e : Cargo K) : Cargo K :=
  ⟨fun t => if t < release then c.m t else e.m t, fun t => if t < release then c.w t else e.w t⟩

def splice (z : K) (i : Tag) : Cargo K :=
  let c := (w.post z).stack.get i
  both c (lieCargo d.L (w.land z).ν (w.land z).v release (c.m release))

/-- Impulses and vorticities. For times up through release: from `post`
(for some components only valid from split time on). Then: Lie transport. -/
def sea (z : K) : Stack K := ⟨w.splice z .A, w.splice z .S, w.splice z .P⟩

/-- Velocity, computed using the stack. -/
def drift (z : K) := induced d.L (w.feed z).q (w.sea z).w

/-- Total fields. -/
def pool : Pool :=
  ⟨fun z => (w.feed z).ν, w.drift, fun z => (w.sea z).w, fun z => (w.sea z).m⟩

/-- Individual fields (with full drift). -/
def part (i : Tag) : Pool :=
  ⟨fun z => (w.feed z).ν, w.drift, fun z => ((w.sea z).get i).w, fun z => ((w.sea z).get i).m⟩

variable {w} {z : K} {t b : ℝ}

lemma after (i) (ht : release ≤ t) :
    let e := lieCargo d.L (w.land z).ν (w.land z).v release
      (((w.post z).stack.get i).m release)
    ((w.sea z).get i).m t = e.m t ∧ ((w.sea z).get i).w t = e.w t := by
  rw [show (w.sea z).get i = w.splice z i by cases i <;> rfl]
  simp [splice, both, not_lt_of_ge ht]

open Purify.Executive (split)

namespace Harbor

variable [KernelTheory] [Chamber.ViscousTheory]

lemma cargo_level {a b : ℝ} {s : Gale K d.L start a} {n j} (h : s.Sharp d.p n j b)
    (i) (hn : tier k 270 + 1 < n := by tierfee) (hj : j ≤ 260500 := by omega) :
    (s.stack.get i).Level d.L (Icc a b) (tier k 270 + 1) (d.p.tierBudget 260600) := by
  cases i
  · exact ⟨h.ma.trim (cashMono _ (by omega)), h.wa.trim (cashMono _ (by omega)),
      h.actEq.1.curl_eq⟩
  · exact ⟨(h.ms.mono h.sub).trim (cashMono _ (by omega)),
      (h.ws.mono h.sub).trim (cashMono _ (by omega)), fun _ _ => rfl⟩
  · exact ⟨h.mp.trim (cashMono _ (by omega)), h.wp.trim (cashMono _ (by omega)),
      fun _ _ => rfl⟩

variable (h : w.Harbor z)
include h

lemma level (i) : ((w.post z).stack.get i).Level d.L (Icc (split d.p) release)
    (tier k 270 + 1) (d.p.tierBudget 260600) :=
  cargo_level h.clear i

lemma total : (w.post z).stack.total.Level d.L (Icc (split d.p) release)
    (tier k 270 + 1) (d.p.tierBudget 260650) :=
  Stack.level h.level (by payfund []) (by tierfee)

lemma moored (ht : t ≤ release) (i : Tag) :
    ((w.sea z).get i).m t = ((w.post z).stack.get i).m t ∧
    ((w.sea z).get i).w t = ((w.post z).stack.get i).w t := by
  rcases ht.eq_or_lt with rfl | ht
  · have a := w.after (z := z) i le_rfl
    exact ⟨a.1.trans lie_init,
      a.2.trans ((congrArg curl lie_init).trans ((h.level i).curl _ h.time))⟩
  · rw [show (w.sea z).get i = w.splice z i by cases i <;> rfl]
    simp [splice, both, ht]

lemma tied_m (ht : t ≤ release) : (w.sea z).m t = (w.post z).stack.m t :=
  congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.moored ht .A).1 (h.moored ht .S).1)
    (h.moored ht .P).1

lemma tied_w (ht : t ≤ release) : (w.sea z).w t = (w.post z).stack.w t :=
  congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.moored ht .A).2 (h.moored ht .S).2)
    (h.moored ht .P).2

lemma old_w (ht : t ≤ release) : (w.sea z).w t = (w.feed z).w t :=
  (h.tied_w ht).trans (congrFun (w.post z).w_eq t).symm

lemma land (hb : b ∈ Icc release d.f) :
    (w.land z).Good d.p (tier k 270) b (d.p.tierBudget 260700) := by
  have hs : Icc release b ⊆ d.plan.I := Icc_subset_Icc Phys.before hb.2
  obtain ⟨air, dv⟩ := ((w.draft h.norm).mono hs).wind (by payfund []) w.weight isCompact_Icc
  exact ⟨hb.1, by tierfee, w.wet h.norm,
    (h.total.m.freeze h.time).weaken (by payfund []),
    air.trim (by payfund []) (by tierfee), dv⟩

end Harbor

/-- Classical solvability. -/
structure Sail (w : Tour d k) (z : K) (b : ℝ) : Prop where
  harbor : w.Harbor z
  bound : b ≤ d.f
  land : (w.land z).Open d.p (tier k 270) b (d.p.tierBudget 260700)

lemma ovens (_w : Tour d k) (K : Type) [RCLike K] [Stock d.p k K] (n i)
    (lo : 2 ≤ n := by tierfee) (hi : n ≤ high k := by tierfee) :
    Baking d.p K n i :=
  Stock.oven (k := k) n lo hi i

namespace Sail

variable (s : w.Sail z b)
include s

lemma runway : Runway d ⟨release, b⟩ :=
  ⟨w.ok, le_rfl, s.land.le, s.bound⟩

lemma mono (ht : t ∈ Icc release b) : w.Sail z t :=
  ⟨s.harbor, ht.2.trans s.bound, s.land.mono ht⟩

variable [KernelTheory] [Chamber.ViscousTheory]

private lemma carried (i) :
    ((w.sea z).get i).Reg (tier k 270 - 1) d.L (Icc release b) ∧
    ((w.sea z).get i).Lie (w.feed z).ν (w.land z).v (Icc release b) := by
  obtain ⟨-, h, e⟩ := lieCargo_good (by tierfee) s.land.pos s.land.le s.land.visc s.land.regv
    (((s.harbor.level i).m.down _).slice s.harbor.time)
  have mm t (ht : t ∈ Icc release b) := (w.after (z := z) i ht.1).1
  have ww t (ht : t ∈ Icc release b) := (w.after (z := z) i ht.1).2
  exact ⟨⟨h.m.congr mm, h.w.congr ww, fun t ht => by rw [mm _ ht, ww _ ht]; rfl⟩,
    e.m.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ ht => mm _ ht),
    e.w.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ ht => ww _ ht)⟩

lemma reg (i) : ((w.sea z).get i).Reg (tier k 270 - 1) d.L (Icc release b) :=
  (s.carried i).1

lemma regular : (w.sea z).total.Reg (tier k 270 - 1) d.L (Icc release b) :=
  Stack.reg s.reg (by tierfee)

/-- Vorticity uniqueness: the stack sums to the evolved vorticity. -/
lemma recombine : EqOn (w.sea z).w (w.land z).w (Icc release b) := by
  have hi : (w.sea z).total.w release = (w.land z).w release :=
    (s.harbor.tied_w le_rfl).trans
      ((s.harbor.total.curl _ s.harbor.time).symm.trans (w.land z).init.symm)
  have u := s.land.regv.of_le (by tierfee : (2 : ℕ∞ω) ≤ (tier k 270))
  have W := Chamber.eq_vorts s.land.pos s.land.le s.land.visc u .zero
    (s.land.regw.of_le (by tierfee)) s.land.vorts rfl
  have W' := (Stack.lie s.reg (fun i => (s.carried i).2) (by tierfee)).w
  exact (Chamber.eq_vorts s.land.pos s.land.le s.land.visc u .zero
    (s.regular.w.of_le (by tierfee)) W' hi).trans W.symm

lemma drift : EqOn (w.drift z) (w.land z).v (Icc release b) :=
  fun _ ht => funext fun x => congrArg (_ + ·) (congrArg (biotSavart d.L · x) (s.recombine ht))

lemma lie (i) : ((w.sea z).get i).Lie (w.feed z).ν (w.drift z) (Icc release b) :=
  ⟨(s.carried i).2.m.congr (fun _ _ => rfl) s.drift (fun _ _ => rfl) (fun _ _ => rfl),
    (s.carried i).2.w.congr (fun _ _ => rfl) s.drift (fun _ _ => rfl) (fun _ _ => rfl)⟩

lemma total : (w.sea z).total.Lie (w.feed z).ν (w.drift z) (Icc release b) :=
  Stack.lie s.reg s.lie (by tierfee)

lemma div (t) (ht : t ∈ Icc release b) : coordDivergence (w.drift z t) = 0 := by
  rw [s.drift ht]; exact s.land.divv _ ht

/-- High bounds on total vorticity and velocity, from just total vorticity sup. -/
lemma high [Stock d.p k K] (hw : Sup (Icc release b) (w.sea z).w 1) :
    Band true d.L (Icc release b) (tier k 270) (w.sea z).w (d.p.tierBudget 261001) ∧
    Band false d.L (Icc release b) (tier k 270) (w.drift z) (d.p.tierBudget 261001) := by
  have st : Sup (Icc release b) (w.land z).w (d.p.tierBudget 261000) := by
    intro t ht x
    rw [← s.recombine ht]
    exact (hw _ ht x).trans (by pay [])
  obtain ⟨a, c⟩ := s.land.high (w.ovens K _ _) (by decide)
    (by payfund [w.ok.lengthShort]) (by payfund [])
    (by payfund [w.ok.lengthShort, w.ok.length_lower]) st
  exact ⟨a.congr s.recombine, c.congr s.drift⟩

end Sail

/-! ## Coasting and high estimates -/

/-- Small-data regime, used to get analytic control. The real bootstrap
will aim for a slightly stronger exponent to allow for a tiny disk. -/
structure Smooth (w : Tour d k) (z : K) (t : ℝ) (i : ℕ) : Prop where
  vort : ∀ x, ‖(w.sea z).w t x‖ ≤ (d.p.tierBudget i)⁻¹
  err : JetBoundOn 1 1 1 (error d (w.drift z) t) univ (d.p.tierBudget i)⁻¹
  imag : ∀ x, ‖imVec K (w.drift z t x)‖ ≤ d.p.V⁻¹ / d.p.tierBudget 0

/-- Classical solvability in the small-data regime. -/
structure Coast (w : Tour d k) (z : K) (b : ℝ) (i : ℕ := 120500) : Prop extends w.Sail z b where
  price : 118000 ≤ i
  smooth : ∀ t ∈ Icc release b, w.Smooth z t i

namespace Coast

variable {i : ℕ} (h : w.Coast z b i)
include h

lemma mono (ht : t ∈ Icc release b) : w.Coast z t i :=
  ⟨h.toSail.mono ht, h.price, fun _ hs => h.smooth _ (Icc_subset_Icc_right ht.2 hs)⟩

lemma low : Sup (Icc release b) (w.sea z).w 1 :=
  fun _ ht x => ((h.smooth _ ht).vort x).trans (by pay [])

variable [KernelTheory] [Chamber.ViscousTheory]

lemma calm : Calm d (Icc release b) (w.drift z) :=
  ⟨h.div, fun _ ht => (h.smooth _ ht).err.weaken (by payfund [cashMono d.p h.price]),
    fun _ ht => (h.smooth _ ht).imag⟩

variable [Stock d.p k K]

/-- High velocity bounds. -/
lemma air : Band false d.L (Icc release b) (tier k 270) (w.drift z) (d.p.tierBudget 261001) :=
  (h.high h.low).2

/-- High bounds on each of the three fields. -/
lemma level (j) :
    ((w.sea z).get j).Level d.L (Icc release b) (tier k 269) (d.p.tierBudget 261100) := by
  have hb := h.air.trim (n := tier k 270 - 1) (B := d.p.tierBudget 261010) (by payfund [])
  have m : Band true d.L (Icc release b) (tier k 270 - 1)
      ((w.sea z).get j).m (d.p.tierBudget 261012) :=
    blanket .impulse 261010 h.runway h.land.wet h.calm hb (h.reg j).m (h.lie j).m
      ((Band.zero (E := V 3 K) hb.clip).weaken (by pay [])) (by
        rw [(h.harbor.moored le_rfl j).1]
        exact (((h.harbor.level j).m.down _).bc h.harbor.time).trans (by payfund []))
      (w.ovens K _ _)
  exact ⟨m.trim (by payfund []) (by tierfee),
    ((m.curl (by tierfee)).congr (fun _ ht => ((h.reg j).curl_eq _ ht).symm)).trim
      (by payfund [w.ok.lengthShort, w.ok.length_lower]) (by tierfee),
    (h.reg j).curl_eq⟩

end Coast

end Tour
end Impulses

/-!
## Real bootstrap

There will be an outer bootstrap on the total vorticity and impulse,
to secure the small-data regime. Since this uses base fields only,
it doesn't require success on any parameter neighborhood.
-/

namespace Tour

variable {d : Rigging} {k : ℕ} {w : Tour d k} {u b : ℝ}

/-- A tiny box. -/
def floats (w : Tour d k) (u : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  (∀ x, ‖(w.sea u).m t x‖ ≤ (d.p.tierBudget i)⁻¹) ∧
    ∀ x, ‖(w.sea u).w t x‖ ≤ (d.p.tierBudget i)⁻¹

lemma shrinks {t} (h : w.floats u 140000 t) : w.floats u 130000 t :=
  ⟨fun _ => (h.1 _).trans (by payfund []), fun _ => (h.2 _).trans (by payfund [])⟩

lemma fog_error (w : Tour d k) (u t : ℝ) :
    error d (w.drift u) t = w.fog u t + biotSavart d.L ((w.sea u).w t) := by
  funext x
  simp [error, drift, induced, feed, wind, add_assoc, Function.comp_def]

variable [KernelTheory] [Chamber.ViscousTheory]

lemma Sail.buffer (s : w.Sail u b) :
    Buffer (Icc release b) (w.floats u 140000) (w.floats u 130000) :=
  (Buffer.norm s.land.pos s.regular.m continuousOn_const continuousOn_const
    (fun _ _ => by payfund [])).and
    (Buffer.norm s.land.pos s.regular.w continuousOn_const continuousOn_const
      (fun _ _ => by payfund []))

open scoped Mint in
lemma Harbor.initial (h : w.Harbor u) : w.floats u 130000 release := by
  unfold floats
  rw [h.tied_m le_rfl, h.tied_w le_rfl]
  rw [← forall_and]
  intro x
  obtain ⟨a, p⟩ := h.dock x
  have s := (h.storage ⟨Phys.before, le_rfl⟩).box x
  simp only [Gale.stack, Stack.m, Stack.w, Pi.add_apply]
  constructor
  · payfund [a.1, s.1, p.1, w.ok.pitch]
  · payfund [a.2, s.2, p.2, w.ok.pitch]

variable [Stock d.p k ℝ] [SonarLaw d.p ℝ]

/-- Real box suffices: high derivative bounds from vorticity sup;
Biot–Savart now sees tiny impulse and vorticity for tiny velocity. -/
lemma Sail.coast (s : w.Sail u b) (h : ∀ t ∈ Icc release b, w.floats u 130000 t) :
    w.Coast u b := by
  refine ⟨s, by decide, ?_⟩
  have hw := (s.high (fun _ ht x => ((h _ ht).2 x).trans (by pay []))).1
  intro t ht
  have hm := (s.regular.m.of_le (show (2 : ℕ∞ω) ≤ ↑(tier k 270 - 1 : ℕ) by tierfee)).slice _ ht
  have jw := hw.down 1 (by tierfee)
  have a := SonarLaw.read (p := d.p)
    ⟨⟨by payfund [w.ok.length_lower], w.ok.length.trans (by payfund [])⟩,
      hm, s.regular.curl_eq _ ht, (jw.bc ht).trans (by payfund []), (h _ ht).1, by payfund []⟩
    _ ⟨by payfund [w.ok.length_lower], le_rfl⟩
  have jb : JetBoundOn 1 1 1 (biotSavart d.L ((w.sea u).w t)) univ (d.p.tierBudget 125000)⁻¹ := by
    intro x _
    constructor
    · exact ((jw.slice ht).biotSavart s.land.pos).smooth.contDiffAt
    · rw [jetNorm_one, max_eq_right zero_le_one, one_mul]
      exact (add_le_add (a.sup x) (a.grad (by payfund []) (h _ ht).2 x)).trans (by payfund [])
  refine ⟨fun x => ((h _ ht).2 x).trans (by payfund []), ?_, ?_⟩
  · rw [fog_error]
    have d1 := w.draft s.harbor.norm
    have time : t ∈ d.plan.I := ⟨Phys.before.trans ht.1, ht.2.trans s.bound⟩
    exact (((d1.jet _ time).order (by tierfee)).add jb).weaken
      (by payfund [fee_range w.ok time.2])
  · intro x
    rw [← ofRealVec_real (w.drift u t x), imVec_ofRealVec, norm_zero]; pay []

/-- Real continuation and bootstrap on one hypothesis: any coasting segment
has a better box at its endpoint. No need to assume or maintain the better box
in `Coast` itself. -/
lemma Harbor.run (h : w.Harbor u) (hb : b ∈ Icc release d.f)
    (gain : ∀ t ∈ Icc release b, w.Coast u t → w.floats u 140000 t) :
    w.Coast u b := by
  have better t (ht : t ∈ Icc release b) (s : w.Sail u t) : w.Coast u t :=
    s.coast fun _ hv => shrinks (s.buffer.boot h.initial (fun _ hx boots =>
      gain _ (Icc_subset_Icc_right ht.2 hx) ((s.mono hx).coast boots)) _ hv)
  refine better b ⟨hb.1, le_rfl⟩ ⟨h, hb.2, (h.land hb).run (B := 1) ?_⟩
  intro t ht o x
  have c := better _ (Ico_subset_Icc_self ht) ⟨h, ht.2.le.trans hb.2, o⟩
  rw [← c.recombine (right_mem_Icc.mpr ht.1)]
  exact c.low _ ⟨ht.1, le_rfl⟩ x

end Tour
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
