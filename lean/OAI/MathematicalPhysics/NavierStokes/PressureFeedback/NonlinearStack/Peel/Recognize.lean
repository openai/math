module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Peel.Recover
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Factoring and recognizing a leaf

* `factor`: peel back from the given leaf, iterating `Kit.recover`
  and using transfer to restore each slot.
* `Origin.recognize`: identify the entire run uniquely with the
  elimination from its root, under appropriate hypotheses about
  a frozen reference.

See `Peeler` for main definitions.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack.Peel

open Analysis.AsymptoticField DifferentialLayer Matrix

/-! ## Backward induction

Invariant `Point`: a node motion satisfying the stack volume
and momentum equations, and

* stress costs at most g in its own units;
* velocity deviation from leaf costs at most g in the same units;
* deformation costs at most p.

Why do these prices suffice for an arbitrary number of slots?
First two: they're in units of wavelength (squared wavelength
for stress); **change of units** pays the loss per slot. Last:
the recovered deformation bound uses nonexpanding average;
deformation only changes away from that average through
slow spatial derivatives, whose cost gains the separation.
-/

variable {A : Type} [Scale] [NormedCommRing A] [IsUltrametricDist A]
variable [Algebra ℚ A] [NormedAlgebra 𝓡 A]

variable {J : ℕ}

section Backward

section
variable (s : DifferentialLayer.Stack A J) (u : Gauge A) (p g : ℝ)
variable (r : Node J → DifferentialLayer.Vec A)
  (m : Slot J → DifferentialLayer.Vec A) (L : DifferentialLayer.Vec A)

/-- Node motion and stress, with the inductive bounds. -/
structure Point (j : Node J) where
  Y : DifferentialLayer.Vec A
  S : DifferentialLayer.Mat3 A
  pref : DifferentialLayer.VPred (s.pref j) Y
  compact : DifferentialLayer.MPred (s.compactAt j) S
  vol : (DifferentialLayer.jacobian s.dx Y).det = 1
  mom : s.Momentum Y (s.ell j ^ 2 • S) (r j)
  init : s.init ∘ Y = s.init ∘ L
  F_fee : u.defo.B (s.deform Y) p
  S_fee : u.mat3.B S g
  near : u.vec.B (s.ei j • (s.velocity Y - s.velocity L)) g
  core : DifferentialLayer.VPred s.core (Y - L)

variable {s u p g r L}

/-- Relate consecutive points by an exact slot. -/
structure Pair (i : Slot J) (a : Point s u p g r L i.castSucc)
    (b : Point s u p g r L i.succ) (X : DifferentialLayer.State A) : Prop where
  compact : DifferentialLayer.SPred (s.compactAt i.succ) X
  fee : u.state.B X g
  F : s.deform b.Y = (s.cell i).child (s.deform a.Y) X.1
  S : a.S = (s.cell i).stress (s.deform a.Y) (s.ratio i ^ 2 • b.S) X.1
  res : (s.cell i).res (s.deform a.Y) (s.ratio i ^ 2 • b.S) (m i) X = 0
  traj : b.Y = a.Y + s.ell i.castSucc • ((s.cell i).displ (s.deform a.Y) X.1).1

end

variable {s : DifferentialLayer.Stack A J} {u : Gauge A} {p g : ℝ}
variable {r : Node J → DifferentialLayer.Vec A}
  {m : Slot J → DifferentialLayer.Vec A} {L : DifferentialLayer.Vec A}
variable (h : Setup s u p g) (iss : Issued s u p r m) (leaf : Leaf s u p r L)
include h

namespace Setup

include leaf in
lemma terminal :
    ∃ b : Point s u p g r L (Fin.last _), b.Y = L ∧ b.S = 0 :=
  ⟨{ Y := L
     S := 0
     pref := leaf.pref
     compact := (Stack.Structure.compact_inv h.toStructure _).zeroM
     vol := leaf.vol
     mom := by rw [smul_zero]; exact leaf.mom
     init := rfl
     F_fee := leaf.cost
     S_fee := u.mat3.zero
     near := by rw [sub_self, smul_zero]; exact u.vec.zero
     core := by rw [sub_self]; exact (h.core 0).zeroV
    }, rfl, rfl⟩

variable (i : Slot J) (b : Point s u p g r L i.succ)

local notation "C" => s.cell i
local notation "ν" => s.ei i.castSucc
local notation "S'" => s.ratio i ^ 2 • b.S

/-- The velocity error from all subsequent slots costs nothing
in current slot units. -/
lemma near : u.vec.B (ν • (s.velocity b.Y - s.velocity L)) 0 := by
  have := (h.kit i).prod.smul_vec (h.ratio i) b.near
  rwa [Stack.ratio, mul_smul,
    Stack.Structure.ell_ei_smul h.toStructure, neg_add_cancel] at this

include leaf in
/-- The child point is a shot: velocity oscillation costs p,
from `near` and the leaf oscillation hypothesis. -/
lemma shot : Shot C u p (s.pref i.succ) s.core (ν • b.Y) := by
  have q := h.toStructure
  let z := ν • (s.velocity b.Y - s.velocity L)
  have add :
      (C).osc ∘ (C).velocity (ν • b.Y) =
      ((C).osc ∘ z) + ((C).osc ∘ (ν • s.velocity L)) := by
    rw [Stack.Structure.cell_velocity q]
    have : ν • s.velocity b.Y = z + ν • s.velocity L := by
      unfold z
      rw [smul_sub, sub_add_cancel]
    rw [this]
    funext d
    simp only [Cell.osc, Function.comp_apply,
      Pi.add_apply, map_add, add_sub_add_comm]
  have core : DifferentialLayer.VPred s.core z :=
    (h.core i).smulV_left _ (fun d => by
      simpa only [Stack.velocity, Function.comp_apply, Pi.sub_apply, map_sub] using
        Stack.Structure.core_dt q (b.core d))
  refine {
    full := h.pref i
    ideal := h.core i
    pref := (h.pref i).smulV ((h.ei _).pref _) b.pref
    init := ?_
    vol := (Stack.Structure.cell_volume q i b.pref).mpr b.vol
    cost := by rw [Stack.Structure.cell_deform q i b.pref]; exact b.F_fee
    osc := ?_
    core := ?_
  }
  · rw [h.init, Stack.Structure.init_smul q (h.ei _), b.init]
    have shorter := (h.left i).smulV ((h.ei i.castSucc).pref _)
      (VPred.mono leaf.init (fun _ => Stack.Structure.pref_mono q (Fin.zero_le _)))
    exact fun d => Stack.Structure.slow q i (shorter d)
  · rw [add]
    exact ((h.kit i).osc ((h.near i b).mono (h.kit i).positive.le)).add (leaf.osc i)
  · rw [add]
    exact (h.core i).addV ((h.core i).oscV core) (leaf.core i)

include iss

/-- Inputs for the momentum transfer. -/
lemma input :
    (C).Momentum (ν • b.Y) S' (ν • r i.castSucc + m i) ∧
    (C).Slow (ν • r i.castSucc) ∧ (C).velocity (ν • r i.castSucc) = 0 := by
  have q := h.toStructure
  have short := (h.left i).smulV ((h.ei i.castSucc).pref _) (iss.pref _)
  refine ⟨?_, fun d => Stack.Structure.slow q i (short d), ?_⟩
  · have := (Stack.Structure.cell_momentum q i b.pref ((h.pref i).smulM
      ((Stack.Structure.const_pow q (h.ell _) _).pref _) (MPred.pref b.compact))
        (iss.pref _)).mpr b.mom
    rwa [← mul_smul, ← mul_pow, iss.incr, smul_add, Stack.Structure.ei_ell_smul q] at this
  · have : s.velocity (r i.castSucc) = 0 := iss.static _
    rw [Stack.Structure.cell_velocity q, this, smul_zero]

variable [CompleteSpace A] [CellTheory]

/-- With the parent recovery, we can recover momentum, stress
and the state of the slot. All in slot units. -/
lemma restore {P v} (d : Recovery C u p (s.pref i.succ) s.core (ν • b.Y) P v) :
    let T := (C).stress ((C).deform P) S' v
    (C).Volume P ∧
    (C).Momentum P T (ν • r i.castSucc) ∧
    DifferentialLayer.MPred (s.compactAt i.castSucc) T ∧ u.mat3.B T g ∧
    ∃ a, DifferentialLayer.SPred (s.compactAt i.succ) (v, a) ∧ u.state.B (v, a) g ∧
      (C).res ((C).deform P) S' (m i) (v, a) = 0 := by
  have q := h.toStructure
  have k := h.kit i
  have w := h.pref i
  have c := h.core i
  have t := k.shift d.v_fee

  -- Transfer yields the momentum equation and a curl-free field.
  obtain ⟨child, slow, static⟩ := h.input iss i b
  have vol := (Stack.Structure.cell_volume q i b.pref).mpr b.vol
  rw [← d.lift] at child vol
  have parent := t.volume_parent d.slow d.mean vol
  have silent : (C).dt ∘ m i = 0 := by rw [h.dt]; exact iss.silent i
  obtain ⟨mom, curl⟩ := t.static_backward
    d.slow parent vol d.mean slow (iss.mean i) static silent child

  -- Price inputs and check aperture before integrating that field.
  have mf := (iss.cost i).mono k.le
  have sf : u.mat3.B S' (10 * p) := by
    rw [sq]
    exact (k.prod.smul_mat3 (k.prod.mul (h.ratio i) (h.ratio i)) b.S_fee).mono
      (by tiny_linarith only [k.nn, k.pos])
  have f := d.fee.mono k.le
  have sw : DifferentialLayer.MPred _ S' := w.smulM
    ((Stack.Structure.const_pow q (Stack.Structure.ratio q _) _).pref _) (MPred.pref b.compact)
  have sc : DifferentialLayer.MPred _ S' := c.smulM_left _ (MPred.core b.compact)
  have fw := w.deform d.pref
  have pw := w.oscV (w.pressure t.toLaws t.converges fw sw (VPred.pref (iss.compact i)) d.full)
  have pc := c.oscV (c.pressure_core ((C).deform P) sc (VPred.core (iss.compact i)) d.core)
  obtain ⟨a, loc, fee, mean, grad⟩ := (h.curlLift i).solve (VPred.compact pw pc)
    (k.osc (k.bill.pressure_bound f sf mf d.v_fee))
    (funext fun _ => t.toLaws.avg_osc _) curl

  have out := k.est.result_bound (x := ((C).deform P, S', m i, v, 0)) ⟨f, sf, mf, d.v_fee, u.zero⟩
  have tw := w.stress t.toLaws t.converges fw sw d.full
  refine ⟨parent, mom, MPred.compact
    (fun l j => (h.shorter i _).mpr ⟨tw l j, t.slow_push _⟩) (c.stress_core _ sc d.core),
    out.2.1.mono k.tax_lt.le, a, ⟨VPred.compact d.full d.core, loc⟩, ⟨?_, ?_⟩,
    (t.res_iff ..).mpr ⟨d.mean, (t.volume_lift d.slow parent).mp vol, mean, grad⟩⟩
  · exact d.v_fee.mono (by tiny_linarith only [k.bill.wide, k.nn])
  · have := k.room
    unfold tax at this
    exact fee.mono (by tiny_linarith only [this, k.nn])

include leaf

/-- Unwind one slot. -/
lemma prev : ∃ node X, Pair m i node b X := by
  have q := h.toStructure
  have k := h.kit i
  -- Recover; express recovered position as ν • Y to go between
  -- slot and stack units.
  obtain ⟨Y, v, d⟩ :
      ∃ Y v, Recovery C u p (s.pref i.succ) s.core (ν • b.Y) (ν • Y) v := by
    obtain ⟨P, v, d⟩ := k.recover (h.shot leaf i b)
    rw [← (Stack.Structure.ei_ell_smul q) i.castSucc P] at d
    exact ⟨_, _, d⟩
  obtain ⟨vol, mom, loc, fee, a, ac, af, res⟩ := h.restore iss i b d
  have pref : DifferentialLayer.VPred (s.pref i.castSucc) Y := by
    rw [← (Stack.Structure.ell_ei_smul q) i.castSucc Y]
    exact (h.left i).smulV ((h.ell _).pref _)
      (fun l => (h.shorter i _).mpr ⟨d.pref l, d.slow l⟩)
  have py := VPred.mono pref (fun _ => Stack.Structure.pref_succ q i)
  have deform := Stack.Structure.cell_deform q i py

  have t := k.shift d.v_fee
  have displ := t.displ_lift d.slow
  rw [d.lift, deform] at displ
  have F : u.defo.B (s.deform Y) p := deform ▸ d.fee
  rw [deform] at mom loc fee res

  -- Read off all terms in the node and slot conclusions.
  refine ⟨{
    Y := Y
    S := _
    pref := pref
    compact := loc
    vol := (Stack.Structure.cell_volume q i py).mp vol
    mom := ?_
    init := ?_
    F_fee := F
    S_fee := fee
    near := ?_
    core := ?_
  }, (v, a), ac, af, ?_, rfl, res, ?_⟩
  · apply (Stack.Structure.cell_momentum q i py ((h.pref i).smulM
      ((Stack.Structure.const_pow q (h.ell _) _).pref _)
        (MPred.mono (MPred.pref loc) (fun _ => Stack.Structure.pref_succ q i)))
      (VPred.mono (iss.pref _) (fun _ => Stack.Structure.pref_succ q i))).mp
    rw [← mul_smul, ← mul_pow, Stack.Structure.inv' q, one_pow, one_smul]
    exact mom
  · have init := (t.init_lift d.slow).symm
    rw [d.lift, h.init, Stack.Structure.init_smul q (h.ei _),
      Stack.Structure.init_smul q (h.ei _), b.init] at init
    rw [← (Stack.Structure.ell_ei_smul q) i.castSucc
      (s.init ∘ Y), init, Stack.Structure.ell_ei_smul q]
  · have e := k.est.displ (F.mono k.le) d.v_fee
    rw [← displ, Stack.Structure.cell_velocity q, Stack.Structure.cell_velocity q] at e
    rw [← sub_add_sub_cancel _ (s.velocity b.Y), smul_add, smul_sub]
    exact (e.2.symm.mono k.tax_lt.le).add ((h.near i b).mono k.pos.le)
  · have c := h.core i
    have e := c.displ_core (s.deform Y) d.core
    rw [← displ] at e
    have := c.smulV_left (s.ell i.castSucc) e.1
    dsimp only at this
    rw [smul_sub, Stack.Structure.ell_ei_smul q, Stack.Structure.ell_ei_smul q] at this
    rw [← sub_sub_sub_cancel_left _ _ b.Y]
    exact c.subV b.core this
  · have := t.deform_lift d.slow
    rw [d.lift, Stack.Structure.cell_deform q i b.pref, deform] at this
    exact this
  · change b.Y = Y + s.ell i.castSucc • ((C).displ (s.deform Y) v).1
    rw [← displ]
    dsimp only
    rw [smul_sub, Stack.Structure.ell_ei_smul q, Stack.Structure.ell_ei_smul q, add_sub_cancel]

end Setup

include iss leaf

variable [CompleteSpace A] [CellTheory]

/-- Peel back from the given leaf, and check that the resulting data
exactly reproduce the given trajectory from the new root. -/
theorem factor : ∃ Y z, Origin s u g r m L Y z := by
  obtain ⟨b, lastY, lastS⟩ := h.terminal leaf
  choose pick get spec using fun i a => h.prev iss leaf i a
  let x : ∀ j, Point s u p g r L j := Fin.reverseInduction b pick
  let z : DifferentialLayer.Run A J := {
    F j := s.deform (x j).Y
    X i := get i (x i.succ)
    m := m
    S j := (x j).S
  }
  have pair (i : Slot J) : Pair m i (x i.castSucc) (x i.succ) (z.X i) := by
    rw [show x i.castSucc = _ from Fin.reverseInduction_castSucc i]
    exact spec i (x i.succ)
  have last : x (Fin.last _) = b := Fin.reverseInduction_last
  have eq (j) : s.traj z (x 0).Y j = (x j).Y := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [Stack.traj_succ s, ih]
      exact (pair i).traj.symm
  exact ⟨_, z, {
    F := fun i _ => (pair i).F
    S := fun i _ => (pair i).S
    last := by dsimp only [z]; rwa [last]
    res := fun i _ => (pair i).res
    region := {
      F := fun j => Stack.Structure.pref_deform h.toStructure (x j).pref
      X := fun i => (pair i).compact
      m := iss.compact
      S := fun j => (x j).compact
    }
    m_eq := rfl
    X_fee := fun i => (pair i).fee
    S_fee := fun j => (x j).S_fee
    pref := (x 0).pref
    deform := rfl
    init := (x 0).init
    vol := (x 0).vol
    mom := (x 0).mom
    cost := (x 0).near
    core := (x 0).core
    leaf_deform := by dsimp only [z]; rw [last, lastY]
    restore := by rwa [eq, last]
  }⟩

end Backward

/-! ## Recognition by forward comparison

The factored run comes only with coarse bounds; we'll identify
it with the DN solution exactly. The reset hypotheses `left` (latch
allows pure state correction) and `detects` are designed for the
case of single carriers on the recognition apertures.
-/

section Cell

variable {c : DifferentialLayer.Cell A} {u : Gauge A} {p g : ℝ}

omit [IsUltrametricDist A] in
/-- Actual output vs. frozen output on nearby inputs. -/
private lemma compare {s : LayerSplice.Stock A} (est : CellEst s c p g)
    {d} (nn : 0 ≤ d) (le : d ≤ g)
    {F y} (hy : s.ins.B (F, 0, y) p)
    {x} (near : s.ins.B (x - (F, 0, y)) (-d)) :
    (s.outs c).B (LayerSplice.result c x - LayerSplice.frozen c (F, 0, y)) (-d + tax p) := by
  refine Gauge.B.trans ?_ ((est.freeze hy).mono (by tiny_linarith only [le]))
  refine Gauge.B.of_sub ?_ (est.lin_cost hy.1 hy.2.2.2.1 near)
  exact (est.strict hy nn le near s.ins.refl near).mono (by tiny_linarith only [nn])

omit [IsUltrametricDist A] in
/-- Detect the state of an actual slot (with zero residual).
From accuracy of the other inputs we recover accuracy of the state,
and thus of the outgoing deformation. -/
private lemma slot {v : Seat A} {P a q} (est : CellEst (.flat u) c p g)
    (ready : v.Ready (.flat u) c P p q)
    (det : Detects c u P v.F v.m v.X p)
    (hp : 0 < p) (ha : 0 ≤ a) (gap : a + 50 * tax p ≤ g)
    {F S m Y}
    (df : u.defo.B (F - v.F) (-(a + 50 * tax p)))
    (ds : u.mat3.B (S - 0) (-(a + 50 * tax p)))
    (dm : u.vec.B (m - v.m) (-(a + 50 * tax p)))
    (loc : DifferentialLayer.SPred P Y) (fee : u.state.B Y p)
    (res : c.res F S m Y = 0) :
    (LayerSplice.Stock.flat u).knob.B ((m, Y) - v.knob) (-(a + 20 * tax p)) ∧
    u.defo.B (c.child F Y.1 - c.fChild v.F v.X.1) (-a) := by
  have cost : p ≤ tax p := by unfold tax; tiny_linarith only [hp]
  let x : LayerSplice.Inputs A := (F, S, m, Y)
  -- Frozen residual at the actual state is small.
  have err := compare est (by tiny_linarith) gap (F := v.F) (y := (v.m, Y))
    ⟨ready.F_bound, u.mat3.zero, ready.knob_bound.1, fee⟩
    (x := x) ⟨df, ds, dm, u.state.refl⟩
  have tiny : u.state.B (c.fRes v.F 0 v.m Y) (-(a + 40 * tax p)) := by
    have := LayerSplice.Stock.res_flat err.symm.2.2
    change u.state.B (c.fRes _ _ _ _ - c.res F S m Y) _ at this
    rw [res, sub_zero] at this
    exact this.mono (by tiny_linarith)
  have close := det.recognize (by tiny_linarith) loc ⟨_, fee⟩ tiny

  -- Now compare also to the planned frozen output.
  have le : -(a + 50 * tax p) ≤ -(a + 20 * tax p) := by tiny_linarith
  have near : (LayerSplice.Stock.flat u).knob.B ((m, Y) - v.knob) (-(a + 20 * tax p)) :=
    ⟨dm.mono le, close.mono (by tiny_linarith)⟩
  have out := compare est (d := a + 20 * tax p) (by tiny_linarith) (by tiny_linarith)
    (F := v.F) (y := v.knob) ⟨ready.F_bound, u.mat3.zero, ready.knob_bound⟩
    (x := x) ⟨df.mono le, ds.mono le, near⟩
  exact ⟨near, (out.mono (s := -a) (by tiny_linarith)).1⟩

end Cell

variable [CompleteSpace A] [CellTheory]

variable {s : DifferentialLayer.Stack A J} {u : Gauge A} {t : Terms J} {b : Batch A J}
variable {r : Node J → DifferentialLayer.Vec A} {m : Slot J → DifferentialLayer.Vec A}
  {L Y : DifferentialLayer.Vec A} {z : DifferentialLayer.Run A J}

/-- Recognition given a reset, matching root, and matched seed launches. -/
theorem Origin.recognize [SolverTheory] (h : Origin s u t.q r m L Y z)
    (setup : NonlinearStack.Setup s (.flat u) t)
    (ready : Ready s (.flat u) t b (Fin.last _))
    (reset : Reset s u t b)
    (root : s.deform Y = b.root)
    (seed : ∀ i, m i = (b.seed i).1) :
    z = solve s b (Fin.last _) := by
  apply setup.facts.unique ready
  have e0 := h.deform.symm.trans root
  have em (i) : z.m i = (b.seed i).1 := by rw [h.m_eq, seed]
  let near (j) := u.defo.B (z.F j - b.F j) (-t.a j)
  have step (i : Slot J) (hi : near i.castSucc) :
      near i.succ ∧
      (LayerSplice.Stock.flat u).knob.B (knobAt z i - (b.seat i).knob) (-t.b i) := by
    have q := setup.terms
    have a := (q.a_pos i.succ).le
    have gap := (q.amp_lo i).trans (q.amp_hi i)
    have ds : u.mat3.B (s.supplied z i - 0) (-(t.a i.succ + 50 * tax (t.p i))) := by
      -- The child stress, even at coarse price, supplies tiny stress here.
      rw [sub_zero]
      refine (setup.supply_fee i (h.S_fee i.succ)).mono ?_
      tiny_linarith only [a, q.gap i, reset.fee i, q.p_le_tax i, q.tax_pos i]
    have last := Fin.le_last i.succ
    have dm : u.vec.B (z.m i - b.m i) (-t.h i) := by
      rw [em]; exact (ready.seed_close i last).1
    obtain ⟨kn, f⟩ := slot (setup.est i) (ready.seat i last) (reset.detects i)
      (q.p_pos i) a gap
      (Gauge.B.mono hi (neg_le_neg gap)) ds (dm.mono (neg_le_neg (q.amp_lo i)))
      (h.region.X i) ((h.X_fee i).mono (reset.fee i)) (h.res i last)
    unfold near
    rw [h.F i last]
    exact ⟨f.trans (ready.seam i last), kn⟩
  have all (j) : near j := by
    induction j using Fin.induction with
    | zero => unfold near; rw [e0]; exact ready.root_close
    | succ i ih => exact (step i ih).1
  refine {
    toDone := h.toDone
    region := h.region
    tail := fun _ lt => False.elim (not_lt_of_ge (Fin.le_last _) lt)
    blank := fun _ lt => False.elim (not_lt_of_ge (Fin.le_last _) lt)
    root := e0
    latch := ?_
    F_near := fun j _ => all j
    knob_near := fun i _ => (step i (all _)).2
    S_bound := h.S_fee
  }
  intro i _
  have eq : knobAt z i - b.seed i = (0, z.X i - (b.seed i).2) :=
    Prod.ext (sub_eq_zero.mpr (em i)) rfl
  rw [eq]
  exact reset.left i ((Stack.Structure.compact_inv setup.toStructure _).subS
    (h.region.X i) (ready.seed_loc i (Fin.le_last _)).2)

end PressureFeedback.NonlinearStack.Peel

end

end OAI.MathematicalPhysics.NavierStokes
