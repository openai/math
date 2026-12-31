module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.Table
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
import OAI.Analysis.AsymptoticField.FrequencyBand

/-!
# Carrying over the true motion

On the rig, transport the true slot velocities from the old
manifest, and lift again from the absolute true root position.
The lifting operations are the full Taylor operations of Paper III RD.
We prove a local-agreement principle so that this lift again realizes the
leaf motion and has the layer-velocity gauge.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Relay.Rudder

open Analysis.AsymptoticField Set Filter PressureFeedback SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

public section

/-- The true ride. -/
structure Ride (w : World Index) where
  y : Node 16 → DifferentialLayer.Vec w.Sym
  v : Slot 16 → DifferentialLayer.Vec w.Sym

/-- Position and velocity facts. No seed condition. -/
structure Carriage (e : Ship) (g : Deck) {w : World Index}
    (s : Score w 16) (f : Flight w 16) (r : Ride w) : Prop extends Layered s f r.y r.v where
  root : r.y 0 = trueY w e
  leaf : Screen.Line (r.y (Fin.last _)) g.leaf
  lanes (i) : ∀ q ∈ w.S, q.2.1 ∉ g.lanes → A.vec (w.here q) (r.v i) = 0

/-- Probe accuracy for whole-watch application. -/
@[expose] def Tint {w : World Index} (r : Ride w) (seed : DifferentialLayer.Vec w.Sym) : Prop :=
  (plain w).vec.B (A.osc probe ∘ (r.v last - seed))
    (FirstVariation.logSeed pitch - p.B 817.7)

variable {w : World Index} {s : Score w 16}

/-- Drop solo gates for replay, to permit candidates without the gates. -/
@[expose] def free (s : Score w 16) := { s with gate := fun _ _ => ∅ }

omit [Params] in
lemma free_ok (h : s.OK) : (free s).OK :=
  { h with
    gate := fun _ _ => by simp [free]
    shift := fun _ hx => hx.elim
    cylinder := fun _ hx => hx.elim }

omit [Params] in
lemma free_pref (j) : (free s).stack.pref j = s.Early j :=
  funext fun _ => propext ⟨And.left, fun k => ⟨k, fun _ _ _ _ m => m.elim⟩⟩

variable {e : Ship} {g : Deck} {b : ℝ} {f : Flight w 16}

lemma Bearing.est [Separated p]
    (h : Bearing e g b s) (i) :
    (s.cell i).HasEstimates (plain w) Flight.centerFee (p.B 824) :=
  ((h.ok.cellGood (h.solo.cost i)).mono (by separate)).estimates (by separate)

end

variable {w w' : World Index} {s : Score w 16} {s' : Score w' 16}

/-! ## Building and localizing lifts -/

variable {e : Ship} {g : Deck} {b : ℝ} {f : Flight w 16}

section
omit [Params]

lemma slow {i : Slot 16} {y} (hy : DifferentialLayer.VPred (s.Early i.castSucc) y) :
    (s.cell i).Slow (s.stack.ei i.castSucc • y) :=
  fun j => ((s.early_const _ _).mul (hy j)).slow

lemma lifted (ok : s.OK) {root} (hy : DifferentialLayer.VPred (s.Early 0) root)
    {v : Slot 16 → DifferentialLayer.Vec w.Sym}
      (hv : ∀ i, DifferentialLayer.VPred (s.Early i.succ) (v i))
    (c : ∀ i, (s.cell i).Converges ((s.cell i).h (v i))) :
    ∃ y, y 0 = root ∧ Lift s y v := by
  let y : Node 16 → DifferentialLayer.Vec w.Sym := Fin.induction root fun i z =>
    s.stack.ell i.castSucc • (s.cell i).lift (s.stack.ei i.castSucc • z) (v i)
  have go (i : Slot 16) : y i.succ =
      s.stack.ell i.castSucc • (s.cell i).lift (s.stack.ei i.castSucc • y i.castSucc) (v i) :=
    Fin.induction_succ ..
  refine ⟨y, rfl, ?_, ?_, c⟩
  · intro j
    induction j using Fin.induction with
    | zero => exact hy
    | succ i ih =>
      rw [go]
      have k : (s.cell i).Inv1 (s.Early i.succ) :=
        free_pref i.succ ▸ (free_ok ok).stackLaws.pref i
      exact k.smulV (s.early_const _ _) (k.lift (c i) (slow ih)
        (k.smulV (s.early_const _ _) (fun j => (ih j).mono Fin.castSucc_lt_succ.le)) (hv i))
  · intro i
    rw [go, smul_smul, mul_comm, ok.stackLaws.inv, one_smul]

structure LocalFacts (leaf : Relay.Pt → AsymptoticVector3) (s : Score w 16)
    (y : Node 16 → DifferentialLayer.Vec w.Sym)
      (v : Slot 16 → DifferentialLayer.Vec w.Sym) (q : Relay.Pt) : Prop where
  leaf_eq : A.vec (w.here q) (y (Fin.last _)) = leaf q
  vol (j) : (DifferentialLayer.jacobian s.stack.dx (y j)).det (w.here q) = 1
  push (i) : A.vec (w.here q) ((s.cell i).push ((s.cell i).h (v i)) ∘ v i) = 0

/-- Local agreement for lifts. Transfer volumes and gauge as well as leaf position. -/
lemma localize {D y v y' v' leaf}
    (h : Overlap s s' D) (l : Lift s y v) (l' : Lift s' y' v')
    (root : DifferentialLayer.VRel (Same D) (y 0) (y' 0))
      (voice : ∀ i, DifferentialLayer.VRel (Same D) (v i) (v' i))
    {q} (hq : q ∈ area w D) (k : LocalFacts leaf s' y' v' q) :
    LocalFacts leaf s y v q := by
  -- Position agreement propagates: lift by related cells.
  have Y (j) : DifferentialLayer.VRel (Same D) (y j) (y' j) := by
    induction j using Fin.induction with
    | zero => exact root
    | succ i ih =>
      have r := h.rel i
      have ell : Same D (s.stack.ell i.castSucc) (s'.stack.ell i.castSucc) :=
        fun _ _ => by simp [Score.stack, h.same_ell]
      have ei : Same D (s.stack.ei i.castSucc) (s'.stack.ei i.castSucc) :=
        fun _ _ => by simp [Score.stack, h.same_ell]
      have m := r.smulV ell (r.lift (l.converges i) (l'.converges i)
        (slow (l.node _)) (slow (l'.node _)) (r.smulV ei ih) (voice i))
      rwa [← l.lift, ← l'.lift, smul_smul, smul_smul,
        h.ok.stackLaws.inv, h.ok'.stackLaws.inv, one_smul, one_smul] at m
  refine ⟨(sameV.mp (Y _) q hq).trans k.leaf_eq, ?_, ?_⟩
  · intro j
    have M : DifferentialLayer.MRel (Same D) (DifferentialLayer.jacobian s.stack.dx (y j))
      (DifferentialLayer.jacobian s'.stack.dx (y' j)) :=
      fun i => h.same_full (Y j i)
    exact ((h.rel 0).det M q hq).trans (k.vol j)
  · intro i
    rw [← k.push i]
    exact funext fun j => (h.rel i).push (l.converges i) (l'.converges i)
      ((h.rel i).h (voice i)) (voice i j) q hq

end

lemma Bearing.outside (h : Bearing e g b s) : Overlap s s (w.W \ g.lanes) :=
  ⟨h.ok, h.ok, sdiff_subset, sdiff_subset, subset_rfl,
    h.world.open_W.inter h.yard.lanes.compl.isOpen, rfl, rfl, rfl, rfl,
    fun _ _ _ _ => rfl⟩

lemma off [Separated p] (h : Bearing e g b s)
    {y v} (l : Lift s y v) (hy : y 0 = trueY w e)
    (hv : ∀ i, ∀ q ∈ w.S, q.2.1 ∉ g.lanes → A.vec (w.here q) (v i) = 0)
    {q} (hq : q ∈ w.S) (hn : q.2.1 ∉ g.lanes) : LocalFacts g.leaf s y v q := by
  have r := h.outside
  have k : Lift s (fun _ => trueY w e) (fun _ => 0) :=
    ⟨fun _ j => ((h.pref h.true_line) j).1.mono (Fin.zero_le _),
      fun _ => (Cell.lift_zero ..).symm,
        fun i => (h.est i).converges (Gauge.zero _)⟩
  apply localize r l k _ _ ⟨hq.1, ⟨hq.2.1, hn⟩, trivial⟩
  · refine ⟨(h.true_line q hq).trans (h.pose.agree _ (h.sea ▸ hq.1)
      _ ⟨h.W ▸ hq.2.1, hn⟩ _).symm, fun _ => ?_, fun _ => ?_⟩
    · exact congrArg (fun a : w.Sym => a (w.here q)) h.true_det
    · funext j
      change ((s.cell _).push _ 0) _ = 0
      rw [Cell.push_zero]
      rfl
  · rw [hy]
    exact fun _ _ _ => rfl
  · exact fun i => sameV.mpr fun q m => hv i q (r.first m) m.2.1.2

/-! ## The overlap of a casting -/

variable {f' : Flight w' 16} {y' : Node 16 → DifferentialLayer.Vec w'.Sym}
  {v' : Slot 16 → DifferentialLayer.Vec w'.Sym}
variable {seed : DifferentialLayer.Vec w'.Sym} (h : Rig e g b s f)
  (m : Manifest e g s' f' seed y' v')
  (c : Cast e g b g.stop s' f' s f)

include h

include c in
lemma same_of_span {u : DifferentialLayer.Vec w.Sym} {u' : DifferentialLayer.Vec w'.Sym}
    (k : ∀ x, x.1 ∈ g.lanes → EqOn (w.pathV x u) (w'.pathV x u') g.span) :
    DifferentialLayer.VRel (Same g.lanes) u u' :=
  sameV.mpr fun q hq => h.unique
    (Beat.of_nice (h.world.nice_vec _) (h.lane hq.2.1) subset_rfl subset_rfl)
    (Beat.of_nice (c.ok'.world.nice_vec _) (c.sub hq.2.1) c.times c.widths)
    (k q.2 hq.2.1) hq.1

include m c in
lemma through [Separated p] {y v} (l : Lift s y v) (hy : y 0 = trueY w e)
    (hv : ∀ i, DifferentialLayer.VRel (Same g.lanes) (v i) (v' i))
    {q} (hq : q ∈ area w g.lanes) : LocalFacts g.leaf s y v q := by
  have root : DifferentialLayer.VRel (Same g.lanes) (y 0) (y' 0) := by
    rw [hy]
    exact same_of_span h c fun x hx _ ht =>
      (h.true_line _ ⟨h.span ht, h.lane hx, trivial⟩).trans (m.root x hx _ ht).symm
  apply localize c.overlap l m.toLift root hv hq
  constructor
  · have nice : w.Nice g.leaf := h.symbol (h.pose.leaf.mono le_rfl (by separate))
    exact h.unique
      (Beat.of_nice (c.ok'.world.nice_vec _) (c.sub hq.2.1) c.times c.widths)
      (Beat.of_nice nice (h.lane hq.2.1) subset_rfl subset_rfl)
      (fun _ ht => m.leaf q.2 hq.2.1 _ ht) hq.1
  · intro j
    rw [m.vol]
    rfl
  · intro i
    rw [m.push]
    rfl

include m c in
/-- Transport layer velocity by zero extension from lanes. This agrees
on the overlap thanks to `Manifest.support`, so `Cast.cutover` gives
regularity; band and early dependence can just be checked per label. -/
lemma extend (i) :
    ∃ u : DifferentialLayer.Vec w.Sym, DifferentialLayer.VRel (Same g.lanes) u (v' i) ∧
      (∀ q ∈ w.S, q.2.1 ∉ g.lanes → A.vec (w.here q) u = 0) ∧
      DifferentialLayer.VPred (s.Early i.succ) u ∧ DifferentialLayer.VPred (w.Sane probe) u := by
  classical
  let U (q : Relay.Pt) := if q.2.1 ∈ g.lanes then A.vec (w'.here q) (v' i) else 0
  have nice : w.Nice U := by
    apply c.cutover (c.ok'.world.nice_vec (v' i)) _ (fun _ _ hn => ite_eq_right hn)
    rintro q ⟨n, n'⟩
    by_cases k : q.2.1 ∈ g.lanes
    · exact ite_eq_left k
    exact (ite_eq_right k).trans (m.support i q.2 n'.2.1 ⟨h.W ▸ n.2.1, k⟩ _ n'.1).symm
  let u := w.writeV U
  have line : Screen.Line u U := .write h.world nice
  have eq {t} (ht : t ∈ w.U) {x} (hx : x ∈ w.W) (j θ) :
      u j (w.here (t, x, θ)) =
      if x ∈ g.lanes then v' i j (w'.here (t, x, θ)) else 0 := by
    have l := congrFun (line (t, x, θ) ⟨ht, hx, trivial⟩) j
    unfold U at l
    dsimp at l
    rw [ite_apply] at l
    exact l

  refine ⟨u, sameV.mpr (fun _ hq => (line _ (c.overlap.first hq)).trans (ite_eq_left hq.2.1)),
    fun _ hq hn => (line _ hq).trans (ite_eq_right hn), ?_, ?_⟩
  · intro j
    refine h.world.early_iff.mpr ?_
    rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩ θ' k
    change u j (w.here (t, x, θ')) = _
    rw [eq ht hx, eq ht hx]
    split
    · rename_i hl
      rw [c.same_slot] at k
      exact (c.ok'.world.early_iff.mp (m.voice i j))
        (t, x, θ) ⟨c.times ht, c.sub hl, trivial⟩ θ' k
    · rfl
  · intro j t ht x hx θ
    simp only [eq ht hx]
    by_cases hl : x ∈ g.lanes
    · simpa only [ite_eq_left hl] using m.sane i j t (c.times ht) x (c.sub hl) θ
    simp only [ite_eq_right hl]
    exact StdBand.const _

public lemma Rig.dormant (i) {q} (hq : q ∈ w.S)
    (hn : q.2.1 ∉ g.lanes) : A.vec (w.here q) (f.v i) = 0 := by
  have k := h.ready.path.slot h.ok i
  have blank : ¬ s.Active i q.2 := fun a => hn (h.active _ _ hq.2.1 a)
  exact (k.dormant hq.2.1 blank hq.1).2.2.1

include m c in
lemma nearby {i} {u : DifferentialLayer.Vec w.Sym}
    (agree : DifferentialLayer.VRel (Same g.lanes) u (v' i))
    (zero : ∀ q ∈ w.S, q.2.1 ∉ g.lanes → A.vec (w.here q) u = 0) :
    (plain w).vec.B (u - f.v i) (-p.B 817.7) := by
  rw [plainV, h.normV]
  intro t ht x hx
  have hq : (t, x) ∈ w.S := ⟨h.span ht, hx, trivial⟩
  change ‖A.vec (w.here (t, x)) _‖ ≤ _
  rw [A.vec_sub]
  by_cases hl : x.1 ∈ g.lanes
  · have e : A.vec (w.here (t, x)) (f.v i) = A.vec (w'.here (t, x)) (f'.v i) :=
      (c.matchesLane x hl).v i (h.span ht)
    rw [sameV.mp agree _ ⟨h.span ht, hl, trivial⟩, e, ← A.vec_sub]
    exact (A.norm_vec_le ..).trans (m.near i)
  · rw [zero _ hq hl, h.dormant i hq hl, sub_self, norm_zero]
    exact (Real.exp_pos _).le

include m c in
lemma tint {r : Ride w} (k : Carriage e g s f r)
    (v : DifferentialLayer.VRel (Same g.lanes) (r.v last) (v' last))
    (u : DifferentialLayer.Vec w.Sym)
    (matchLane : ∀ x, x.1 ∈ g.lanes → EqOn (w.pathV x u) (w'.pathV x seed) g.span)
    (blank : ∀ q ∈ w.S, q.2.1 ∉ g.lanes → A.vec (w.here q) u = 0) :
    Tint r u := by
  rw [Tint, plainV, h.normV]
  intro t ht x hx
  unfold World.pathV
  by_cases hl : x.1 ∈ g.lanes
  · have rgn := c.overlap
    have agreed := rgn.osc ((rgn.rel 0).subV v (same_of_span h c matchLane))
    rw [sameV.mp agreed (t, x) ⟨h.span ht, hl, trivial⟩]
    apply (A.norm_vec_le ..).trans
    -- Old accuracy modulo an unspecified quiet term: apply osc.
    obtain ⟨a, ha, low⟩ := m.osc
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    have hu : A.osc probe (a j) = 0 := by rw [A.osc_eq, (ha j : A.avg probe _ = _), sub_self]
    apply le_trans _ ((norm_le_pi_norm (v' last - a - seed) j).trans low)
    rw [sub_right_comm]
    simpa only [Function.comp_apply, Pi.sub_apply, map_sub, hu, sub_zero] using
      A.norm_osc probe ((v' last - seed - a) j)
  · have a : DifferentialLayer.VRel (Same (w.W \ g.lanes))
      (r.v last - u) (0 : DifferentialLayer.Vec w.Sym) := by
      refine sameV.mpr (fun q m => ?_)
      have hq := h.outside.first m
      rw [A.vec_sub, k.lanes _ _ hq m.2.1.2, blank q hq m.2.1.2, sub_self]
      rfl
    have zero := h.outside.osc a
    rw [show A.osc probe ∘ (0 : DifferentialLayer.Vec w.Sym) =
      0 from funext fun _ => map_zero _] at zero
    rw [sameV.mp zero (t, x) ⟨h.span ht, ⟨hx, hl⟩, trivial⟩, A.vec_zero, norm_zero]
    exact (Real.exp_pos _).le

/-! ## The carriage -/

public lemma Rig.cheapVoice [Separated p] {i u}
    (n : (plain w).vec.B (u - f.v i) (-p.B 817.7)) :
    (plain w).vec.B u Flight.centerFee :=
  (n.mono (by separate)).of_sub (h.ready.center.X_le i).1

include m c in
/-- Absolute lift on the new workspace, velocity close to the new flight,
with probe accuracy against matched seeds (agree on lanes, zero off lanes;
such as that in `Offers`). -/
public theorem Rig.carry [Separated p] :
    ∃ r, Carriage e g s f r ∧
      ∀ u : DifferentialLayer.Vec w.Sym,
        (∀ x, x.1 ∈ g.lanes → EqOn (w.pathV x u) (w'.pathV x seed) g.span) →
        (∀ q ∈ w.S, q.2.1 ∉ g.lanes → A.vec (w.here q) u = 0) →
          Tint r u := by
  choose v agree zero voice sane using extend h m c
  have near i := nearby h m c (agree i) (zero i)
  obtain ⟨y, root, l⟩ := lifted h.ok (fun j => (h.pref h.true_line j).1) voice
    (fun i => (h.est i).converges (h.cheapVoice (near i)))
  have k (q) (hq : q ∈ w.S) : LocalFacts g.leaf s y v q := by
    by_cases hl : q.2.1 ∈ g.lanes
    · exact through h m c l root agree ⟨hq.1, hl, trivial⟩
    · exact off h.bearing l root zero hq hl
  have ride : Carriage e g s f ⟨y, v⟩ := {
    root := root
    leaf := fun q hq => (k q hq).leaf_eq
    toLift := l
    vol j := show (DifferentialLayer.jacobian s.stack.dx (y j)).det =
      1 from h.world.ext (fun q hq => (k q hq).vol j)
    voice := voice
    lanes := zero
    sane := sane
    push i := h.world.vec_ext (fun q hq => (k q hq).push i)
    near i := plainV.mp (near i) }
  exact ⟨_, ride, tint h m c ride (agree _)⟩

end PressureFeedback.Relay.Rudder

end

end OAI.MathematicalPhysics.NavierStokes
