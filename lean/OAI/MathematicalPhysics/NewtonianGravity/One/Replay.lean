module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Design
import OAI.MathematicalPhysics.NewtonianGravity.One.WorkSpec

/-!
# Prefix locality of links

For splicing across runs in the scheduled construction: on changing
the ghost but keeping enough of its prefix, we get **equality** of
departure tracks (also physical point map and density).

This uses locality already built into the scripts of links: controls to
and from zero on bounded intervals, dispatch by local data,
and agreement of reference data and screening given a sufficient tape prefix.
The continuous solve for joining flights is used only as a function of
matched data.

The computation budgets here are immaterial. This proof, like splicing
itself, belongs to verification of trajectories, not to the processor
algorithm.
-/

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter
open scoped FastNormed FastBox FastVolume FastCoord

namespace Link.FIR

/-! ## Locality of the window construction -/

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {h : ℕ} {m m' : ℕ → Transfer X} {M M' : ℤ → Transfer X}

private theorem evolve_congr (hm : ∀ i < h, m i = m' i)
    (n : ℕ) (hn : n ≤ h) : evolve h m n = evolve h m' n := by
  induction n with
  | zero => rw [evolve, evolve]
  | succ n ih => rw [evolve, evolve, hm n hn, ih (Nat.le_of_succ_le hn)]

variable [CompleteSpace X]

private theorem bridge_congr (hm : ∀ i < h, m i = m' i)
    {n : ℕ} (hn : n ≤ h) (x y : X × ℝ →L[ℝ] X) :
    bridge h m x y n = bridge h m' x y n := by
  unfold bridge controls response
  rw [evolve_congr hm n hn, evolve_congr hm h le_rfl]

private theorem pulse_congr {i : ℤ}
    (hm : ∀ k : ℤ, i ≤ k → k ≤ i + 2*h → M k = M' k)
    {j : ℕ} (hj : j ≤ 2*h) : pulse h M i j = pulse h M' i j := by
  unfold pulse
  split
  · refine bridge_congr ?_ (by omega) _ _
    intro n hn; unfold fromAt
    exact hm _ (by omega) (by omega)
  split
  · rfl
  · rw [hm (i+h) (by omega) (by omega)]
    refine bridge_congr ?_ (by omega) _ _
    intro n hn; unfold fromAt
    exact hm _ (by omega) (by omega)

private theorem source_congr {ι : Type} [Fintype ι] {w w' : ℤ → ℝ} {k : ℤ}
    {M M' : ℤ → Transfer (EuclideanSpace ℝ ι)}
    (hm : ∀ i : ℤ, (i - k).natAbs ≤ 2*h → M i = M' i ∧ w i = w' i) :
    source h M w k = source h M' w' k := by
  unfold source band
  apply congrArg Ell.mk
  apply Finset.sum_congr rfl
  intro j hj
  have hj : j ≤ 2*h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold seeds
  rw [pulse_congr (M := M) (M' := M') (fun _ _ _ => (hm _ (by omega)).1) hj,
    (hm _ (by omega)).2]

end Link.FIR

namespace Problem
variable {P : Problem}

/-! ## Replication through local matches -/

namespace Query.Replica

variable {q q' : P.Query} (r : q.Replica q')
include r

private theorem k : q.k = q'.k := congrArg Outer.k r.o

private theorem L : q.L = q'.L :=
  show (2:ℝ) ^ q.n = 2 ^ q'.n by rw [r.n]

private theorem w : q.w = q'.w := by rw [Query.w, Query.w, r.L]

private theorem t : q.t = q'.t := by
  unfold Query.t Query.factor
  rw [r.w, r.L, r.V]

private theorem e : q.e = q'.e := by unfold Query.e; rw [r.E, r.V]

private theorem ang : q.ang = q'.ang := by unfold Query.ang; rw [r.J, r.V, r.L]

private theorem sign : q.sign = q'.sign := congrArg Match.parity r.flip

private theorem winding : q.ω = q'.ω := by unfold ω; rw [r.leg, r.time, r.y]

private theorem enc : q.enc = q'.enc := by
  funext p
  have hs : q.spin = q'.spin := by
    rw [q.spin_eq, q'.spin_eq]
    unfold inst
    rw [r.site, r.y, r.k]
  have hc : q.charts p = q'.charts p := by unfold charts inst; rw [r.n, r.k, r.site]
  have hsu : q.setup = q'.setup := congrArg P.setup r.site
  have ha : q.action p = q'.action p :=
    show (q.enc p).S = (q'.enc p).S by rw [q.action_eq, q'.action_eq, hc, hsu]
  have he : q.embed p = q'.embed p :=
    show (q.enc p).embed = (q'.enc p).embed by rw [q.embed_eq, q'.embed_eq, hc, hsu, r.V, r.sign]
  unfold Query.enc
  rw [r.L, r.V, r.y, hs, r.sign, ha, he]

private theorem density : q.density = q'.density := by
  unfold Query.density
  rw [r.enc, r.panel, r.e, r.ang]

private theorem dispatch (term : P.Terminals) : q.dispatch = q'.dispatch := by
  funext p s
  exact congrFun ((term s).replay r.o r.site r.n r.flip r.index r.enc) p

private theorem point (term : P.Terminals) : q.point = q'.point := by
  unfold Query.point
  rw [r.dispatch term, r.panel, r.e, r.ang]

private theorem matrix (r' : q.next.Replica q'.next) : q.M = q'.M := by
  unfold M fiberMove fiberLift fiberProj cross
  rw [r.winding, r.y, r.leg, r.gain, r.time, r'.y]

end Query.Replica

namespace Half

variable {s : Side}

private structure Paired (h h' : P.Half s) : Prop where
  focus : h.q.Replica h'.q
  panel : h.p = h'.p
  departure : h.dep.Replica h'.dep

namespace Paired

variable {h h' : P.Half s} (r : Paired h h')
include r

private theorem vel : h.q.vel s = h'.q.vel s := by
  cases s
  · unfold Query.vel
    rw [r.focus.leg, r.focus.time, r.focus.y]
  · have w : h.q.prev.Replica h'.q.prev := r.departure
    unfold Query.vel
    rw [w.gain, w.leg, w.time, w.y]

private theorem enc : h.r = h'.r := by
  unfold Half.r; rw [r.focus.enc, r.panel]

private theorem tip : h.tip = h'.tip := by unfold Half.tip; rw [r.panel]

private theorem ticket : h.ticket = h'.ticket := by
  have hc : h.circ = h'.circ := by unfold circ; rw [r.focus.site, r.focus.y, r.vel]
  unfold Half.ticket
  rw [r.vel, refEllipse_def, h'.refEllipse_def, r.tip, r.focus.sign, hc, r.enc]

private theorem call : h.call = h'.call := by
  have hs : h.spin = h'.spin := by rw [spin_def, h'.spin_def, r.enc, r.panel, r.tip]
  unfold Half.call look localUnits y
  rw [r.focus.site, r.focus.y, r.focus.sign, r.panel, hs]

private theorem dispatch (term : P.Terminals) : h.dispatch = h'.dispatch := by
  unfold Half.dispatch; rw [r.panel, r.focus.dispatch term]

private theorem z (term : P.Terminals) : h.z = h'.z := by
  funext x
  rw [z_def, h'.z_def, r.dispatch term, r.call]

private theorem middle (term : P.Terminals) : h.middle = h'.middle := by
  funext n x
  rw [middle_def, h'.middle_def, r.departure.L, r.departure.V,
    endpoint_def, h'.endpoint_def, flight_def, h'.flight_def,
    r.focus.site, r.focus.L, r.focus.V, r.dispatch term, r.call]

end Paired
end Half

namespace Bridge

private theorem z_eq (term : P.Terminals) {b b' : P.Bridge}
    (r : ∀ s, Half.Paired (b.half s) (b'.half s)) : b.z = b'.z := by
  have f (s) : (b.q s).Replica (b'.q s) := (r s).focus
  have ht : b.ticket = b'.ticket := funext fun s => (r s).ticket
  have hs : b.start = b'.start := by
    funext s g
    unfold start; rw [ht]
  have hc : b.constraint = b'.constraint := by
    funext s
    unfold constraint key mark
    rw [(r s.flip).middle term, (r s).middle term, ht]
  have he : b.energy = b'.energy := funext fun s => (f s).e
  have hb : b.solve = b'.solve := by
    funext s n e u
    rw [b.solve_def, b'.solve_def, hc, hs]
  funext s
  unfold z terminal ticketAt actual
  rw [(f s).ang, (f s).e, he, hb, (r s).z term]

end Bridge
end Problem

/-! ## The link track -/

namespace Link

open Problem

variable {P : Problem} {q q' : P.Query}

private theorem track_eq (term : P.Terminals)
    (wide : ∀ j : ℤ, j.natAbs ≤ 4*P.period+1 → (q.shift j).Replica (q'.shift j)) :
    track q .track = track q' .track := by
  have r : q.Replica q' := by simpa only [Query.shift_zero] using wide 0 (by omega)
  have n : q.next.Replica q'.next := wide 1 (by omega)
  -- Window sums use only a finite horizon.
  have he : departure q = departure q' := by
    have pair (i) (hi : (i - q.i).natAbs ≤ 4*P.period+1) :
        Query.Replica ⟨q.x, i⟩ ⟨q'.x, i⟩ := by
      have h := wide _ hi
      unfold Query.shift at h
      rw [← r.i, add_sub_cancel] at h
      exact h
    unfold departure
    rw [← r.i]
    exact FIR.source_congr fun i hi =>
      let p := pair i (by omega)
      ⟨p.matrix (pair (i+1) (by omega)), p.w⟩
  -- Actual join.
  have hz (c) : (spanAt q c).z = (spanAt q' c).z := by
    refine Bridge.z_eq term fun s => ?_
    cases s
    · exact ⟨r, congrFun r.panel _, r⟩
    · refine ⟨n, congrFun n.panel _, ?_⟩
      change q.next.prev.Replica q'.next.prev
      rwa [Query.next_prev, Query.next_prev]
  -- Mesh and aperture.
  have hs : stride q = stride q' := by unfold stride; rw [r.n]
  have hl : laps q = laps q' := by unfold laps; rw [hs]
  have hp : port q = port q' := by
    funext s j x; unfold port Bridge.port; rw [hl, hz]
  have hd : D q = D q' := by
    funext s j c; unfold D Bridge.D; rw [hl, hz]
  have hm : spacing q = spacing q' := by unfold spacing pitch; rw [hs, r.L]
  have hsp : spin q = spin q' := funext fun
    | .past => n.t
    | .future => r.t
  have ha : ask (q.pier .future) = ask (q'.pier .future) := by
    rw [Query.pier, Query.pier]
    unfold ask; rw [r.density]
  have hplan : plan q = plan q' := by
    have he : ell q .future = ell q' .future := he
    unfold plan cap budgetZ spinVol
    rw [he, hm, r.winding, hsp, ha, hd]
  have ht : trim q .track = trim q' .track := by unfold trim; rw [r.h]
  have hc : cuts q .track = cuts q' .track := by unfold cuts; rw [r.cuts, n.cuts]
  unfold track page zone radius
  rw [hp, hplan, ht, hc]

/-- Replay the constructed route. -/
public theorem route_replay (term : P.Terminals) (loc : P.Replicates) :
    (route P).Replays := by
  obtain ⟨B, h⟩ := loc
  use fun k => B k * 2
  let R := 4*P.period+1
  filter_upwards [P.query_x.eventually (P.eventually_queries.mp h),
    P.above_n (fun o => (P.l o.k * R : ℕ))] with q hrep hlarge τ hl
  have wide (j : ℤ) (hj : j.natAbs ≤ R) :
      ((q.withGhost τ).shift j).Replica (q.shift j) := by
    have hs := (q.n_shift j).trans (Nat.mul_le_mul_left _ hj)
    have hy : (q.shift j).n ≤ 2*q.n := by
      have hx : P.l q.k * R ≤ q.n := Nat.cast_le.mp hlarge.le
      omega
    apply hrep (q.i+j)
    change τ.label q.x.c (B q.k * (q.shift j).n) = _
    have hj : B q.k * (q.shift j).n ≤ B q.k * 2 * q.n := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hy
    rw [← τ.label_take _ hj, hl, q.x.ghost.label_take _ hj]
    rfl
  have r : (q.withGhost τ).Replica q := by simpa only [Query.shift_zero] using wide 0 (by omega)
  exact ⟨track_eq term wide, r.point term, r.density⟩

end Link
end OAI.MathematicalPhysics.NewtonianGravity.One
