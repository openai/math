module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.Source

/-!
# Meeting at cargo seams

The actual packets handed over (not the modeled packets) are exactly
the pieces' vorticity seams. The issue corner increments the slot index;
the landing corner hands off through posed chambers.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Helm

open Analysis.AsymptoticField MemoryGeometry PacketTravel CascadeTransport CapsuleExposure Ribbon
open Set
open scoped FastVector ContDiff
open PhysicalCascade (high)

section

/-- Push in scalar frames. -/
private lemma push_scalar {s : Ribbon.Seat} {h : ℝ} (ne : h ≠ 0) (hs : s.lin = h • 1)
    (f : Wind) (x : R3) :
    s.push f x = (h ^ 2)⁻¹ • f (h⁻¹ • (x - s.c)) := by
  have inv (y) : s.inv y = h⁻¹ • y := by
    have g := s.lin_inv y
    rw [hs] at g
    exact (eq_inv_smul_iff₀ ne).mpr g
  rw [Seat.push, Seat.home, inv, Seat.coeff, Seat.det, hs, mat_det_smul, mat_det_one, mul_one]
  rw [smul_smul, show (h ^ 3)⁻¹ * h = (h ^ 2)⁻¹ by field_simp]
  rfl

variable [Scale] [par : Params] {l : Leg} {i : ℕ}

private abbrev size (i : ℕ) :=
  (Root.system i).h (Root.system i).Em

private lemma size_pos (i) : 0 < size i :=
  mul_pos (Real.rpow_pos_of_pos (scalePower_pos ..) _) (scalePower_pos ..)

private lemma size_ei (i) :
    (Root.system i).h (Root.system i).Ei = (Root.system i).n * size i := by
  have e : (Root.system i).Ei = (Root.system i).n * (Root.system i).Em := by
    change scalePower _ _ = scalePower _ _ * scalePower _ _
    rw [← scalePower_add_apply]; congr 1; ring
  rw [e, size, Root.h, Root.h, mul_left_comm]

variable [Width]

private abbrev cost (j : Port l i) :=
  Voyage.vis i ((Width.table i).portCrew j) * Cargo.unit (Root.system i)

private lemma ratio_eq (j : Port l i) : Voyage.ratio j = cost j * size i ^ 2 := by
  unfold Voyage.ratio cost size Cargo.unit Root.flux; ring

/-- Read one cradle contribution as a plant, also tracking rescaling
for the case of different units at arrival. -/
private lemma grown {s : Ribbon.Seat} (j : Port l i) (f : Wind) {a : ℝ}
    (ne : a ≠ 0) (lin : s.lin = (a * size i) • 1) :
    Voyage.ratio j • s.push f =
      Cargo.plant ((a ^ 2)⁻¹ * cost j) (a * size i) s.c f := by
  have nz := (size_pos i).ne'
  funext x
  rw [Pi.smul_apply, push_scalar (mul_ne_zero ne nz) lin, ratio_eq, smul_smul,
    show cost j * size i ^ 2 * ((a * size i) ^ 2)⁻¹ = (a ^ 2)⁻¹ * cost j by
      generalize size i = b at nz ⊢
      generalize cost j = c
      field_simp]
  rfl

private lemma planted {s : Ribbon.Seat} (j : Port l i) (f : Wind)
    {w : ℝ} (value : cost j = w) {x} (site : s.c = x) (lin : s.lin = size i • 1) :
    Voyage.ratio j • s.push f = Cargo.plant w (size i) x f := by
  simpa [value, site] using grown (s := s) j f one_ne_zero (by simpa)

variable [Roster] [PacketTravel.Direct] [Reservation]

/-- Literal-index seams from bookings: direct toMain and three through legs. -/
class Lines (i : ℕ) : Prop where
  lands (s) : Lands (Direct.ticket.pod i none s) (Root.system i) s
  returns (k s) : Returns
    (fun l => (Reservation.tickets.side l k).pod i (some k) s) (Root.system i) k s

omit [Width] [Roster] in
lemma lines [DirectLands] [ThroughBooking] : Ev i, Lines i := by
  filter_upwards [DirectLands.lands, ThroughBooking.returns] with i h k
  exact ⟨h, k⟩

namespace Lines

variable [Lines i]

private theorem direct (j : Port .toMain i) :
    Lands (Voyage.pod (l := .toMain) j) (Root.system i) ((Roster.manifest i).label .early j) :=
  Lines.lands _

private abbrev house (j : Cell .late i) := ((Width.table i).portCrew j).side
private abbrev site (j : Cell .late i) := (Roster.manifest i).label .late j

private theorem sides (j : Cell .late i) :
    Returns
      (fun l => (Reservation.tickets.side l (house j)).pod i (some (house j)) (site j))
      (Root.system i) (house j) (site j) :=
  Lines.returns _ _

end Lines

/-- Unposed points of interface. -/
def entry (l : Leg) (cargo : (In l).raw i) : Wind :=
  ∑ j, Voyage.ratio (l := l) j • (Raw.unposed l i l.start j).push
    ((Boarding.ship _ _ _).symm cargo j)

private def exit (l : Leg) (cargo : (Out l).raw i) : Wind :=
  ∑ j, Voyage.ratio (l := l) j • (Raw.unposed l i l.stop j).push
    ((Boarding.ship _ _ _).symm cargo j)

section

private lemma start_arm [Charts i] (j : Port l i) :
    (Raw.unposed l i l.start j).lin = (Voyage.pod j).arm l.start :=
  (Charts.pod j).seat_lin (left_mem_Icc.mpr (Leg.start_lt_stop _).le)

private lemma stop_arm [Charts i] (j : Port l i) :
    (Raw.unposed l i l.stop j).lin = (Voyage.pod j).arm l.stop :=
  (Charts.pod j).seat_lin (right_mem_Icc.mpr (Leg.start_lt_stop _).le)

variable [Lines i] [Charts i]

private lemma exit_arrive (z : (Out .arrive).raw i) :
    exit .arrive z = Cargo.accepted i z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have g := Lines.sides j
  have c : (Raw.unposed .arrive i Leg.arrive.stop j).c =
      (Roster.manifest i).finish (Root.system i) .late j := g.arrival
  rw [grown _ _ (a := (Root.system i).n) (scalePower_pos ..).ne', c, size_ei]
  exact (stop_arm j).trans g.arrival_arm

lemma entry_sail (z : (In .sail).raw i) :
    entry .sail z = Cargo.outbound i .late z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have g := Lines.sides j
  exact planted j _ rfl g.dep ((start_arm j).trans g.dep_arm)

lemma entry_toMain (z : (In .toMain).raw i) :
    entry .toMain z = Cargo.outbound i .early z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have g := Lines.direct j
  exact planted j _ rfl g.dep ((start_arm j).trans g.dep_arm)

private lemma exit_toMain (z : (Out .toMain).raw i) :
    exit .toMain z = Cargo.landed i z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have g := Lines.direct j
  have ne : (Width.table i).portCrew j ≠ .sign := by
    obtain ⟨k, h, j, rfl⟩ := board_covers _ j
    rw [portCrew_board]
    rintro rfl
    exact h.elim
  refine planted j _ ?_ g.endpt ((stop_arm j).trans g.endpt_arm)
  rw [cost, Voyage.vis, Cargo.weight, ite_eq_right ne]

private lemma exit_sail (z : (Out .sail).raw i) :
    exit .sail z = entry .issue z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have g := Lines.sides j
  have c : Raw.unposed .sail i Leg.sail.stop j = Raw.unposed .issue i Leg.issue.start j := by
    refine Seat.ext' _ _ ?_ g.tie
    rw [stop_arm, start_arm]
    exact g.tie_arm
  rw [c]
  rfl

private lemma exit_issue (z : (Out .issue).raw i) {s : Ribbon.Seat} (center : s.c = 0)
    (lin : s.lin = (Root.system i).n⁻¹ • 1) :
    exit .issue z = s.push (entry .arrive z) := by
  rw [exit, entry, Seat.push_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have g := Lines.sides j
  have c : Raw.unposed .issue i Leg.issue.stop j =
      (Raw.unposed .arrive i Leg.arrive.start j).trans s := by
    apply Seat.ext'
    · rw [Seat.trans_lin, lin, smul_mul_assoc, one_mul, stop_arm, start_arm]
      exact g.issue_arm
    · rw [Seat.trans_c, Seat.place, center, add_zero, lin]
      exact g.issue
  rw [c, Seat.trans_push, Seat.push_smul]
  rfl

end

namespace Voyage

variable [FrameRegistration.Score] [Gimbal]

lemma Used.start {v : Voyage l i} (h : v.Used) :
    v.q l.start = entry l v.cargo := by
  obtain ⟨_, g⟩ := h.posed.geared
  have e : v.swing l.start = .refl := by
    cases l
    · rfl
    · exact g.toMainRefl (by norm_num [Leg.start])
    · rfl
    · exact g.sideRefl (by norm_num [Leg.start])
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.ready.start]
  change _ • ((Raw.unposed l i l.start j).trans (v.swing _).toSeat).push _ = _
  rw [e, Ride.refl, Ride.still]
  simp only [Seat.trans_refl]
  rfl

omit [FrameRegistration.Score] in
private lemma landing (v : Voyage l i) :
    v.gain • v.q l.stop = (v.swing l.stop).toSeat.push (exit l v.lands) := by
  rw [q, Finset.smul_sum, exit, Seat.push_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ⇑((Boarding.ship _ _ _).symm v.lands j) = v.gain • ⇑(v.path j l.stop) := by
    rw [lands_port]
    rfl
  rw [e, Seat.push_smul, Seat.push_smul, Seat.push_smul, ← Seat.trans_push, smul_comm]
  rfl

namespace Posed

private lemma finish {v : Voyage l i} (p : v.Posed) (hl : l ≠ .toMain) :
    v.q l.stop = (v.swing l.stop).toSeat.push (exit l v.lands) := by
  rw [← landing, p.gain_eq, ite_eq_right hl, one_smul]

variable [Lines i] [Charts i]

lemma accepted {v : Voyage .arrive i} (p : v.Posed) :
    v.q 0.02 = Cargo.accepted i v.lands := by
  have e : Leg.arrive.stop = 0.02 := time02
  rw [← e, p.finish (by decide), exit_arrive]
  exact Seat.refl_push _

lemma pass {v : Voyage .sail i} (p : v.Posed) :
    v.q 0.13 = entry .issue v.lands := by
  have e : Leg.sail.stop = 0.13 := time13
  rw [← e, p.finish (by decide), exit_sail]
  exact Seat.refl_push _

lemma landed [Separated par] [Funded i] {v : Voyage .toMain i} (p : v.Posed) :
    v.q 0.13 = (FrameRegistration.Raw.P v.pose 0.13).seat.push
      (FrameRegistration.Raw.m v.pose ^ 2 • Cargo.landed i v.lands) := by
  have g : Leg.toMain.stop = 0.13 := time13
  have h : (v.swing 0.13).toSeat = (FrameRegistration.Raw.P v.pose 0.13).seat :=
    congrArg Ride.toSeat (FrameRegistration.Raw.toMain_land v.pose)
  rw [Seat.push_smul, ← exit_toMain, ← h, ← g, ← landing, p.gain_eq, ite_eq_left rfl,
    inv_pow, smul_inv_smul₀ (pow_ne_zero _ p.m.pos.ne')]

lemma issued {v : Voyage .issue i} (p : v.Posed) :
    (FrameRegistration.Raw.arm i v.pose 1).vort (v.q 1) = entry .arrive v.lands := by
  obtain ⟨_, g⟩ := p.geared
  let s := (FrameRegistration.Raw.C i v.pose 1).seat
  have lin : s.lin = (Root.system i).n⁻¹ • 1 := rfl
  have e : (FrameRegistration.Raw.arm i v.pose 1).seat = s.trans (v.swing 1).toSeat := by
    rw [FrameRegistration.Raw.arm, Frame.seat_comp, ← FrameRegistration.Raw.side_issue]
    rfl
  have q : v.q 1 = (v.swing 1).toSeat.push (exit .issue v.lands) := p.finish (by decide)
  rw [← Frame.seat_pull, q, exit_issue _ (s := s) g.issue lin,
    ← Seat.trans_push, ← e, Seat.pull_push]

end Posed
end Voyage

end

/-!
# Blank preload

In the absence of gusts a high-charge entry packet retains
additional derivatives even through the leg. The high-charge
induction really is on the finite slices: through-path premiums have
strict prefix dependence. Thus feedback enters only after learning
the bill on a snapshot, and the holding convention pays the whole
next slice.
-/

variable [Scale] [P : Params] [Width] {l : Leg} {i : ℕ}

abbrev depth := PhysicalCascade.m + 11

namespace Voyage

variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] [Wet]
variable [Separated P] [Funded i] {v : Voyage l i}

/-- Entry charge bound at higher order. -/
abbrev Heavy (v : Voyage l i) (A : ℝ) :=
  ∀ j, ‖(v.packet j).toSm.atOrder depth‖ ≤ A

private lemma Ready.preload [Calendar] (h : v.Ready) (wet : Snap i)
    {far} (recycle : v.Recycled far) (still : v.gust = 0)
    {A : ℝ} (entry : v.Heavy A) (ha : A ≤ high 931 i)
    (t j) :
    ‖(v.path j t).atOrder depth‖ ≤ high 900 i * A := by
  have light := h.light wet recycle le_rfl (fun j => (entry j).trans ha) (by
    intro s hs j
    have z : v.addend j s = 0 := by
      apply DFunLike.coe_injective
      rw [h.airborne, indicator_of_mem hs, uplift, still, Pi.zero_apply, Seat.turn_zero,
        smul_zero]
      rfl
    rw [z, ParabolicEvolution.mass_zero]
    exact (inv_pos.mpr (scalePower_pos ..)).le)
  exact (((h.ticket j).preload le_rfl (right_mem_Icc.mpr l.start_lt_stop.le)
    (fun s hs => light s hs j)).2 t (.inr rfl) _).trans
      (mul_le_mul_of_nonneg_left (entry j) (scalePower_pos ..).le)

variable [Calendar] [FrameRegistration.Score]

lemma Used.preload
    [Widths i] [Charts i]
    {s : Voyage .sail i} {v : Voyage .issue i}
    (g : s.Used) (h : v.Used) (wet : Snap i)
    {far far'} (recycle : s.Recycled far) (recycle' : v.Recycled far')
    (still : s.gust = 0) (still' : v.gust = 0)
    (entry : s.Heavy (high 930 i)) (pass : s.lands = v.cargo)
    {t} (ht : t ∈ span .issue) :
    JetBoundOn depth 1 1 (v.q t) univ (skim i) := by
  have passes : v.Heavy (high 931 i) := by
    intro j
    have z := g.ready.preload wet recycle still entry (by bank) Leg.sail.stop j
    have e := s.lands_port j
    rw [g.posed.gain_eq, ite_eq_right (by decide), one_smul, pass] at e
    have e' : (v.packet j).toSm = s.path j Leg.sail.stop := congrArg Sm.toSm e
    rw [e']
    exact z.trans (by bank)
  exact h.posed.skim ht le_rfl fun j =>
    (h.ready.preload wet recycle' still' passes le_rfl t j).trans (by bank)

end Voyage

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes
