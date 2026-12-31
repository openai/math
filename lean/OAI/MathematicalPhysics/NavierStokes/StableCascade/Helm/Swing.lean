module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.HelmVoyage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Snapshot
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ValveRaw
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Moving seats through a voyage

Decode poses on a leg; compose with pod frames. Check that the dial
ingredients really give the transformed velocity, down to the speeds.
Half-open spin suffices there; carry placement bounds also through the
endpoints by continuity. Then pay to insert the gust via the near input.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Helm

open Analysis.AsymptoticField MemoryGeometry PacketTravel CascadeTransport CapsuleExposure Ribbon
open Set
open scoped FastVector
open PhysicalCascade (vpow high)

section

private lemma through {l} {f : ℝ → ℝ} {a}
    (hc : ContinuousOn f (span l)) (h : ∀ t ∈ spin l, f t ≤ a) {t} (ht : t ∈ span l) :
    f t ≤ a := by
  rw [span, ← closure_Ico l.start_lt_stop.ne] at ht hc
  exact le_on_closure h hc continuousOn_const ht

open FrameRegistration.Raw

private lemma place_near {q : Sim ℝ} {δ} (h : ‖q - ident‖ ≤ δ)
    (small : δ ≤ 1 / 2) (x : R3) :
    ‖(frame q).seat.place x - x‖ ≤ 7 * δ * ‖x‖ + 3 * δ := by
  rw [Seat.place, frame_lin (mem_goodSim.mpr (h.trans small)), add_sub_right_comm]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_center q).trans (by gcongr)))
  exact ((lin q - 1).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((lin_near q).trans (by gcongr)) (norm_nonneg _))

private lemma unput_home {p} (h : p ∈ goodSim) :
    unput p = (frame p).seat.home := by
  funext x
  rw [unput, Seat.home, Seat.inv_eq, frame_lin h]
  rfl

variable [Scale] [par : Params] {l : Leg} {i : ℕ}

lemma thin [Separated par] [Funded i] : thinness i ≤ 1 / 4 := by bank

private lemma thinner [Separated par] [Funded i] : thinness i ≤ 1 / 2 :=
  thin.trans (by norm_num)

variable [Width]

abbrev ticketPrice := high 902

section
variable [Roster] [PacketTravel.Direct] [Reservation]

/-- Sound charts for all leg realizations. -/
class Charts (i : ℕ) : Prop where
  pod {l : Leg} (j : Port l i) : (Voyage.pod j).Sound (Root.system i) l

lemma charts [PodLaw] [Roster.Sound] [DirectOk] [Secure] : Ev i, Charts i := by
  have h : Ev i, ∀ (l) (j : Port l i), (Voyage.pod j).Sound (Root.system i) l :=
    Filter.eventually_all.mpr fun l => Atlas.sound (Atlas.late_ok l)
  exact h.mono fun _ g => ⟨g _⟩

end

namespace Voyage

abbrev rate (v : Voyage l i) := α v.pose
abbrev frame (v : Voyage l i) (t) := Raw.group (v.vapor t)
abbrev main (v : Voyage l i) (t) := Raw.mainFrame (v.vapor t)

namespace Posed

variable [FrameRegistration.Score] {v : Voyage l i} (p : v.Posed) {t : ℝ}
include p

lemma frame_swing (ht : t ∈ spin l) :
    (v.swing t).toSeat = (v.frame t).seat := by rw [p.swing_eq ht]; rfl

lemma norm_lin (ht : t ∈ spin l) :
    ‖(v.swing t).lin‖ = (v.frame t).l := by rw [p.frame_swing ht, Frame.norm_seat_lin]

omit p in
lemma issue {w : Voyage .issue i} (h : w.Posed) (ht : t ∈ spin .issue) :
    w.main t = P w.pose t :=
  congrArg (fun x => FrameRegistration.Raw.frame x.1.2) (h.read ht).map

lemma seat_pose [Roster] [PacketTravel.Direct] [Reservation] (ht : t ∈ spin l) :
    v.seat t = Raw.posed l i t (v.frame t) := by
  funext j
  change ((pod j).seat t).trans (v.swing t).toSeat = _
  rw [p.frame_swing ht]

private lemma near (ht : t ∈ spin l) :
    ‖(v.vapor t).2.1 - ident‖ ≤ thinness i ∧
    ‖(v.vapor t).2.2 - ident‖ ≤ thinness i :=
  halves (halves (p.vapor_near ht).1).2

variable [Separated par] [Funded i]

lemma tame (ht : t ∈ spin l) : Raw.tame (v.vapor t) :=
  (p.vapor_near ht).1.trans thin

private lemma group_pose (ht : t ∈ spin l) :
    (v.vapor t).2.1 ∈ goodSim :=
  mem_goodSim.mpr ((p.near ht).1.trans thinner)

private lemma main_pose (ht : t ∈ spin l) :
    (v.vapor t).2.2 ∈ goodSim :=
  mem_goodSim.mpr ((p.near ht).2.trans thinner)

lemma frame_l (ht : t ∈ spin l) : (v.frame t).l = (v.vapor t).2.1.2.1 :=
  FrameRegistration.Raw.frame_l (length_bounds (p.group_pose ht)).floor _

lemma safe_l (ht : t ∈ spin l) : Safe (v.frame t).l := by
  rw [p.frame_l ht]; exact length_bounds (p.group_pose ht)

lemma rate (t) : Safe (v.rate t) := near_one ((p.snug.rate t).trans thinner)

lemma m : Safe (FrameRegistration.Raw.m v.pose) := near_one (p.snug.scale.trans thinner)

lemma lin (ht : t ∈ spin l) : FrameRegistration.Raw.lin (v.vapor t).2.1 = (v.swing t).lin := by
  rw [p.frame_swing ht]; exact (frame_lin (p.group_pose ht)).symm

/-! ## Through-close even at filled pose endpoints -/

lemma swing_bounds (ht : t ∈ span l) : (v.swing t).Bounds 2 := by
  have b (s) (hs : s ∈ spin l) : (v.swing s).Bounds 2 := by
    rw [p.frame_swing hs]
    exact frame_bounds (p.group_pose hs)
  have g := p.moves
  exact ⟨through g.lin.cont.norm (fun s h => (b s h).lin) ht,
    through g.inv.cont.norm (fun s h => (b s h).inv) ht,
    through g.c.cont.norm (fun s h => (b s h).c) ht⟩

lemma swing_near (ht : t ∈ span l) (x : R3) :
    ‖(v.swing t).place x - x‖ ≤ 7 * thinness i * ‖x‖ + 3 * thinness i := by
  refine through (((p.moves.place x).cont).sub continuousOn_const).norm ?_ ht
  intro s hs
  rw [Pi.sub_apply, p.frame_swing hs]
  exact place_near (p.near hs).1 thinner x

lemma main_near (ht : t ∈ spin l) (x : R3) :
    ‖(v.main t).seat.place x - x‖ ≤ 7 * thinness i * ‖x‖ + 3 * thinness i :=
  place_near (p.near ht).2 thinner x

private lemma swing_speed (ht : t ∈ spin l) :
    ‖(v.swing t).A'‖ ≤ 7 * thinness i ∧ ‖(v.swing t).c'‖ ≤ 3 * thinness i := by
  rw [p.swing_eq ht]
  have h := (p.vapor_near ht).2
  have e := ((norm_snd_le _).trans (norm_snd_le (v.speed t))).trans h
  exact ⟨(norm_dlin (p.group_pose ht) _).trans (by gcongr),
    (vec.le_of_opNorm_le norm_vec (v.speed t).2.2).trans (by gcongr)⟩

/-! ## With actual cradles -/

variable [Roster] [PacketTravel.Direct] [Reservation]

lemma power (ht : t ∈ spin l) (j) :
    (v.dial j t).power = v.rate t / (v.frame t).l ^ 2 := by
  rw [p.frame_l ht, Voyage.rate, ← (p.read ht).rate]; rfl

lemma wind (ht : t ∈ spin l) (j) :
    (v.dial j t).wind =
      v.rate t • (atLarge i
        (regular v.pose t) + v.water.2 t)
        + (v.main t).seat.symm.turn (v.beacon t) := by
  funext x
  rw [Voyage.rate, ← (p.read ht).rate, ← (p.read ht).wide]
  simp only [Pi.add_apply, Pi.smul_apply, Raw.Dial.wind]
  congr 1
  rw [Seat.turn, Seat.symm_inv, Seat.symm_place]
  change FrameRegistration.Raw.lin (v.vapor t).2.2
    (v.beacon t (unput (v.vapor t).2.2 x)) = _
  rw [← frame_lin (p.main_pose ht), unput_home (p.main_pose ht)]

variable [Charts i]

omit [Separated par] [Funded i] in
lemma motion (j) : Ride.Moves (v.ride j) (span l) := (Charts.pod j).moves.trans p.moves

omit [Separated par] [Funded i] in
lemma continuous (j) : ContinuousOn (fun t => v.seat t j) (span l) :=
  continuousOn_iff_continuous_domRestrict.mpr <| Seat.continuous_of_coords
    (continuousOn_iff_continuous_domRestrict.mp (p.motion j).lin.cont)
    (continuousOn_iff_continuous_domRestrict.mp (p.motion j).c.cont)

lemma bounds (ht : t ∈ span l) (j) : (v.seat t j).Bounds (ticketPrice i) := by
  have h := Raw.pod_bounds (Charts.pod j) ht
  have g := p.swing_bounds ht
  change (((pod j).seat t).trans _).Bounds _
  constructor
  · rw [Seat.trans_lin]; bank [g.lin, h.lin]
  · rw [Seat.trans_inv]; bank [g.inv, h.inv]
  · rw [Seat.trans_c, Seat.place]; bank [g.lin, g.c, h.c]

lemma speed (ht : t ∈ spin l) (j) :
    ‖(v.ride j t).A'‖ ≤ ticketPrice i ∧ ‖(v.ride j t).c'‖ ≤ ticketPrice i := by
  have ht' : t ∈ span l := Ico_subset_Icc_self ht
  have h : ((pod j).ride t).Bounds _ := Raw.pod_bounds (Charts.pod j) ht'
  have a : ‖((pod j).ride t).A'‖ ≤ _ := (Charts.pod j).speed_bound _ ht
  have b : ‖((pod j).ride t).c'‖ ≤ _ := (Charts.pod j).velocity_bound _ ht
  have g := p.swing_bounds ht'
  obtain ⟨a', b'⟩ := p.swing_speed ht
  simp only [ride, Ride.trans, Ride.boost]
  exact ⟨by bank [h.lin, a, g.lin, a'], by bank [a', h.c, b', g.lin, b]⟩

lemma pos (ht : t ∈ spin l) (j) :
    (v.dial j t).pos (Raw.podData (pod j) t) = (v.seat t j).place := by
  funext u
  change put (v.vapor t).2.1 _ =
    (((pod j).seat t).trans (v.swing t).toSeat).place _
  rw [put, p.lin ht, Seat.trans_place, Seat.place,
    (Charts.pod j).place (Ico_subset_Icc_self ht), p.swing_eq ht]
  rfl

lemma vel (ht : t ∈ spin l) (j) :
    (v.dial j t).vel (Raw.podData (pod j) t) = (v.ride j t).boost := by
  funext u
  have e : ((pod j).ride t).place u = _ := (Charts.pod j).place (Ico_subset_Icc_self ht) u
  have w : (v.dial j t).pose = (v.vapor t).2.1 := rfl
  rw [Raw.Dial.vel, w, p.lin ht, ride, Ride.boost_trans, e, Ride.boost, p.swing_eq ht,
    add_right_comm]
  rfl

lemma inv (ht : t ∈ spin l) (j) :
    (v.dial j t).inv (Raw.podData (pod j) t) = (v.seat t j).inv := by
  change _ * (FrameRegistration.Raw.lin (v.vapor t).2.1).inverse =
    (((pod j).seat t).trans (v.swing t).toSeat).inv
  rw [Seat.trans_inv, Seat.inv_eq, Seat.inv_eq, p.lin ht,
    (Charts.pod j).seat_lin (Ico_subset_Icc_self ht)]
  rfl

lemma drift (ht : t ∈ spin l) (j) :
    (v.dial j t).drift (Raw.podData (pod j) t) = (v.ride j t).plan (v.dial j t).wind := by
  funext u
  rw [Raw.Dial.drift, p.inv ht, p.vel ht, p.pos ht]; rfl

end Posed
end Voyage

end

/-!
# Inserting the gust

The near correction is *not* from the held histories. It carries the gust,
giving the velocity tilt exactly. Pose it contemporaneously at width squared;
the label drift then receives precisely the rate times gust.
Although resulting data can lie outside the ideal incoming corridor,
it pays within the set allowance, so the boosted wind works too.
-/

open PhysicalCascade.Valve

section
variable [Scale] [P : Params] [Separated P] [Width]
variable {l : Leg} {i : ℕ}
variable [FrameRegistration.Score] [Roster] [PacketTravel.Direct] [Reservation]
variable [Funded i] [Charts i]

namespace Voyage.Posed

variable {v : Voyage l i} (p : v.Posed)
include p

private lemma uplift {R} (f : PktStream PhysicalCascade.m R)
    (hf : ∀ t, ⇑(f t) = v.gust t)
    (cost : ‖f‖ ≤ (high 956 i)⁻¹) :
    v.Airborne v.addend ∧ ‖v.addend‖ ≤ (high 955 i)⁻¹ := by
  let T := projIcc _ _ l.start_lt_stop.le
  have c : IsCad T := IsCad.projIcc ..
  have tilt (j) : ∃ w : Breeze PhysicalCascade.m,
      (∀ t, ⇑(w t) = (spin l).indicator (v.uplift j) t) ∧ ‖w‖ ≤ (high 955 i)⁻¹ := by
    have cs := c.map (continuousOn_iff_continuous_domRestrict.mp (p.continuous j))
    have ca := c.map (continuousOn_iff_continuous_domRestrict.mp (p.moves.lin.cont.norm.pow 2))
    have hrate (t) : ‖‖(v.swing (T t)).lin‖ ^ 2‖ ≤ 4 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (p.swing_bounds (T t).property).lin _).trans
        (by norm_num)
    obtain ⟨w, hw, bound⟩ := tilt (a := l.start) (b := l.stop) cs ca f
      (B := (high 955 i)⁻¹) (inv_nonneg.mpr (scalePower_pos ..).le)
      (fun t _ => p.bounds (T t).property j) (fun t _ => hrate t) (by bank [cost])
    refine ⟨w, fun t => (hw t).trans ?_, bound⟩
    split
    next ht =>
      rw [indicator_of_mem ht, Voyage.uplift]
      simp [T, projIcc_of_mem _ (Ico_subset_Icc_self ht), hf]
    · rw [indicator_of_notMem ‹_›]
  choose w hw fee using tilt
  have ha : v.Airborne v.addend := Classical.epsilon_spec ⟨w, fun t j => hw j t⟩
  refine ⟨ha, (pi_norm_le_iff_of_nonempty _).mpr fun j => ?_⟩
  have e : v.addend j = w j :=
    Breeze.ext fun t => DFunLike.coe_injective ((ha t j).trans (hw j t).symm)
  exact e ▸ fee j

end Voyage.Posed
end

open Mesh

section
variable [p : Params] [Separated p]

wvariable PoseLine.Charged Cabled Mesh.Funded PodLaw DirectOk Secure Roster.Sound

lemma gust_price {l} (s : Test) (v : ∀ i, Voyage l i) (d)
    (hp : ∀ i, (v i).pose = PoseLine.bundle (s i))
    (hg : ∀ i, (v i).gust = gust (s i)) :
    (Ev i, (v i).Airborne (v i).addend) ∧
      Approximates (Near _) (pay d s) (fun i => (v i).addend) 0 := by
  have cost : Ev i, (v i).Airborne (v i).addend ∧
      ‖(v i).addend‖ ≤ scalePower (-Budget.vp 954) i := by
    filter_upwards [eventually_funded, charts, PoseLine.Charged.good]
      with i hi hc h
    have p : (v i).Posed := ⟨by rw [hp]; exact h.snug _, by rw [hp]; exact ⟨_, h.geared _⟩⟩
    obtain ⟨f, hf, fee⟩ := exists_minus (s i) (by bank)
    rw [← hg] at hf
    obtain ⟨u, n⟩ := p.uplift f hf fee
    exact ⟨u, n.trans (by bank)⟩
  refine ⟨cost.mono (fun _ h => h.1), ?_⟩
  have g := Growth.of_le_scalePower (cost.mono fun _ h => h.2)
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := (Near (route l)).X)).mp ⟨_, g⟩
  refine ⟨z, hz, le_trans ?_ (Mesh.Funded.lower d s)⟩
  rw [sub_zero, Budget.fee, ← Real.exp_neg]
  exact hz.norm_le_exp_iff.mpr g

end

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes
