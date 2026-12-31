module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.Point

/-!
# The sharp and real seating plans

For both trips:

* Verify the endpoint formulas: raw representatives for the
  sharp maps, and diagonal Jacobians.
* Enumerate the seats: polynomial parametrization of all
  potential sites. Its image stays in the booking room, even
  on a roomy extension in parameter space.
* Cash the estimates from booking geometry, for all real
  passengers.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade

open Analysis.AsymptoticField MemoryGeometry PacketTravel Set Metric HarmonicTransfer
open TwoRegionControl
open scoped FastVector FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-! ### Position formulas -/

public section
namespace MemoryGeometry.Fares

local notation "x" => Root.system

theorem represents_n : Represents (fun k => (x k).n) Nscl := represents_cpowN _

theorem represents_ρ : Represents (fun k => (x k).ρ) rSide := represents_cpowN _

theorem represents_ratio : Represents (fun k => (x k).Q) ratio := represents_cpowN _

theorem represents_width (a : ℝ) : Represents (fun k => (x k).w ^ a) (TwoRegionControl.width a) := by
  refine (represents_cpowN _).congr (holds_of_all fun k => ?_)
  change (Scale.n k) ^ (Ex.N * (-(1e-6 * Ex.side * a))) =
    ((Scale.n k) ^ (Ex.N * (-(1e-6 * Ex.side * 1)))) ^ a
  rw [← Real.rpow_mul (Scale.pos _).le, mul_one, ← neg_mul, mul_assoc]

theorem represents_span (a : ℝ) : Represents (fun k => (x k).spanW a) (PacketTravel.spanW a) :=
  represents_ρ.mul (represents_width _)

theorem represents_depths (a : ℝ) : Represents (fun k => (x k).H ^ (-a)) (depth a) := by
  refine (represents_cpowN _).congr (holds_of_all fun k => ?_)
  change (Scale.n k) ^ (-(a * p.S 185)) =
    ((Scale.n k) ^ p.S 185) ^ (-a)
  rw [← Real.rpow_mul (Scale.pos _).le, mul_neg, mul_comm (p.S 185)]

theorem represents_depth : Represents (fun k => (x k).H ^ (-0.05 : ℝ)) (depth 0.05) :=
  represents_depths _

omit [Params] in
theorem single {s : RepresentativeSequence ℝ} {c : 𝓡} (h : Represents s c) (j : Fin 3) :
    VRep (fun k => s k • unitVec j) (Pi.single j c) := by
  have e : (Pi.single j c : AsymptoticVector3) = c • asymptoticUnitVec j := by
    change _ = c • (Pi.single j 1 : AsymptoticVector3)
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [e]
  exact VRep.smul (vrep_unitVec j) h

theorem rep_recipient : VRep (fun k => (x k).recipient) recipient :=
  single (represents_span _) _

theorem rep_donor : VRep (fun k => (x k).donor) donor :=
  rep_recipient.sub (single ((Represents.natCast 8).mul (represents_span _)) _)

theorem rep_axis (i) : VRep (fun k => (x k).axis i) (axis i) := by
  fin_cases i
  · exact single represents_depth 2
  · exact single represents_depth.neg 2
  · exact single (represents_width _) 1

theorem rep_hub (i) : VRep (fun k => (x k).hub i) (hub i) :=
  (rep_axis i).add (single ((Represents.natCast _).mul (represents_width _)) 0)

theorem represents_diag (j) : Represents (fun k => (x k).diag j) (diagonalFare j) := by
  have sq := represents_n.pow 3
  have yz := represents_ρ.mul (sq.inv (pow_ne_zero _ (cpowN_pos _).ne'))
  fin_cases j
  · exact (represents_ρ.mul (sq.pow 2)).mul (represents_ratio.inv (cpowN_pos _).ne')
  · exact yz
  · exact yz

lemma represents_pitch : Represents (fun k => (Root.system k).h (Root.system k).Em) pitch := by
  refine (represents_cpowN _).congr (holds_of_all fun k => ?_)
  change Scale.n k ^ pitchExp =
    (Scale.n k ^ Expo.visc) ^ (-(2 : ℝ) / 3) * Scale.n k ^ (Expo.memOrd - 2 * Ex.N)
  rw [pitchExp, Real.rpow_add (Scale.pos _), mul_comm (-(2 / 3)) Expo.visc, neg_div,
      Real.rpow_mul (Scale.pos _).le]

end MemoryGeometry.Fares

namespace PacketTravel.Booking

/-- Sharp offset is the real one. -/
class ExactOffset [Offset] : Prop where
  rep : VRep (fun k => (Root.system k).offsetM 4) Offset.vec

omit [Scale] p in
theorem shift : WStep (Root.TunedTable) (Offset SmallOffset : ExactOffset) := by
  filter_upwards
  intros
  have g : (fun k => (Root.system k).offsetM 4) ≼ scalePower 0 := by
    apply Growth.of_le
    filter_upwards [Root.TunedTable.tuned] with k hk
    simpa [scalePower] using (Root.system k).offsetM_four
  obtain ⟨z, hz⟩ := VRep.of_poly g.polyGrowth
  let off : Offset := ⟨z⟩
  refine ⟨off, ⟨?_⟩, ⟨hz⟩⟩
  rw [← Real.exp_zero]
  exact hz.norm_le_exp_iff.mpr g

@[expose] def depart [Offset] : House → AsymptoticVector3 → AsymptoticVector3
  | none => fun s => cabinShift + s
  | some i => sideStart ratio i

@[expose] def land : House → AsymptoticVector3 → AsymptoticVector3
  | none => id
  | some i => sideFinish ratio i

open MemoryGeometry.Fares

private lemma factor (i) (s : AsymptoticVector3) :
    rSide • content ratio i s = fun j => diagonalFare j * (s j - axis i j) := by
  funext j
  fin_cases j
  · change rSide * ((Nscl ^ 3) ^ 2 * (ratio⁻¹ * s 0 - axis i 0)) =
      diagonalFare 0 * (s 0 - axis i 0)
    rw [axis_x, sub_zero, sub_zero, ← mul_assoc, ← mul_assoc]
    rfl
  · exact (mul_assoc ..).symm
  · exact (mul_assoc ..).symm

private lemma sideStart_eq (i) (s : AsymptoticVector3) :
    sideStart ratio i s = recipient + rSide • hub i + rSide • content ratio i s := by
  rw [sideStart, loadAt, smul_add, add_assoc]

private lemma sideFinish_eq (i) (s : AsymptoticVector3) :
    sideFinish ratio i s = donor + rSide • hub i + Nscl • rSide • content ratio i s := by
  rw [sideFinish, unpackAt, smul_add, add_assoc, smul_comm Nscl]

private lemma rep_content {s} {z} (hs : VRep s z) (i) :
    VRep (fun k => (Root.system k).content i (s k)) (rSide • content ratio i z) := by
  rw [factor]
  exact fun j => (represents_diag j).mul ((hs.sub (rep_axis i)).comp j)

theorem rep_start [Offset] [ExactOffset] {s} {z} (hs : VRep s z) (h) :
    VRep (fun k => (Root.system k).start h (s k)) (depart h z) := by
  cases h with
  | none =>
    exact ((rep_recipient.sub (single (represents_span 0.91) 2)).add ExactOffset.rep).add hs
  | some i =>
    rw [depart, sideStart_eq]
    exact (rep_recipient.add ((rep_hub i).smul represents_ρ)).add (rep_content hs i)

theorem rep_finish {s} {z} (hs : VRep s z) (h) :
    VRep (fun k => (Root.system k).finish h (s k)) (land h z) := by
  cases h with
  | none => exact hs
  | some i =>
    rw [land, sideFinish_eq]
    exact (rep_donor.add ((rep_hub i).smul represents_ρ)).add ((rep_content hs i).smul represents_n)

private lemma jac (i) (s) :
    jacobianWithin univ (fun y => rSide • content ratio i y) s = slope (some i) := by
  let A := slope (some i)
  have e : (fun y => rSide • content ratio i y) =
      fun y => A *ᵥ y - A *ᵥ axis i := by
    funext y
    rw [factor, ← Matrix.mulVec_sub]
    exact funext fun j => (Matrix.mulVec_diagonal diagonalFare (y - axis i) j).symm
  rw [e, jacobianWithin_sub_const, jacobianWithin_mulVec_id]

theorem jacobianWithin_depart [Offset] (h) (s) : jacobianWithin univ (depart h) s = slope h := by
  cases h with
  | none =>
    change jacobianWithin univ (fun y => cabinShift + id y) s = 1
    rw [jacobianWithin_const_add, jacobianWithin_id]
  | some i =>
    rw [depart, funext (sideStart_eq i), jacobianWithin_const_add, jac]

theorem jacobianWithin_land (h) (s) :
    jacobianWithin univ (land h) s = (if h = none then 1 else Nscl) • slope h := by
  cases h with
  | none => rw [ite_eq_left rfl, one_smul, land, slope, jacobianWithin_id]
  | some i =>
    rw [ite_eq_right (by simp), land, funext (sideFinish_eq i), jacobianWithin_const_add,
      jacobianWithin_smul_left, jac]

end PacketTravel.Booking
end

/-! ### A polynomial census

Independent coordinates, each of the form $b+d z^2$. Square to
keep depth of the two off-plane slabs positive (in their
respective directions) even on the extended domain.
-/

namespace PacketTravel.Booking

/-- One scalar reel in the polynomial code. -/
def Reel (h : House) (j : Fin 3) (T : Set 𝓡) : Prop :=
  ∃ b d b₀ d₀, Represents b₀ b ∧ Represents d₀ d ∧ ‖b‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧
    (∀ z : 𝓡, ‖z‖ ≤ 1 → b + d * z ^ 2 ∈ T) ∧
    ∀ k s, (Root.system k).Site h s → s j ∈ uIcc (b₀ k) (b₀ k + d₀ k)

lemma symmetric {h j T} {c w : 𝓡} {c₀ w₀} (hc : Represents c₀ c) (hw : Represents w₀ w)
    (small : ‖c‖ ≤ 1) (small' : ‖w‖ ≤ 1)
    (post : ∀ x : 𝓡, ‖x - c‖ ≤ ‖w‖ → x ∈ T)
    (pre : ∀ k s, (Root.system k).Site h s → |s j - c₀ k| ≤ w₀ k) : Reel h j T := by
  refine ⟨_, _, _, _, hc.sub hw, hw.add hw, by trop, by trop, ?_, ?_⟩
  · intro z hz
    apply post
    rw [add_sub_right_comm, sub_right_comm, sub_self, zero_sub]
    trop
  · intro k s hs
    have e := abs_sub_le_iff.mp (pre k s hs)
    change s j ∈ uIcc (c₀ k - w₀ k) (c₀ k - w₀ k + (w₀ k + w₀ k))
    rw [← add_assoc, sub_add_cancel]
    exact Icc_subset_uIcc ⟨sub_le_comm.mp e.2, sub_le_iff_le_add'.mp e.1⟩

section
variable [FarApart]

def deep (i : Fin 3) : Set 𝓡 :=
  {x | ‖x‖ ≤ ‖depth 0.1‖ ∧ (i ≠ 2 → ‖depth 100‖ ≤ ‖x‖) ∧
    (i = 0 → 0 < x) ∧ (i = 1 → x < 0) ∧ (i = 2 → ‖x‖ ≤ ‖depth 101‖)}

lemma depthReel (i : Fin 3) : Reel (some i) 2 (deep i) := by
  have fees (z : 𝓡) (hz : ‖z‖ ≤ 1) :
      let y := depth 86 + depth 0.9 * z ^ 2
      ‖y‖ ≤ ‖depth 0.1‖ ∧ ‖depth 100‖ ≤ ‖y‖ ∧ 0 < y := by
    have b := cpowN_pos (-(86 * p.S 185))
    have le : depth 86 ≤ depth 86 + depth 0.9 * z ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (cpowN_pos _).le (sq_nonneg _))
    exact ⟨by trop [hz], le_trans (by trop []) (norm_mono b.le le), b.trans_le le⟩
  have pos k : 0 ≤ (Root.system k).H ^ (-86 : ℝ) :=
    Real.rpow_nonneg (scalePower_pos _ k).le _
  fin_cases i
  · refine ⟨_, _, _, _, Fares.represents_depths 86, Fares.represents_depths 0.9,
      by trop [], by trop [], fun z hz => ?_, fun k s (hs : Root.Side ..) => ?_⟩
    · simpa [deep] using fees z hz
    · exact Icc_subset_uIcc ⟨hs.pos rfl, (le_abs_self _).trans
        (hs.depth_le.trans (le_add_of_nonneg_left (pos k)))⟩
  · refine ⟨_, _, _, _, (Fares.represents_depths 86).neg, (Fares.represents_depths 0.9).neg,
      by trop [], by trop [], fun z hz => ?_, fun k s (hs : Root.Side ..) => ?_⟩
    · rw [neg_mul, ← neg_add]
      generalize hy : depth 86 + depth 0.9 * z ^ 2 = y
      have f := fees z hz
      rw [hy] at f
      simpa [deep] using f
    · rw [uIcc_comm]
      exact Icc_subset_uIcc ⟨(add_le_of_nonpos_left (neg_nonpos.mpr (pos k))).trans
        (abs_le.mp hs.depth_le).1, le_neg_of_le_neg (hs.neg rfl)⟩
  · apply symmetric Represents.zero (Fares.represents_depths 200) (by simp) (by trop [])
    · intro x hx
      rw [sub_zero] at hx
      simp [deep]
      exact ⟨by trop [hx], by trop [hx]⟩
    · exact fun _ _ (hs : Root.Side ..) => by simpa using hs.backup rfl

lemma reels (h : House) :
    ∃ T : Fin 3 → Set 𝓡, (∀ j, Reel h j (T j)) ∧ ∀ x :
      AsymptoticVector3, (∀ j, x j ∈ T j) → x ∈ abroad h := by
  cases h with
  | none =>
    refine ⟨fun _ => {x | ‖x‖ ≤ 1}, fun j => ?_, fun x hx => ?_⟩
    · apply symmetric Represents.zero Represents.one (by simp) (by simp)
      · exact fun x hx => show ‖x‖ ≤ 1 from by simpa using hx
      · intro k s hs
        rw [sub_zero]
        exact (PiLp.norm_apply_le s j).trans hs
    · rw [abroad, mem_closedBall, dist_zero_right]
      exact ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hx).trans (by trop [])
  | some i =>
    refine ⟨![{x | ‖x‖ ≤ wi 0.998}, {x | ‖x - axis i 1‖ ≤ wi 0.998}, deep i],
      ?_, fun _ hx => (inSlab_iff _ _).mpr ⟨hx 0, hx 1, hx 2⟩⟩
    have hw : Represents (fun k => 2 * (Root.system k).w) (2 * TwoRegionControl.width 1) :=
      (Represents.natCast 2).mul (represents_cpowN _)
    have fee : ‖2 * TwoRegionControl.width 1‖ ≤ wi 0.998 := by trop []
    have fee' : ‖2 * TwoRegionControl.width 1‖ ≤ 1 := fee.trans (by trop [])
    intro j
    fin_cases j
    · apply symmetric Represents.zero hw (by simp) fee'
      · exact fun x hx => ((sub_zero x) ▸ hx : ‖x‖ ≤ _).trans fee
      · exact fun _ _ (hs : Root.Side ..) => by simpa using hs.x_le
    · exact symmetric ((Fares.rep_axis i).comp 1) hw
        ((norm_le_pi_norm _ 1).trans ((TwoRegionControl.norm_axis i).trans (by trop []))) fee'
        (fun _ hx => hx.trans fee) (fun _ _ (hs : Root.Side ..) => hs.z_le)
    · exact depthReel i

end

def key (b d y : ℝ) : ℝ := Classical.epsilon fun z =>
  z ∈ Icc 0 1 ∧ b + d * z ^ 2 = y

omit [Scale] [Params] in
lemma openKey {b d y : ℝ} (h : y ∈ uIcc b (b + d)) :
    key b d y ∈ Icc 0 1 ∧ b + d * (key b d y) ^ 2 = y := by
  apply Classical.epsilon_spec (p := fun z => z ∈ Icc (0 : ℝ) 1 ∧ b + d * z ^ 2 = y)
  rw [← uIcc_of_le zero_le_one]
  have hc : ContinuousOn (fun z => b + d * z ^ 2) (uIcc 0 1) := by fun_prop
  exact intermediate_value_uIcc hc (by simpa using h)

omit [Params] in
lemma nameCube {x : RepresentativeSequence R3} (h : Ev k, ∀ j, x k j ∈ Icc 0 1) :
    ∃ z ∈ closedBall 0 1, VRep x z := by
  choose z hz hr using fun j : Fin 3 =>
    Represents.zero.capture_Icc Represents.one (h.mono fun _ hk => hk j)
  refine ⟨z, mem_closedBall_zero_iff.mpr ?_, hr⟩
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => col_unit_le (hz j))

theorem census [FarApart] : Census := by
  constructor
  intro h
  obtain ⟨T, rs, into⟩ := reels h
  choose b d b₀ d₀ hb hd low high post pre using rs
  let w k (x : R3) := WithLp.toLp 2 (fun j => key (b₀ j k) (d₀ j k) (x j))
  refine ⟨fun z j => b j + d j * z j ^ 2, w, by fun_prop, ?_, ?_, ?_⟩
  · exact fun z hz => into _ fun j =>
      post j _ ((norm_le_pi_norm _ j).trans (mem_closedBall_zero_iff.mp hz))
  · intro z hz
    have hj := JetBound.id (P := closedBall 0 1)
      (mem_closedBall_zero_iff.mp hz) (fun _ => mem_closedBall_zero_iff.mp)
    exact JetBound.pi (Real.exp_pos _).le fun j =>
      ((JetBound.const _).add ((JetBound.const _).mul ((hj.apply j).pow 2))).mono
        (by trop [low j, high j])
  · intro s hs
    have cabin : Ev k, ∀ j, w k (s k) j ∈ Icc 0 1 :=
      hs.mono fun k hk j => (openKey (pre j k _ hk)).1
    obtain ⟨z, hz, hr⟩ := nameCube cabin
    exact ⟨cabin, z, hz, hr, fun j =>
      ((hb j).add ((hd j).mul ((hr.comp j).pow 2))).congr
        (hs.mono fun k hk => (openKey (pre j k _ hk)).2)⟩

/-! ### Cashing the prices -/

omit p in
lemma cash {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {T : X ≃ₗᵢ[𝓡] Col E} {x : RepresentativeSequence E} {a : X} {r : RepresentativeSequence ℝ} {b : 𝓡}
    (hx : Represents x (T a)) (hr : Represents r b) (hb : 0 < b) (lt : ‖a‖ < ‖b‖) :
    Ev k, ‖x k‖ ≤ r k := by
  have he : cmag (T a) < b := col_lt hb.le (by simpa [norm_cmag])
  exact (hx.cmag.lt hr he).mono fun _ hk => hk.le

variable [FarApart]
  {e : Entry} {l : Leg} {h : House} {s : RepresentativeSequence R3} {z : AsymptoticVector3}

lemma activeCost (ok : e.Ok l h) (hs : VRep s z) (hz : z ∈ abroad h) :
    Ev k, ∀ t ∈ Ico l.start l.stop,
      let q := e.pod k h (s k)
      let x := Root.system k
      ‖q.velocity t‖ ≤ x.big 400 ∧ ‖q.speed t‖ ≤ x.Q ^ 4 * x.h x.Em := by
  refine holds_all.mpr fun u => holds_imp.mpr fun hu => ?_
  have ht : Hyper.mk u ∈ l.active := by
    unfold Leg.active; transfer k [hu]; exact hu
  have vs := (ok.jet_vel _ ht _ hz).norm
  have bs := (ok.jet_speed ht hz).norm
  have one := cash (ok.represents_velocity rfl ht hs hz).rep
    (represents_cpowN (p.B 400)) (cpowN_pos _) (vs.trans_lt (by trop []))
  have two := cash (ok.represents_speed rfl ht hs hz).rep
    ((Fares.represents_ratio.pow 4).mul Fares.represents_pitch)
      (mul_pos (pow_pos (cpowN_pos _) _) pitch_pos)
    (bs.trans_lt (by trop []))
  exact one.and two

lemma fullCost (ok : e.Ok l h) (hs : VRep s z) (hz : z ∈ abroad h) :
    Ev k, ∀ t ∈ Icc l.start l.stop,
      let q := e.pod k h (s k)
      let x := Root.system k
      ‖q.center t‖ ≤ x.spanW (-8) ∧
      ‖q.arm t‖ ≤ x.Q ^ 4 * x.h x.Em ∧
      ‖(q.arm t).inverse‖ ≤ x.Q ^ 4 / x.h x.Em ∧
      0 < (q.arm t).det := by
  refine holds_all.mpr fun u => holds_imp.mpr fun hu => ?_
  have ht : Hyper.mk u ∈ l.full := by
    unfold Leg.full; transfer k [hu]; exact hu
  have ha := ok.represents_arm rfl ht hs hz
  have hd := ok.det_pos ht hz
  have Q := pow_pos (show 0 < ratio from cpowN_pos _) 4
  have c := cash (ok.represents_center rfl ht hs hz).rep (Fares.represents_span (-8))
    (mul_pos (cpowN_pos _) (cpowN_pos _)) ((ok.extent _ ht _ hz).trans_lt (by trop []))
  have a := cash ha.rep ((Fares.represents_ratio.pow 4).mul Fares.represents_pitch)
    (mul_pos Q pitch_pos) ((ok.jet_arm ht hz).norm.trans_lt (by trop []))
  have i := cash (ha.inverse hd.ne').rep
    ((Fares.represents_ratio.pow 4).div Fares.represents_pitch pitch_pos.ne')
    (div_pos Q pitch_pos) ((ok.jet_inv ht hz).norm.trans_lt (by trop []))
  exact c.and (a.and (i.and (Represents.zero.lt ha.det hd)))

lemma podLaw [Census] : PodLaw where
  sound {e l h} ok := by
    refine holds_all.mpr fun s => holds_imp.mpr fun site => ?_
    obtain ⟨z, hz, hs⟩ := Census.site h s site
    filter_upwards [activeCost ok hs hz, fullCost ok hs hz] with k A B
    exact ⟨ok.carries _ _,
      fun t ht => (B t ht).1, fun t ht => (A t ht).1, fun t ht => (B t ht).2.1,
      fun t ht => (A t ht).2, fun t ht => (B t ht).2.2.1, fun t ht => (B t ht).2.2.2⟩

end PacketTravel.Booking

omit [Scale] p in
public theorem PacketTravel.ticketing : WStep (FarApart) (Census : PodLaw) := by
  filter_upwards
  intros
  have := Booking.census
  exact ⟨this, Booking.podLaw⟩

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
