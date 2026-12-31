module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.Analysis.AsymptoticField.Thicken
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Match
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.MovingDomain
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.KSet


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Arc calculus -/

section

variable {c d r s x y n : 𝓡}

private lemma round_rep (x c) : ∃ n ∈ cInt, cbar 1 (x - c) = x - n - c := by
  obtain ⟨n, hn, h⟩ := cbar_eq_add 1 (x - c)
  exact ⟨-n, neg_mem hn, by rw [h, mul_one, sub_right_comm x (-n), sub_neg_eq_add]⟩

private lemma round_min (x c) (hn : n ∈ cInt) :
    |cbar 1 (x - c)| ≤ |x - n - c| := by
  have e := cbar_add_int zero_le_one (x - c) (neg_mem hn)
  rw [← e, mul_one, ← sub_eq_add_neg, sub_right_comm]
  exact abs_cbar_le ..

lemma round_iff : x ∈ roundArc c r ↔ Fringe 1 |cbar 1 (x - c)| (r / 63) :=
  Iff.rfl

lemma round_in (hn : n ∈ cInt) (h : |x - n - c| ≤ r / 63) :
    x ∈ roundArc c r :=
  round_iff.mpr (Fringe.le ((round_min x c hn).trans h))

lemma round_mono (h : r ≤ s) : roundArc c r ⊆ roundArc c s :=
  fun _ hx => round_iff.mpr ((round_iff.mp hx).trans_le (by gcongr))

/-- Paying the valuation fringe by increasing the radius. -/
lemma round_pay (h : x ∈ roundArc c r) (hrs : r < s) (hgap : 1 ≤ ‖s - r‖) :
    |cbar 1 (x - c)| < s / 63 :=
  (round_iff.mp h).upper (by gcongr) (by rwa [← sub_div, norm_div, norm_ofNat_col, div_one])

lemma round_out (h : x ∈ roundArc c r) :
    ∃ n ∈ cInt, |x - n - c| < (r + 1/100) / 63 := by
  obtain ⟨n, hn, e⟩ := round_rep x c
  refine ⟨n, hn, e ▸ round_pay h (lt_add_of_pos_right _ (by positivity)) ?_⟩
  rw [add_sub_cancel_left, norm_div, norm_one, norm_ofNat_col, div_one]

lemma round_open (c r) : OpenRep (roundArc c r) :=
  (Fringe.openRep_left zero_lt_one _).preimage
    ((ni_abs_cbar 1).after (by fun_prop))

lemma round_local (c r) (hy : ‖y - x‖ < 1) (hx : x ∈ roundArc c r) :
    y ∈ roundArc c r := by
  refine round_iff.mpr (Fringe.trans ?_ (round_iff.mp hx))
  obtain ⟨n, hn, e⟩ := round_rep x c
  rw [e]
  refine Fringe.of_le (round_min y c hn) ?_
  rw [sub_sub y, sub_sub x]
  refine Fringe.of_le (abs_sub_le y x _) (Fringe.ball ?_)
  rwa [add_sub_cancel_right, norm_abs_eq_norm]

/-- Intersecting small arcs force nearby centers. With centers spanning ≤0.9
and total radii (including buffers) ≤0.1, no wrap-around is possible. -/
lemma round_gap {b : 𝓡} (hi : x ∈ roundArc c r) (hj : x ∈ roundArc d s)
    (hb : (r + 1/100)/63 + (s + 1/100)/63 ≤ b) (hb' : b ≤ 1/10)
    (hd : |c - d| ≤ 0.9) : |c - d| < b := by
  obtain ⟨m, hm, hi⟩ := round_out hi
  obtain ⟨n, hn, hj⟩ := round_out hj
  rw [sub_sub, abs_sub_comm] at hi
  rw [sub_sub] at hj
  have close := (abs_sub_le ..).trans_lt ((add_lt_add hi hj).trans_le hb)
  rw [add_sub_add_comm] at close
  have e : m = n := cInt_eq hm hn <| by
    rw [← add_sub_cancel_right (m - n) (c - d)]
    exact (abs_sub ..).trans_lt
      ((add_lt_add_of_lt_of_le (close.trans_le hb') hd).trans_eq (by norm_num))
  rwa [e, sub_self, zero_add] at close

lemma phase_close [LaunchLabels.Address] [BufferedCylinder.Day] [Act] {v w}
    (h : ‖v - w‖ < ‖kappa‖⁻¹) : ‖phase v - phase w‖ < 1 := by
  rw [phase, phase, ← mul_sub, add_sub_add_right_eq_sub, norm_mul]
  have hp := inv_pos.mp ((norm_nonneg _).trans_lt h)
  exact (mul_lt_mul_of_pos_left h hp).trans_eq (mul_inv_cancel₀ hp.ne')

end

/-! ## A lifted primitive -/

section
open Filter Metric
open scoped Topology

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

abbrev cue (x : AsymptoticVector3) := WindingPlacement.phase (x 2)

lemma cue_regular : Regular cue := by
  unfold cue WindingPlacement.phase
  fun_prop

private def freq : AsymptoticVector3 →L[𝓡] 𝓡 := kappa • ContinuousLinearMap.proj 2

private lemma cue_eq : cue = (fun x => freq x + kappa * Address.f0) :=
  funext fun _ => mul_add ..

lemma dirDerivWithin_cue (v x : AsymptoticVector3) : dirDerivWithin univ v cue x = kappa * v 2 := by
  rw [cue_eq, dirDerivWithin_univ, fderiv_add_const, freq.fderiv]
  rfl

lemma cue_jet {P : Set AsymptoticVector3} (h : ∀ v ∈ P, ‖kappa * v 2‖ ≤ 1) (x : AsymptoticVector3) :
    PositiveOrderJetBound P cue x (closedBall 0 1) := by
  rw [cue_eq]
  exact PositiveOrderJetBound.affine _ _ (by simp) fun v hv => mem_closedBall_zero_iff.mpr (h v hv)

/-- Primitive after phasing. -/
lemma phased [Params] [Encore] [Hall] [GridOK]
    {g : 𝓡 → 𝓡} (rg : Regular g) (x d : AsymptoticVector3) :
    dirDerivWithin univ d (fun y => kappa⁻¹ * g (cue y)) x =
      dirDerivWithin univ 1 g (cue x) * d 2 := by
  have hk : kappa ≠ 0 := norm_pos_iff.mp (GridOK.norm_kappa.symm ▸ Real.exp_pos _)
  rw [((rg.after cue_regular).regAt univ_mem).cdr.dirDerivWithin_const_mul,
    (rg.regAt univ_mem).cdr.dirDerivWithin_after (cue_regular.regAt univ_mem).cdr,
    dirDerivWithin_cue, show kappa * d 2 = (kappa * d 2) • 1 from (mul_one _).symm,
    dirDerivWithin_smul_dir, smul_eq_mul]
  field_simp

lemma cue_arc_open (c r) : OpenRep (cue ⁻¹' roundArc c r) :=
  (round_open _ _).preimage cue_regular.ni

end

/-! ## Phase arcs -/

namespace Fans

variable {x y n r s : 𝓡} {i : Lane}

theorem fan_local (i r) (hy : ‖y - x‖ < 1) : x ∈ fan i r → y ∈ fan i r :=
  round_local (center i) r hy

theorem fan_mono (h : r ≤ s) : fan i r ⊆ fan i s :=
  round_mono h

variable {a b : Slot}

theorem halo_left (a) : zone (some a) ⊆ halo a := fan_mono (by norm_num)

private theorem center_bounds (i : Lane) : center i ∈ Icc 0 0.9 := by
  cases i with
  | none => norm_num [center, mem_Icc]
  | some i =>
    rw [center]
    have h : (i.val : 𝓡) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨by positivity, by linear_combination h/7⟩

variable {j : Lane}

private theorem diameter (i j) : |center i - center j| ≤ 0.9 :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (center_bounds j).1).trans (center_bounds i).2,
      (sub_le_self _ (center_bounds i).1).trans (center_bounds j).2⟩

theorem wide_unique (ha : x ∈ fan (some a) 0.74) (hb : x ∈ fan (some b) 0.74) : a = b := by
  have h := round_gap (b := 1/10) ha hb (by norm_num) le_rfl (diameter _ _)
  rw [center, center, abs_sub_lt_iff] at h
  have e : (a.val : 𝓡) = b.val := cInt_eq (natCast_mem _ _) (natCast_mem _ _)
    (abs_sub_lt_iff.mpr ⟨by linear_combination 7 * h.1, by linear_combination 7 * h.2⟩)
  exact Fin.ext (Nat.cast_injective e)

theorem wide_right (a) : Disjoint (fan (some a) 0.74) (zone none) := by
  refine disjoint_left.mpr fun x ha h => ?_
  have q := round_gap (b := 1/63) ha h (by norm_num) (by norm_num) (diameter _ _)
  rw [center, center, abs_sub_lt_iff] at q
  have h₁ : (a.val : 𝓡) < 1 := by linear_combination 7 * q.1
  have h₂ : (0 : 𝓡) < a.val := by linear_combination 7 * q.2
  exact h₂.not_ge ((cInt_lt_succ_iff (natCast_mem _ _) (zero_mem _)).mp
    (h₁.trans_eq (zero_add _).symm))

theorem halo_wide (a) : halo a ⊆ fan (some a) 0.74 := fan_mono (by norm_num)

theorem halo_unique (ha : x ∈ halo a) (hb : x ∈ halo b) : a = b :=
  wide_unique (halo_wide _ ha) (halo_wide _ hb)

theorem halo_right (a) : Disjoint (halo a) (zone none) :=
  (wide_right a).mono_left (halo_wide a)

theorem zone_unique (hi : x ∈ zone i) (hj : x ∈ zone j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact ((halo_right _).notMem_of_mem_left (halo_left _ hj) hi).elim
  · exact ((halo_right _).notMem_of_mem_left (halo_left _ hi) hj).elim
  · exact congrArg some (halo_unique (halo_left _ hi) (halo_left _ hj))

/-! ## Alignment with the splitting slots -/

theorem degree_cast : (casting.degree : 𝓡) = 63 := by
  exact_mod_cast show casting.degree = 63 from rfl

theorem d_cast : (casting.d : 𝓡) = 9 := by
  exact_mod_cast show casting.d = 9 from rfl

private theorem slot_iff :
    |x - n - center (some a)| ≤ r/63 ↔
    (casting.degree : 𝓡) * (x - n) - casting.d * (a.val : 𝓡) ∈ Icc (0.5-r) (0.5+r) := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (show (0 : 𝓡) < 63 by norm_num),
    ← abs_mul, mul_sub, center, mul_div_cancel₀ _ (by positivity), ← sub_sub, abs_sub_le_iff,
    degree_cast, d_cast, mem_Icc]
  rw [and_comm, sub_le_comm, sub_le_iff_le_add' (b := (0.5 : 𝓡))]

theorem left_slot (h : x ∈ zone (some a)) : casting.atSlot a 0.25 0.75 x := by
  obtain ⟨n, hn, h⟩ := round_out h
  exact ⟨n, hn, Icc_subset_Icc (by norm_num) (by norm_num) (slot_iff.mp h.le)⟩

theorem halo_of_slot (h : casting.atSlot a (-0.1) 1.1 x) : x ∈ halo a := by
  obtain ⟨n, hn, h⟩ := h
  exact round_in hn (slot_iff.mpr (Icc_subset_Icc (by norm_num) (by norm_num) h))

theorem guard_slot (h : x ∈ halo a) : casting.atSlot a (-1) 2 x := by
  obtain ⟨n, hn, h⟩ := round_out h
  exact ⟨n, hn, Icc_subset_Icc (by norm_num) (by norm_num) (slot_iff.mp h.le)⟩

/-! ## Label lanes -/

variable [Address] [Day] [Act]

theorem lane_open (i) : OpenRep (lane i) :=
  cue_arc_open (center i) 0.2

theorem lane_local (i) {p q : AsymptoticVector3} (h : ‖q 2 - p 2‖ < ‖kappa‖⁻¹) :
    p ∈ lane i → q ∈ lane i :=
  fan_local _ _ (phase_close h)

theorem arcOK : ArcOK where
  halo_left := halo_left
  lane_open := lane_open
  lane_local := lane_local
  lanes_open
    | false => OpenRep.iUnion fun _ => lane_open _
    | true => lane_open _
  lanes_local
    | false, h, hp =>
      let ⟨a, ha⟩ := mem_iUnion.mp hp
      mem_iUnion.mpr ⟨a, lane_local _ h ha⟩
    | true, h, hp => lane_local _ h hp
  disjoint := disjoint_left.mpr fun _ hl hr =>
    let ⟨_, ha⟩ := mem_iUnion.mp hl
    Option.some_ne_none _ (zone_unique ha hr)

end Fans

/-!
## Inner lanes

`cars r` is the open collection of all winding lanes,
with the phase radius set to `r/63` (and with
valuation margin convention as in `fan`). In particular
`active` corresponds to `r=0.2`.

During early pieces of the K stage we use a narrower set
of active lanes, leaving margins for compact support. Here
we normalize the name for this narrower sector, `eraCore`,
and give some simple lane set manipulations.
-/

section
open MovingDomain
variable [Address] [Day] [Act]

def cars (r : 𝓡) : Set AsymptoticVector3 := {x | ∃ i, phase (x 2) ∈ fan i r}

abbrev eraCore := cars 0.199

lemma cars_active : cars 0.2 = active := by
  ext p
  simp only [cars, mem_ofPred_eq, Option.exists, active, lanes, mem_union, mem_iUnion, lane, zone]
  exact or_comm

lemma cars_mono {r s : 𝓡} (h : r ≤ s) : cars r ⊆ cars s :=
  fun _ hx => Exists.imp (fun _ hi => Fans.fan_mono h hi) hx

lemma core_active : eraCore ⊆ active := by
  rw [← cars_active]
  exact cars_mono (by norm_num)

lemma cars_open (r : 𝓡) : OpenRep (cars r) := by
  rw [cars, ofPred_exists]
  exact OpenRep.iUnion fun i => cue_arc_open (center i) r

lemma cars_local {x y : AsymptoticVector3} {r : 𝓡}
    (h : ‖y 2 - x 2‖ < ‖kappa‖⁻¹) : x ∈ cars r → y ∈ cars r :=
  Exists.imp fun i => Fans.fan_local i r (phase_close h)

/-- Trim the compact set witnessing the inset by closed arc tests.
The r to s margin pays for the valuation fringe. -/
lemma inset_cars {r s : 𝓡} (hrs : r < s) (hgap : 1 ≤ ‖s - r‖)
    {S K : Set AsymptoticVector3} (h : Inset S K) :
    Inset (S ∩ cars s) (K ∩ cars r) := by
  obtain ⟨B, hB, hk, hs⟩ := h
  have trim (i : Lane) := hB.superlevel (f :=
    fun x : AsymptoticVector3 => -|cbar 1 (cue x - center i)|)
    (((ni_abs_cbar 1).after
      ((cue_regular.ni.mono (subset_univ _)).sub (NearlyInternalOn.const _))).neg)
    (-(s / 63))
  choose C hc inside outside using trim
  refine ⟨⋃ i, C i, KSet.iUnion hc, ?_, ?_⟩
  · rintro x ⟨hx, i, hi⟩
    exact mem_iUnion.mpr ⟨i, inside i ⟨hk hx, neg_lt_neg (round_pay hi hrs hgap)⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hb, hw⟩ := outside i hi
    exact ⟨hs hb, i, Fringe.le (neg_le_neg_iff.mp hw)⟩

lemma inset_core {S K : Set AsymptoticVector3} (h : Inset S K) :
    Inset (S ∩ active) (K ∩ eraCore) := by
  rw [← cars_active]
  exact inset_cars (by norm_num) (by norm_num) h

end

/-!
## Reading at a winding gate

For WaveMatch at gate j:

* The geometry for the active signal is tested at this depth only,
  with explicit address `address₁` or `address₂`.
* The placement at that gate is `PressureFeedback.WaveMatch.post` applied to the address.
  For the placement one gate deeper, use `Route.step`.
* A separate test, also for certain passive labels off the active
  lanes of T2, puts them in room strips and thus gives access to the
  Match conclusion on trajectories. In the opposite case the whole
  slice has clearance from active labels, also through the motions
  on the bands tested for this Match.
-/

variable [w : Params] [Day] [Hall] [Address]

abbrev addrRate := Real.exp (w.B 290)

/-- Preparation for the signal launch; zones of the address
precisely cover the active set `S`. -/
structure Reading (c : LaunchDepth.Track) (R : ℕ → ℝ)
    (gate : ℕ → AsymptoticVector3 → AsymptoticVector3)
    (S : Set AsymptoticVector3) (j : ℕ) (a : WaveMatch.Address) : Prop where
  zones : a.zone false ∪ a.zone true = S
  post (b) {p} : p ∈ a.zone b → WaveMatch.post c j b (a.q b p) = gate j p
  strip (b) : MapsTo (a.q b) (a.zone b) (strip (5/8))
  works {K} : MovingDomain.Inset S K →
    a.Works K (R j) addrRate ((R j)^2)

def address₁ (j : ℕ) : WaveMatch.Address where
  zone b := if b then ∅ else disk
  q _ := U₁ j
  k := k₁ j

class Readout₁ : Prop where
  reading {j} : j ≤ t1.m → addrRate ≤ R₁ j →
    Reading t1 R₁ gate₁ disk j (address₁ j)

variable [Act] [LaunchDepth.Cabinet] [Encore]

def address₂ (j : ℕ) : WaveMatch.Address where
  zone b := disk ∩ lanes b
  q b p := U₂ j p - desk b
  k := k₂ j

/-- Receptive to Match at gate j, through the axial slice
and a neighborhood of it. -/
def Receptive (j : ℕ) (z : 𝓡) : Prop :=
  ∀ ⦃p⦄, p ∈ disk → ‖p 2 - z‖ < ((R₂ j)^2)⁻¹ →
    ∃ b, ∃ x ∈ strip (5/8), WaveMatch.post t2 j b x = gate₂ j p

class Readout₂ : Prop where
  reading {j} : j ≤ t2.m → Reading t2 R₂ gate₂ (disk ∩ active) j (address₂ j)

  receptive {j} : j ≤ t2.m → ∀ {p}, p ∈ active → Receptive j (p 2)

  /-- Relative to matching at i+1, when not receptive,
  we have clearance through each band of the meeting pair. -/
  clear {i z} : i < t2.m → ¬ Receptive (i+1) z →
    ∀ ⦃p⦄, p ∈ disk → ‖p 2 - z‖ < ((R₂ (i+1))^2)⁻¹ →
      ∀ ⦃q⦄, q ∈ disk ∩ active →
        (∀ t ∈ (Track.pairBand t2) i, gapW ≤ ‖S₂ i t p - S₂ i t q‖) ∧
        (∀ t ∈ (Track.shortBand t2) (i+1), gapW ≤ ‖S₂ (i+1) t p - S₂ (i+1) t q‖)

  /-- For any pair of labels and any one room, a periodic leaf
  realizing the **exact** motion of both addresses along vertical label
  shifts. The role as an address in that room uses this when the label
  is actually on that room's lanes. -/
  pair_leaf {i} : i ≤ t2.m → ∀ ⦃p⦄, p ∈ disk → ∀ ⦃q⦄, q ∈ disk → ∀ b,
    ∃ L : Leaf, L.Periodic ∧ ∀ r ∈ ({p, q} : Set AsymptoticVector3),
      ∀ t : 𝓡, ‖t‖ < ((R₂ i)^2)⁻¹ →
        L.fly (k₂ i * t) ((address₂ i).q b r) =
          (address₂ i).q b (shift t r)

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
