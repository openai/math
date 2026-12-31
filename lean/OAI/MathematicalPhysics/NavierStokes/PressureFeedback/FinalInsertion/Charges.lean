module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Charged
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Reception
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic


open OAI.Analysis.AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set Cadence MovingDomain DifferentialLayer
open BufferedCylinder (Day Hall)
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Haul
open Leader (slab turn strain strainFee)

section
variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable {J : Set 𝓡} {W : 𝓡 → ℝ}

private lemma Link.launch_eq {f g : Route} (h : Link f g) (ha : launch ∈ slab) :
    basis f launch = basis g launch := by
  obtain ⟨s, -, l, r, -⟩ := h
  rw [l, r ha, s.child_start]

variable [WindingPlacement.Interlude]

/-- Stitch one more edge of each priced route: the gradient increment
on a link is a difference of strains. -/
private lemma chain {n : ℕ} {f : Fin (n + 1) → Route}
    (ha : launch ∈ slab)
    (links : ∀ i : Fin n, Link (f i.castSucc) (f i.succ))
    (cheap : ∀ i, ∀ t ∈ slab, ‖strain (f i t)‖ ≤ strainFee t)
    (hj : J ⊆ slab) (ho : J.OrdConnected)
    (short : ∀ s ∈ J, ∀ t ∈ J, ‖t - s‖ ≤ 1)
    (hw : ∀ t ∈ J, 0 < W t)
    {e} (he : ∀ t ∈ J, strainFee t ≤ e)
    (C : ℕ → ℝ) (rise : ∀ i, C i ≤ C (i + 1))
    (pay : ∀ i, C i * C i * e ≤ C (i + 1))
    (init : Afford J W (C 0) (basis (f 0))) :
    ∀ i, Afford J W (C i.val) (basis (f i)) := by
  refine Fin.induction init ?_
  intro i ih
  obtain ⟨s, hs, left, right, next⟩ := links i
  rw [left] at ih
  refine (ih.step hs ha hj ho short hw ?_ (rise _) (pay _)).congr (right.symm.mono hj)
  intro t ht
  let dx j := speed (f j) t * (basis (f j) t)⁻¹
  have hdx j : ‖dx j‖ ≤ e := (cheap j t (hj ht)).trans (he t ht)
  have id : kick s t = dx i.succ - dx i.castSucc := by
    dsimp only [dx]
    have h := hj ht
    rw [next h, right h, left, hs.gradient ha h, add_sub_cancel_left]
    rfl
  rw [id]
  exact um_sub (hdx _) (hdx _)

end

private abbrev escalation [Params] (i : ℕ) := (Atlas.big 700 ^ 20) ^ (3 ^ i : ℕ)

section
variable [p : Params] [HarmonicTransfer.FarApart]

private lemma rise {i j : ℕ} (h : i ≤ j) : escalation i ≤ escalation j :=
  pow_le_pow_right₀ (by tfast) (Nat.pow_le_pow_right (by decide) h)

private lemma pay (i) :
    escalation i * escalation i * Atlas.big 700 ^ 20 ≤ escalation (i + 1) := by
  have e : escalation (i + 1) = escalation i ^ 3 := by
    rw [escalation, pow_succ _ i, pow_mul]
  have : Atlas.big 700 ^ 20 ≤ escalation i := by
    simpa [escalation] using rise (Nat.zero_le i)
  rw [e, pow_succ _ 2, sq]
  exact mul_le_mul_of_nonneg_left this (mul_self_nonneg _)
end

section
variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart GridOK Calendar Routes Depth₁ Depth₂ Atlas.DipOrder
  Atlas.Premium Atlas.Publish

open Atlas PortEnvironment

private theorem certificate : Shipper := by
  have root := Premium.raw 0
  have y : rawPose 0 = InsertionBounds.base.Y := Publish.y.symm
  rw [y] at root
  have ha : launch ∈ slab := start_screen nodeV_le
  have b : nodeB ≤ t1.m := GridOK.b.lt.le
  have ht : turn ∈ slab := J_screen nodeV_le (gate_J b)
  have ab : launch ∈ early := ⟨ha, start_turn⟩
  have low t (st : t ≤ turn) : exp (4 * p.B 700) ≤ dipped nodeV t :=
    Leader.Forecast.deep st (by rw [sub_self, norm_zero]; exact Real.exp_pos _)
  have price t : strainFee t ∈ Icc 0 (big 700 ^ 2) := by
    constructor <;> trop [one_dipped nodeV_le t]
  have tiny : ∀ t ∈ early, strainFee t ≤ (big 700 ^ 2)⁻¹ := fun t h => by trop [low t h.2]
  refine ⟨watch_screen, Leader.Forecast.late_window,
    price, tiny, root.moor.price, root.moor.mono, low, ?_⟩
  have o := LaunchDepth.Track.ord_screen t2 nodeV
  intro x hx n hn f init cheap det links
  -- Restrict the movement prices before any strokes.
  have row₀ : Afford slab (weight nodeV) (big 501) (basis (f 0)) :=
    (root.moor.rate x hx).congr init.symm
  have col₀ : Afford late (fun _ => 1) (escalation 0) (basis (f 0)) := by
    simp only [escalation, pow_zero, pow_one]
    exact ((root.moor.lateRate x hx).restrict (J' := late)
      (fun _ h => ⟨h.1, suffixBand.mpr (.le h.2)⟩)).congr
        (init.symm.mono inter_subset_left)
  intro i
  -- The early price is unchanged, whereas the late price can be cubed
  -- after a stroke.
  have row := chain ha links cheap (J := early) inter_subset_left
    (o.inter ordConnected_Iic) (fun _ hs _ hu => dist_hours hu.1.1 hs.1.1)
    (fun t _ => zero_lt_one.trans_le (root.moor.price t).1)
    tiny
    (fun _ => big 501) (fun _ => le_rfl) (fun _ => by tfast) (row₀.restrict inter_subset_left) i
  have col := chain ha links cheap (J := late) inter_subset_left
    (o.inter ordConnected_Ici) (fun _ hs _ hu => dist_hours hu.1.1 hs.1.1)
    (fun _ _ => zero_lt_one) (fun t _ => (price t).2.trans (by tfast))
    escalation (fun _ => rise (Nat.le_succ _)) pay col₀ i
  have trunk : Afford late (fun _ => 1) (big 701) (basis (f i)) :=
    fun s hs t ht => (col s hs t ht).trans (mul_le_mul_of_nonneg_right
      ((rise ((Nat.le_of_lt_succ i.isLt).trans hn)).trans (by tfast)) (by positivity))
  refine ⟨row, trunk, ?_⟩
  -- Absolute estimate, by paying through the splice.
  have first : ∀ j, basis (f j) launch = MovingDomain.frame InsertionBounds.base.Y (launch, x) :=
    Fin.induction (init ha) fun j ih => ((links j).launch_eq ha).symm.trans ih
  have cost : ‖basis (f i) launch‖ ≤ sketch := by
    rw [first]
    exact (root.glass.size (launch, x) ⟨ha, hx.1, Or.inr hx.2⟩).coarse
  have bill s (hs : s ∈ early) : ‖basis (f i) s‖ ≤ big 811.3 := by
    apply (propagate (det i launch ha) (row _ ab _ hs)).trans
    have pr s := (root.moor.price s)
    trop [cost, (pr (max launch s)).1, (pr (max launch s)).2, (pr (min launch s)).1]
  intro t h
  have hp : ‖basis (f i) t‖ ≤ big 811.4 := by
    rcases le_total t turn with l | l
    · exact (bill t ⟨h, l⟩).trans (by tfast)
    exact (propagate (det i turn ht) (trunk turn ⟨ht, le_rfl⟩ t ⟨h, l⟩)).trans
      (by trop [bill turn ⟨ht, le_rfl⟩])
  rw [Prod.norm_def]
  refine max_le (hp.trans (by tfast)) ?_
  exact (propagate (det i t h) ((cheap i t h).trans (price t).2)).trans (by trop [hp])

end

theorem shipper :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes Depth₁ Depth₂ Atlas.DipOrder
      Atlas.Premium Atlas.Publish) (: Shipper) := by
  filter_upwards
  intros
  exact certificate

end Haul

namespace Leader.Forecast

open VR (bill)
open Haul

/-! ## Budget of a trail -/

section
variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [WindingPlacement.Interlude]

abbrev weight : 𝓡 → ℝ := Atlas.weight nodeV

wvariable InsertionBounds
variable [Stage] [Marker] [LaunchLabels.Address] [Material.Farm] [Shipper]

namespace Trailed
variable {F : Frame} {x : AsymptoticVector3} (h : Trailed F x)
include h

/-- Carry node tag through blank slots. -/
lemma tag (j) (θ) : Tag F x j θ := by
  induction j using Fin.induction with
  | zero =>
    constructor
    · intro t ht
      rw [h.base _ _ ht]
      simpa [strain] using (Shipper.price t).1
    · intro t ht
      rw [h.base _ _ (Shipper.times ht)]
      simp [DifferentialLayer.beta]
  | succ i ih =>
    rcases h.shelf i with e | u
    · constructor
      · intro t ht; rw [e _ _ ht]; exact ih.price _ ht
      · intro t ht; rw [e _ _ (Shipper.times ht)]; exact ih.axial _ ht
    · exact (u θ).1

/-- Slot tests; blank gives faint with zero charge. -/
lemma flags (i) (θ) : Flags F x i θ := by
  rcases h.shelf i with e | u
  swap
  · exact (u θ).2
  left
  intro η _ t ht
  dsimp only [panel]
  rw [e _ _ (Shipper.times ht.1), sub_self, norm_zero, zero_mul]
  exact inv_nonneg.mpr (Real.exp_pos _).le

theorem budget (j) (θ) : Haul.Budgeted (route F x θ j) :=
  Shipper.budget _ h.inside (n := 17) le_rfl _
    (fun _ ht => congrArg Prod.fst (h.base θ _ ht))
    (fun i => (h.tag i θ).price) (fun _ _ ht => h.vol _ _ ht) (fun i => h.cross i θ) _

theorem route_late (j) (θ) {t u} (ht : t ∈ late) (hu : u ∈ late) :
    ‖Haul.arc ((panel F x).F j θ) u t‖ ≤ bill 701 := by
  have a := (h.budget j θ).late _ hu _ ht
  rw [div_one, mul_one] at a
  exact a

theorem bound (j) (θ) {t} (ht : t ∈ slab) : ‖(panel F x).F j θ t‖ ≤ bill 811.5 :=
  (norm_fst_le (F j _)).trans ((h.budget j θ).cost _ ht)

end Trailed

end

/-!
## The rough-response panel check

The physical skew kernel difference at a faint slot uses the axial
law to read only a cheap column. For two-time kernels we also use
propagation.
-/

section Kernel
open Matrix
variable [Scale]

private lemma pull_beta {G : DifferentialLayer.Defo 𝓡} (hf : G.1.det = 1) :
    DifferentialLayer.beta G = G.1ᵀ * (strain G - (strain G)ᵀ) * G.1 := by
  have e : strain G * G.1 = G.2 := by
    rw [strain, Matrix.mul_assoc, inv_mul_of_det_one hf, mul_one]
  rw [DifferentialLayer.beta, mul_sub, sub_mul, Matrix.mul_assoc _ (strain G), ← transpose_mul, e]

private lemma curl {G : DifferentialLayer.Defo 𝓡} (hf : G.1.det = 1) :
    ‖G.1.adjugateᵀ * DifferentialLayer.beta G * G.1.adjugate‖ ≤ ‖strain G‖ := by
  rw [pull_beta hf, ← inv_of_det_one hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, mul_inv_of_det_one hf, transpose_one, one_mul,
    Matrix.mul_assoc, mul_inv_of_det_one hf, mul_one]
  exact um_sub le_rfl (Matrix.norm_transpose _).le

private lemma axial_size {M : AsymptoticMatrix3} (hs : Mᵀ = -M) : ‖axial M‖ = ‖M‖ := by
  rw [norm_axial_eq, norm_sub_rev, hs, sub_neg_eq_add,
    ← two_smul 𝓡 M, norm_smul]
  norm_num

/-- Exact skew reading cost when axial at one line. Measure after congruence
by the inverse frame; pay just image of the line by the frame. -/
private lemma line_price {M F : AsymptoticMatrix3} {v : AsymptoticVector3} (hv : v ⬝ᵥ v = 1)
    (hs : Mᵀ = -M) (ha : M *ᵥ v = 0) (hf : F.det = 1) :
    ‖F.adjugateᵀ * M * F.adjugate‖ = ‖M‖ * ‖F *ᵥ v‖ := by
  obtain ⟨a, e⟩ : ∃ a : 𝓡, axial M = a • v := by
    have h := cross_cross_eq_smul_sub_smul (axial M) v v
    rw [hv, one_smul, cross_axial, hs, sub_neg_eq_add, add_mulVec, ha, add_zero] at h
    exact ⟨_, (sub_eq_zero.mp (by simpa using h.symm)).symm⟩
  have vn : ‖v‖ = 1 := by trop [congrArg norm hv, norm_dotProduct_self v]
  rw [← axial_size (M := _ * _ * _) (by simp [hs, Matrix.mul_assoc]),
    axial_pull, adjugate_adjugate _ (by decide), hf, one_pow, one_smul, ← axial_size hs,
    e, mulVec_smul, norm_smul, norm_smul, vn, mul_one]

private lemma d_unit {e : AsymptoticVector2} (h : e ⬝ᵥ e = 1) : d e ⬝ᵥ d e = 1 := by
  rw [← h, d, dotProduct_mk3]
  simp [dotProduct, Fin.sum_univ_two, add_comm]

variable [p : Params]
wvariable Shipper Stage Marker

namespace Trailed

open Vertical (Panel)
variable {F : Frame} {x : AsymptoticVector3} (h : Trailed F x)
include h

theorem diagonal (j) (θ) {t} (ht : t ∈ watch.span) :
    Panel.Axial (axis x) ((panel F x).B j θ t) := by
  refine ⟨?_, (h.tag _ _).axial t ht⟩
  simp [panel, DifferentialLayer.beta, neg_sub]

lemma curl_price (j) (θ) {t} (ht : t ∈ slab) :
    ‖(panel F x).K j θ t * (panel F x).B j θ t * ((panel F x).K j θ t)ᵀ‖ ≤ strainFee t := by
  rw [Panel.K, transpose_transpose]
  exact (curl (h.vol _ _ ht)).trans ((h.tag _ _).price _ ht)

omit [Shipper] in
/-- Two-time kernel paid by diagonal kernel times propagation. -/
lemma kernel (j) (θ) {t u} (ht : t ∈ slab) (hu : u ∈ slab) (M : AsymptoticMatrix3) :
    ‖(panel F x).K j θ t * M * ((panel F x).K j θ u)ᵀ‖ ≤
      ‖(panel F x).K j θ t * M * ((panel F x).K j θ t)ᵀ‖ * ‖Haul.arc ((panel F x).F j θ) u t‖ := by
  have e : ((panel F x).K j θ t)ᵀ * Haul.arc ((panel F x).F j θ) u t = ((panel F x).K j θ u)ᵀ := by
    rw [Haul.arc, Panel.K, Panel.K, transpose_transpose, transpose_transpose,
      ← Matrix.mul_assoc, adjugate_mul, h.vol _ _ ht, one_smul, one_mul,
      inv_of_det_one (h.vol _ _ hu)]
  rw [← e, ← Matrix.mul_assoc]
  exact norm_matMul_le ..

wvariable HarmonicTransfer.FarApart

attribute [local trop_rule] norm_matMul_le Matrix.norm_transpose

theorem B_bound (j) (θ) {t} (ht : t ∈ slab) : ‖(panel F x).B j θ t‖ ≤ bill 811.8 := by
  have price := ((h.tag j θ).price _ ht).trans (Shipper.price t).2
  have bound : ‖(F j (t, x, θ)).1‖ ≤ _ := h.bound _ _ ht
  dsimp only [panel]
  rw [pull_beta (h.vol _ _ ht)]
  trop [price, bound]

/-- Early charge with ratio. -/
lemma first_kernel (j) (θ) {t u} (ht : t ∈ early) (hu : u ∈ early) (le : u ≤ t) :
    ‖(panel F x).K j θ t * (panel F x).B j θ t * ((panel F x).K j θ u)ᵀ‖ ≤
      (bill 700)⁻¹ * (weight t / weight u) := by
  have via : ‖Haul.arc ((panel F x).F j θ) u t‖ ≤ bill 501 *
      (weight (max u t) / weight (min u t)) := (h.budget j θ).early _ hu _ ht
  rw [max_eq_right le, min_eq_left le] at via
  apply (h.kernel _ _ ht.1 hu.1 _).trans
  trop [(h.curl_price j θ ht.1).trans (Shipper.cheap _ ht), via,
    (Shipper.weight t).1, (Shipper.weight u).1]

wvariable Issued

/-- Late charge: faint pays also the kernel cost of this slot change. -/
lemma light {i : Fin 17} {θ} (q : Faint (panel F x) (axis x) i hot θ) :
    (panel F x).Light i hot θ := by
  refine ⟨(bill 704)⁻¹, ⟨by trop [], by trop []⟩, ?_⟩
  intro η hη t ht u hu _
  have st : t ∈ late := ⟨Shipper.times ht.1, ht.2.le⟩
  have su : u ∈ late := ⟨Shipper.times hu.1, hu.2.le⟩
  refine (h.kernel _ _ st.1 su.1 _).trans ?_
  have a := h.diagonal i.castSucc η ht.1
  have b := h.diagonal i.succ η ht.1
  rw [Panel.K, transpose_transpose, line_price (v := d (axis x))
    (d_unit (Issued.ready.unit _))
    (by rw [transpose_sub, a.1, b.1, neg_sub, neg_sub_neg])
    (by rw [sub_mulVec, d, b.2, a.2, sub_self]) (h.vol _ _ st.1)]
  trop [q _ hη _ ht, h.route_late i.succ η st su]

/-- RR tests for the whole trail. -/
theorem checked :
    (panel F x).Checked watch turn (axis x) (pitch x) (focus x) where
  det j θ _ ht := h.vol j θ (Shipper.times ht)
  cost j θ _ ht :=
    ⟨(h.bound j θ (Shipper.times ht)).trans (by trop []), h.B_bound j θ (Shipper.times ht)⟩
  axial j θ _ ht := h.diagonal _ _ ht
  early := by
    refine ⟨(bill 700)⁻¹, ⟨by trop [], by trop []⟩, weight, fun t ht =>
      ⟨⟨(Shipper.weight t).1, (Shipper.weight t).2.trans (by trop [])⟩, ?_⟩⟩
    intro j θ u hu
    exact h.first_kernel j θ ⟨Shipper.times ht.1, ht.2⟩
      ⟨Shipper.times ⟨hu.1, hu.2.trans ht.1.2⟩, hu.2.trans ht.2⟩ hu.2
  travels j θ _ ht _ hu :=
    (h.route_late j θ ⟨Shipper.times ht.1, ht.2.le⟩ ⟨Shipper.times hu.1, hu.2.le⟩).trans
      (by trop [])
  curl j θ t ht :=
    ((h.curl_price j θ (Shipper.times ht.1)).trans (Shipper.price t).2).trans (by trop [])
  slots i θ := Or.imp_left h.light (h.flags i θ)

end Trailed

end Kernel

/-!
## Station test shelving

On each station we need only the Fit data for its own slots.
The other slots are through-empty there by occupancy. This
geometric separation allows charging slots once each.
-/

open NonlinearStack SymbolAlgebra

section
variable [Scale] [p : Params]

variable {i : Fin 17} {x y : AsymptoticVector3}

section
wvariable Agreement Heard Concert Chime

abbrev board := read (relay.frame (rack Chosen.dial))

lemma quartz : Quartz (relay.frame (rack Chosen.dial)) :=
  Chime.quartz ((Concert.relay true).walk (Heard.isle ▸ Agreement.dial))

end

section
wvariable Agreement Heard Location StationLaw
variable {s : Station}

/-- Movie on a Q station: stopped at node 2. -/
lemma read_quartz (hs : x ∈ s.U) (hp : s.isPort = false)
    (hx : x ∈ Room.world.W) (j) (θ) {t} (ht : t ∈ slab) :
    movie j (t, x, θ) = board (min j 2) (t, x, θ) := by
  have h : x ∉ sell := by
    intro he
    obtain ⟨l, he⟩ := mem_iUnion.mp he
    rw [StationLaw.unique hs.2 he.2] at hp
    contradiction
  rw [← times] at ht
  have e := Agreement.radio (z := (x, θ)) hx h j t ht
  rw [Heard.isle] at e
  exact e

end

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [WindingPlacement.Interlude]
variable [Stage] [Marker]

lemma flag (F : Frame) (U : Set AsymptoticVector3) (hx : x ∈ U) (e)
    (h : Test Stage.reed Marker.focus e U i F) (he : axis x = e) (θ) :
    Tag F x i.succ θ ∧ Flags F x i θ := by
  subst e
  exact ⟨⟨h.price _ hx θ, h.axial _ hx θ⟩, h.slots _ hx θ⟩

wvariable Shipper

/-- Transplant the slot-column tests for a nonfinal slot,
using both nodes but not the whole panel. -/
lemma copy (F G : Frame) (x : AsymptoticVector3) (hi : i ≠ 16)
    (e : ∀ j ∈ ({i.castSucc, i.succ} : Set _),
      ∀ θ, ∀ t ∈ slab, G j (t, x, θ) = F j (t, x, θ))
    (θ) (h : Tag F x i.succ θ ∧ Flags F x i θ) :
    Tag G x i.succ θ ∧ Flags G x i θ := by
  have at_succ : i.succ ∈ ({i.castSucc, i.succ} : Set _) := by simp
  constructor
  · constructor
    · intro t ht; rw [e _ at_succ _ _ ht]; exact h.1.price t ht
    · intro t ht; rw [e _ at_succ _ _ (Shipper.times ht)]; exact h.1.axial t ht
  rcases h.2 with light | clock | focused
  · left
    intro η hη t ht
    have hts := Shipper.times ht.1
    dsimp only [panel]
    rw [e _ at_succ _ _ hts, e _ (mem_insert ..) _ _ hts]
    exact light η hη t ht
  · right; left
    refine ⟨clock.single, clock.pitch, ?_⟩
    intro j hj η hη t ht
    dsimp only [panel, Vertical.Panel.K]
    rw [e _ hj _ _ (Shipper.times ht.1)]
    exact clock.columns _ hj _ hη _ ht
  · exact (hi focused.1).elim

end

variable {s : Station}

section
wvariable StationLaw Hangs Zoned

/-- Curtain displacement supported away from Q stations. -/
lemma H_quartz (hs : x ∈ s.U) (hp : s.isPort = false)
    (a) {t} (ht : t ∈ slab) (θ) :
    H Stage.reed Curtain.u a t x θ = H Stage.reed 0 a t x θ := by
  refine congrArg (fun M => 1 + a • M) (jacobianWithin_congr ?_)
  filter_upwards [(StationLaw.openU s).isOpen.mem_nhds hs] with y hy
  by_contra hn
  have z := Hangs.support _ ⟨ht, workspace_large hy.1, trivial⟩ hn
  rw [must_port _ hy z.2] at hp
  contradiction

end

wvariable Agreement Heard Concert Chime Location StationLaw Zoned Elegant

section
wvariable Tuned QMandate PortMandate Issued LongitudeLaw Shipper

theorem shelf_movie (hx : x ∈ Room.world.W) : Shelf movie x := by
  intro i
  by_cases ha : x ∈ angle
  swap
  · exact .inl (empty_off hx ha i)
  obtain ⟨s, hs⟩ := island ha
  have e := axis_station hs
  cases hp : s.isPort with
  | false =>
    rcases le_or_gt (2 : Fin 17) i with hi | hi
    · exact .inl (empty_high hx hs hp hi)
    right; intro θ
    have hi' : i.succ ≤ 2 := hi
    have test := (quartz s hp).test i (Fin.zero_le _) hi'
    refine copy board _ _ (hi.trans (by decide)).ne ?_ θ
      (flag _ _ hs _ test e θ)
    intro j hj η t ht
    have : j ≤ 2 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl
      · exact Fin.castSucc_lt_succ.le.trans hi'
      · exact hi'
    rw [read_quartz hs hp hx _ _ ht, min_eq_left this]
  | true =>
    rcases lt_or_ge i 2 with hi | hi
    · exact .inl (empty_low hx hs hp hi)
    have test := (Elegant.silk s hp).test i hi (Fin.le_last _)
    exact .inr (flag _ _ hs _ test e)

wvariable Opened Atlas.Publish VorticityClearance.Across

/-- The actual trail has the shelf. -/
theorem trails (hx : x ∈ Room.world.W) : Trailed movie x where
  inside := intoSea hx
  base θ _ := base_movie hx θ
  cross := cross_movie hx
  vol j θ _ ht := vol_movie hx j θ ht
  shelf := shelf_movie hx

end

/-- Final movement comparison. Test endpoints on the same station;
its last-node data suffice. -/
theorem movements [Hangs] : Moves Stage.reed Curtain.u angle 17 movie where
  rel := by
    intro x y θ η hx hy h a t ht ha
    obtain ⟨s, hs⟩ := island hx
    have hs' := same_island _ hs hy h.vert
    cases hp : s.isPort with
    | false =>
      dsimp only
      rw [read_quartz hs hp (angle_in hx) _ _ ht,
        read_quartz hs' hp (angle_in hy) _ _ ht,
        H_quartz hs hp a ht, H_quartz hs' hp a ht]
      exact (quartz s hp).moves.rel hs hs' h a _ ht ha
    | true => exact (Elegant.silk s hp).moves.rel hs hs' h a _ ht ha

theorem slit_movie [Shipper] (hx : x ∈ angle) (θ) :
    Shears (movie 17) x θ := by
  intro I C h
  obtain ⟨s, hs⟩ := island hx
  cases hp : s.isPort with
  | false =>
    obtain ⟨M, m, b⟩ := (quartz s hp).shear x hs θ _ _ h
    refine ⟨M, m, ?_⟩
    intro t ht
    rw [read_quartz hs hp (angle_in hx) _ _ (Shipper.slit ht.2)]
    exact b t ht
  | true => exact (Elegant.silk s hp).shear x hs θ _ _ h

end

/-! ## Assembly -/

section
variable [Scale] [p : Params]

open Relay.Helm

section Endings
wvariable HarmonicTransfer.FarApart
  Location Opened Tuned Agreement Atlas.Publish Haul.Shipper VorticityClearance.Across
  StationLaw Zoned Issued LongitudeLaw QMandate PortMandate
  Heard Concert Chime Elegant

theorem charged [Hangs] : Charged where
  blank x hx θ t ht :=
    (single_off hx.1 hx.2 17 θ ht).trans (root_movie hx.1 θ ht)
  vol x hx θ t ht := (trails (angle_in hx)).vol 17 θ ht
  coarse x hx θ t ht :=
    ((trails (angle_in hx)).bound 17 θ ht).trans (by trop [])
  price x hx θ t ht := ((trails (angle_in hx)).tag 17 θ).price t ht
  moves := movements
  slit x hx := slit_movie hx

wvariable Fitted Aligned

theorem checking : Checked := by
  refine ⟨turn, ?_⟩
  intro x hx
  rw [Aligned.lanes] at hx
  rw [panel_eq, fits, Aligned.reed, Aligned.focus]
  exact (trails (lanes_in hx)).checked

end Endings

end

open Relay.Helm

theorem pay : WStep
    (HarmonicTransfer.FarApart
      Location Opened Tuned Agreement Atlas.Publish Haul.Shipper VorticityClearance.Across
      StationLaw Zoned Issued LongitudeLaw QMandate PortMandate
      Heard Concert Chime Elegant Hangs Fitted Aligned)
    (Charged : Checked) := by
  filter_upwards
  intros
  exact ⟨charged, checking⟩

end Leader.Forecast

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
