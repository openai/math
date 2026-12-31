module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.KSet


open OAI.Analysis AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped AsymptoticField.Hyperfinite NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ReferenceMotion

open Cadence Ports HarmonicTransfer JoinedLayer BufferedCylinder Material AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

/-! ## Marker bands -/

namespace YardProof

open Farm Set Metric

variable [Scale] [p : Params]
wvariable FarmLaw

lemma region (r : ℝ) : OpenRep (yard r) :=
  (Fringe.openRep_left one_pos (fixed r)).preimage FarmLaw.bands.marker.reg.ni

lemma margin {r s : ℝ} (h : r < s) (hr : r < 9) :
    ∃ K, KSet K ∧ yard r ⊆ K ∧ K ⊆ yard s := by
  have b : Bornology.IsBounded (yard r) :=
    (isBounded_closedBall (x := 0)).subset (fun x hx =>
      mem_closedBall_zero_iff.mpr (FarmLaw.bands.bounded x (yard_band hr hx)))
  obtain ⟨S, hS, leS⟩ := exists_kSet_superset b
  obtain ⟨K, hK, left, right⟩ := hS.superlevel
    (FarmLaw.bands.marker.reg.ni.neg.mono (subset_univ S)) (-fixed s)
  exact ⟨K, hK, fun x hx => left ⟨leS hx, neg_lt_neg (yard_lt h hx)⟩,
    fun x hx => Or.inl (le_of_neg_le_neg (right hx).2)⟩

variable [FarApart]

lemma stable {r : ℝ} {x y : AsymptoticVector3} (hx : x ∈ yard r)
    (h : ‖y - x‖ ≤ Real.exp (-p.B 281)) : y ∈ yard r := by
  have small : ‖garden.mark y - garden.mark x‖ < 1 := by
    refine lt_of_le_of_lt (FarmLaw.bands.marker.reg.lip_of_cjet isOpen_univ (by simp)
      (inv_pos.mpr (Real.exp_pos _)) (fun z _ => FarmLaw.bands.marker.jet z)) ?_
    trop [h]
  exact (Fringe.ball small).trans hx

lemma law : YardLaws where
  bands := FarmLaw.bands
  stable := stable
  region := region
  margin := margin
  isClopen _ := clopen_of_stable (Real.exp_pos _) fun _ _ hx h => stable hx h.le
  jet x := by
    have h := FarmLaw.bands.marker.jet x
    have k := FarmLaw.bands.marks x
    rw [← um_box_eq] at h
    exact (h.map.narrow (Real.exp_pos _) (by trop) (by trop)).cjet
      ((AsymptoticField.norm_mono k.1 k.2).trans (by trop))

end YardProof

/-! ## Motion and prices -/

namespace StaticProof

open Moments Plate

variable [Scale]

section Prices

section
open Filter Topology

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {S T : Set X} {u : X → AsymptoticVector3} {e x : X} {b : Prop} {A B : ℝ}

lemma lower (hu : Paid b S e u x A) (hs : T ⊆ S) (h : A ≤ B) :
    Paid b T e u x B :=
  ⟨(hu.jet.mono_set hs).mono h, (hu.dot.mono_set hs).mono h,
    fun hb => ((hu.ddot hb).mono_set hs).mono h⟩

/-- Feed a reparameterization preserving the distinguished direction;
here we use only time-independent changes on spatial labels. -/
lemma feed {f : X → TX} {P : Set TX} {g : Profile} {d : TX}
    (hf : PositiveOrderJetBound S f x P) (hg : Paid b P d g (f x) A)
    (he : ∀ᶠ y in 𝓝 x, dirDerivWithin univ e f y = d) :
    Paid b S e (g ∘ f) x A := by
  have sub {u : Profile} (h : RegularAt u (f x)) :
      dirDerivWithin univ e (u ∘ f) =ᶠ[𝓝 x] dirDerivWithin univ d u ∘ f := by
    filter_upwards [hf.reg.diff.continuousAt.eventually h.eventually, hf.reg.eventually, he]
      with y h₁ h₂ h₃
    exact (h₁.cdr.dirDerivWithin_after h₂.cdr e).trans (by rw [h₃]; rfl)
  have h := sub hg.jet.reg
  exact ⟨hg.jet.comp hf, (hg.dot.comp hf).congr h,
    fun hb => ((hg.ddot hb).comp hf).congr (EventuallyEq.trans
      ((eventually_eventually_nhds.mpr h).mono fun _ hi => dirDerivWithin_congr_near hi _)
        (sub hg.dot.reg))⟩

omit [Model X X₀] [Scale] [NormedSpace 𝓡 X] in
lemma zero {r} (h : 0 ≤ r) : (0 : X) ∈ steps r := (norm_zero.trans_le h)

/-- Differentiate at the cost of the inverse *spatial* width. -/
lemma space {g : Profile} {z} {r l : ℝ}
    (h : Paid b (steps r ×ˢ steps l) (1, 0) g z A) (hr : 0 ≤ r) (hl : 0 < l) (i) :
    Paid False (steps r ×ˢ steps l) (1, 0)
      (dirDerivWithin univ (0, asymptoticUnitVec i) g) z (A / l) := by
  have p (c : 𝓡) (hc : ‖c‖ = l) : c • ((0, asymptoticUnitVec i) : TX) ∈ steps r ×ˢ steps l := by
    simp [steps, hr, norm_asymptoticUnitVec, norm_smul, hc]
  exact ⟨h.jet.dirDerivWithin_of_width _ hl p, (h.dot.dirDerivWithin_of_width _ hl p).congr
    (h.jet.reg.eventually.mono fun _ hy => hy.dirDerivWithin_comm ..), False.elim⟩

end

variable [p : Params] {t : 𝓡} {x : AsymptoticVector3} {r s : ℝ} {b : Prop} {i : ℕ}

lemma time : 0 < rate t := div_pos (reach_pos t) (Real.exp_pos _)

omit [Scale] in
lemma width_pos : 0 < width := inv_pos.mpr (Real.exp_pos _)

section
wvariable Charges

lemma motion (hr : r < 9) (ht : t ∈ (LaunchDepth.Track.screen t1) 0) (hx : x ∈ yard r) :
    Paid b (cone t (depth 0 t)) (1, 0) (y 0) (t, x) price := by
  have h := (Charges.slice (Nat.zero_le _) hr _ ht).1
  exact ⟨h.position _ hx, h.velocity _ hx, fun _ => h.accel _ hx⟩

lemma single [Depth₁] (hr : r < 9) (ht : t ∈ (LaunchDepth.Track.screen t1) 0) (hx : x ∈ yard r)
    {w A : ℝ} (hw : w ≤ rate t) (ha : price ≤ A) :
    Paid b (steps w) 1 (parcel x) t A := by
  have hd := Depth₁.line.one_le (Nat.zero_le _) t
  have e := Geo.zero_box (one_pos.trans_le hd) width_pos.le
  refine lower (feed ?_ (motion hr ht hx) ?_) Subset.rfl ha
  · exact (PositiveOrderJetBound.id (zero time.le) (fun _ h => le_trans h hw)).prod (.const x e)
  · exact Filter.Eventually.of_forall fun _ =>
      ((HasRegularDerivAlongAt.id).prod (.const x)).eqn

end

variable [FarApart]

section
wvariable Days

omit [FarApart] in
lemma screen (hi : i ≤ t1.m) : common i ⊆ (LaunchDepth.Track.screen t1) 0 :=
  (Days.nest (Nat.zero_le _) hi).trans (Days.card (Nat.zero_le _)).common_subset

variable [Dates]

lemma on_air : exposure ⊆ (LaunchDepth.Track.screen t1) 0 :=
  (exposure_subset_common le_rfl).trans (screen le_rfl)

omit [Page] [Days] in
lemma shallow₀ [Depth₁] (ht : t ∈ exposure) : depth 0 t = 1 :=
  shallow (Nat.zero_le _) (exposure_subset_common le_rfl ht).2

end

section

wvariable Depth₁

omit [FarApart] in
lemma toll_high (i) : Real.exp (p.B 298) ≤ toll i :=
  le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (Depth₁.gear.one_le i))

lemma margin (hi : i ≤ t1.m) {B} (h : toll i ≤ B) (ht : t ∈ common i) :
    B⁻¹ ≤ gap (depth 0 t) := by
  have a : depth 0 t ≤ R₁ i := Depth₁.line.suffixBand (Nat.zero_le _) hi ht.2
  unfold gap
  unfold toll at h
  trop [h, a, Depth₁.line.one_le (Nat.zero_le _) t]

lemma high (i) : price ≤ toll i := le_trans (by tfast) (toll_high i)

lemma order (i) : price ≤ toll t1.m ∧ toll t1.m ≤ toll i := by
  refine ⟨high _, ?_⟩
  rw [toll, Depth₁.endR, one_pow, mul_one]
  exact toll_high _

end

/-! ### Material chart -/

section

variable [Farm] {a : AsymptoticVector3} {f : AsymptoticVector3 → AsymptoticVector3}

/-- Chart on straight labels covering the inner region. -/
structure Corridor (r s : ℝ) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  narrow : s < 9
  covers : yard r ⊆ f '' Moments.box
  fits : MapsTo f Moments.box (yard s)
  regular : Regular f
  cheap (x : AsymptoticVector3) : JetBound (Metric.closedBall 0 fieldCost⁻¹) f x fieldCost

omit [FarApart] in
lemma exists_corridor [YardLaws] (hr : 1 ≤ r) (h : r < s) (hs : s < 9) :
    ∃ f, Corridor r s f := by
  have lo : 1 ≤ fixed s := by simpa using fixed_le.mpr (hr.trans h.le)
  have hi : fixed s < 9 := (fixed_lt.mpr hs).trans_eq (fixed_natCast 9)
  obtain ⟨f, reg, cheap, cover, fits⟩ := YardLaws.bands.corridor _ ⟨lo, hi⟩
  have e : Icc (-1) 1 = Moments.box := ext fun _ => forall_and.symm
  rw [e] at cover fits
  exact ⟨f, hs, (yard_lt h).trans cover, fun x hx => .inl (fits ⟨x, hx, rfl⟩), reg, cheap⟩

namespace Corridor

/-- Spatial width while passing through the (possibly mixing)
chart — we accept the full vertical loss. -/
abbrev l (d : ℝ) := Real.exp (-p.B 297) / d ^ 3

omit [Scale] [Farm] [FarApart] in
lemma pos {d} (h : 1 ≤ d) : 0 < l d :=
  div_pos (Real.exp_pos _) (pow_pos (one_pos.trans_le h) _)

variable (q : Corridor r s f)
include q

lemma map {d} (hd : 1 ≤ d) (z : TX) {w : ℝ} (hw : 0 ≤ w) :
    PositiveOrderJetBound (steps w ×ˢ steps (l d)) (fun y => (y.1, f y.2)) z
      (Geo.cone d w width) := by
  have j : JetBound (steps fieldCost⁻¹) f z.2 fieldCost :=
    (q.cheap _).mono_set fun _ h => mem_closedBall_zero_iff.mpr h
  have k : PositiveOrderJetBound (steps (l d)) f z.2 (steps (width / d ^ 3)) :=
    j.map.narrow (pos hd) (by trop [hd]) (by trop [hd])
  refine (positiveOrderJetBound_fst (zero hw) (fun _ h => h.1)).prod ((k.comp
    (positiveOrderJetBound_snd (zero (pos hd).le) (fun _ h => h.2))
      (fun _ hx _ hy => um_add hx hy)).mono ?_)
  exact fun _ hx => ⟨le_trans hx (div_le_self width_pos.le (one_le_pow₀ hd)),
    (norm_le_pi_norm _ _).trans hx⟩

def chart [Plate] (f : AsymptoticVector3 → AsymptoticVector3) : Profile := y 0 ∘ fun z => (z.1, f z.2)

wvariable Days Depth₁ Charges

lemma both {w : ℝ} (hi : i ≤ t1.m) {B} (hB : toll i ≤ B)
    (ht : t ∈ common i) (ha : a ∈ Moments.box) (hw : w ≤ rate t) :
    Paid b (steps w ×ˢ {0}) (1, 0) (chart f) (t, a) B ∧
      ∀ j, Paid False (steps w ×ˢ {0}) (1, 0)
        (dirDerivWithin univ (0, asymptoticUnitVec j) (chart f)) (t, a) B := by
  have hd : 1 ≤ depth 0 t := Depth₁.line.one_le (Nat.zero_le _) _
  have k := feed (e := (1, 0)) (q.map hd (t, a) time.le)
    (motion (b := b) q.narrow (screen hi ht) (q.fits ha)) (by
      filter_upwards with z
      rw [← ((q.map hd z (time (t := t)).le).reg).dirDerivWithin_left]
      exact (HasRegularDerivAlongAt.id.prod (.const (f z.2))).eqn)
  have sub : (steps w ×ˢ {0} : Set TX) ⊆ steps (rate t) ×ˢ steps (l (depth 0 t)) :=
    prod_mono (fun _ h => le_trans h hw) (singleton_subset_iff.mpr (zero (pos hd).le))
  refine ⟨lower k sub ((high i).trans hB), fun j =>
    lower (space k time.le (pos hd) j) sub (le_trans ?_ hB)⟩
  have c : depth 0 t ≤ R₁ i := Depth₁.line.suffixBand (Nat.zero_le _) hi ht.2
  unfold toll
  trop [c, hd]

wvariable YardLaws OnScreen

theorem atlas {I : Set 𝓡} {w : 𝓡 → ℝ} (hi : i ≤ t1.m) {B} (hB : toll i ≤ B)
    (h : I ⊆ common i) (hw : ∀ t ∈ I, w t ≤ rate t) :
    Atlas B I w b (chart f) where
  reg := by
    refine ⟨common i ×ˢ (f ⁻¹' yard s), (Days.card hi).common_open.isOpen.prod
      ((YardLaws.region s).preimage q.regular.ni).isOpen, prod_mono h q.fits, ?_⟩
    exact (OnScreen.steps (Nat.zero_le _)).reg.comp
      (RegularOn.id.fst.prod (q.regular.after RegularOn.id.snd))
      (fun _ hz => ⟨screen hi hz.1, yard_band q.narrow hz.2⟩)
  time _ ht _ ha := (q.both hi hB (h ht) ha (hw _ ht)).1
  speed _ ht _ ha := (q.both (b := False) hi hB (h ht) ha (hw _ ht)).2

end Corridor
end

/-! ### Through exposure -/

section

omit [FarApart] in
lemma iso : steps (rate t) ×ˢ steps width ⊆ cone t 1 :=
  fun _ hz => ⟨hz.1, hz.2, by rw [one_pow, div_one]; exact (norm_le_pi_norm _ _).trans hz.2⟩

wvariable Dates Depth₁

lemma slow_of {f : Profile} {Ω} (reg : RegularOn f (exposure ×ˢ Ω))
    (h : ∀ t ∈ exposure, ∀ x ∈ Ω, Paid False (cone t (depth 0 t)) (1, 0) f (t, x) price) :
    Slow exposure rate (steps width) Ω lightToll f := by
  have k t ht x hx := lower (h t ht x hx) ((shallow₀ ht).symm ▸ iso (t := t)) le_rfl
  exact ⟨reg, fun t ht x hx => lower (k t ht x hx) .rfl (by tfast), fun t ht x hx i =>
    lower (space (k t ht x hx) time.le width_pos i) .rfl (by tfast)⟩

wvariable Days Charges OnScreen YardLaws

lemma slow (hr : r < 9) :
    Slow exposure rate (steps width) (yard r) lightToll (y 0) ∧
    Slow exposure rate (steps width) (yard r) lightToll (play 0).axis := by
  have sub := prod_mono on_air (yard_band hr)
  refine ⟨slow_of ((OnScreen.steps (Nat.zero_le _)).reg.mono sub)
    (fun _ ht _ hx => motion hr (on_air ht) hx),
    slow_of ((band_reg (Nat.zero_le _)).2.mono sub) fun _ ht _ hx => ?_⟩
  have d := (Charges.length (Nat.zero_le _) hr _ (on_air ht) _ hx).axis
  exact ⟨d.1, d.2, False.elim⟩

end

end Prices

/-! ## Signals from the beacon -/

open Beacon

omit [Scale] in
lemma tiny : precision < 1 := by norm_num [precision]

lemma radial {v : AsymptoticVector3} (h : ‖(v 0) ^ 2 + (v 1) ^ 2 - 1‖ ≤ precision) :
    ‖clen (O2.spin v) - 1‖ ≤ precision := by
  have l : 1 ≤ ‖clen (O2.spin v) + 1‖ :=
    (norm_one (α := 𝓡)).ge.trans
      (AsymptoticField.norm_mono zero_le_one (le_add_of_nonneg_left (clen_nonneg _)))
  refine (le_mul_of_one_le_left (norm_nonneg _) l).trans ?_
  rw [← norm_mul, ← sq_sub_sq, sq_clen]
  simpa [dotProduct, Fin.sum_univ_three, sq, add_comm] using h

variable [p : Params] [FarApart] {t : 𝓡} {x : AsymptoticVector3}

section
open Slot

def shift (t : 𝓡) := rStar⁻¹ * ((1 - t) * Slot.axial)

lemma shift_cost (ht : t ∈ exposure) : ‖shift t‖ ≤ scalePowerNorm 0.1 := by
  rw [shift, norm_mul, norm_mul, norm_sub_rev]
  rcases ht.2 with h | h
  · have j := hours_norm_sub ht.1 h
    rw [reach, norm_sub_rev 1, norm_last_sub_one] at j
    trop [j, horizon_lt_collarWidth]
  trop [h]

omit [FarApart]
lemma chart (t : 𝓡) (θ h : ℝ) (y : AsymptoticVector3) :
    position t y - sample θ h =
      rStar⁻¹ • y - ![ccos (fixed θ), csin (fixed θ), fixed h + shift t] := by
  rw [position, smul_sub, ← sub_add_eq_sub_sub_swap]
  congr 1
  ext i
  fin_cases i <;> simp [ccos_fixed, csin_fixed, sample,
    shift, Slot.center, Slot.boost, asymptoticUnitVec]

lemma spin_lab (t : 𝓡) (y : AsymptoticVector3) :
    O2.spin (rStar⁻¹ • y) = O2.spin (position t y) := by
  have h : O2.spin (asymptoticUnitVec 2) = 0 := by ext i; fin_cases i <;> simp [asymptoticUnitVec]
  simp [position, Slot.center, Slot.boost, h]
end

section

lemma second : exposure ⊆ ChamberSolution.second := by
  intro t ht
  refine ⟨Or.inl ?_, hours_subset_collar ht.1⟩
  refine ((Fringe.rev.mpr ht.2).lower (sub_lt_self _ Slot.t0_pos) ?_).le
  rw [sub_sub_cancel]
  tfast

-- Compare the beacon frame in terminal units on reference labels.
wvariable OnScreen YardLaws

omit [FarApart] [YardLaws] in
lemma unit (ht : t ∈ (LaunchDepth.Track.screen t1) 0) (hx : x ∈ work) :
    (play 0).axis (t, x) ⬝ᵥ (play 0).axis (t, x) = 1 := by
  rw [Playhead.axis, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, ← sq_clen]
  exact inv_mul_cancel₀ (pow_ne_zero _ (length_pos (Nat.zero_le _) ⟨ht, hx⟩).ne')

wvariable Dates Days

variable {i : ℕ}

/-- Identify frames: no approximation, just differentiation of
the identification between tracks through exposure. -/
lemma link (hi : i ≤ t1.m) (ht : t ∈ exposure) (hx : x ∈ work) :
    Beacon.frame t x = (play i).F (t, x) ∧ Farm.Y (t, x) = y i (t, x) := by
  have c := exposure_subset_common hi ht
  have m : t ∈ (LaunchDepth.Track.screen t1) 0 ∩ Page.day := ⟨on_air ht, Days.day hi c⟩
  have e : ∀ x ∈ work, Farm.Y (t, x) = y i (t, x) := fun x hx =>
    ((OnScreen.same hi).2.2 ⟨c, hx⟩ |>.trans (OnScreen.farm ⟨m, hx⟩)).symm
  exact ⟨jacobianWithin_congr (Filter.eventually_of_mem (work_region.isOpen.mem_nhds hx) e), e x hx⟩

open HarmonicTransfer.Slot (rStar)

lemma direction (hi : i ≤ t1.m) (q : Quiet x) (ht : t ∈ exposure) (hx : x ∈ work) :
    ‖Slot.rStar⁻¹ • (play i).string (t, x) - O2.spin (lab t x)‖ ≤ precision := by
  rw [Playhead.string, ← (link hi ht hx).1]
  exact q.direction _ (second ht)

lemma size (hi : i ≤ t1.m) (q : Quiet x) (ht : t ∈ exposure) (hx : x ∈ work) :
    ‖(play i).D (t, x) / Slot.rStar - 1‖ ≤ precision := by
  rw [Playhead.D, div_eq_inv_mul, ← abs_of_pos (inv_pos.mpr Slot.rStar_pos), ← clen_smul]
  exact um_trans ((norm_clen_sub_le _ _).trans (direction hi q ht hx))
    (radial (q.radius _ (second ht)))

lemma axis (q : Quiet x) (ht : t ∈ exposure) (hx : x ∈ work) :
    ‖(play 0).axis (t, x) - O2.spin (position t (y 0 (t, x)))‖ ≤ precision := by
  rw [← (link (Nat.zero_le _) ht hx).2, ← spin_lab]
  refine um_trans ?_ (direction (Nat.zero_le _) q ht hx)
  have e : ((play 0).D (t, x) / Slot.rStar - 1) • (play 0).axis (t, x) =
      Slot.rStar⁻¹ • (play 0).string (t, x) - (play 0).axis (t, x) := by
    rw [sub_smul, one_smul, div_eq_inv_mul, mul_smul, Playhead.rescale]
  rw [norm_sub_rev, ← e, norm_smul]
  have j := norm_dotProduct_self ((play 0).axis (t, x))
  rw [unit (on_air ht) hx, norm_one] at j
  trop [size (Nat.zero_le _) q ht hx, j]

/-- Sample the cylinder in terminal units, translating heights
by the axial boost. Read off near-orthogonality of axis and radius. -/
lemma hit {χ : AsymptoticVector3 → 𝓡} {r} (s : Station r χ) (ht : t ∈ exposure) (θ h) :
    ∃ x, χ x = 1 ∧ ‖position t (y 0 (t, x)) - sample θ h‖ ≤ precision ∧
      ‖(play 0).axis (t, x) ⬝ᵥ sample θ 0‖ ≤ precision ∧
      ‖(play 0).axis (t, x) 2‖ ≤ precision := by
  have cheap : ‖fixed h + shift t‖ ≤ scalePowerNorm 0.1 := by
    trop [norm_fixed_le h, shift_cost ht]
  obtain ⟨x, hx, a⟩ := s.sample (fixed θ) cheap
  have ne := hx.symm ▸ (show (1 : 𝓡) ≠ 0 from one_ne_zero)
  have w := (s.collar ne).1
  have n : ‖position t (y 0 (t, x)) - sample θ h‖ ≤ precision := by
    rw [← (link (Nat.zero_le _) ht w).2, chart]
    exact a _ (second ht)
  have d : ‖(play 0).axis (t, x) - O2.spin (sample θ h)‖ ≤ precision := by
    refine um_trans (axis (s.quiet ne) ht w) ?_
    rw [← map_sub, O2.norm_spin]
    exact (norm_hor_le _).trans n
  refine ⟨x, hx, n, ?_, ?_⟩
  · have b := norm_dotProduct_le ((play 0).axis (t, x) - O2.spin (sample θ h)) (sample θ 0)
    have z : O2.spin (sample θ h) ⬝ᵥ sample θ 0 = 0 := by
      simp [dotProduct, Fin.sum_univ_three, sample, mul_comm]
    rw [sub_dotProduct, z, sub_zero, norm_sample, mul_one] at b
    exact b.trans d
  · have k := (norm_le_pi_norm _ 2).trans d
    simpa using k

lemma link_one : EqOn (Beacon.frame 1) (fun x => (play 0).F (1, x)) work :=
  fun _ hx => (link (Nat.zero_le _) ExposureLaw.one hx).1

lemma det (hx : x ∈ work) : (Beacon.frame 1 x).det = 1 := by
  rw [link_one hx]
  exact ((OnScreen.steps (Nat.zero_le _)).snap _ (on_air ExposureLaw.one)).det _ hx

lemma vec_ne {v : AsymptoticVector3} (hv : v ≠ 0) (hx : x ∈ work) : Beacon.frame 1 x *ᵥ v ≠ 0 :=
  fun e => hv (pull_unique (det hx) (e.trans (Matrix.mulVec_zero _).symm))

/-- The quiet station holds lengths in *all* directions
nearly constant relatively (`ruler v` measured at time 1). -/
lemma almost (hi : i ≤ t1.m) (q : Quiet x) (ht : t ∈ exposure) (hx : x ∈ work)
    {v : AsymptoticVector3} (hv : v ≠ 0) :
    ‖clen ((play i).F (t, x) *ᵥ v) / ruler v x - 1‖ ≤ precision := by
  rw [← (link hi ht hx).1]
  have b : (1 : 𝓡) ∈ ChamberSolution.second := second ExposureLaw.one
  have rel := q.rigid t (second ht) 1 b
  have w := norm_mulVec_le (Beacon.frame t x * (Beacon.frame 1 x)⁻¹ - 1)
    (Beacon.frame 1 x *ᵥ v)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (by rw [det hx]; exact isUnit_one), Matrix.mul_one] at w
  have ne : ruler v x ≠ 0 := clen_eq_zero.not.mpr (vec_ne hv hx)
  rw [div_sub_one ne, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne), ruler, norm_clen]
  exact (norm_clen_sub_le _ _).trans (w.trans (mul_le_mul_of_nonneg_right rel (norm_nonneg _)))

lemma reg {v : AsymptoticVector3} (hv : v ≠ 0) : RegularOn (ruler v) work := by
  have t := on_air ExposureLaw.one
  have f : RegularOn (fun x => (play 0).F (1, x)) work :=
    ((OnScreen.steps (Nat.zero_le _)).reg.holdLeft t).jacobianWithin_univ work_region.isOpen
  exact ((f.congr link_one).mulVec (.const v)).clen (fun _ hx => vec_ne hv hx)

wvariable Depth₁ Charges

/-- Price the ruler and its inverse. The determinant-one identity
[giving a lower bound by the adjugate] lets us narrow jets enough
to pay for both the square root in the length and the inversion. -/
lemma priced {v : AsymptoticVector3} {r} (hv : ‖v‖ = 1) (hr : r < 9) (hx : x ∈ yard r) :
    0 < ruler v x ∧ JetBound (steps lightToll⁻¹) (ruler v) x lightToll ∧
    JetBound (steps lightToll⁻¹) (fun x => (ruler v x)⁻¹) x lightToll := by
  have j := (Charges.slice (Nat.zero_le _) hr _ (on_air ExposureLaw.one)).1.frame _ hx
  rw [show d₁ 0 1 = 1 from shallow₀ ExposureLaw.one] at j
  have w := yard_band hr hx
  let f := Beacon.frame 1
  have det : (f x).det = 1 := det w
  have k : JetBound (steps width) f x price :=
    (j.right (fun _ h => iso ⟨zero time.le, h⟩)).congr
      (Filter.eventually_of_mem (work_region.isOpen.mem_nhds w) fun _ hy =>
        (link_one hy).trans (Geo.bar_one _).symm)
  have g := k.mulVec (.const v)
  rw [hv, mul_one] at g
  have lower : (1 : ℝ) ≤ _ := calc
    1 = ‖(f x).adjugate *ᵥ (f x *ᵥ v)‖ := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det, one_smul, Matrix.one_mulVec, hv]
    _ ≤ _ := norm_mulVec_le ..
  have a := k.adjugate.norm
  have ne : f x *ᵥ v ≠ 0 := vec_ne (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)) w
  have map := g.map.narrow (b := ‖f x *ᵥ v‖) (show 0 < lightToll⁻¹ by positivity)
    (by tfast) (by trop [a, lower])
  have b : JetBound (steps lightToll⁻¹) (ruler v) x ‖f x *ᵥ v‖ := (map.cjet le_rfl).clen ne le_rfl
  have h : 0 < ruler v x := clen_pos.mpr ne
  exact ⟨h, b.mono (g.norm.trans (by tfast)),
    (b.inv h.ne' (norm_clen _).ge).mono (by trop [a, lower])⟩

theorem signals : Signals where
  hit s _ ht := hit s ht
  slow h := slow h
  unit _ ht _ hx := unit ht hx
  ratio s hi _ ht _ hx :=
    ⟨size hi (s.quiet hx) ht (s.collar hx).1,
      fun _ hv => almost hi (s.quiet hx) ht (s.collar hx).1 hv⟩
  reg := reg
  priced hv h _ hx := priced hv h hx

end

/-! ## Supplying the material atlas -/

wvariable Clear

omit [FarApart] in
lemma clear (ht : t ∈ exposure) (hx : x ∈ work) :
    1 ≤ ‖position t (parcel x t)‖ := by
  rw [position, norm_smul, norm_inv, ← div_eq_inv_mul]
  exact (one_le_div (norm_pos_iff.mpr Slot.rStar_pos.ne')).mpr (Clear.cavity _ ht _ hx)

wvariable Signals YardLaws OnScreen Dates Days Depth₁ API Plate.Room Charges

/-- The same chart both accommodates support changes (buffer)
and samples the cylinder through exposure. -/
lemma guide {r s : ℝ} (hr : 1 ≤ r) (h : r < s) (hs : s < 9) :
    ∃ Γ, Guide r s Γ := by
  obtain ⟨f, q⟩ := exists_corridor hr h hs
  refine ⟨Corridor.chart f, {
    covers := ?_
    inside := ?_
    atlas := fun hi hB h hw _ => q.atlas hi hB h hw
    stage := ?_
  }⟩
  · rintro t _ _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := q.covers hx
    exact ⟨z, hz, rfl⟩
  · rintro i B hi hB t ht _ ⟨z, hz, e⟩
    exact Room.buffer (Nat.zero_le _) (screen hi ht) hs (Corridor.chart f (t, z))
      ⟨_, q.fits hz, rfl⟩ (Metric.mem_closedBall.mpr
        ((dist_eq_norm ..).trans_le (e.trans (margin hi hB ht))))
  · intro B I w hB hi hw hp d
    refine {
      toPrices := hp
      lower := (high _).trans hB |>.trans' (by tfast)
      duration := fun _ ht => norm_hours (hi ht).1
      atlas := q.atlas le_rfl hB (hi.trans (exposure_subset_common le_rfl)) hw
      clear := fun _ ht _ hz => clear (hi ht) (yard_band hs (q.fits hz))
      hits := ⟨precision, tiny, ?_⟩
    }
    intro t ht θ w
    obtain ⟨χ, c⟩ := API.reserve _ (left_mem_Icc.mpr (by norm_num))
    obtain ⟨x, hx, hx', -⟩ := Signals.hit c t (hi ht) θ w
    have m : x ∈ yard 1 := .inr (by
      rw [fixed_one]
      exact (c.collar (hx.trans_ne one_ne_zero)).2.trans_lt tiny)
    obtain ⟨z, hz, rfl⟩ := q.covers (yard_mono hr m)
    exact ⟨z, hz, hx'⟩

theorem station : Static where
  exposed := exposure_subset_common
  on_air := on_air
  clear _ ht _ hx := clear ht hx
  puncture := YardLaws.nonempty le_rfl
  regular _ hx := (OnScreen.steps (Nat.zero_le _)).reg.holdRight hx
  parcel hr _ hx _ ht _ hw _ ha _ := single hr ht hx hw ha
  guide := guide
  margin hi h _ ht := margin hi h ht
  order _ := order _

end StaticProof

public theorem yardLaw :
    WStep (FarApart FarmLaw)
      (: YardLaws) := by
  filter_upwards
  intros
  exact YardProof.law

public theorem staticGeometry :
    WStep (FarApart Dates Days Depth₁ Plate.OnScreen YardLaws
      Plate.Charges Plate.Room Plate.Clear Beacon.API)
      (Plate.Signals : Plate.Static) := by
  filter_upwards
  intros
  have := StaticProof.signals
  exact ⟨this, StaticProof.station⟩

end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
