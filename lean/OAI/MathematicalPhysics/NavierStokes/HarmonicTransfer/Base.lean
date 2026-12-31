module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CompactDefinition
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

/-! ## Resonance lines and phase normalization -/

/-- Phase line: normalized frequencies for time, angle and dummy angle. -/
@[ext] structure Line where
  ω : 𝓡
  m : ℚ
  r : ℚ

instance : Zero Line := ⟨⟨0, 0, 0⟩⟩

namespace Label

open Classical in
/-- First nonzero temporal index (using plate only after all K-indices). -/
def n (i : Label) : ℤ :=
  if h : ∃ k, idx i k ≠ 0 then idx i (Nat.find h) else j i

def pitch (i : Label) : Line :=
  ⟨ω i / n i, (m i : ℚ) / n i, i.2 / n i⟩

end Label

namespace Line

def Active (l : Line) (q : 𝓡) : Prop :=
  ∃ i, ¬ Label.low i ∧ ‖Label.k i * q - Label.ω i‖ < 1 ∧ Label.pitch i = l

/-- Valid line at a speed, with zero meaning there is no resonance there. -/
def Valid (l : Line) (q : 𝓡) : Prop :=
  l.Active q ∨ (l = 0 ∧ ¬∃ l' : Line, l'.Active q)

def phase (l : Line) (t z q θ ψ : 𝓡) : 𝓡 :=
  l.ω * (z/q - t) + l.m * θ + l.r * ψ

end Line

namespace Label

variable {i i' : Label}

section

omit [Scale]

theorem n_eq_zero : n i = 0 ↔ low i := by
  classical
  rw [low_iff, n]
  split
  · rename_i h
    have := Nat.find_spec h
    have hi : idx i ≠ 0 := fun he => this (by simp [he])
    simp [this, hi]
  · rename_i h
    push Not at h
    rw [and_iff_right (show idx i = 0 from Finsupp.ext h)]

theorem n_eq (h : tl i = tl i') : n i = n i' := by
  unfold n
  classical
  change (if h : ∃ k, (tl i).1 k ≠ 0 then (tl i).1 (Nat.find h) else (tl i).2) = _
  rw [h]
  rfl

@[simp] theorem n_zero : n 0 = 0 := n_eq_zero.mpr low_zero

theorem n_smul (a : ℤ) (i : Label) : n (a • i) = a * n i := by
  classical
  obtain rfl | ha := eq_or_ne a 0
  · simp
  have he k : idx (a • i) k ≠ 0 ↔ idx i k ≠ 0 := by
    simp [ha]
  unfold n
  split
  · rename_i h
    have h' := (exists_congr he).mp h
    have eq : Nat.find h = Nat.find h' := Nat.find_congr (Nat.find_spec h) (fun k _ => he k)
    rw [dite_eq_left h', eq]
    simp
  · rename_i h
    rw [dite_eq_right (mt (exists_congr he).mpr h)]
    simp

@[simp] theorem n_neg (i : Label) : n (-i) = -n i := by
  simpa using n_smul (-1) i

end

@[simp] theorem n_mul_pitch_ω (i : Label) : (n i : 𝓡) * i.pitch.ω = ω i := by
  by_cases hi : low i
  · simp [n_eq_zero.mpr hi, hi.ω_eq]
  · exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr (mt n_eq_zero.mp hi))

theorem pitch_smul {a : ℤ} (ha : a ≠ 0) (i : Label) : pitch (a • i) = pitch i := by
  simp [pitch, n_smul, zsmul_eq_mul, mul_div_mul_left, ha]

private theorem pitch_eq {q : 𝓡} (hi : ¬ low i) (hi' : ¬ low i')
    (h : ‖k i * q - ω i‖ < 1) (h' : ‖k i' * q - ω i'‖ < 1) : pitch i = pitch i' := by
  obtain ⟨a, b, ha, hb, e⟩ := proportional hi hi' h h'
  rw [← pitch_smul ha i, e, pitch_smul hb]

end Label

namespace Line

@[simp] theorem ω_zero : (0 : Line).ω = 0 := rfl
@[simp] theorem m_zero : (0 : Line).m = 0 := rfl
@[simp] theorem r_zero : (0 : Line).r = 0 := rfl

open Label

variable {l l' : Line} {q q' : 𝓡} {i : Label}

theorem Active.valid (h : l.Active q) : l.Valid q := Or.inl h

theorem exists_valid (q : 𝓡) : ∃ l : Line, l.Valid q := by
  by_cases h : ∃ l : Line, l.Active q
  · exact h.imp fun _ => Active.valid
  · exact ⟨0, .inr ⟨rfl, h⟩⟩

theorem Active.uniq (h : l.Active q) (h' : l'.Active q) : l = l' := by
  obtain ⟨i, hi, he, rfl⟩ := h
  obtain ⟨i', hi', he', rfl⟩ := h'
  exact pitch_eq hi hi' he he'

theorem Valid.uniq (h : l.Valid q) (h' : l'.Valid q) : l = l' := by
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
  · exact h.uniq h'
  · exact (h' ⟨_, h⟩).elim
  · exact (h ⟨_, h'⟩).elim
  · rfl

theorem Active.shift (h : l.Active q) (hs : ‖q' - q‖ ≤ ‖B‖⁻¹) : l.Active q' := by
  obtain ⟨i, hi, he, hp⟩ := h
  refine ⟨i, hi, um_trans_lt ?_ he, hp⟩
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul (norm_k_le i) hs (norm_nonneg _) (norm_nonneg _)).trans_lt (by tfast)

theorem Valid.shift (h : l.Valid q) (hs : ‖q' - q‖ ≤ ‖B‖⁻¹) : l.Valid q' := by
  rcases h with h | ⟨rfl, h⟩
  · exact (h.shift hs).valid
  · exact .inr ⟨rfl, fun ⟨_, he⟩ => h ⟨_, he.shift (by rwa [norm_sub_rev])⟩⟩

private theorem pitch_norm (hi : ¬ low i) : ‖i.pitch.ω‖ = ‖Label.ω i‖ := by
  rw [← n_mul_pitch_ω, norm_mul, norm_intCast_col (mt n_eq_zero.mp hi), one_mul]

theorem Valid.norm_le (h : l.Valid q) : ‖l.ω‖ ≤ ‖K‖ := by
  rcases h with ⟨i, hi, _, rfl⟩ | ⟨rfl, _⟩
  · rw [pitch_norm hi]; exact norm_ω_le i
  · rw [ω_zero, norm_zero]; exact norm_nonneg _

theorem Active.norm_ge (h : l.Active q) : ‖kd‖ ≤ ‖l.ω‖ := by
  obtain ⟨i, hi, _, rfl⟩ := h
  rw [pitch_norm hi, norm_ω_eq_norm_k hi]
  exact Width.narrow.nonlow_norm_κ hi

theorem Active.one_lt (h : l.Active q) : 1 < ‖l.ω‖ :=
  lt_of_lt_of_le (by tfast) h.norm_ge

theorem Active.ne_zero (h : l.Active q) : l ≠ 0 := by
  rintro rfl; exact h.one_lt.not_ge (by simp)

theorem Valid.active (h : l.Valid q) (hne : l ≠ 0) : l.Active q :=
  h.resolve_right fun h => hne h.1

theorem Active.norm_q (h : l.Active q) : ‖q‖ = 1 := by
  obtain ⟨i, hi, he, _⟩ := h
  exact norm_eq_one hi (he.trans_le (le_norm_ω hi))

theorem Active.central (h : l.Active q) : ‖q-1‖ < 1 ∨ ‖q-2‖ < 1 := by
  obtain ⟨i, hi, he, _⟩ := h
  rcases Label.cases i with h|h|h
  · exact .inl (h.norm_sub_one_lt (he.trans (by tfast)))
  · exact .inr (h.norm_sub_two_lt (he.trans (by tfast)))
  · exact (hi h).elim

/-- A label whose phase is compatible with the line. -/
structure Fits (l : Line) (i : Label) : Prop where
  time : (n i : 𝓡) * l.ω = Label.ω i
  angle : (n i : 𝓡) * l.m = Label.m i
  shift : (n i : 𝓡) * l.r = i.2

theorem Fits.zero : l.Fits 0 := by constructor <;> simp

theorem Fits.phase (h : l.Fits i) (t z q θ ψ) :
    (n i : 𝓡) * l.phase t z q θ ψ =
      Label.ω i * (z/q-t) + Label.m i * θ + i.2 * ψ := by
  simp only [Line.phase, mul_add, ← mul_assoc, h.time, h.angle, h.shift]

theorem Valid.fit_or_zero (h : l.Valid q) (hq : ‖q‖ = 1)
    (he : ‖k i * q - Label.ω i‖ < 1) :
    i = 0 ∨ (l.Active q ∧ ¬ low i ∧ pitch i = l) := by
  by_cases hi : low i
  · left
    by_contra hn
    rw [hi.ω_eq, sub_zero, norm_mul, hq, mul_one, hi.norm_k hn] at he
    exact lt_irrefl _ he
  · have ha : (pitch i).Active q := ⟨i, hi, he, rfl⟩
    obtain rfl := h.uniq ha.valid
    exact .inr ⟨ha, hi, rfl⟩

theorem Valid.fits (h : l.Valid q) (hq : ‖q‖ = 1)
    (he : ‖k i * q - Label.ω i‖ < 1) : l.Fits i := by
  rcases h.fit_or_zero hq he with rfl | ⟨_, hi, rfl⟩
  · exact Fits.zero
  · have hn : (n i : 𝓡) ≠ 0 := Int.cast_ne_zero.mpr (mt n_eq_zero.mp hi)
    refine ⟨n_mul_pitch_ω i, ?_, ?_⟩ <;>
      simp only [pitch, Rat.cast_div, Rat.cast_intCast, mul_div_cancel₀ _ hn]

end Line

/-! ## Profiles and fat atoms -/

def Wake.Late (z : 𝓡) : Prop := ZRight ‖Bc‖ z ∧ ‖z‖ ≤ ‖emissionTimescale‖

abbrev Ex.fatK : ℝ := 3
abbrev fatK : 𝓡 := cpowN Ex.fatK

def φTile : Tile 𝓡 := Tile.full ‖fatK‖⁻¹ (by tfast)
@[simp] theorem φTile_dom : φTile.dom = univ := rfl

abbrev fatTile := qSlab.prod φTile

namespace Fat

abbrev Pt := (((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡
abbrev Field := TrigonometricField fatTile

def eqSpeed : Pt := ((0, 1), 0)

/-- A sector in speed space stable under perturbing the speed.
Two useful sectors are the resonance of a single label in width wide,
and activity of a line. -/
structure Sector where
  tune : 𝓡 → Prop
  shift : ∀ {a b}, tune a → ‖b-a‖ ≤ ‖B‖⁻¹ → tune b

def activity (l : Line) : Sector := ⟨l.Active, Line.Active.shift⟩

/-- Allowed support. -/
def Tube (S : Sector) (x : Compact.Coord) : Prop :=
  Wake.Late (z x) ∧ S.tune x.2

def Supported (S : Sector) (F : Field) : Prop :=
  ∀ x ∈ fatTile.dom, F x ≠ 0 → Tube S x.1

/-- The broad support and rates, without periodicity or phase covariance. -/
structure Broad (S : Sector) (F : Field) : Prop where
  support : Supported S F
  time : TrigonometricField.Rate et (fun _ => ‖Om‖) F
  axial : TrigonometricField.Rate ez (fun _ => 1) F
  speed : TrigonometricField.Rate eqSpeed (fun x => zSpan (z x)) F

def Periodic (H : Field) : Prop :=
  ∀ x ∈ qSlab.dom, ∀ φ d, wave d = 1 → H (x, φ+d) = H (x, φ)

def Covariant (l : Line) (δ : ℚ) (H : Field) : Prop :=
  ∀ x ∈ qSlab.dom, ∀ φ d, wave d = 1 →
    wave (δ * d) * H (x, φ + l.m * d) = H (x, φ)

/-- Profile of a fat atom, before sampling at the phase line. -/
structure Profile (l : Line) (δ : ℚ) (H : Field) : Prop extends broad : Broad (activity l) H where
  periodic : Periodic H
  cov : Covariant l δ H

/-- Sampling a fat profile, with possible additional shifts. -/
def Emits (l : Line) (δ ε : ℚ) (H : Field) (f : PhysQ) : Prop :=
  ∀ x ∈ physQ.dom,
    f x = wave (δ * deckQ.θ x + ε * deckQ.ψ x) *
      H (deckQ.base x, l.phase (t x) (z x) x.2 (deckQ.θ x) (deckQ.ψ x))

end Fat

def Fat (f : PhysQ) : Prop :=
  ∃ l δ ε H, Fat.Profile l δ H ∧ Fat.Emits l δ ε H f

/-!
## Phase lift for the wake

Given a packet on the compact speed band, write each coefficient in free
phase gauge, and replace that phase (along with the angular phase) by a
single periodic variable. On a nominal compact symbol in the wake, all
coefficients where the phase matters will agree on how to evaluate that
variable: overlapping tubes have proportional labels.
-/

namespace Fat

theorem line_ω {q} {l : Line} (ha : l.Active q)
    {i} (hi : ‖Width.wide.κ i * q - Label.ω i‖ ≤ 1) :
    (Label.n i : 𝓡) * l.ω = Label.ω i := by
  by_cases hi' : Label.low i
  · simp [Label.n_eq_zero.mpr hi', hi'.ω_eq]
  have H : 1 < ‖kd‖ := by tfast
  have h := Width.wide.detuning_lt H ha.norm_q.le (hi.trans_lt H)
  obtain ⟨j, hj', hj, rfl⟩ := ha
  obtain ⟨a, b, ha, _, e⟩ := Label.proportional_tl hi' hj' h (hj.trans H)
  apply mul_left_cancel₀ (Int.cast_ne_zero (α := 𝓡) |>.mpr ha)
  rw [← mul_assoc, ← Int.cast_mul, ← Label.n_smul,
    Label.n_eq (sub_eq_zero.mp ((map_sub Label.tl ..).symm.trans e)),
    Label.n_smul, Int.cast_mul, mul_assoc, Label.n_mul_pitch_ω]
  simpa only [map_zsmul, zsmul_eq_mul] using
    (sub_eq_zero.mp ((map_sub Label.ω ..).symm.trans e.ω_eq)).symm

def winding (n : ℤ) : Pt →L[𝓡] 𝓡 := (n : 𝓡) • (ContinuousLinearMap.snd ..)

theorem winding_ok (n : ℤ) : fatTile.PhaseOK (winding n) := by
  intro v hv
  change ‖(n : 𝓡) * v.2‖ ≤ _
  exact um_mul_left (IsUltrametricDist.norm_intCast_le_one ..)
    ((show ‖v.2‖ ≤ ‖fatK‖⁻¹ from hv.2).trans (by tfast))

def turn (n : ℤ) : TrigonometricField qSlab →L[𝓒] Field :=
  (TrigonometricField.modulate (winding n)).comp TrigonometricField.fst

theorem turn_apply (n) (f) {x} (hx : x ∈ fatTile.dom) :
    turn n f x = wave (n * x.2) * f x.1 := by
  rw [turn, ContinuousLinearMap.comp_apply, TrigonometricField.modulate_apply (winding_ok n) _ hx,
    TrigonometricField.fst_apply _ hx]
  rfl

@[simp] theorem norm_turn (n) (f) : ‖turn n f‖ = ‖f‖ :=
  (TrigonometricField.norm_modulate (winding_ok _) _).trans (TrigonometricField.norm_fst f)

def turnLift (i : Label) : TrigonometricField qSlab →L[𝓒] Field :=
  (turn (Label.n i)).comp (ContinuousLinearMap.mul 𝓒 _ (Compact.chirp i))

theorem turnLift_eq (i) (f) : turnLift i f = turn (Label.n i) (Compact.chirp i * f) := rfl

private theorem norm_build {g : Compact.Coord → 𝓒} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖TrigonometricField.build qSlab g‖ ≤ 1 := by
  by_cases h : qSlab.Fits g
  · exact TrigonometricField.norm_le fun x
      hx => by rw [TrigonometricField.build_apply h hx]; exact hg x
  · simp [TrigonometricField.build, h]

theorem norm_turnLift_le (i) (f) : ‖turnLift i f‖ ≤ ‖f‖ := by
  rw [turnLift_eq, norm_turn]
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_build (fun _ => (norm_wave _).le)))

def lifts : Qpkt →L[𝓒] Packet fatTile :=
  Pack.diag turnLift zero_le_one (by simpa using norm_turnLift_le)

end Fat

namespace Packet
open Fat

def lift : Qpkt →L[𝓒] Field := (Pack.totalL 𝓒).comp lifts

theorem hasSum_lift (f : Qpkt) : HasSum (fun i => turnLift i (f i)) (lift f) :=
  (lifts f).summable.hasSum

theorem lift_single (i) (f) : lift (Pack.single i f) = turnLift i f := by
  rw [lift, lifts, ContinuousLinearMap.comp_apply, Pack.diag_single]
  exact Pack.total_single ..

theorem hasSum_lift_apply (f : Qpkt) {x} (hx : x ∈ fatTile.dom) :
    HasSum (fun i => wave (Label.n i * x.2) * (Compact.chirp i x.1 * f i x.1)) (lift f x) := by
  have h := (hasSum_lift f).map (TrigonometricField.evL x) (TrigonometricField.evL x).continuous
  simpa only [Function.comp_def, TrigonometricField.evL_apply, turnLift_eq,
    Fat.turn_apply _ _ hx, TrigonometricField.mul_apply] using h

theorem norm_lift_apply_le {f : Qpkt} {x} (hx : x ∈ fatTile.dom)
    {r : ℝ} (h : ∀ i, ‖f i x.1‖ ≤ r) : ‖lift f x‖ ≤ r := by
  rw [← (hasSum_lift_apply f hx).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw [norm_mul, norm_wave, one_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    ((TrigonometricField.norm_apply_le ..).trans ?_)).trans (h i)
  exact norm_build fun _ => (norm_wave _).le

theorem norm_lift_le (f : Qpkt) : ‖lift f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le fun _ hx => norm_lift_apply_le hx (fun _ => norm_at_le ..)

theorem lift_apply_congr {f g : Qpkt} {x} (hx : x ∈ fatTile.dom)
    (h : ∀ i, f i x.1 = g i x.1) : lift f x = lift g x := by
  rw [← (hasSum_lift_apply f hx).tsum_eq, ← (hasSum_lift_apply g hx).tsum_eq]
  simp only [h]

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
