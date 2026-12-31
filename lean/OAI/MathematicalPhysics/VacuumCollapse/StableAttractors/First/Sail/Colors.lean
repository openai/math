module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Pennon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Harbor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Angular dyad symbols

Frequency resolution and smoothness bounds for the symbols to be quantized.
Each piece lives in an annulus of radial frequency `P` (ratio 32 dyadic)
and an angular ball or annulus of width `z` (ratio 4 dyadic). For
uniform estimates, freeze the transverse stretching at the start of the
ride. On support the resolved coordinates then have symbol bounds of
size 1 (vertical derivatives cost width⁻¹).

Frequency decomposition in `resolution`. Normalized cancellation
symbols and their identity in `gild`. Range `palette`. Finally,
after constructing the rack and getting the coordinate estimates
(notably `yaw_stitch`), the `weave_*` estimates. Application: Tiller.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Dominance Est Price VDom

open scoped Accelerate
open Filter Set
attribute [local instance] Run.curr

/-! ## Frequency resolution -/

/-- Indices for the dyadic pieces, radial and angular respectively. -/
abbrev Tint := (Σ _j : ℕ, ℕ)

def tones (a b : ℕ) : Finset Tint :=
  (Finset.Ico a b).sigma (fun j => Finset.range (j+1))

def bass (j : ℕ) : ℝ := 32 ^ j

def Tint.band (c : Tint) := bass c.1
def Tint.aperture (c : Tint) : ℝ := (4 ^ c.2)⁻¹
def Tint.rim (c : Tint) : Bool := c.2 != c.1

theorem bass_pos (j) : 0 < bass j := by unfold bass; positivity
theorem Tint.radial (c : Tint) : 0 < c.band := bass_pos _
theorem Tint.angular (c : Tint) : 0 < c.aperture := by unfold Tint.aperture; positivity

def blob {n : ℕ} (r : ℝ) (ξ : X n) :=
  Real.smoothTransition ((r+1)^2 - ξ ⬝ᵥ ξ)

theorem blob_on {n r} {ξ : X n} (h : len ξ ≤ r) : blob r ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [← len_sq_dot]; nlinarith [len_nonneg ξ])

theorem blob_off {n r} {ξ : X n} (p : 0 < r) (h : r + 1 ≤ len ξ) : blob r ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [← len_sq_dot]; nlinarith)

theorem blob_reg {n} (r) (ξ : X n) : CAt ⊤ (blob r) ξ :=
  Real.smoothTransition.contDiff.contDiffAt.comp ξ (by change CAt ⊤ _ _; est)

/-- Low pass at radial frequency bass j. -/
def pass (j : ℕ) (ξ : X 4) := blob 1 ((bass j)⁻¹ • ξ)

def cuff (ξ : X 4) := blob 1 ((32:ℝ)⁻¹ • ξ) - blob 1 ξ

theorem cuff_bound {ξ} (h : cuff ξ ≠ 0) : len ξ ∈ Icc 1 64 := by
  unfold cuff at h
  constructor
  · by_contra! hle
    exact h (by rw [blob_on, blob_on hle.le, sub_self]; rw [len_smul]; price)
  · by_contra! hle
    apply h
    rw [blob_off (by norm_num), blob_off (by norm_num), sub_self]
    · price
    · rw [len_smul]; price

def plume (r : Bool) (η : X 3) :=
  blob 128 η - if r then blob 128 ((4:ℝ) • η) else 0

theorem plume_bound {r η} (h : plume r η ≠ 0) :
    len η ≤ 129 ∧ (r = true → 1 ≤ len η) := by
  unfold plume at h
  constructor
  · by_contra! hle
    apply h
    rw [blob_off (by norm_num), blob_off (by norm_num)]
    · simp
    · rw [len_smul]; price
    · price
  · intro e
    by_contra! hle
    apply h
    rw [ite_eq_left e, blob_on, blob_on, sub_self]
    · rw [len_smul]; price
    · price

private theorem plume_sum (j : ℕ) (u : X 3) :
    (∑ k ∈ Finset.range (j+1),
      plume (k != j) (((4:ℝ) ^ k) • u)) = blob 128 u := by
  let f k := blob 128 (((4:ℝ) ^ k) • u)
  rw [Finset.sum_range_succ]
  have e : plume (j != j) (((4:ℝ) ^ j) • u) = f j := by simp [plume, f]
  erw [e]
  trans (∑ k ∈ Finset.range j, (f k - f (k+1))) + f j
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [plume, (Finset.mem_range.mp hk).ne, f, pow_succ', smul_smul]
  rw [Finset.sum_range_sub', sub_add_cancel]
  simp [f]

theorem flap_bound {n : X 3} (hn : n ⬝ᵥ n = 1) (ξ : X 4) :
    len (flap n ξ) ≤ 2 * len ξ := by
  have h : len n = 1 := by nlinarith [len_sq_dot n, len_nonneg n]
  refine (len_sub_le _ _).trans ?_
  have e := abs_dot_le n (X.tail ξ)
  rw [h] at e
  rw [len_smul, h]
  linarith [X.len_tail_le ξ]

def Pennon.mask (p : Pennon) (r : Bool) : ℝ := cuff p.ξ * plume r p.η

/-- Resolve a frequency in the coordinates of a tint. -/
def hoist (c : Tint) (d : Drum) (ξ : X 4) : Pennon :=
  (d, c.aperture, c.band⁻¹ • ξ, c.aperture⁻¹ • flap d.2 (c.band⁻¹ • ξ))

/-- Frequency cutoff. -/
def banner (c : Tint) (d : Drum) (ξ : X 4) := (hoist c d ξ).mask c.rim

theorem resolution {a b} (h : a ≤ b) {d : Drum} (hn : d.2 ⬝ᵥ d.2 = 1) (ξ : X 4) :
    ∑ c ∈ tones a b, banner c d ξ = pass b ξ - pass a ξ := by
  rw [tones, Finset.sum_sigma, ← Finset.sum_Ico_sub (fun j => pass j ξ) h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [banner, Pennon.mask, hoist, Tint.aperture, Tint.band, Tint.rim,
    Pennon.ξ, Pennon.η, ← Finset.mul_sum, inv_inv]
  rw [plume_sum]
  trans cuff ((bass j)⁻¹ • ξ)
  · by_cases e : cuff ((bass j)⁻¹ • ξ) = 0
    · rw [e, zero_mul]
    rw [blob_on, mul_one]
    exact (flap_bound hn _).trans (by price [(cuff_bound e).2])
  simp [cuff, pass, bass, pow_succ, smul_smul]

namespace Pennon

theorem mask_reg (r) (p : Pennon) : CAt ⊤ (fun p => p.mask r) p := by
  have f (x : X 4) : CAt ⊤ cuff x := by
    unfold cuff; est [blob_reg 1 x, blob_reg 1 ((32:ℝ)⁻¹ • x)]
  have g (x : X 3) : CAt ⊤ (plume r) x := by
    cases r
    · unfold plume; simpa using blob_reg 128 x
    · unfold plume; simp only [↓reduceIte]; est [blob_reg 128 x, blob_reg 128 ((4:ℝ) • x)]
  unfold mask ξ η
  est [f p.ξ, g p.η]

/-- On (closed) support. -/
def flying (r : Bool) : Set Pennon :=
  {p | len p.ξ ∈ Icc 1 64 ∧ len p.η ≤ 129 ∧ (r = true → 1 ≤ len p.η)}

theorem flying_closed (r) : IsClosed (flying r) := by
  have u : Continuous (fun p : Pennon => len p.ξ) :=
    continuous_len.comp continuous_snd.snd.fst
  have v : Continuous (fun p : Pennon => len p.η) :=
    continuous_len.comp continuous_snd.snd.snd
  refine (isClosed_Icc.preimage u).inter ((isClosed_le v continuous_const).inter ?_)
  change IsClosed {p : Pennon | r = true → _}
  cases r
  · simp
  · simp only [forall_const]
    exact isClosed_le continuous_const v

theorem flies {r} {p : Pennon} (h : p.mask r ≠ 0) : p ∈ flying r :=
  ⟨cuff_bound (left_ne_zero_of_mul h), plume_bound (right_ne_zero_of_mul h)⟩

theorem valid {r} {p : Pennon} (h : p ∈ flying r) (hg : p.1 ∈ face)
    (e : p.1.2 ⬝ᵥ p.η = 0) : p ∈ place r :=
  ⟨hg, len_pos.mp (zero_lt_one.trans_le h.1.1),
    fun hr => (pos hg e (len_pos.mp (zero_lt_one.trans_le (h.2.2 hr)))).ne'⟩

end Pennon

theorem hoist_orth (c : Tint) {d} (hg : d ∈ face) (ξ) :
    d.2 ⬝ᵥ (hoist c d ξ).η = 0 := by
  dsimp [hoist, Pennon.η]
  simp [flap_apply, dotProduct_smul, dotProduct_sub, hg.2]

/-! ## Normalized cancellation symbols and identity at actual frequency -/

section
variable (c : Tint) (d : Drum) (l : Fin 3)

def helmCut (ξ) (h : Mat 4) :=
  banner c d ξ * (hoist c d ξ).helm c.rim l h

def leeCut (ξ) (h : Mat 4) :=
  banner c d ξ * (hoist c d ξ).lee l h

def hawserCut (i j) (ξ) :=
  banner c d ξ * (hoist c d ξ).hawser c.rim l i j

/-- Size of the residual term: P z³ in core (bounded there), zero otherwise. -/
def glint := c.band * Pennon.small c.aperture c.rim

open Pennon

theorem gild (hd : d ∈ face) (ξ) {h : Mat 4} (hs : h.Symm) :
    banner c d ξ * (∑ k, ∑ i, ∑ j, coin d l k i j * ξ k * h i j) +
      c.aperture * ((ξ ⬝ᵥ course d) * helmCut c d l ξ h) =
    glint c * leeCut c d l ξ h +
      c.aperture * c.band⁻¹ * (∑ i, ∑ j, hawserCut c d l i j ξ * torrentSymbol d.1.inv ξ h i j) := by
  rw [coin_sum]
  unfold helmCut leeCut hawserCut glint
  simp_rw [mul_assoc (banner ..), ← Finset.mul_sum]
  by_cases e : banner c d ξ = 0
  · rw [e]; ring
  let p := hoist c d ξ
  have hp : p ∈ place c.rim := valid (flies e) hd (hoist_orth _ hd _)
  have rel : p.z • p.η = flap p.1.2 p.ξ := smul_inv_smul₀ c.angular.ne' _
  have id := scroll hp.1 rel hp.2.1 hs c.rim hp.2.2 l
  rw [Ω, V, g, show p.1 = d from rfl, show p.z = c.aperture from rfl,
    show p.ξ = c.band⁻¹ • ξ from rfl, map_smul, smul_dotProduct, torrentSymbol_smul] at id
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (c.band⁻¹ ^ 2),
    ← Finset.mul_sum] at id
  dsimp only [p] at id
  linear_combination (norm := (field_simp [c.radial.ne']; ring))
    c.band * banner c d ξ * id

end

/-! ## Hyperfinite range -/

variable [Run]

def octave : ℋ ℕ :=
  Classical.epsilon fun k => bass k ^ 5 ≤ N.val ∧ N.val < 32 ^ 5 * bass k ^ 5

private theorem octave_rule :
    Ev (bass octave ^ 5 ≤ N.val ∧ N.val < 32 ^ 5 * bass octave ^ 5) := by
  evt [N.large 1] with h
  obtain ⟨k, hk⟩ := exists_nat_pow_near h (show (1:ℝ) < 32 ^ 5 by norm_num)
  rw [pow_succ' _ k, pow_right_comm] at hk
  exact Classical.epsilon_spec (show ∃ k, bass k ^ 5 ≤ _ ∧ _ < 32 ^ 5 * bass k ^ 5 from ⟨k, hk⟩)

private theorem octave_mag : N.Mag 0.2 (bass octave) := by
  obtain ⟨h, k⟩ := Ev.and_iff.mp octave_rule
  vdom +npow [h, k, Ev.all (bass_pos octave)]

def alto : ℋ ℕ := octave * 2
def treble : ℋ ℕ := octave * 11
theorem overlap : Ev (alto ≤ treble) := Ev.all (Nat.mul_le_mul_left _ (by decide))

theorem alto_mag : N.Mag 0.4 (bass alto) := by
  have e : Ev (bass alto = bass octave ^ 2) := Ev.all (pow_mul _ _ _)
  vdom +npow [octave_mag, e]

theorem treble_mag : N.Mag 2.2 (bass treble) := by
  have e : Ev (bass treble = bass octave ^ 11) := Ev.all (pow_mul _ _ _)
  vdom +npow [octave_mag, e]

def palette : ℋ (Finset Tint) := tones alto treble

private theorem treble_bound : Bound (Nat.cast (R := ℝ) treble) := by
  have h : Ev (5 * Nat.cast treble * Real.log 32 ≤ 11 * Real.log N.val) := by
    evt [octave_rule] with h
    have e := Real.log_le_log (pow_pos (bass_pos _) _) h.1
    rw [Real.log_pow, bass, Real.log_pow] at e
    unfold treble
    push_cast at *
    linarith
  vdom [h, N.log_mag, show 0 < Real.log 32 from Real.log_pos (by norm_num),
    Ev.all (Nat.cast_nonneg (α := ℝ) treble)]

theorem palette_card : Bound (Nat.cast (R := ℝ) palette.card) := by
  have h : Ev (Nat.cast palette.card ≤ Nat.cast (R := ℝ) treble ^ 2) := by
    evt []
    norm_cast
    simp only [palette, tones, Finset.card_sigma, Finset.card_range, sq]
    trans ∑ _j ∈ Finset.Ico alto treble, treble
    · exact Finset.sum_le_sum fun j hj => (Finset.mem_Ico.mp hj).2
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  vdom +npow [h, treble_bound, Ev.all (Nat.cast_nonneg (α := ℝ) palette.card)]

/-- Raise a flag to signal which dyad we're on. Allow also radial frequency
at the treble endpoint, so we can estimate the low-pass symbol at either end. -/
class Flag where
  color : ℋ Tint
  keys : Ev (alto ≤ color.1 ∧ color.1 ≤ treble)
  nested : Ev (color.2 ≤ color.1)

abbrev raise {c : ℋ Tint} (h : Ev (c ∈ palette)) : Flag where
  color := c
  keys := by
    evt [h]; obtain ⟨l, r⟩ := Finset.mem_Ico.mp (Finset.mem_sigma.mp h).1
    exact ⟨l, r.le⟩
  nested := by
    evt [h]; exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp h).2)

open Sail.Flag

section
variable [Flag]

theorem strong : Ev (0 < color.band) := Ev.all color.radial
theorem open_aperture : Ev (0 < color.aperture) := Ev.all color.angular

theorem band_lo : N.Lo 0.4 color.band := by
  have h : Ev (bass alto ≤ color.band) := by
    evt [keys] with k; exact pow_le_pow_right₀ (by norm_num) k.1
  vdom [h, alto_mag, Ev.all (bass_pos alto)]

theorem band_hi : N.Bd 2.2 color.band := by
  have h : Ev (color.band ≤ bass treble) := by
    evt [keys] with k; exact pow_le_pow_right₀ (by norm_num) k.2
  vdom [h, treble_mag, strong]

theorem bounded_aperture : Ev (color.aperture ≤ 1) :=
  Ev.all (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

theorem wide_aperture : N.g.Dom color.aperture⁻¹ (color.band ^ (0.4:ℝ)) := by
  have h : Ev ((color.aperture⁻¹)^5 ≤ color.band ^ 2) := by
    evt [nested] with k
    rw [Tint.aperture, Tint.band, bass, inv_inv, pow_right_comm, pow_right_comm 32]
    norm_num; exact pow_le_pow_right₀ (by norm_num) k
  dominance only [h, strong, open_aperture]

theorem glint_bound : Bound (glint color) := by
  have h : Ev (|glint color| ≤ 1) := by
    evt []
    by_cases e : color.2 = color.1
    · rw [glint, Pennon.small, Tint.band, Tint.rim, Tint.aperture, bass, e]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_pos (by positivity), inv_pow, ← div_eq_mul_inv,
        div_le_one (by positivity), pow_right_comm 4]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    simp [glint, Pennon.small, Tint.rim, e]
  vdom [h]

end

/-! ## Fixing a stretch -/

section
omit [Run]
variable (n : X 3)

@[no_expose] def keel : X 3 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp (.inr ..)

/-- The transverse projection as an endomorphism. -/
def brim : X 4 →L[ℝ] X 4 := keel.comp (flap n)

theorem brim_apply (ξ : X 4) : brim n ξ = X.cons 0 (flap n ξ) := by rfl

/-- Pure stretch, factor a in the transverse plane. -/
def sheer (a : ℝ) : X 4 →L[ℝ] X 4 := ContinuousLinearMap.id ℝ _ + (a-1) • brim n

variable (a b : ℝ) (ξ ζ : X 4)

theorem sheer_apply : sheer n a ξ = ξ + (a-1) • brim n ξ := rfl

theorem sheer_one : sheer n 1 ξ = ξ := by simp [sheer_apply]

theorem brim_dot : brim n ξ ⬝ᵥ ζ = ξ ⬝ᵥ brim n ζ := by
  rw [X.dot_tail, X.dot_tail ξ]
  simp [brim_apply, flap_apply, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_comm n (X.tail ξ), mul_comm]

theorem sheer_dot : sheer n a ξ ⬝ᵥ ζ = ξ ⬝ᵥ sheer n a ζ := by
  simp [sheer_apply, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, brim_dot]

variable {n} (hn : n ⬝ᵥ n = 1)
include hn

theorem brim_twice : brim n (brim n ξ) = brim n ξ := by
  simp [brim_apply, flap_apply, dotProduct_sub, dotProduct_smul, hn]

theorem brim_sheer : brim n (sheer n a ξ) = a • brim n ξ := by
  rw [sheer_apply, map_add, map_smul, brim_twice _ hn]; module

theorem flap_sheer : flap n (sheer n a ξ) = a • flap n ξ := by
  simpa [X.tail_smul, brim_apply] using congrArg X.tail (brim_sheer a ξ hn)

theorem sheer_sheer : sheer n a (sheer n b ξ) = sheer n (a*b) ξ := by
  rw [sheer_apply, brim_sheer _ _ hn, sheer_apply, sheer_apply]
  module

def drape (p w : ℝ) (hp : p ≠ 0) (hw : w ≠ 0) : X 4 ≃L[ℝ] X 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (p⁻¹ • sheer n w⁻¹).toLinearMap
    invFun := fun ξ => p • sheer n w ξ
    left_inv := by
      intro ξ
      change p • sheer n w (p⁻¹ • sheer n w⁻¹ ξ) = _
      rw [map_smul, sheer_sheer _ _ _ hn, mul_inv_cancel₀ hw, sheer_one, smul_inv_smul₀ hp]
    right_inv := by
      intro ξ
      change p⁻¹ • sheer n w⁻¹ (p • sheer n w ξ) = _
      rw [map_smul, sheer_sheer _ _ _ hn, inv_mul_cancel₀ hw, sheer_one, inv_smul_smul₀ hp]
  }

end

variable [Ride]

def pivot : ℋ (X 3) := (Ride.z 0).2
theorem pivot_len : Ev (len pivot = 1) := Ride.shape.mono fun h => (h 0).2
theorem pivot_unit : Ev (pivot ⬝ᵥ pivot = 1) := by
  evt [pivot_len] with e; rw [← len_sq_dot, e, one_pow]

theorem pivot_safe : Safe {(0:X 3)}ᶜ pivot :=
  (Gauge.Safe.of_compact (isCompact_shell 3) pivot_len).mono fun _ => ne_zero_of_mem_shell

omit [Run] [Ride] in
theorem flap_reg (n : X 3) : CAt ⊤ flap n := by
  suffices ContDiff ℝ (⊤ : ℕ∞) flap from this.contDiffAt
  rw [contDiff_clm_apply_iff]; intro ξ
  refine contDiff_iff_contDiffAt.mpr fun n => ?_
  simp only [flap_apply]
  change CAt ⊤ _ _
  est

theorem flap_dom : N.g.Dom (flap pivot) 1 :=
  (pivot_safe.sym (fun n _ => flap_reg n)).val

theorem brim_dom : N.g.Dom (brim pivot) 1 :=
  flap_dom.clm (ContinuousLinearMap.compL ℝ (X 4) (X 3) (X 4) keel)

section
variable [Flag]

/-- Rack stretch: in frequency the inverse stretches by P longitudinally,
P z transversely, all frozen at momentum pivot. -/
def mast : ℋ (X 4 ≃L[ℝ] X 4) :=
  if h : pivot ⬝ᵥ pivot = 1 then drape h _ _ color.radial.ne' color.angular.ne'
  else .refl _ _

theorem mast_forward :
    Ev (mast.toContinuousLinearMap = color.band⁻¹ • sheer pivot color.aperture⁻¹) := by
  evt [pivot_unit] with h; rw [mast, dite_eq_left h]; rfl

theorem mast_inverse :
    Ev (mast.symm.toContinuousLinearMap = color.band • sheer pivot color.aperture) := by
  evt [pivot_unit] with h; rw [mast, dite_eq_left h]; rfl

omit [Ride] in
theorem aperture_bound : Bound color.aperture := by vdom [open_aperture, bounded_aperture]

/-- Rack corresponding to the flag. -/
@[instance_reducible] def plant : Rack where
  P := color.band
  width := color.aperture
  A := mast
  ppos := strong
  wpos := open_aperture
  plo := band_lo
  phi := band_hi
  narrow := aperture_bound
  wide := wide_aperture
  forward := by
    refine Gauge.Dom.congr ?_ (mast_forward.mono Eq.symm)
    unfold sheer
    dominance only [aperture_bound, open_aperture, brim_dom]
  inverse := by
    refine Gauge.Dom.congr ?_ (mast_inverse.mono Eq.symm)
    unfold sheer
    dominance only [aperture_bound, brim_dom]
  self_adjoint := by
    evt [mast_forward] with m
    intro ξ ζ
    change mast.toContinuousLinearMap ξ ⬝ᵥ ζ = ξ ⬝ᵥ mast.toContinuousLinearMap ζ
    simp only [m, smul_apply, smul_dotProduct, dotProduct_smul, sheer_dot]

end

attribute [local instance] plant

/-! ## Coordinate estimates -/

variable {y : ℋ W} {v : ℋ (X 4)}

theorem Beach.pdist (hy : Beach y) : N.Bd (-0.999) (y.2 - pivot) := by
  have e : Ev (‖y.2-pivot‖ ≤ ‖y - Ride.z 0‖) := Ev.all (le_max_right _ _)
  unfold Beach at hy
  vdom [e, hy]

theorem Beach.ptiny (hy : Beach y) : Tiny (y.2 - pivot) := by vdom [hy.pdist]

theorem Beach.safe (hy : Beach y) : Safe {(0:X 3)}ᶜ y.2 :=
  safe_near pivot_safe isClosed_singleton.isOpen_compl hy.ptiny

theorem Beach.arrow (hy : Beach y) : Ev (ang y.2 ∈ shell 3) :=
  hy.safe.mem.mono fun h => ang_mem h

section
variable [Cut] [Stage] [Cylinder]

def baseDrum : ℋ (W → Drum) := fun y => (base y.1, ang y.2)

theorem Beach.chart (hy : Beach y) : Safe face (baseDrum y) :=
  (hy.halo.base_warm.prod
    (Gauge.Safe.of_compact (isCompact_shell 3) hy.arrow)).mono
      fun _ h => ⟨h.1, dot_of_mem_shell h.2⟩

end

section
variable [Flag]

/-- Change in transverse projection on the scale of the width. -/
def wag : ℋ (X 3 → (X 4 →L[ℝ] X 3)) :=
  fun p => color.aperture⁻¹ • (flap (ang p) - flap pivot)

open Gauge

theorem wag_sym (hy : Beach y) :
    N.g.Sym ⊤ wag y.2 (fun _ => color.aperture⁻¹) 1 := by
  let g := fun p => flap (ang p)
  have d : COn ⊤ g {(0:X 3)}ᶜ :=
    fun _ e => CAt.chain (flap_reg _) (contDiffAt_ang e)
  have h := hy.safe.sym d
  have cheaper : N.g.Drift ⊤ g y.2 (fun _ => color.aperture⁻¹) color.aperture := by
    refine .of_pd_top h.uc fun i => ?_
    exact ((h.pd i le_top).cost (fun _ => cost_le (.inl 0))).mono
      (by dominance only [open_aperture])
  have dist : N.g.Dom (g y.2 - flap pivot) color.aperture := by
    have f := dom_sub_smooth pivot_safe (fun p e => (d p e).lower le_top) hy.ptiny
    have eq : Ev (g y.2 - g pivot = g y.2 - flap pivot) := by
      evt [pivot_len] with e; unfold g; rw [ang_of_mem e]
    refine (f.congr eq).trans ?_
    have h : N.Lo (-0.88) color.aperture := width_lo
    dominance only [hy.pdist, h]
  have s := (cheaper.sub (Drift.const (flap pivot))).sym dist
  refine ((Sym.const (.refl (a := color.aperture⁻¹))).smul s).mono ?_
  dominance only [open_aperture]

private abbrev Panel := W × X 4

private abbrev Stitch (point : ℋ Panel) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Panel → E)) :=
  N.g.Sym ⊤ f point (Sum.elim cost (fun _ => 1)) 1

private theorem n_stitch (hy : Beach y) (v : ℋ (X 4)) :
    Stitch (y, v) (fun q => ang q.1.2) := by
  have h : N.g.Sym ⊤ ang y.2 (fun _ => color.aperture⁻¹) 1 :=
    (hy.safe.sym (fun _ e => contDiffAt_ang e)).cost fun _ => cost_le (.inl 0)
  exact h.liftRight.liftLeft

private theorem v_stitch (y : ℋ W) (hv : Bound v) :
    Stitch (y, v) (fun q => q.2) := by
  have h : N.g.Sym ⊤ (fun v => v) v (fun _ => 1) 1 := Drift.id.sym (Scale.Bd.zero_iff.mp hv)
  exact h.liftRight

/-- ξ coordinate of the hoisted pennon. -/
private def arc : ℋ (X 4 → X 4) := fun v => color.band⁻¹ • mast.symm v

private theorem arc_stitch (y : ℋ W) (hv : Bound v) :
    Stitch (y, v) (fun q => arc q.2) := by
  have h := (Sym.const (a := Rack.P⁻¹) .refl).smul (stretch_sym y hv)
  exact h.mono (by dominance only [Rack.ppos])

private theorem arc_eq : Ev (∀ v, arc v = sheer pivot color.aperture v) := by
  evt [mast_inverse] with e
  intro v
  change _ • mast.symm.toContinuousLinearMap v = _
  rw [e, smul_apply, inv_smul_smul₀ color.radial.ne']

/-- η coordinate. Compare transverse projection to the one at pivot. -/
private def yaw : ℋ (Panel → X 3) :=
  fun q => color.aperture⁻¹ • flap (ang q.1.2) (arc q.2)

private theorem yaw_eq :
    Ev (∀ q, yaw q = flap pivot q.2 + wag q.1.2 (arc q.2)) := by
  evt [pivot_unit, arc_eq] with h e
  intro q
  have h0 : flap pivot q.2 = color.aperture⁻¹ • flap pivot (arc q.2) := by
    rw [e, flap_sheer _ _ h, inv_smul_smul₀ color.angular.ne']
  rw [h0, yaw, wag, smul_apply, sub_apply, smul_sub, add_sub_cancel]

private theorem yaw_stitch (hy : Beach y) (hv : Bound v) :
    Stitch (y, v) yaw := by
  have f := ((v_stitch y hv).map flap_dom).mono (t := 1) (by dominance only)
  have g : Stitch (y, v) (fun q => wag q.1.2) := (wag_sym hy).liftRight.liftLeft
  refine (f.add ((g.eval (arc_stitch y hv)).mono (by dominance only))).congr ?_
  evt [yaw_eq] with h; exact Eventually.of_forall h

private theorem stretch_reflect (hy : Beach y)
    (hξ : Bound (arc v)) (hη : Bound (yaw (y, v))) : Bound v := by
  have w := (wag_sym hy).val.eval (Scale.Bd.zero_iff.mp hξ)
  have f : Bound (flap pivot v) := by
    rw [one_mul] at w
    refine (hη.sub (Scale.Bd.zero_iff.mpr w)).congr ?_
    evt [yaw_eq] with h; rw [h]; exact add_sub_cancel_right ..
  have brim_b : Bound (brim pivot v) :=
    Scale.Bd.zero_iff.mpr ((Scale.Bd.zero_iff.mp f).clm keel)
  have e : Ev (arc v = v + (color.aperture-1) • brim pivot v) :=
    arc_eq.mono fun h => h v
  vdom [hξ, brim_b, e, aperture_bound]

/-! ## Symbol estimates -/

private theorem weave_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → ℝ) (g : ℋ (Panel → E)) {S K : Set E}
    (d : COn ⊤ u S) (c : IsClosed K) (z : ∀ p, p ∉ K → u p = 0)
    (b : ∀ {y : ℋ W} {v : ℋ (X 4)}, Beach y → Bound v → Stitch (y, v) g)
    (s : ∀ {y : ℋ W} {v : ℋ (X 4)}, Beach y → Ev (g (y, v) ∈ K) →
      Bound v ∧ Sail.Safe S (g (y, v)))
    {L : ℋ Web} (e : Ev (∀ q, stretched L q = u (g q))) : Weave L := by
  constructor
  · intro y v hy hv
    have k := b hy hv
    by_cases h : Ev (g (y, v) ∈ K)
    · exact (k.smooth d (s hy h).2).congr (e.mono fun h => Eventually.of_forall h)
    refine Sym.zero.congr ?_
    evt [e, Ev.not_iff.mpr h, k.uc 0 le_top] with e h k
    exact (k.continuousAt.eventually (c.isOpen_compl.eventually_mem h)).mono
      fun q h => (e q).trans (z _ h)
  · intro y v hy hv
    have h : Ev (g (y, v) ∉ K) := Ev.not_iff.mpr fun h => hv (s hy h).1
    evt [e, h]; exact (e _).trans (z _ h)

variable [Cut] [Stage] [Cylinder]

private def highFlag : ℋ (Panel → Pennon) :=
  fun q => hoist color (baseDrum q.1) (mast.symm q.2)

private theorem high_stitch (hy : Beach y) (hv : Bound v) :
    Stitch (y, v) highFlag := by
  have s : Stitch (y, v) (fun q => base q.1.1) :=
    (still_base hy.halo).liftLeft.liftLeft
  exact (s.prodMk (n_stitch hy v)).prodMk
    ((Sym.const (Scale.Bd.zero_iff.mp aperture_bound)).prodMk
      ((arc_stitch y hv).prodMk (yaw_stitch hy hv)))

open Pennon

omit [Cut] [Stage] [Cylinder] [Flag] [Ride] in
private theorem pack {n : ℕ} {x : ℋ (X n)} {r : ℝ} (h : Ev (len x ≤ r)) :
    Sail.Safe univ x :=
  (Safe.of_compact (isCompact_closedBall 0 r) (h.mono fun h => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_len _).trans h)).univ

private theorem high_safe {r : Bool} (hy : Beach y)
    (h : Ev (highFlag (y, v) ∈ flying r)) :
    Bound v ∧ Sail.Safe (place r) (highFlag (y, v)) := by
  have a := pack (h.mono fun g => g.1.2)
  have b := pack (h.mono fun g => g.2.1)
  refine ⟨stretch_reflect hy (Scale.Bd.zero_iff.mpr a.dom) (Scale.Bd.zero_iff.mpr b.dom), ?_⟩
  have zsafe : Sail.Safe univ color.aperture :=
    (Safe.of_compact isCompact_Icc
      (Ev.and (open_aperture.mono le_of_lt) bounded_aperture)).univ
  have s : Sail.Safe (face ×ˢ (univ ×ˢ (univ ×ˢ univ))) (highFlag (y, v)) :=
    hy.chart.prod (zsafe.prod (a.prod b))
  have c : IsClosed {p : Pennon | p.1.2 ⬝ᵥ p.η = 0} :=
    isClosed_eq (by unfold η; fun_prop) continuous_const
  exact ((s.closed (flying_closed r) h).closed c
    (hy.chart.mem.mono fun g => hoist_orth _ g _)).mono
    fun _ g => valid g.1.2 g.1.1.1 g.2

private theorem to_weave {u : Bool → Pennon → ℝ}
    (s : ∀ r, COn ⊤ (u r) (place r))
    (z : ∀ r p, p ∉ flying r → u r p = 0) :
    Weave (fun y ξ => u color.rim (hoist color (baseDrum y) ξ)) := by
  obtain ⟨r, e⟩ := Ev.exists_const color.rim
  refine weave_comp _ highFlag (s r) (flying_closed r) (z r) high_stitch high_safe ?_
  evt [e]; intro q; exact congrArg (fun r => u r (highFlag q)) e

theorem weave_banner : Weave (fun y => banner color (baseDrum y)) :=
  to_weave (u := fun r p => p.mask r) (fun _ _ _ => mask_reg _ _)
    (fun _ _ h => by_contra fun e => h (flies e))

private theorem mask_weave {u : Bool → Pennon → ℝ}
    (s : ∀ r, COn ⊤ (u r) (place r)) :
    Weave (fun y ξ => banner color (baseDrum y) ξ *
      u color.rim (hoist color (baseDrum y) ξ)) :=
  to_weave (u := fun r p => p.mask r * u r p)
    (fun r p h => (mask_reg r p).mul (s r p h))
    (fun _ _ h => by_contra fun e => h (flies (left_ne_zero_of_mul e)))

theorem weave_helmCut (l h) :
    Weave (fun y ξ => helmCut color (baseDrum y) l ξ h) :=
  mask_weave (u := fun r p => p.helm r l h) fun _ _ g => (coefficients_reg g _).1 _

theorem weave_leeCut (l h) :
    Weave (fun y ξ => leeCut color (baseDrum y) l ξ h) :=
  mask_weave (u := fun _ p => p.lee l h) fun _ _ g => (coefficients_reg g _).2.1 _

theorem weave_hawserCut (l i j) :
    Weave (fun y => hawserCut color (baseDrum y) l i j) :=
  mask_weave (u := fun r p => p.hawser r l i j) fun _ _ g => (coefficients_reg g _).2.2 _ _

end

theorem weave_pass [Flag] (h : Ev (color.2 = 0)) :
    Weave (fun _ => pass color.1) := by
  refine weave_comp (blob 1) (fun q => q.2) (S := univ) (fun _ _ => blob_reg _ _)
    (K := {v | len v ≤ 1+1}) (isClosed_le continuous_len continuous_const)
    (fun _ k => blob_off zero_lt_one (not_le.mp k).le) (fun _ => v_stitch _)
    (fun _ k => ⟨Scale.Bd.zero_iff.mpr (pack k).dom, pack k⟩) ?_
  evt [arc_eq, h] with e h
  intro q
  change blob 1 (arc q.2) = _
  rw [e]; simp [Tint.aperture, h, sheer_one]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
