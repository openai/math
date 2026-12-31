module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.MeshLength
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rescaling sharpness and mesh approximation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal

section

variable {D P L : Type*} [AddCommMonoid D] [SMul ℝ≥0 D]
variable [AddCommGroup P] [Lattice P] [Module ℝ P] [PosSMulMono ℝ P]
variable [Lattice L]
variable {c : Catalog D P} {W : (Bool → P) → L} {Z : D → (Bool → P) → L}
variable {len : L → ℝ} {f : ℝ}

private theorem scale_upper (a b μ ν s f : ℝ) (hs : 0 ≤ s) :
    max (s*a-s*μ) 0 * max (s*b-s*ν) 0 * f =
      max (a-μ) 0 * max (b-ν) 0 * (s^2 * f) := by
  rw [← mul_sub, ← mul_sub]
  nth_rw 1 [← mul_zero s]
  nth_rw 2 [← mul_zero s]
  rw [← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs]
  ring

private theorem scale_euler (a b μ ν E s f : ℝ) :
    ((s*a-s*μ)*(s*b-s*ν) - s^2*E)*f =
      ((a-μ)*(b-ν) - E) * (s^2 * f) := by ring

theorem Triangular.sharp_scale (hc : c.Triangular) (h : c.Sharp W Z len f)
    {w : P →ₗ[ℝ] ℝ} (hw : c.width = w)
    (s : ℝ≥0) (hs : 0 < s) :
    c.Sharp (fun p => W ((s:ℝ) • p))
      (fun d p => Z (s • d) ((s:ℝ) • p)) len ((s:ℝ)^2 * f) := by
  have ws (p : Bool → P) (i) : c.width (((s:ℝ) • p) i) = s * c.width (p i) := by
    rw [Pi.smul_apply, hw, map_smul, smul_eq_mul]
  have ls {p : Bool → P} {i r} (hl : r < c.width (p i)) :
      s * r < c.width (((s:ℝ) • p) i) := by
    rw [ws]
    exact mul_lt_mul_of_pos_left hl (NNReal.coe_pos.mpr hs)
  constructor
  · intro _ _ _ hd hle
    exact h.pull (hc.scale hd _) (fun i => smul_le_smul_of_nonneg_left (hle i) s.coe_nonneg)
  · intro _ _ _ _ _ _ hd hr hx hy
    have := h.lower (hc.scale hd _) (hc.rate s hs hd hr) (ls hx) (ls hy)
    rwa [ws, ws, scale_euler] at this
  · intro _ _ _ _ _ p hd hr
    have := h.upper (p := (s:ℝ) • p) (hc.scale hd _) (hc.rate s hs hd hr)
    rwa [ws, ws, scale_upper _ _ _ _ _ _ s.coe_nonneg] at this
  · intro _ _ _ _ _ _ hd hr hx hy
    have := h.high (hc.scale hd _) (hc.rate s hs hd hr) (ls hx) (ls hy)
    rwa [ws, ws, scale_euler] at this
  · intro A B C _ _ hg ha hb hd hx hy
    rw [smul_sub, smul_sub, smul_sub]
    exact h.guard (hc.guard s hs ha hb hd hg) (hc.scale ha _) (hc.scale hb _) (hc.scale hd _)
      (ls hx) (ls hy)

end

section

variable {D P : Type*} [AddCommGroup P] [Lattice P]
variable {R : Type} [CommRing R] {E : Point} [Module E.R R]
variable {A : Spectrum R} {I : Band}
variable {c : Catalog D P} {f : ℝ}
variable {W : (Bool → P) → AddSubgroup R}
variable {Z : D → (Bool → P) → AddSubgroup R}

theorem sharp_of_tracks (hi : I.Pos) (n : ℕ)
    (W' : Band → (Bool → P) → AddSubgroup R)
    (Z' : Band → D → (Bool → P) → AddSubgroup R)
    (hw : ∀ p, A.Tracks E I (W p) (fun J => W' J p))
    (hz : ∀ {d}, c.Good d → ∀ p, A.Tracks E I (Z d p) (fun J => Z' J d p))
    (h : ∀ J ≤ I, c.Sharp (W' J) (Z' J) E.dime (f * J.weight n)) :
    c.Sharp W Z E.dime (f * I.mass 0) where
  pull hd hle := ((hw _).inf (hz hd _)).eq (hz hd _) (fun J hj => (h J hj).pull hd hle)
  lower hd hr hx hy := by
    rw [← mul_assoc]
    refine (hz hd _).dime_ge hi n _ (fun J hj => ?_)
    rw [mul_assoc]
    exact (h J hj).lower hd hr hx hy
  upper hd hr := by
    rw [← mul_assoc]
    refine (hz hd _).dime_le hi n _ (fun J hj => ?_)
    rw [mul_assoc]
    exact (h J hj).upper hd hr
  high hd hr hx hy := by
    rw [← mul_assoc]
    refine (hz hd _).dime_eq hi n _ (fun J hj => ?_)
    rw [mul_assoc]
    exact (h J hj).high hd hr hx hy
  guard g ha hb hc hx hy := (hz hc _).le ((hz ha _).sup (hz hb _)) (fun J hj =>
    (h J hj).guard g ha hb hc hx hy)
end

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
