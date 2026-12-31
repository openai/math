module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tri

/-!
# Normalized triangle checks

A pair at depth d gives a triangle in the seam representation;
the pair may be rescaled to triangle depth other than 1. Conversely
tests at that pair can be checked using the triangle.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad
open scoped NNReal

variable {D P L : Type} [CompleteLattice L]
variable [AddCommGroup P] [Module ℝ P]
variable {c : Catalog D P} {W : Cost P → L}
variable {x y : ℕ} {p : Cost P} {a b : P}

/-- Pair of axis decrements, as a triangular constraint. -/
def sail (W : Cost P → L) (x y : ℕ) (p : Cost P) (a b : P) (t : ℝ) : L :=
  tri (fun r => W (p - r⁺ • poi x a)) (fun r => W (p - r⁺ • poi y b)) t

/-- Passing split tests for a given pair. -/
def Pass (W : Cost P → L) (x y : ℕ) (p : Cost P) (Z : L) (a b : P) : Prop :=
  ∀ i j : ℝ≥0, i+j < 1 →
    Z ≤ W (p - poi x (i • a)) ⊔ W (p - poi y (j • b))

variable {Z : L}

theorem pass_left (hz : Z ≤ W p) (b : P) : Pass W x y p Z 0 b := by
  intro i j _
  rw [smul_zero, map_zero, sub_zero]
  exact hz.trans le_sup_left

theorem pass_right (hz : Z ≤ W p) (a : P) : Pass W x y p Z a 0 := by
  intro i j _
  rw [smul_zero, map_zero, sub_zero]
  exact hz.trans le_sup_right

/-- Normalizing a triangle. -/
theorem le_sail_iff {t : ℝ≥0} (hz : Z ≤ W p) :
    Z ≤ sail W x y p a b t ↔ Pass W x y p Z (t • a) (t • b) := by
  constructor
  · intro h i j hij
    rcases (show 0 ≤ t from zero_le).eq_or_lt with ht | ht
    · rw [← ht, zero_smul]
      exact pass_left hz _ i j hij
    have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
    have hi := mul_nonneg i.coe_nonneg ht'.le
    have hj := mul_nonneg j.coe_nonneg ht'.le
    have hij' : (i:ℝ) * t + j * t < t := by
      rw [← add_mul]
      exact mul_lt_of_lt_one_left ht' (by exact_mod_cast hij)
    have hs := h.trans (tri_le_split hi hj hij')
    rw [posPart_of_nonneg hi, posPart_of_nonneg hj, ← map_smul, ← map_smul,
      mul_smul, mul_smul] at hs
    exact hs
  · intro h
    refine le_tri (by simpa) (by simpa) (fun i j hi hj hij => ?_)
    have ht := (add_nonneg hi hj).trans_lt hij
    let r : ℝ≥0 := ⟨i/t, div_nonneg hi ht.le⟩
    let s : ℝ≥0 := ⟨j/t, div_nonneg hj ht.le⟩
    have hrs : r+s < 1 := by
      change i/(t:ℝ) + j/t < 1
      rw [← add_div, div_lt_one ht]
      exact hij
    have g := h r s hrs
    change Z ≤ W (p - poi x ((i/(t:ℝ)) • ((t:ℝ) • a))) ⊔
      W (p - poi y ((j/(t:ℝ)) • ((t:ℝ) • b))) at g
    rw [posPart_of_nonneg hi, posPart_of_nonneg hj]
    simpa only [smul_smul, div_mul_cancel₀ _ ht.ne', map_smul] using g

variable [Lattice P] [AddCommMonoid D] [Module ℝ≥0 D]
variable {Pair : D → P → P → Prop} {d : D}

theorem Pairing.le_seam_iff (h : c.Pairing Pair) (hd : c.Good d) :
    Z ≤ c.seam W x y d p ↔
      Z ≤ W p ∧ ∀ a b, Pair d a b → Pass W x y p Z a b := by
  rw [le_seam]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · exact fun g a b hp i j hij => g _ _ ((h.test hd _ _).mpr ⟨a,b,i,j,hp,hij,rfl,rfl⟩)
  · intro g r s ht
    obtain ⟨a,b,i,j,hp,hij,rfl,rfl⟩ := (h.test hd _ _).mp ht
    exact g a b hp i j hij

theorem Pairing.seam_le_sail (h : c.Pairing Pair) (hd : c.Good d)
    {s : ℝ≥0} (hp : Pair d (s • a) (s • b)) :
    c.seam W x y d p ≤ sail W x y p a b s :=
  (le_sail_iff (c.seam_le ..)).mpr (((h.le_seam_iff hd).mp le_rfl).2 _ _ hp)

theorem Triangular.seam_zero (h : c.Triangular) (W : Cost P → L) (x y : ℕ) (p : Cost P) :
    c.seam W x y 0 p = W p := by
  obtain ⟨_,hq⟩ := h.pairs
  refine le_antisymm (c.seam_le ..) ((hq.le_seam_iff h.zero).mpr
    ⟨le_rfl,fun a b hab => ?_⟩)
  rcases hq.at_zero hab with rfl|rfl
  · exact pass_left le_rfl _
  · exact pass_right le_rfl _

variable {e : D}

theorem Triangular.test_add (h : c.Triangular) (hd : c.Good d) (he : c.Good e)
    {a b : P} (ht : c.Test d a b) :
    c.Test (d+e) a b := by
  obtain ⟨_,hq⟩ := h.pairs
  obtain ⟨x,y,i,j,hp,hij,rfl,rfl⟩ := (hq.test hd _ _).mp ht
  refine (hq.test (h.add hd he) _ _).mpr ⟨x,y,i,j,?_,hij,rfl,rfl⟩
  obtain ⟨hx,hy⟩ := hq.nn hd hp
  simpa only [add_zero, one_smul] using hq.add (s := 1) (t := 0) hd he hx hy
    (by simpa only [one_smul]) (by simpa only [zero_smul] using hq.trivial he)

theorem Triangular.seam_add_le (h : c.Triangular) (hd : c.Good d) (he : c.Good e) :
    c.seam W x y (d+e) p ≤ c.seam W x y d p :=
  (c.le_seam W).mpr ⟨c.seam_le .., fun _ _ ht => c.seam_le_test W (h.test_add hd he ht)⟩

/-- Undo one scalar in a paired direction. -/
theorem Pairing.unscale (h : c.Pairing Pair) {t : ℝ≥0} (ht : 0 < t)
    (hg : c.Good (t • d)) (hp : Pair (t • d) a b) :
    Pair d (t⁻¹ • a) (t⁻¹ • b) := by
  simpa only [inv_smul_smul₀ ht.ne'] using h.scale hg hp t⁻¹

/-- Undo scaling unless one of the inputs is zero. -/
theorem Pairing.descend (h : c.Pairing Pair) {s t : ℝ≥0}
    (hd : c.Good d) (hg : c.Good (t • d))
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : Pair (t • d) (s • a) (s • b)) :
    ∃ u : ℝ≥0, s = t * u ∧ Pair d (u • a) (u • b) := by
  rcases (show 0 ≤ t from zero_le).eq_or_lt with ht|ht
  · rw [← ht, zero_smul] at hp
    refine ⟨0, ?_, by simpa only [zero_smul] using h.trivial hd⟩
    rw [mul_zero]; by_contra hs
    rcases h.at_zero hp with ha'|hb'
    · apply ha; rw [← inv_smul_smul₀ hs a, ha', smul_zero]
    · apply hb; rw [← inv_smul_smul₀ hs b, hb', smul_zero]
  · refine ⟨t⁻¹ * s, (mul_inv_cancel_left₀ ht.ne' _).symm, ?_⟩
    rw [mul_smul, mul_smul]
    exact h.unscale ht hg hp

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
