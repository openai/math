module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Plane
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale

/-!
# Sail assemblies for single or double seam depths

Single-depth: universally computes the literal seam at the scaled depth.
Double-depth: contains literal seam, equal under rectangle pairing laws.
This is what lets us combine two depths as one shape with vector stamps,
needed for guard inclusion at pulses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad
open scoped NNReal

/-- An array of sails (unary triangles), linearly reparametrized. -/
structure Rig (P S : Type) where
  Tag : Type
  a : Tag → P
  b : Tag → P
  height : Tag → S → ℝ

variable {D P L : Type} [CompleteLattice L]
variable [AddCommGroup P] [Module ℝ P]

section
variable {S : Type} [Zero S] [Max S]

def Rig.level (R : Rig P S) (W : Cost P → L) (x y : ℕ) (p : Cost P) (s : S) : L :=
  W p ⊓ ⨅ i, sail W x y p (R.a i) (R.b i) (R.height i (s ⊔ 0))

variable {R : Rig P S} {W : Cost P → L} {x y : ℕ} {p : Cost P} {s : S}

theorem Rig.le : R.level W x y p s ≤ W p := inf_le_left

theorem Rig.le_sail (i : R.Tag) :
    R.level W x y p s ≤ sail W x y p (R.a i) (R.b i) (R.height i (s ⊔ 0)) :=
  inf_le_right.trans (iInf_le _ i)

end

variable (Pair : D → P → P → Prop)

def single (d : D) : Rig P ℝ where
  Tag := {ab : P × P // Pair d ab.1 ab.2}
  a i := i.val.1
  b i := i.val.2
  height _ s := s

variable [Lattice P]

structure Two (d e : D) where
  a : P
  b : P
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  l : ℝ≥0
  r : ℝ≥0
  left : Pair d (l • a) (l • b)
  right : Pair e (r • a) (r • b)

def both (d e : D) : Rig P (ℝ × ℝ) where
  Tag := Two Pair d e
  a := Two.a
  b := Two.b
  height i v := v.1 * i.l + v.2 * i.r

variable [AddCommMonoid D] [Module ℝ≥0 D]
variable {c : Catalog D P} {Pair} {d e : D}
variable {W : Cost P → L} {x y : ℕ} {p : Cost P}

theorem Pairing.single_level (h : c.Pairing Pair) (hc : c.Triangular) (hd : c.Good d)
    (W : Cost P → L) (x y : ℕ) (p : Cost P) (s : ℝ) :
    (single Pair d).level W x y p s = c.seam W x y (s.toNNReal • d) p := by
  have hg := hc.scale hd s.toNNReal
  refine le_antisymm ((h.le_seam_iff hg).mpr ⟨Rig.le,?_⟩) ?_
  · intro a b hp
    rcases s.toNNReal.coe_nonneg.eq_or_lt with h0|hs
    · have hs : s.toNNReal = 0 := by exact_mod_cast h0.symm
      rw [hs, zero_smul] at hp
      rcases h.at_zero hp with rfl|rfl
      · exact pass_left Rig.le _
      · exact pass_right Rig.le _
    have ht := NNReal.coe_pos.mp hs
    let i : (single Pair d).Tag := ⟨(_, _), h.unscale ht hg hp⟩
    rw [← smul_inv_smul₀ ht.ne' a, ← smul_inv_smul₀ ht.ne' b]
    apply (le_sail_iff Rig.le).mp
    rw [Real.coe_toNNReal']
    exact Rig.le_sail i
  · simp only [Rig.level, single]
    refine le_inf (c.seam_le ..) (le_iInf fun i => ?_)
    rw [← Real.coe_toNNReal']
    exact h.seam_le_sail hg (h.scale hd i.2 s.toNNReal)

theorem Pairing.seam_le_both (h : c.Pairing Pair) (hc : c.Triangular)
    (hd : c.Good d) (he : c.Good e) (s t : ℝ≥0) :
    c.seam W x y (s • d + t • e) p ≤ (both Pair d e).level W x y p (s,t) := by
  have hg := hc.add (hc.scale hd s) (hc.scale he t)
  simp only [Rig.level, both]
  refine le_inf (c.seam_le ..) (le_iInf fun (i : Two Pair d e) => ?_)
  rw [sup_eq_left.mpr (show 0 ≤ ((s:ℝ),(t:ℝ)) from ⟨s.coe_nonneg,t.coe_nonneg⟩)]
  simp only
  rw [← NNReal.coe_mul, ← NNReal.coe_mul, ← NNReal.coe_add]
  refine h.seam_le_sail hg (h.add (s := s*i.l) (t := t*i.r) (hc.scale hd _) (hc.scale he _)
    i.a0 i.b0 ?_ ?_)
  · rw [mul_smul,mul_smul]
    exact h.scale hd i.left _
  · rw [mul_smul,mul_smul]
    exact h.scale he i.right _

omit [AddCommMonoid D] [Module ℝ≥0 D] in
theorem both_le_sail (i : Two Pair d e) (s t : ℝ≥0) :
    (both Pair d e).level W x y p (s,t) ≤ sail W x y p i.a i.b ((s*i.l + t*i.r : ℝ≥0) : ℝ) := by
  have h := (both Pair d e).le_sail (W := W) (x := x) (y := y) (p := p) (s := (s,t)) i
  rw [sup_eq_left.mpr (show 0 ≤ ((s:ℝ),(t:ℝ)) from ⟨s.coe_nonneg,t.coe_nonneg⟩)] at h
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
  exact h

private theorem pass_split (h : c.Pairing Pair) (hc : c.Triangular)
    (hd : c.Good d) (he : c.Good e)
    {s t r v : ℝ≥0} {a b : P} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : r+v = 1)
    (h₁ : Pair (s • d) (r • a) (r • b)) (h₂ : Pair (t • e) (v • a) (v • b)) :
    Pass W x y p ((both Pair d e).level W x y p (s,t)) a b := by
  rcases eq_or_ne a 0 with rfl|ha'
  · exact pass_left Rig.le _
  rcases eq_or_ne b 0 with rfl|hb'
  · exact pass_right Rig.le _
  obtain ⟨l,rfl,hl⟩ := h.descend hd (hc.scale hd s) ha' hb' h₁
  obtain ⟨r,rfl,hr⟩ := h.descend he (hc.scale he t) ha' hb' h₂
  rw [← one_smul ℝ≥0 a, ← one_smul ℝ≥0 b, ← hv]
  exact (le_sail_iff Rig.le).mp (both_le_sail ⟨_,_,ha,hb,l,r,hl,hr⟩ s t)

/-- Pair-fusion requirement for reconstruction. -/
def Welded (w : P →ₗ[ℝ] ℝ) (W : Cost P → L) (x y : ℕ) (p : Cost P) (Z : L) : Prop :=
  PairFusion w (fun a b => Z ≤ W (p - poi x a) ⊔ W (p - poi y b))

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

/-- On rectangles the double-depth assembly recovers the seam cut. -/
theorem Pairing.both_level (h : c.Pairing Pair) (hc : c.Triangular)
    (hd : c.Good d) (he : c.Good e)
    {w : P →ₗ[ℝ] ℝ} (hw : c.width = w) {s t : ℝ≥0}
    (hf : Welded w W x y p ((both Pair d e).level W x y p (s,t))) :
    (both Pair d e).level W x y p (s,t) = c.seam W x y (s • d + t • e) p := by
  refine le_antisymm ?_ (h.seam_le_both hc hd he s t)
  rw [h.le_seam_iff (hc.add (hc.scale hd s) (hc.scale he t))]
  refine ⟨Rig.le, fun a b hab i j hij => ?_⟩
  have hi : (i:ℝ) ≤ 1 := by
    exact_mod_cast (show i ≤ 1 from (le_add_of_nonneg_right zero_le).trans hij.le)
  have hj : (j:ℝ) ≤ 1 := by
    exact_mod_cast (show j ≤ 1 from (le_add_of_nonneg_left zero_le).trans hij.le)
  have fusion := PairFusion.scale hf i.coe_nonneg hi j.coe_nonneg hj
  rw [← hw] at fusion
  exact h.decompose (hc.scale hd s) (hc.scale he t) fusion
    (fun _ _ ha hb _ _ hv h₁ h₂ => pass_split h hc hd he ha hb hv h₁ h₂ i j hij) a b hab

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
