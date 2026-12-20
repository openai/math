module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.Rel.Pic
public import Mathlib.Basic.Real.Basic

/-!
# Degrees on lines

An additive degree on isomorphism classes, nonnegative on generated lines.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.Line

variable {X : Space}

structure IsDegree (d : Line X → ℝ) : Prop where
  add (L M : Line X) : d (L + M) = d L + d M
  iso {L M : Line X} : L.Iso M → d L = d M
  nonneg {L : Line X} : L.Generated → 0 ≤ d L

namespace IsDegree

variable {d : Line X → ℝ} (h : IsDegree d)
include h

theorem zero : d 0 = 0 := by simpa using (h.add 0 0).symm

def hom (h : IsDegree d) : Line X →+ ℝ :=
  ⟨⟨d, h.zero⟩, h.add⟩

@[simp] theorem hom_apply (L : Line X) : h.hom L = d L := rfl

def pic (h : IsDegree d) : Pic X →+ ℝ := Pic.lift h.hom (fun e => h.iso e)

@[simp] theorem pic_cl (L : Line X) : h.pic (Pic.cl L) = d L := rfl

theorem neg (L : Line X) : d (-L) = -d L := map_neg h.hom L

theorem sub (L M : Line X) : d (L - M) = d L - d M := map_sub h.hom L M

theorem nsmul (n : ℕ) (L : Line X) : d (n • L) = n • d L := map_nsmul h.hom _ _

theorem zsmul (n : ℤ) (L : Line X) : d (n • L) = n • d L := map_zsmul h.hom _ _

theorem sum {ι : Type*} (s : Finset ι) (L : ι → Line X) :
    d (∑ i ∈ s, L i) = ∑ i ∈ s, d (L i) := map_sum h.hom L s

theorem div {c : ℝ} (hc : 0 ≤ c) : IsDegree (fun L => d L / c) where
  add _ _ := by rw [h.add, add_div]
  iso e := by rw [h.iso e]
  nonneg hg := div_nonneg (h.nonneg hg) hc

end BSD.AG.Line.IsDegree
