module

public import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor
/-!
# Depth on cuts

`lower t p` is the depth-t subobject of p, regarded as a subobject
of the original ambient. `burrow` is analogous for the bottom t.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Depths
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] {X Y : C}

def lower (s : ℝ) (p : Sb X) := p.incl.push (D s p.obj)

def burrow (t : ℝ) (p : Sb X) := p ⊓ K t X

lemma lower_range (s : ℝ) (f : Mor X Y) :
    lower s f.range = f.push (D s X) := by
  rw [lower, ← push_D s f.factor_epic, ← Mor.seq_push, Mor.factor_incl]

lemma lower_push (s : ℝ) (f : Mor X Y) (p : Sb X) :
    lower s (f.push p) = f.push (lower s p) := by
  have e : f.push p = (p.incl ≫ₐ f).range := by rw [Mor.range_seq, Sb.range_incl]
  rw [e, lower_range, Mor.seq_push]
  rfl

lemma burrow_eq (t : ℝ) (p : Sb X) :
    burrow t p = p.incl.push (K t p.obj) := by
  rw [burrow, ← pull_K t p.incl_monic, Mor.push_pull, Sb.range_incl, inf_comm]

lemma push_burrow_le (t : ℝ) (f : Mor X Y) (p : Sb X) :
    f.push (burrow t p) ≤ burrow t (f.push p) :=
  le_inf (f.push_mono inf_le_left)
    (f.push_le_iff.mpr (inf_le_right.trans (le_pull_K t f)))

variable (ℓ : Length C ℝ)

lemma sb_burrow [ℓ.Balanced] (t : ℝ) (p : Sb X) :
    ℓ.sb (burrow t p) = ℓ.h p.obj t := by
  rw [burrow_eq, ℓ.sb_push_monic p.incl_monic, ℓ.sb_K]

variable [ℓ.DepthBounded]

lemma push_profile {f : Mor X Y} (hf : f.Monic) (p : Sb X) (t : ℝ) :
    ℓ.profile (f.push p).obj t = ℓ.profile p.obj t := by
  let a := p.incl ≫ₐ f
  have he : f.push p = a.range := by unfold a; rw [Mor.range_seq, Sb.range_incl]
  have hm : (a.factor ≫ₐ a.range.incl).Monic := by
    rw [Mor.factor_incl]; exact p.incl_monic.seq hf
  rw [he]
  exact (ℓ.profile_iso (hm.of_seq.isIso a.factor_epic).iso t).symm

lemma profile_lower {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (p : Sb X) :
    ℓ.profile (lower s p).obj t = ℓ.profile p.obj (s + t) := by
  rw [lower, push_profile ℓ p.incl_monic, ℓ.profile_D _ hs ht]

end OAI.NumberTheory.Langlands.Depths
