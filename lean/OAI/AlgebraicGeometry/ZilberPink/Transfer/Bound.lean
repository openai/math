module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Extend
public import OAI.AlgebraicGeometry.ZilberPink.Conclusions
import OAI.AlgebraicGeometry.ZilberPink.Transfer.ComplexFamily

/-!
# Recursive bound from correspondences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)
open OAI.NumberTheory.Transcendence.Analytic _root_.AlgebraicGeometry.PSpace

variable {S : Type} [Var S] {special : Set S → Prop}
variable {n : ℕ} {j : S → CP (Fin n)}

open Family

variable [DegreeEstimates]

private lemma AffineCorrespondence.bound (b : AffineCorrespondence special j) (hj : Imm j) (hb : b.T.Bounded) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ (d : ℕ) (Y : Set S), ZI Y → ZLC Y → projDegree (j '' Y) ≤ d →
        WeightBound (fun Z => projDegree (j '' Z))
          (fun Z => ZI Z ∧ b.Lifts Y Z) (g d) := by
  obtain ⟨f,hf,h⟩ := complex_bound b.T (FI.of (Fin n)) b.spec hb
  obtain ⟨c,hc⟩ := Cut.exists_of_zc (zc_zcl (s := b.Q))
  refine ⟨fun d => f (c+d),hf.comp (c_add (.const _) .id),?_⟩
  intro d Y hi hy hd
  have cut : Cut (b.envelope Y) (c+d) :=
    (hc.mono (by omega)).inter (((b.slice_cut hj hi).mono (by omega)).pull Sum.inr)
  apply (h _ _ cut b.envelope_sub).image
    (fun V => zcl (b.f '' (V ∩ (b.Q ∩ b.f ⁻¹' Y))) ∩ Y)
  rintro _ ⟨hz,W,hw,rfl,-⟩
  refine ⟨zcl W,b.extend hj hy hw,by rw [hw.closed],
    b.degree_le hj hz hw.irr (hw.subset.trans inter_subset_left)
      (zcl_rel (image_subset_iff.mpr (hw.subset.trans inter_subset_right))).symm⟩

theorem Transfer.recursiveBound {P : Bridge special → Prop}
    (h : Transfer special P) (hj : Imm j) (hb : ∀ b, P b → b.T.Bounded) :
    RecursiveBound special j := by
  have hat : AffineTransfer special j (fun b => b.T.Bounded) :=
    h.affine hj (fun b p _ => hb b p)
  obtain ⟨L,hL,hl⟩ := hat
  choose g hg k using fun b : L => b.val.bound hj (hL _ b.property)
  refine ⟨(fun d => ∑ b, g b d),c_sum _ (fun b _ => hg b),?_⟩
  intro d Y hi hy hd
  apply WeightBound.exists_finset _ (fun Z hz => DegreeEstimates.proj_pos (hz.irr.image hj.morph))
  apply (WeightBound.finset (le_refl (∑ b, g b d))).cover
    (fun b Z => ZI Z ∧ b.val.Lifts Y Z) _ (fun b _ => k b d Y hi hy hd)
  intro Z hz
  obtain ⟨b,hb,w⟩ := hl Y Z hy hz
  exact ⟨⟨b,hb⟩,Finset.mem_univ _,hz.irr,w⟩
