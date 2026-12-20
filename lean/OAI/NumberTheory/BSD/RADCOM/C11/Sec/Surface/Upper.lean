module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Net
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Crossing
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Balance
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Step

/-!
# Surface count: finite upper bound

To bound a vertical slice, pass horizontally and divide out the previous
zeros. At a given height, the horizontal restrictions after division
face random tests (translated). If their evaluations nearly land in Y,
charge for imposing through Y on the slice by the expected gap on
finitely many heights plus a vertical loss. On the slice now through Y,
charge at graph crossings and divide.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR

variable {I J Λ : Type} [Fintype I] [Fintype J]
  {C : Sheet} [C.Linear KB] {V : C.Ob}
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)
  [C.Length] [C.Complete]
  (F : J → C.Cut) (b : J → Γ)
  [Fintype Λ] [C.Reg] [CodeFacts]

open Rand Filter OAI.NumberTheory.RankCircuits.Mean

private lemma along_row (i : ℕ) (z : Γ)
    (h : ∀ j, p.atGraph b j z ∉ previous i) :
    (p.vertical g A i).valAt (p.slice g A F b i) z ≤
      g.seen A p.x F (p.row z - Twist.divisor (previous i)) (fun j ↦ p.atGraph b j z) (axis i) := by
  obtain ⟨f,hf⟩ := p.restrict_row g A z
  let X := p.remainder g A F b i
  have hz : f.arr.map X ≤ (g.sec A p.x (p.row z)).via (previous i) ⊥ :=
    (via_iff (by wt)).mpr fun s hs ↦ (hf X s).trans_le (p.remainder_zero g A F b hs z).le
  obtain ⟨U,hu,-,off⟩ := g.step_divide A p.x ((p.row z).divisor_step _) hz
  rw [slice_at]
  refine ((hf X (axis i)).symm.trans (off _ (axis_notMem i)).symm).trans_le ?_
  exact valAt_mono _ ((le_tests_iff ..).mpr ⟨hu,fun j ↦
    ((off _ (h j)).trans (hf X _)).trans_le (p.remainder_at ..)⟩) _

private lemma mean_val_le (i : ℕ) (Y : C.Cut) (ε : ℝ)
    (h : ∀ H : Twist, H.deg = p.k + Fintype.card J - i →
      𝖤 (fun b ↦ gap (g.seen A p.x F H b (axis i)) Y) ≤ ε)
    (z : Γ) :
    𝖤 (fun b ↦ gap ((p.vertical g A i).valAt (p.slice g A F b i) z) Y) ≤ ε := by
  refine le_trans ?_ (h (p.row z - Twist.divisor (previous i)) (by simp [deg_row]))
  rw [← avg_translate (f := fun b ↦ gap (g.seen _ _ _ _ b _) _) (fun j ↦ p.r j • z)]
  exact avg_mono (bdd_gap fun _ ↦ valAt_le_full ..) (bdd_gap fun _ ↦ Grid.seen_le_full ..)
    ((p.sure_avoid z (previous i)).mono fun b hb ↦ gap_mono_left (p.along_row g A F b i z hb) _)

theorem upper (i : ℕ) (Y : C.Cut) (ε R : ℝ)
    (h : ∀ H : Twist, H.deg = p.k + Fintype.card J - i →
      𝖤 (fun b ↦ gap (g.seen A p.x F H b (axis i)) Y) ≤ ε)
    (hR : ∀ G : Twist, G.deg = p.k → len ((g.sec A p.y G).through Y) ≤ R)
    (T : Finset Γ) :
    𝖤 (fun b ↦ len (p.slice g A F b i)) ≤
      R + (∑ j, (p.r j : ℝ)^2 * len (Y ⊓ F j)) +
        (T.card * ε + (p.vertical g A i).loss T Y V.full) := by
  let S := p.vertical g A i
  let c := ∑ j, (p.r j : ℝ)^2 * len (Y ⊓ F j)
  let f b z := gap (S.valAt (p.slice g A F b i) z) Y
  refine le_trans (b := 𝖤 (fun b ↦ R + c + ((∑ z ∈ T, f b z) + S.loss T Y V.full))) ?_ ?_
  swap
  · rw [law.add, law.const, law.add, law.const, law.sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact add_le_add le_rfl (add_le_add
      (Finset.sum_le_sum fun z _ ↦ p.mean_val_le g A F i Y ε h z) le_rfl)
  refine avg_mono (bdd_len fun _ ↦ slice_le ..) ((Bounded.const _).add
    ((Bounded.sum fun _ _ ↦ bdd_gap fun _ ↦ valAt_le_full ..).add (.const _))) ?_
  filter_upwards [p.sure_cross_column (axis i)] with b hx
  let X := p.slice g A F b i
  have hX : X ≤ S.obj.full := p.slice_le ..
  calc
    _ = len (X ⊓ S.through Y) + gap X (S.through Y) :=
      (add_sub_cancel ..).symm
    _ ≤ _ := by
      apply add_le_add
      · obtain ⟨G,d,hG⟩ := hx.cost Finset.univ (fun j ↦ Y ⊓ F j)
          (show X ⊓ S.through Y ≤ S.through Y from inf_le_right)
          (fun j _ z e ↦ le_inf
            ((S.valAt_mono inf_le_right z).trans (S.valAt_through_le Y z))
            ((S.valAt_mono inf_le_left z).trans (p.slice_cross g A F b i j z e)))
        simp only [deg_column, add_sub_cancel_right] at d
        simp only [Int.cast_pow] at hG
        exact hG.trans (add_le_add (hR G d) le_rfl)
      · exact (S.cost_through_le_via_add_loss T
          (by rwa [through_full])).trans (add_le_add (S.via_cost_le T hX Y) le_rfl)

end OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
