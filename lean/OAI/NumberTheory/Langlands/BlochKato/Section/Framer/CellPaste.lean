module

public import OAI.NumberTheory.Langlands.BlochKato.TurnBill
import OAI.NumberTheory.Langlands.BlochKato.Section.FrameLocal

/-!
# Frame shifting a paste
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Framer

variable [F.Sound] [BasicAPI] {ι κ : Type} [Fintype ι] [Fintype κ] (R : Framer F κ)
variable {d : ι → B.D} {x : ι → F.Model} {z : F.Model}
variable (t : Split Finset.univ d) (p : Paste F.free Finset.univ d x z)
variable (sx : ∀ i, R.Splits (x i))
include p sx

lemma splits_paste : R.Splits z := by
  classical
  let l := (Finset.univ : Finset (Set κ)).toList
  have w := R.batch_paste l p
  rw [show R.batch l ∘ x = x by funext i; exact R.batch_fixed l (sx i)] at w
  rw [p.unique w]
  exact R.splits_batch (fun i j h => ⟨{i},by simp [l], by simp [Ne.symm h]⟩) z
include t

lemma paste_shift (a : ι → κ → ℝ) :
    Paste F.free Finset.univ d (fun i => R.mix (fun j => twist (a i j • d i) (x i)))
      (R.mix (fun j => twist (∑ i, a i j • d i) z)) := by
  classical
  have sz := R.splits_paste p sx
  have sh (s : Finset ι) j (u : F.Model) :
      Near (∑ i∈s, d i) u (twist (∑ i∈s, a i j • d i) u) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, twist_zero]; exact .refl ..
    | @insert i s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, twist_add]
      have di := t.nonneg i (Finset.mem_univ i)
      exact (ih.mono (le_add_of_nonneg_left di)).trans
        ((Near.step di ..).mono (le_add_of_nonneg_right ((t.mono (Finset.subset_univ s)).total)))
  refine ⟨p.near.trans ?_, fun i hi => ?_⟩
  · conv => arg 2; rw [← sz.mix]
    exact R.near_mix F.hasTwists t.total (fun _ => sz) (fun _ => sz.tw F.hasTwists _)
      (fun _ => sh ..)
  · obtain ⟨e,k,n⟩ := p.here i hi
    let s := Finset.univ.erase i
    have b : Separate (d i) (∑ j∈s,d j) := Separate.sum (t.nonneg i hi) <| by
      intro j hj
      obtain ⟨h,m⟩ := Finset.mem_erase.mp hj
      exact t.apart hi m (Ne.symm h)
    refine ⟨_, k.add b, R.near_mix F.hasTwists (k.add b).right
      (fun _ => (sx i).tw F.hasTwists _) (fun _ => sz.tw F.hasTwists _) ?_⟩
    intro j
    rw [← Finset.sum_erase_add _ _ hi, twist_add]
    exact ((n.tw _).mono (le_add_of_nonneg_right b.right)).trans
      ((sh s j _).mono (le_add_of_nonneg_left k.right))

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
