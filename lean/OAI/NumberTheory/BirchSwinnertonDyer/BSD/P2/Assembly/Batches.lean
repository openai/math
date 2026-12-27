module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Batch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.ClonePack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Intervals


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H Gauss Clone

variable {ι : Type} {P : ι → Pencil} {t : Tariff}

/-- On going to the initial interval, both kinds of labels pull back
from marked cuts in the original station. -/
private lemma seats {g : Goal P} {W} (s : Station g t W) :
    ∃ d : Desk (TensorCat.of s.A.G), ∀ x,
      d.Covers (s.A.η.obj (s.obj x)) (s.lot x).Marked := by
  obtain ⟨d,h⟩ := s.clone
  refine ⟨d, fun x => ?_⟩
  have top : s.S.Marked (pushCut (s.emb x) ⊤) :=
    by rw [s.image]; exact .cut x.big
  apply (h.mono (s.A.η.map (s.emb x)) top).sub
  intro _ m
  cases m with
  | cut hq => exact ⟨_,.cut (add_nonneg x.big hq),rfl⟩
  | jet i y a =>
    refine ⟨_,.jet i y a,?_⟩
    change pullCut (s.emb x) (_ ⊓ s.room x) = pullCut (s.emb x) _
    rw [pullCut_inf, ← s.image, pullCut_pushCut_of_mono, inf_top_eq]

variable {z : Factorial} {a : ι → ℚ} {i : Index ι}

/-- Use coin-weighted sums of those seats for all widths. -/
public theorem Batch.clones (b : Batch z P a t i) :
    ∃ d : Desk (TensorCat.of b.s.A.G), ∀ v,
      d.Covers (b.s.A.η.obj (b.obj v)) (b.tab v).Marked := by
  obtain ⟨d,h⟩ := seats b.s
  obtain ⟨d',packs⟩ := d.packs
  refine ⟨d', fun v => ?_⟩
  apply (packs _ (fun _ => b.coin) _ (fun e => h (b.seat v e))).sub
  intro _ m
  cases m with
  | cut hp => exact ⟨_,fun _ => .cut hp,rfl⟩
  | jet j x t => exact ⟨_,fun _ => .jet j x t,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
