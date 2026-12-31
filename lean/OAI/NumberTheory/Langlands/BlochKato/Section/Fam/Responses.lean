module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine

/-!
# Basic χ responses API

Paper 9 sw:X1. In addition to adm rules: scalar exactness, axis
comparison and continuity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Analysis.Langlands

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (F : Fam B.D)

structure Responses : Prop extends F.AdmFacts where
  line_lower (d) : (B.form d : EReal) ≤ (F.line d).chi
  line_sharp {f : Age G} (hf : 0 ≤ f) (hc : f.Compact) :
    (F.line (-B.rel f)).chi.toReal = B.form (B.rel f)
  center_axis {M N : F.Model} (hle : M ≤ N)
      {i a} (ha : 0 ≤ a) (hne : Near (B.axis i a) M N) {d} (hd : B.D.deg d = 0) :
    (Twists.twist d M).chi + N.chi ≤ (Twists.twist d N).chi + M.chi
  continuous {M : F.Model} (hm : M.Admissible) {x y} (hc : F.Cell x y)
      {f a} (h : B.score.Converges f a) :
    Tendsto (fun n => ((Twists.twist (B.rel (f n)) M).chiOn x y).toReal)
      atTop (𝓝 ((Twists.twist (B.rel a) M).chiOn x y).toReal)

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
