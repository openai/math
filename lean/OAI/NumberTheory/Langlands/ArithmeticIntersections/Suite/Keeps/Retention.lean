module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Manifest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Voyage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Launch

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Boarding
set_option autoImplicit false

variable [HaveSun] [GoodModelAPI] {E P E' P' : Base} [Full E.R] [Full E'.R]
  {T : PlaceTower} {x : Raw E T} {y : Raw E' T}
  {r : Reversal E.R P.R} {s : Reversal E'.R P'.R}
  {e : Extension E E'}

public theorem Keeps.retention (k : Keeps e x y) (hx : Manifest r x) (hy : Manifest s y) :
    ∃ (t : Spindle.Thread e.pass.p (fun _ => x.spindle) y.spindle Set.univ)
      (f : Flotilla e.m.toTMap (x.pair r).etape (y.pair s).etape),
      y.flow = Flow.along e.pass t (fun _ => x.flow) ∧
      f.front = (t.align e.diag).iso ∧
      ∀ F, f.tinted ((x.pair r).color F) ((y.pair s).color F) ∧
        Nonempty (f.Tow (hx.pair.color F) (hy.pair.color F)) ∧
        ∀ (p : Extension P P') (z : Conjugation r s e.m.toTMap p.m.toTMap),
          Nonempty ((convoy z P.P P'.P f).Tow
            (load (hx.pair.color F) r P.P) (load (hy.pair.color F) s P'.P)) := by
  obtain ⟨t,ht⟩ := k.passes.spindle
  obtain ⟨f,hf,g⟩ := launch (t.align e.diag) hx.closes hy.closes trivial e.strong
    (fun _ => e.preserves.place _ _)
  refine ⟨t,f,ht,hf, fun F => ?_⟩
  obtain ⟨a,⟨b⟩⟩ := g F trivial trivial trivial
  exact ⟨a, ⟨b⟩, fun _ z => ⟨voyage z _ _ b⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
