module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Rhumb
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pier.Live.Tradewind
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # The repeater still detects -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {P B : x.Cargo}
  {z : Chart x} {a : x.Flag} {h : x.Helm} {u : z.slow.Rate} {g : z.Gust h} {l : z.Live a}

namespace Chart

theorem Calm.valid_slow {v} (c : z.Calm h u v) : z.slow.Valid u := by
  intro A X B e
  rw [← c.replay, ← c.replay, ← c.replay]
  exact c.valid (e.map (z.replay h).exact)

namespace Alarm
variable (A : Alarm q g l u P B)

theorem repeat_support {t : Thread.Arr P.slow P.slow} (ht : Thread.Supported x.slow.portside t) :
    Thread.Supported x.slow.portside (A.repeatLine t) := by
  filter_upwards [ht, A.hn, A.hf] with i t n f using t.seq (n.seq f)

theorem repeat_detect (vu : z.slow.Valid u) (wind : z.slow.Wind)
    (t : Thread.Arr P.slow P.slow) (iso : ∀ i, (t i).IsIso)
    (ht : Thread.Supported x.slow.portside t)
    (b : ℝ) (hb : b ∈ Set.Ioo q.lo q.hi) :
    z.slow.price.readIm u b
      (l.slow.map _ _ (A.repeatLine t) (A.repeat_support ht) ≫ g.launch l B A.t)
        ≤ -(q.δ * q.α) := by
  have := l.slow.map_iso wind _ _ t ht iso
  refine le_trans ?_ (A.detect b hb)
  apply le_of_eq
  apply z.slow.price.readIm_iso vu b (asIso (l.slow.map _ _ t ht)) (Iso.refl _)
  let d : Thread.Arr P.slow B.slow := fun i => A.n i ≫ₐ A.f i
  have hd : Thread.Supported x.slow.portside d := by
    filter_upwards [A.hn, A.hf] with i n f using n.seq f
  have s := l.slow.map_seq wind _ _ _ A.n A.f d A.hn A.hf hd (.of_forall fun _ => rfl)
  have s' := l.slow.map_seq wind _ _ _ t d _ ht hd (A.repeat_support ht)
    (.of_forall fun _ => rfl)
  rw [Iso.refl_hom, Category.comp_id, ← s', ← s, Category.assoc, Category.assoc]
  rfl

end Alarm
end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
