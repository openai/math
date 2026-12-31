module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ordinary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.SlotRamp

/-!
# Festival across any embedding, and its use in a sector
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands

open Mixed Arith Reel

variable {B : Base} {p : Nat.Primes} [IsAlgClosed (C p)]
  {s : Spindle B.R}

section

variable [GenericKit.{0}] [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
  {n : Marking B}
  {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
  [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
  {r : RowFun B.R.B (FB N)} {q : Shelf p (BF N)}

/-- Across any embedding. Invoked directly for a sector sampling composed
with the prime-to-sector embedding (or any other realization). -/
public lemma Festival.openFor_of (G : Festival q) (w : Hosts p n s) (e : (B.prime p).Eval)
    (f : e.system.Embedding ((FB.system N).pull r))
    (mem : ∀ {V A x}, x ∈ n p e (Study.line _) V A → (fun z => f (x z)) ∈ G.gens V (r.row A)) :
    G.OpenFor s n e f := by
  refine ⟨?_, mem⟩
  intro a D U mu ou L h he hx
  obtain ⟨_,_,w,h'⟩ := w
  obtain ⟨ι,hi⟩ := w.allows h he
  refine Wings.iced_of_link (mem (h' _ _ _ _ _ (w.trunk_mem hi D hx))) ?_
  exact ((w.returns hi D hx).link (w.continuous h e hx)).map (f.isometry _).uniformContinuous

end

variable [HaveSun] [Full B.R] [SolarGrouping B.R] {n : Marking B}

/-- Frozen readings in an expanded evaluation go to the sector readings.
Use e.g. with the embedding of `hv.system.eval`. -/
public lemma Hosts.sector_frozen (w : Hosts p n s) {a : Params p} {L : Belt p s} (h : L.Fits a)
    (D : Chamber a) {v : B.R.Place} (hv : v.SectorOf (B.prime p)) (e : v.Eval)
    (f : (e.expand (B.prime p)).system.Embedding e.system)
    (mem : ∀ {A} {x : (B.prime p).system A}, (B.prime p).sections.Good x →
      f ((B.prime p).sections.rep x (e.expand _)) = v.sections.rep ((B.prime p).res v x) e)
    (hx i) :
    f (D.frozen (L.static (e.expand _) hx) i) = D.frozen (L.static e hx) i := by
  obtain ⟨_,_,w,-⟩ := w
  rw [D.frozen_eq, D.frozen_eq, ← L.rep_atPlace, ← L.rep_atPlace, mem]
  · congr 1
    exact (w.profile h (D.jump_allowed i)).res_lat hv hx (D.height_mem i).1
  · exact Place.Lat.good_pt _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
