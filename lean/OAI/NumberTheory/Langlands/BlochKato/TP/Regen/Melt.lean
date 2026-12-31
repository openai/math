module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Return
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Calx

/-!
# Bridging divisibility through dust
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Fabric Scale

variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric R (HD I K)}
  {a : Dust F} {s : F.Spin} {φ : Zrows I →+* F.A.End}
  {p : Panel K} {x : ℕ} {fee markPin : HP I K}

lemma Splinters.factor {π : I.Blocks} {q : RowSeq I Nat.Primes} {d : HB I}
    (s : Splinters π q d) : Dust.Factor (fun n i => (q n i).val) := by
  filter_upwards [s.dvs] with n h i
  constructor
  · exact_mod_cast (q n i).property.pos
  · exact_mod_cast h i

lemma melt
    (r : a.Row φ) (h : a.Stir s)
    (pos : F.Pos) {Use} (b : a.Boarded Use)
    (loom : ∀ G, Use G → G.Loom (p.bed I) (hRoad I K))
    (boost : ∀ G, Use G → G.Boost (p.bed I) (hRoad I K))
    {q} (hq : Batch.QEntries q) (diag : φ q = s.mix (I.diag q hq))
    (hq' : Dust.Factor q) {m} (w : a.Wand m) (k : F.Carries F m (mark x fee))
    (v : ∀ {T c t u}, Seat (p.bed I) (hRoad I K) T c u → mark x markPin ∈ c →
      ∀ e : t + mark x fee = u,
        ∀ z, ∃ y, (k.map c e.le).H 0 z = (s.act (I.diag q hq) c u).H 0 y) :
    Melt p x markPin ((w.carriesBridge k).op ∅) (h.spinBridge.single q hq) := by
  intro T c t seat hx ha
  suffices ∀ u (e : t + mark x fee = u),
      Drip (((w.carriesBridge k).op ∅).cut (Set.empty_subset c))
        ((h.spinBridge.single q hq).cut (Set.empty_subset c)) e.le from this _ rfl
  intro u e
  have seat' : Seat (p.bed I) (hRoad I K) T c u := e ▸ seat.add_mark hx fee
  have hdivide := r.act_divide h pos b
    (fun G g => (loom G g).reg seat.spindle.forest)
    (fun G g => seat.atMost (boost G g) 1 (by decide))
    hq diag hq' w k e.le (v seat' ha e)
  rw [Spin.act_single] at hdivide
  unfold Op.cut
  rw [Carries.restrict_op]
  exact hdivide

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
