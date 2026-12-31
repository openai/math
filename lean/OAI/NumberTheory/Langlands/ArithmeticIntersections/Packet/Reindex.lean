module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# Restricting the epoch order
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
variable {κ : Type} [LinearOrder κ]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [LinearOrder ι] in
theorem slotEval_comp {R : RawPP Mat} {slot : Pack → MP G ι → R.pred Mat.one}
    {κ α : Type} (σ : κ → ι) (e : α → κ) :
    @slotEval _ _ _ _ _ R (fun p f => slot p (f.mapDomain σ)) e =
      @slotEval _ _ _ _ _ R slot (σ ∘ e) := by
  funext a v
  cases v
  simp [slotEval, Finsupp.mapDomain_fun_comp]

namespace Forum

variable (T : Forum G ι S) (σ : κ ↪o ι)

def reindex : Forum G κ S where
  slot p f := T.slot p (f.mapDomain σ)
  slot_sup p f g := by rw [MP.mapDomain_sup _ _ σ.injective, T.slot_sup]
  slot_smul g p f := T.slot_smul g p _
  gauge i := T.gauge (σ i)
  good := T.good
  fine := T.fine
  fresh p f _ _ h := by rw [Finsupp.mapDomain_single]; exact T.fresh p f (σ.strictMono h)
  horizon j i := T.horizon (σ j) (σ i)
  scale h := T.scale (σ.strictMono h)
  rect h := T.rect (σ.strictMono h)
  depth h := T.depth (σ.strictMono h)
  pays j _ _ i c d hi hd hc :=
    T.pays (σ j) (σ ∘ i) c d (fun k => σ.strictMono (hi k)) hd
      (fun _ _ h h' => hc h (σ.injective h'))
  early h p s t _ hs ht gs gt c _ hd hm := by
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact T.early (σ.strictMono h) p s t hs ht gs gt c hd hm
  late h p s t _ hs ht gs gt c _ hd hm := by
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact T.late (σ.strictMono h) p s t hs ht gs gt c hd hm
  len p f := by rw [T.len, MP.mass_mapDomain]

theorem reindex_slot (p f) : (T.reindex σ).slot p f = T.slot p (f.mapDomain σ) := rfl
theorem reindex_gauge (i) : (T.reindex σ).gauge i = T.gauge (σ i) := rfl
theorem reindex_good : (T.reindex σ).good = T.good := rfl

theorem reindex_weak (hw : T.Weak) : (T.reindex σ).Weak := by
  intro p c hc ε hε
  filter_upwards [hw p c hc ε hε] with a ha j
  rw [reindex_slot, reindex_gauge, Finsupp.mapDomain_single]
  exact ha _

theorem reindex_strong (hs : T.Strong) : (T.reindex σ).Strong := by
  intro p c hc ε hε
  filter_upwards [hs p c hc ε hε] with a ha j
  rw [reindex_slot, reindex_gauge, Finsupp.mapDomain_single]
  exact ha _

theorem reindex_indisc (hi : T.Indisc) : (T.reindex σ).Indisc := by
  intro α _ _ e e' he he' a t
  rw [show (T.reindex σ).slot = fun p f => T.slot p (f.mapDomain σ) from rfl,
    slotEval_comp, slotEval_comp]
  exact hi _ _ (σ.strictMono.comp he) (σ.strictMono.comp he') t

end Forum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
