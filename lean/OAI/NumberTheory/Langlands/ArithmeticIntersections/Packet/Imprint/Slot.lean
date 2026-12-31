module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.NomGauge
import OAI.NumberTheory.Langlands.TermSubst

/-!
# Slot on a full packet wire in the genuine subsystem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
namespace Imprint

open Langlands

open Set Filter
open scoped Langlands.Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable (T : Stage G ℝ S)

/-- Amplified slot. -/
def pad (p : PacketName) (f : MP G ℝ) : S.pred p.shape :=
  p.fill (T.slot p.pack f)

theorem pad_supports (p : PacketName) (f) : Supports {p.wire} (pad T p f) := by
  intro g hg
  have hp : g • p.pack = p.pack := p.pack.supports g hg
  unfold pad
  rw [← p.fill_smul, ← T.slot_smul, hp]

/-- Amplified slot in the genuine subsystem. -/
def readout (p : PacketName) (f : MP G ℝ) : (genuine S).space.pred p.shape :=
  (Raw.packet (pad_supports T p f)).here

def price (j : ℝ) : (genuine S).space.Gauge :=
  (T.gauge j).comp (genuine S).emb

variable (p : PacketName)

theorem emb_readout (f) : (genuine S).emb (readout T p f) = pad T p f := rfl
theorem price_apply (j) (x : (genuine S).space.pred a) :
    price T j x = T.gauge j ((genuine S).emb x) := rfl

theorem readout_supports (f) : Supports {p.wire} (readout T p f) :=
  (genuine S).emb.supports_app.mp (pad_supports T p f)

theorem readout_smul (g : Sym) (f) :
    readout T (g • p) f = g • readout T p f := by
  apply (genuine S).emb.injective
  change p.fill (T.slot (g • p.pack) f) = g • p.fill (T.slot p.pack f)
  rw [T.slot_smul, p.fill_smul]

theorem readout_union (f g) :
    readout T p (f ⊔ g) = readout T p f ⊔ readout T p g := by
  apply (genuine S).emb.injective
  change p.fill (T.slot p.pack (f ⊔ g)) =
    p.fill (T.slot p.pack f) ⊔ p.fill (T.slot p.pack g)
  rw [T.mds.sup, p.fill_sup]

theorem pad_rank (f) : S.len (pad T p f) = min p.width f.mass := by
  unfold pad
  rw [p.len_fill, ← p.size_eq, T.mds.len]

theorem readout_rank (f) :
    (genuine S).space.len (readout T p f) = min p.width f.mass :=
  pad_rank T p f

theorem readout_price (j f) :
    price T j (readout T p f) =
      ENNReal.ofReal p.width * T.gauge j (T.slot p.pack f) :=
  p.gauge_fill ..

variable {κ : Type}

private def expand : ∀ {a}, Symbol G κ a → PPTerm (SlotVar G κ) a
  | _, .slot p f => towerTerm (.slot p.pack f) (p.n + 1)

private theorem len_eval (e : κ → ℝ) (t : PPTerm (Symbol G κ) a) :
    (genuine S).space.len (t.eval (value _ (readout T) e)) =
      S.len ((t.bind expand).eval (slotEval _ T.slot e)) := by
  rw [← (genuine S).emb.len_app, RawPP.Hom.app_eval_term, PPTerm.eval_bind]
  apply congrArg S.len.val
  suffices (fun {a} (x : Symbol G κ a) =>
      (genuine S).emb (value _ (readout T) e x)) =
    (fun {a} x => (expand x).eval (slotEval _ T.slot e)) by rw [this]
  funext a x
  cases x with
  | slot q f =>
    exact (towerTerm_eval (slotEval _ T.slot e) (.slot q.pack f) (q.n + 1)).symm

theorem readout_indisc (hi : T.Indisc) [LinearOrder κ] [Finite κ]
    {e e' : κ → ℝ} (he : StrictMono e) (he' : StrictMono e')
    (t : PPTerm (Symbol G κ) a) :
    (genuine S).space.len (t.eval (value _ (readout T) e)) =
    (genuine S).space.len (t.eval (value _ (readout T) e')) := by
  rw [len_eval T, len_eval T]
  exact hi e e' he he' _

theorem readout_fresh (j : ℝ) (f : MP G ℝ) (hf : ∀ i ∈ f.support, i < j) :
    price T j (readout T p f) = 0 := by
  rw [readout_price]
  suffices T.gauge j (T.slot p.pack f) = 0 by rw [this, mul_zero]
  induction f using Finsupp.induction with
  | zero =>
    obtain ⟨i, hi⟩ := exists_lt j
    simpa using T.fresh p.pack 0 hi
  | single_add i x f hi hx ih =>
    have h0 : f i = 0 := by simpa using hi
    have hj := hf i (by simpa [h0])
    have he : Finsupp.single i x + f = Finsupp.single i x ⊔ f := by
      ext1 k
      obtain rfl | h := eq_or_ne k i
      · simp [h0]
      · simp [h]
    have hf' := ih fun k hk => hf k (by
      have h : k ≠ i := by rintro rfl; contradiction
      simpa [h] using hk)
    have h := (T.gauge j).submod (T.slot p.pack (.single i x)) (T.slot p.pack f)
    rw [hf', T.fresh _ _ hj, add_zero] at h
    rw [he, T.mds.sup]
    exact le_antisymm (le_self_add.trans h) bot_le

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
