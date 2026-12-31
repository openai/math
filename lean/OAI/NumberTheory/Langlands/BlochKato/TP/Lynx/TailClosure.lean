module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Finite
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Plain
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail.Quote

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
open Tensor Peak Price.ScoreProof

namespace Tail

open Analysis.Langlands

variable [ScoreAPI] {X : Type} {x y : X} {p : Tensor.Price X ℚ} (hp : p.Law .trivial)
  {D : Club} {A : Type} [Ring A] [Algebra ℚ A]
  (a : ∀ n, Amplifier D A (Fin n))
  (u : ∀ n, Plain x y p (a n).dst)
  {I J : Type} [Finite I] [Finite J]
  (F : Table X I) (G : Table X J) (f : I → A)

private def high (n : ℕ) : EReal := raw (u n) (repTable F n) (repOp (a n) f)

include hp

private lemma scalar_eq (t : I → ℚ) :
    asym (high a u F (scalar A t)) = wExtend (F.quote p t) := by
  rw [← zero_add (wExtend _), ← asym_zero]
  refine asym_squeeze hp F t fun n => ?_
  rw [high, show repOp (a n) (scalar A t) = scalar _ (tp t) from
    funext fun j => (a n).scalar (t ∘ j)]
  exact raw_scalar _ hp _ _

private lemma product (t : J → ℚ) :
    asym (high a u (F.prod G) (times f t)) = asym (high a u F f) + wExtend (G.quote p t) := by
  refine asym_squeeze hp G t fun n => ?_
  have e : high a u (F.prod G) (times f t) n =
      raw (u n) ((repTable F n).prod (repTable G n)) (times (repOp (a n) f) (tp t)) := by
    unfold high
    apply le_antisymm
    · refine raw_copy _ hp (fun z => (fun i => (z i).1, fun i => (z i).2)) ?_ ?_ ?_
      · intro x j k h
        exact ⟨fun i => (h i).1, fun i => (h i).2⟩
      · simp [Finset.sum_add_distrib]
      · intro z; exact (a n).run.map_smul_univ _ _
    · refine raw_copy _ hp (fun z i => (z.1 i, z.2 i)) ?_ ?_ ?_
      · intro x j k h i; exact ⟨h.1 i, h.2 i⟩
      · simp [Finset.sum_add_distrib]
      · intro z; exact ((a n).run.map_smul_univ _ _).symm
  rw [e]
  exact raw_product _ hp _ _ _ _

private lemma face {m} (hm : F.fmt.LocalSum m) (hnn : ∀ i, f i ≠ 0 → 0 ≤ m i) :
    asym (high a u F ({i | m i = 0}.indicator f)) ≤ asym (high a u F f) := by
  obtain ⟨c, hc⟩ := cheap F hp hm
  refine asym_sublinear (c := c) fun n hn => ?_
  have h := raw_wire (u n) hp (maskWire (F := repTable F n) (amp_face f hnn (a n)))
  rw [EReal.coe_zero, add_zero] at h
  exact (h.trans (raw_product _ hp _ _ _ _).1).trans
    (add_le_add le_rfl (wExtend_mono (hc n hn)))

end Tail

open Tail

public theorem finite_rates [ScoreAPI] {X : Type} {x y : X} {p : Tensor.Price X ℚ} (hp : p.Law .trivial)
    {D : Club} (hD : D.Stable)
    (h : ∀ {B : Type} [Ring B] [Algebra ℚ B], D.ok B → Nonempty (Plain x y p B))
    {A : Type} [Ring A] [Algebra ℚ A] (ok : D.ok A) :
    Nonempty (FiniteRates x y p A) := by
  let a (n : ℕ) := (hD ok (Fin n)).some
  let u (n) := (h (a n).ok).some
  refine ⟨{
    cost F f := asym (high a u F f)
    wire w := asym_shift fun n => raw_wire (u n) hp (powerWire (a n) w)
    face F f := face hp a u F f
    scalar_eq := scalar_eq hp a u
    product F G f t := by rw [scalar_eq hp, product hp]
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
