module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import OAI.NumberTheory.Langlands.Jensen.ExpBound

/-!
# Ordinary marking at a grouped prime: sector patching

In particular one can apply with bounded literal shear families in the ordinary marking.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Jensen
open Filter

variable [HaveSys]

lemma Marking.mem_ordinary_of_pieces
    {B : Base} {m : Marking B} {p : Nat.Primes} {S U A}
    {ι : Type*} [Finite ι] [Nonempty ι]
    {x : ι → Tilt p (Cp p) → (B.prime p).system A} {y : Tilt p (Cp p) → (B.prime p).system A}
    (hx : ∀ i, x i ∈ m.ordinary p S U A)
    (hp : ∀ e, ∃ i, ∀ z,
      (B.prime p).sections.rep (y z) e = (B.prime p).sections.rep (x i z) e) :
    y ∈ m.ordinary p S U A := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    choose c hc M hM using fun i => (hx i).1.tail q hq
    obtain ⟨i, hi⟩ := Finite.exists_min c
    obtain ⟨j, hj⟩ := Finite.exists_max M
    refine ⟨_, hc i, M j, ?_⟩
    filter_upwards [eventually_all.mpr hM] with z hz e
    obtain ⟨k, hk⟩ := hp e
    rw [hk]
    exact ((hz k e).of_le (hi k)).mono (hj k)
  · intro z hz c hc M hM
    filter_upwards [eventually_all.mpr fun i => (hx i).1.small z hz c hc M hM] with w hw e
    obtain ⟨k, hk⟩ := hp e
    rw [hk, hk]
    exact hw k e
  · intro e
    obtain ⟨i, hi⟩ := hp e
    dsimp
    rw [funext hi]
    exact (hx i).2 e

namespace Arith.Place

variable {R : Arith} [R.SystemGrouping] [R.GroupingEval]
  {u v : R.Place} {A : Row R.B}

lemma SectorOf.rep_eq_of_res_eq (h : v.SectorOf u)
    {x y : u.system A} (hx : u.sections.Good x) (hy : u.sections.Good y)
    (he : u.res v x = u.res v y) {e : u.Eval} (hp : e.Picks v) :
    u.sections.rep x e = u.sections.rep y e := by
  obtain ⟨f, -, -, -, hf⟩ := h.system.eval
  rw [h.eval.over_iff.mp (h.eval.over_iff_part.mpr ⟨hp, rfl⟩)]
  apply (f (e.part v)).injective A
  rw [(hf hx).2, (hf hy).2, he]

lemma Groups.paste_bounded [R.Complete]
    {ι : Type} [Nonempty ι] {w : ι → R.Place} (h : u.Groups w)
    (x : ι → u.system A) (hx : ∀ i, IsScalarBound 0 (x i)) :
    ∃ y : u.system A, IsScalarBound 0 y ∧ (∀ i, u.res (w i) y = u.res (w i) (x i)) ∧
      ∀ e i, Eval.Picks e (w i) → u.sections.rep y e = u.sections.rep (x i) e := by
  let := h.finite
  choose t ht using fun i => hx i
  obtain ⟨j, hj⟩ := Finite.exists_max t
  let l := BT.shift (0 : u.system A) (-(t j))
  let r := BT.shift (0 : u.system A) (t j)
  obtain ⟨z, hz⟩ := h.system.onto A (fun i => u.res (w i) (x i))
  let y := (z ⊓ r) ⊔ l
  have hlr : l ≤ r := le_trans (ht j).1 (ht j).2
  have hy : IsScalarBound 0 y := ⟨_, le_sup_right, sup_le inf_le_right hlr⟩
  have hres i : u.res (w i) y = u.res (w i) (x i) := by
    have hl : l ≤ x i := le_trans (shift_mono le_rfl (neg_le_neg (hj i))) (ht i).1
    have hr : x i ≤ r := le_trans (ht i).2 (shift_mono le_rfl (hj i))
    have hs := (h.sector i).system
    rw [hs.res_sup, hs.res_inf, hz, ← hs.res_inf, ← hs.res_sup,
        inf_eq_left.mpr hr, sup_eq_left.mpr hl]
  exact ⟨y, hy, hres, fun _ i => (h.sector i).rep_eq_of_res_eq
    (u.allBounded hy) (u.allBounded (hx i)) (hres i)⟩

end Arith.Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections
