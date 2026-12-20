module

public import OAI.NumberTheory.HeckeWeil.Flats.Sort
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Slide

/-!
# Bitonic sort on SIMD decks

Scalar bitonic sorting as in Flats.Sort, cost it for SIMD:
each comparator layer has partners across lanes at fixed XOR displacement.
We also parallelize the forward-fill step used in lookup (window doubling).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

namespace Parallel

variable {c : Scale} {r : ℕ}

open Bitonic

/-- Global array cells: 2^r rows × lanes. -/
@[oom_inline] abbrev Cell (c : Scale) (r : ℕ) := Fin (2 ^ (r + c.dH))

/-- Order by row then lane (lane bits low). -/
def pack (c : Scale) (r : ℕ) : Pos r × c.Lane ≃ Cell c r :=
  ((Equiv.prodCongr (.refl _) (laneCode c)).trans finProdFinEquiv).trans
    (finCongr (by rw [pow_add, ← c.H_eq]))

lemma pack_lt {i j : Pos r} (h : i < j) (l d : c.Lane) :
    pack c r (i, l) < pack c r (j, d) := by
  change (laneCode c l).val + c.H * i.val < (laneCode c d).val + c.H * j.val
  have t := Nat.mul_le_mul_left c.H (show i.val + 1 ≤ j.val from h)
  rw [Nat.mul_succ] at t; omega

lemma packBit (i : Pos r) (l : c.Lane) (j : ℕ) :
    (pack c r (i, l)).val.testBit j =
      if j < c.dH then (laneCode c l).val.testBit j else i.val.testBit (j - c.dH) := by
  have h : (laneCode c l).val < 2 ^ c.dH := by rw [← c.H_eq]; exact Fin.isLt _
  have v : (pack c r (i, l)).val = 2 ^ c.dH * i.val + (laneCode c l).val := by
    rw [← c.H_eq, Nat.add_comm (c.H * _)]; rfl
  rw [v, Nat.testBit_two_pow_mul_add _ h]

lemma peer_pack (p : Pass (r + c.dH)) (i : Pos r) :
    ∃ (j : Pos r) (d : c.Lane), ∀ l, p.peer (pack c r (i, l)) = pack c r (j, l + d) := by
  obtain ⟨⟨k, d⟩, eq⟩ := (pack c r).surjective p.mask
  refine ⟨⟨_, Nat.xor_lt_two_pow i.isLt k.isLt⟩, d, fun l => Fin.ext (Nat.eq_of_testBit_eq ?_)⟩
  intro b
  simp [Pass.peer, ← eq, packBit, laneAdd]
  split <;> rfl

variable {σ α : Type} {D : Deck (σ × c.Lane)} [Slides D]

/-- Signal giving the cell occupied at row i. -/
def place (i : Pos r) (s : σ × c.Lane) : Cell c r := pack c r (i, s.2)

@[wire_rule] lemma place_cost (i : Pos r) : Cost D (place i) 0 := by
  apply Cost.zero_send
  intro j
  change Fin (Nat.clog 2 _) at j
  change Cost D (fun s => (pack c r (i, s.2)).val.testBit j) 0
  simp_rw [packBit]
  change Cost D (fun s => if j.val < c.dH then (pid s).val.testBit j else _) _
  wire; oom

/-- The SIMD slice of a global array. -/
def slab (x : σ → Cell c r → α) (s : σ × c.Lane) (i : Pos r) : α :=
  x s.1 (place i s)

section

variable [Bus α] [Finite (Pin α)]
  {x : σ → Cell c r → α} {le : α → α → Prop} {k m : ℕ}

lemma pass_cost (p : Pass (r + c.dH)) (cmp : Gates (fun q : α × α => le q.1 q.2) m)
    (h : Cost D (slab x) k) :
    Cost D (slab fun s => p.step le (x s))
      (k + 65536 * 2 ^ r * (1 + m + width α)) := by
  apply h.bind
  choose j d eq using peer_pack p
  refine Cost.congr (x := fun s i =>
    let a := slab x s i
    let b := slide (d i) (fun t => slab x t (j i)) s
    if (if p.high (place i s) then le b a else le a b) then a else b) ?_ ?_
  · wire [Pass.high, cmp]; oom
  · intro s; funext i; simp only [slab, Pass.step, slide, place, eq]

lemma run_cost (ps : List (Pass (r + c.dH)))
    (cmp : Gates (fun q : α × α => le q.1 q.2) m) (h : Cost D (slab x) k) :
    Cost D (slab fun s => act ps le (x s))
      (k + ps.length * (65536 * 2 ^ r * (1 + m + width α))) := by
  induction ps generalizing k x with
  | nil => simpa [act]
  | cons p ps ih =>
    rw [List.length_cons, Nat.add_comm ps.length, add_mul, one_mul, ← add_assoc]
    exact ih (pass_cost p cmp h)

end

variable {β : Type} [LinearOrder α] [Bus α] [Finite (Pin α)] [Bus β] [Finite (Pin β)]
  {m k k' : ℕ}
  {x : σ → Cell c r → α} {y : σ → Cell c r → β}

lemma reorder_cost (cmp : Gates (fun q : α × α => q.1 ≤ q.2) m)
    (hx : Cost D (slab x) k) (hy : Cost D (slab y) k') :
    Cost D (slab fun s => reorder (x s) (y s))
      (k + (k' + 2 ^ ⌜96⌝ * 2 ^ r * (1 + r + c.dH) ^ 2 * (1 + m + width α + width β + r + c.dH))) := by
  apply hx.bind
  apply (hy.weaken _).bind
  let D' := (D.add (slab x)).add (slab y)
  let i : Cell c r := ⟨0, by positivity⟩
  have h : Cost D' (slab (r := r) fun s => packet i (x s) (y s)) 0 := by
    refine Cost.congr (x := fun s j => (false, slab x s j, place j s, slab y s j)) ?_ ?_
    · unfold D'; wire; oom
    · intro; funext; simp [slab, packet]
  let out (s : σ) := route (h := r + c.dH) i (x s) (y s)
  have run := run_cost (le := fun x y => key x ≤ key y) (network _) (key_cmp (β := β) cmp) h
  change Cost D' (slab out) _ at run
  refine (run.bind (l := 0) ?_).le (by oom)
  refine Cost.congr (x := fun s j => (slab out s j).2.2.2) ?_ ?_
  · wire; oom
  · intro s; funext j
    exact route_data le_rfl i _ _ (place j s)

lemma cellCmp : Gates (fun q : Cell c r × Cell c r => q.1 ≤ q.2)
    (2 ^ ⌜32⌝ * (1 + r + c.dH)) := by wire; oom

end Parallel

namespace Parallel

variable {n : ℕ} {α : Type}

/-- y summarizes windows sufficiently to continue search for
latest value in x with a jump of d. -/
private def Covers (x y : Fin n → Option α) (d : ℕ) : Prop :=
  ∀ i, fill x i =
    if (y i).isSome ∨ i.val < d then y i else fill x ⟨i.val - d, by omega⟩

private lemma covers_one (x : Fin n → Option α) : Covers x x 1 := by
  cases n
  · exact fun i => Fin.elim0 i
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left (Or.inr (by simp))]
    simp only [fill]; rw [run_succ]
    cases h : x 0 <;> simp [run_zero]
  | succ j =>
    simp [fill]
    rw [run_succ]; rfl

/-- Combine summaries to double window size. -/
private def widenFill (d : Fin n) (y : Fin n → Option α) (i : Fin n) : Option α :=
  if (y i).isSome ∨ i < d then y i else y (i - d)

private lemma Covers.widen {x y : Fin n → Option α} {d : Fin n} (h : Covers x y d) :
    Covers x (widenFill d y) (d.val * 2) := by
  intro i
  rw [h i]
  split
  · rename_i hi
    rw [← Fin.lt_def] at hi
    rw [widenFill, ite_eq_left hi, ite_eq_left (hi.imp_right fun _ => by omega)]
  rename_i hi
  rw [← Fin.lt_def] at hi
  have e := Fin.sub_val_of_le (show d ≤ i by omega)
  rw [widenFill, ite_eq_right hi,
      show (⟨i.val - d.val, by omega⟩ : Fin n) = i - d from Fin.ext e.symm, h (i - d)]
  simp only [show (i - d).val < d.val ↔ i.val < d.val * 2 by omega,
    show (⟨(i - d).val - d.val, by omega⟩ : Fin n) = ⟨i.val - d.val * 2, by omega⟩ from
      Fin.ext (by simp; omega)]

variable {c : Scale} {r : ℕ} {σ : Type}
  [Bus α] [Finite (Pin α)] {D : Deck (σ × c.Lane)} [Slides D]
  {x : σ → Cell c r → Option α} {k : ℕ}

/-- Price for one doubling via shift permutation. -/
@[local oom_hint] private def widenPrice (c : Scale) (r : ℕ) (α : Type) [Bus α] :=
  2 ^ ⌜200⌝ * 2 ^ r * (1 + r + c.dH) ^ 2 * (1 + r + c.dH + width α)

private lemma widen_cost (d : Cell c r) (hx : Cost D (slab x) k) :
    Cost D (slab fun s => widenFill d (x s)) (k + widenPrice c r α) := by
  apply hx.bind
  let key (_s : σ) (i : Cell c r) := i + d
  have hk : Cost (D.add (slab x)) (slab key) (2 ^ r * 2 ^ ⌜40⌝ * (1 + r + c.dH)) := by
    unfold slab key; wire; oom
  let y (s : σ) := reorder (key s) (x s)
  have he s i : y s i = x s (i - d) := by
    change x s ((Tuple.sort (Equiv.addRight d)) i) = _
    rw [Tuple.sort_perm]
    simp [sub_eq_add_neg]
  have hy := reorder_cost cellCmp hk (Cost.last D (slab x))
  change Cost _ (slab y) _ at hy
  refine (hy.bind (l := 2 ^ r * 2 ^ ⌜40⌝ * (1 + r + c.dH + width α)) ?_).le (by oom)
  refine Cost.congr (x := fun s i =>
    if (slab x s i).isSome ∨ place i s < d then slab x s i else slab y s i) ?_ ?_
  · wire; oom
  · intro; funext; simp only [slab, widenFill, he]

private lemma fill_cost (hx : Cost D (slab x) k) :
    Cost D (slab fun s => fill (x s)) (k + (r + c.dH) * widenPrice c r α) := by
  have aux (t : ℕ) (ht : t ≤ r + c.dH) :
      ∃ y, Cost D (slab y) (k + t * widenPrice c r α) ∧ ∀ s, Covers (x s) (y s) (2 ^ t) := by
    induction t with
    | zero => simpa using (show ∃ y, Cost D (slab y) k ∧ ∀ s, Covers (x s) (y s) 1 from
        ⟨_, hx, fun s => covers_one (x s)⟩)
    | succ t ih =>
      let d : Cell c r := ⟨2 ^ t, by oom [ht]⟩
      obtain ⟨y, hy, h⟩ := ih (by omega)
      rw [Nat.succ_mul, ← add_assoc, pow_succ]
      exact ⟨_, widen_cost d hy, fun s => Covers.widen (d := d) (h s)⟩
  obtain ⟨y, hy, h⟩ := aux _ le_rfl
  refine hy.congr fun s => funext fun i => ?_
  dsimp only [slab]
  rw [h, ite_eq_left (.inr (Fin.isLt _))]

/-- Price component for sort/fill/unsort. -/
@[oom_hint] def deliverPrice (c : Scale) (r w : ℕ) :=
  2 ^ ⌜256⌝ * 2 ^ r * (1 + r + c.dH) ^ 3 * (1 + r + c.dH + w)

lemma deliver_cost {β : Type} [Bus β] [Finite (Pin β)] [LinearOrder β]
    {key : σ → Cell c r → β} {k' m : ℕ}
    (cmp : Gates (fun q : β × β => q.1 ≤ q.2) m)
    (hk : Cost D (slab key) k') (hx : Cost D (slab x) k) :
    Cost D (slab fun s => deliver (key s) (x s))
      (256 * (k + k' + deliverPrice c r (m + width α + width β))) := by
  have hid : Cost D (slab fun _ (i : Cell c r) => i) 0 := by unfold slab; wire; oom
  exact (reorder_cost cellCmp (reorder_cost cmp hk hid)
    (fill_cost (reorder_cost cmp hk hx))).le (by oom)

end Parallel

end OAI.NumberTheory.HeckeWeil.Flats.Diag
