module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Spend
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Exchange
public import OAI.NumberTheory.Langlands.BlochKato.Price.Region
import OAI.NumberTheory.Langlands.BlochKato.Price.Ink
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Buying in a larger pre-room

A window is like a Market, with a target to preserve and
the wallet as keepsakes, but crucially coverage is not required.
We shrink to the submodule of covered coupons; this doesn't hinder
testing, since if the Q-array is inside, so are its entries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable (C : Room k (p : Set I)) (W : Wallet C.toPre) (t : Test k I)
variable (D : Pre (o k) k (p : Set I))

structure Window (ext : C.toPre.Hom D) (z : ℕ → D.V) (d v : ℝ)
    (sell : D.Doc Unit → ℝ → Prop) : Prop where
  width : 0 ≤ v
  nn {x a} : sell x a → 0 ≤ a
  times {x y a b} : sell x a → sell y b → sell (x*y) (a*b)
  plus {x y a b} : sell x a → sell y b → sell (x+y) (soft v a b)
  drop {x y a} : x ≤ y → sell y a → sell x a
  zero : sell 0 0
  wallet {x} : W.has x → sell (push ext x) (value C x)
  target (n : ℕ) (x) : W.has x → ∀ b,
    sell (D.bill (D.eval t.P z)^n * push ext x) b → d^n * value C x ≤ b
  offer : sell (D.bill (D.eval t.Q z)) 1

variable {C W t D} {ext : C.toPre.Hom D} {z : ℕ → D.V} {d v : ℝ}
    {sell : D.Doc Unit → ℝ → Prop}

namespace Window

variable (w : Window C W t D ext z d v sell)

include w

lemma narrow (E : Pre (o k) k (p : Set I)) (j : E.Hom D)
    (f : C.toPre.Hom E) (u : ℕ → E.V)
    (comm : ∀ x, j.map (f.map x) = ext.map x)
    (pEq : j.map (E.eval t.P u) = D.eval t.P z)
    (qEq : j.map (E.eval t.Q u) = D.eval t.Q z) :
    Window C W t E f u d v (fun x => sell (push j x)) := by
  have triangle (x) : push j (push f x) = push ext x := by
    obtain ⟨x, rfl⟩ := C.toPre.bill_surjective x
    rw [push_bill, push_bill, push_bill, comm]
  refine ⟨w.width, w.nn, ?_, ?_, fun l => w.drop (push_mono _ l), ?_, ?_, ?_, ?_⟩
  · intro x y a b h k
    rw [map_mul]
    exact w.times h k
  · intro x y a b h k
    rw [map_add]
    exact w.plus h k
  · rw [map_zero]
    exact w.zero
  · intro x h
    rw [triangle]
    exact w.wallet h
  · intro n x h b
    rw [map_mul, map_pow, push_bill, pEq, triangle]
    exact w.target n x h b
  · rw [push_bill, qEq]
    exact w.offer

variable (C W t d) in
def Success (D : Room k (p : Set I)) :=
  ∃ z : ℕ → D.V,
    Loyal C W D ∧ d ≤ D.h (D.toPre.eval t.P z) ∧ D.h (D.toPre.eval t.Q z) ≤ 1

lemma solve (api : ExchangeAPI) (hd : 0 ≤ d)
    (cover : ∀ x, ∃ a, sell x a) :
    ∃ (h : Charge D) (g : ∀ (a : k) (x), h.h (a • x) = ‖a‖ * h.h x),
      Success C W t d ⟨D, h, g⟩ ∧
      ∀ x y, Can sell x y → h.ofBill x ≤ h.ofBill y := by
  let keep x a := ∃ y, W.has y ∧ x = push ext y ∧ a = value C y
  have m : Market v sell keep := by
    refine ⟨w.width, fun _ _ _ l => Pre.Doc.mul_mono le_rfl l,
      w.nn, w.times, w.plus, w.drop, w.zero, cover, ?_, ?_, ?_, ?_⟩
    · exact ⟨_, W.one, (map_one _).symm, (map_one _).symm⟩
    · rintro _ _ _ _ ⟨x, h, rfl, rfl⟩ ⟨y, k, rfl, rfl⟩
      exact ⟨_, ⟨_, W.times h k, rfl, (map_mul ..).symm⟩, (map_mul ..).le⟩
    · rintro _ _ ⟨x, h, rfl, rfl⟩
      exact w.wallet h
    · rintro _ _ b ⟨x, h, rfl, rfl⟩
      simpa only [pow_zero, one_mul] using w.target 0 x h b
  obtain ⟨h, s, e, l, trade⟩ := api D m (D.bill (D.eval t.P z)) hd (by
    rintro n _ _ _ ⟨x, h, rfl, rfl⟩
    exact w.target n x h)
  have g (a) : h.ofBill (coin D a) = ‖a‖ := by
    apply e
    exact ⟨_, W.coin a, (push_coin ..).symm, (coin_room ..).symm⟩
  refine ⟨h, ground h g, ⟨z, ⟨ext, ?_⟩, ?_, ?_⟩, trade⟩
  · intro x k
    change h.h _ = C.charge.h x
    rw [← h.ofBill_bill, ← C.charge.ofBill_bill]
    exact e _ _ ⟨_, k, (push_bill ..).symm, rfl⟩
  · exact l.trans_eq (h.ofBill_bill _)
  · exact (h.ofBill_bill _).symm.le.trans (s _ _ w.offer)

def pool (w : Window C W t D ext z d v sell) : Submodule k D.V where
  carrier := {x | ∃ a, sell (D.bill x) a}
  zero_mem' := by
    exact ⟨0, by rw [D.bill_zero]; exact w.zero⟩
  add_mem' := by
    rintro x y ⟨a, h⟩ ⟨b, k⟩
    exact ⟨_, w.drop (D.bill_add_le x y) (w.plus h k)⟩
  smul_mem' := by
    rintro a x ⟨b, h⟩
    exact ⟨value C (coin C.toPre a) * b,
      by rw [bill_scale, ← push_coin ext]; exact w.times (w.wallet (W.coin a)) h⟩

lemma pool_drop {x y} (l : D.bill x ≤ D.bill y) (hy : y ∈ w.pool) : x ∈ w.pool := by
  obtain ⟨_, h⟩ := hy
  exact ⟨_, w.drop l h⟩

lemma pool_old (x) : ext.map x ∈ w.pool := by
  obtain ⟨_, h, l⟩ := W.covers (C.toPre.bill x)
  have l := push_mono ext l
  rw [push_bill] at l
  exact ⟨_, w.drop l (w.wallet h)⟩

lemma zone : D.Region ↑p w.pool := by
  apply Pre.region_full
  · simpa only [ext.u] using w.pool_old C.u
  · rintro x y ⟨a, h⟩ ⟨b, k⟩
    exact ⟨a*b, by rw [D.bill_t]; exact w.times h k⟩
  · exact fun _ _ => w.pool_drop (bill_act ..)

def old (w : Window C W t D ext z d v sell) : C.toPre.Hom w.zone.pre where
  incl := subset_rfl
  site := ext.site
  map := ext.map.codRestrict w.pool w.pool_old
  act i a x := Subtype.ext (ext.act i a x)
  outside {i} hi := (hi i.property).elim
  u := Subtype.ext ext.u
  t x y := Subtype.ext (ext.t x y)

omit w in
/-- Pass an environment to the subspace. Retract linearly;
evaluation on the entries of Q was already inside. -/
private theorem reach
    (M : Submodule k D.V) (drop : ∀ x y, D.bill x ≤ D.bill y → y ∈ M → x ∈ M)
    (ht : t.On p) (hz : D.eval t.Q z ∈ M) :
    ∃ u, (∀ i, u i ∈ M) ∧
      D.eval t.P u = D.eval t.P z ∧ D.eval t.Q u = D.eval t.Q z := by
  have sub : t.Q.space ≤ M.comap (plug z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    by_cases h : t.Q m = 0
    · rw [h]; exact Submodule.zero_mem _
    exact drop _ _ (D.bill_eval_entry ht.2 (ht.2 _ (Finsupp.mem_support_iff.mpr h)) z) hz
  obtain ⟨r, e⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  let f := M.subtype ∘ₗ r
  let u j := f (z j)
  have eval (A : Pencil k I) (h : A.space ≤ t.Q.space) :
      D.eval A u = D.eval A z := by
    rw [D.eval_eq, D.eval_eq]
    refine Finset.sum_congr rfl (fun m _ => congrArg _ ?_)
    have val : plug z (A m) ∈ M :=
      sub (h (Submodule.subset_span ⟨m, rfl⟩))
    calc
      plug u (A m) = f (plug z (A m)) := by
        simp [plug, Finsupp.linearCombination_apply, Finsupp.sum, u]
      _ = _ := congrArg M.subtype (DFunLike.congr_fun e ⟨_, val⟩)
  exact ⟨u, fun j => (r (z j)).property, eval _ t.spans, eval _ le_rfl⟩

theorem close (api : ExchangeAPI)
    (ht : t.On p) (hd : 0 ≤ d) :
    ∃ (E : Room k (p : Set I)) (j : E.toPre.Hom D), Success C W t d E ∧
      ∀ x y, Can sell (push j x) (push j y) → value E x ≤ value E y := by
  obtain ⟨u, hu, e, f⟩ := reach (z := z) w.pool (fun _ _ => w.pool_drop) ht ⟨1, w.offer⟩
  let r := w.zone
  have w' := w.narrow r.pre r.hom w.old (fun i => ⟨u i, hu i⟩) (fun _ => rfl)
    ((r.inc_eval ht.1 _).trans e) ((r.inc_eval ht.2 _).trans f)
  obtain ⟨h, g, s, trade⟩ := w'.solve api hd (by
    intro x
    obtain ⟨x, rfl⟩ := r.pre.bill_surjective x
    rw [push_bill]
    exact x.property)
  refine ⟨⟨_, h, g⟩, r.hom, s, ?_⟩
  intro x y c
  refine trade _ _ ?_
  intro t a
  dsimp only
  rw [map_mul, map_mul]
  exact c _ _

end Window

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
