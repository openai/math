module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Abel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Existence of lists with prefix corrections

Paper 5, prop:prefix. We use four copies of the core
(instead of three) to factor the deletion- and insertion-stability arguments.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace ListsExist

/-! ### Stability of a repeated segment under one edit -/

section Edit

variable {α G : Type} [AddCommGroup G]
variable (d : List α → G) (d_app : ∀ x y, d (x ++ y) = d x + d y)

include d_app

private lemma edit
    (p r s u old v new : List α)
    (hr : d r = 0)
    (h : ((p ++ r) ++ r ++ s) = u ++ old ++ v)
    (hlen : old.length ≤ 1) :
    ∃ p' s', u ++ new ++ v = p' ++ r ++ s' ∧
      (d p' = d p ∨ d p' = d p - d old + d new) := by
  rw [List.append_assoc (p ++ r)] at h
  have hpr : (p ++ r) <+: (u ++ old ++ v) := ⟨_, h⟩
  by_cases hu : (p ++ r).length ≤ u.length
  · obtain ⟨x, hx⟩ := List.prefix_of_prefix_length_le hpr
      ⟨_, (List.append_assoc u old v).symm⟩ hu
    exact ⟨p, x ++ new ++ v, by simp only [← hx, List.append_assoc], Or.inl rfl⟩
  · have ho : (u ++ old).length ≤ (p ++ r).length := by
      rw [List.length_append]
      omega
    obtain ⟨x, hx⟩ := List.prefix_of_prefix_length_le ⟨v, rfl⟩ hpr ho
    rw [← hx, List.append_assoc (u ++ old), List.append_cancel_left_eq] at h
    refine ⟨u ++ new ++ x, s, by simp only [← h, List.append_assoc], Or.inr ?_⟩
    have e : d (u ++ old ++ x) = d p := by rw [hx, d_app, hr, add_zero]
    rw [← e]
    simp only [d_app]
    abel

end Edit

/-! ### The prefix corrections -/

open Equiv

variable {E : Type} [inst : DecidableEq E]

private def countV (w : List (Letter E)) : Letter E → ℤ :=
  fun a => (w.count a : ℤ)

private lemma cv_app (x y : List (Letter E)) :
    countV (x ++ y) = countV x + countV y := by
  funext _
  simp [countV]

private lemma perm (x y : List (Letter E)) (h : countV x = countV y) :
    x.Perm y :=
  List.perm_iff_count.mpr fun a => Int.ofNat_inj.mp (congrFun h a)

/-- Change in multiplicities by passing this prefix around, with permutation `f`. -/
private def delta (f : Perm E) (x : List (Letter E)) :=
  countV (x.map (Letter.map f)) - countV x

private lemma d_nil (f : Perm E) : delta f [] = 0 := sub_self _

private lemma d_app (f : Perm E) (x y : List (Letter E)) :
    delta f (x ++ y) = delta f x + delta f y := by
  simp only [delta, List.map_append, cv_app]
  abel

private def Related (f : Perm E) (a b : Letter E) : Prop :=
  a.down = b.down ∧ f.SameCycle a.factor b.factor

private def Corrects (w : List (Letter E)) (f : Perm E) (a b : Letter E) : Prop :=
  ∃ p, p <+: w ∧ delta f p = countV [b] - countV [a]

private lemma four_copies
    (core tail : List (Letter E))
    (hflat : ∀ f, delta f core = 0)
    (hall : ∀ f a b, Related f a b → Corrects core f a b) :
    HasPrefixCuts (((core ++ core) ++ (core ++ core)) ++ tail) := by
  intro θ a k u v u' v' h₀ h₁
  let f : Perm E := θ.symm
  let b := a.map (θ ^ k : Perm E)
  have hab : f.SameCycle a.factor b.factor :=
    (Equiv.Perm.sameCycle_inv).mpr ⟨k, rfl⟩
  have hn := d_nil f
  have hc := hflat f

  -- Two intact copies after the deletion, and letter removed in cut coordinates
  obtain ⟨p, s, he, h⟩ := edit (delta f) (d_app f) [] (core ++ core) tail
    u [a] v [] (by rw [d_app, hc, add_zero]) h₀ le_rfl
  rw [List.append_nil, h₁] at he
  obtain ⟨a', had, haf, ha⟩ :
      ∃ a' : Letter E, a.down = a'.down ∧ f.SameCycle a.factor a'.factor ∧
        countV [a'] = countV [a] - delta f p := by
    rcases h with h | h
    · exact ⟨a, rfl, .refl _ _, by rw [h, hn, sub_zero]⟩
    · exact ⟨a.map f, rfl, ⟨1, by simp⟩, by
        rw [h, hn, delta, List.map_singleton]
        abel⟩

  -- One intact copy after the insertion, and letter inserted in cut coordinates
  obtain ⟨q, t, he', h⟩ := edit (delta f) (d_app f) p core s
    u' [] v' [b] hc (by rw [List.append_assoc p, List.append_nil, he]) (Nat.zero_le _)
  obtain ⟨b', hbd, hbf, hb⟩ :
      ∃ b' : Letter E, b.down = b'.down ∧ f.SameCycle b.factor b'.factor ∧
        countV [b'] = countV [b] + (delta f q - delta f p) := by
    rcases h with h | h
    · exact ⟨b, rfl, .refl _ _, by rw [h, sub_self, add_zero]⟩
    · refine ⟨b.map f, rfl, ⟨1, by simp⟩, ?_⟩
      have dd : delta f [b] = countV [b.map f] - countV [b] := rfl
      rw [h, hn, dd]
      abel

  -- Choose correcting prefix in the intact copy
  obtain ⟨r, ⟨z, hr⟩, hd⟩ := hall f b' a'
    ⟨hbd.symm.trans had, hbf.symm.trans (hab.symm.trans haf)⟩
  let l := q ++ r
  let m := z ++ t
  have he'' : u' ++ [b] ++ v' = l ++ m := by
    rw [he', ← hr]
    simp only [l, m, List.append_assoc]
  refine ⟨l, m, he'', perm _ _ ?_⟩
  calc
    _ = countV (l ++ m) + delta f l := by
      simp only [cv_app, delta, f]
      abel

    _ = countV (u' ++ v') + countV [a] := by
      rw [← he'', d_app f q r, hd, ha, hb]
      simp only [cv_app]
      abel
    _ = _ := by
      rw [← h₁, h₀]
      simp only [cv_app]
      abel

variable [Fintype E]

private lemma path (f : Perm E) (a b : Letter E) (h : Related f a b) :
    ∃ p : List (Letter E), (p.map Letter.factor).Nodup ∧ delta f p = countV [b] - countV [a] := by
  let hreach := h.2.exists_nat_pow_eq
  let k := Nat.find hreach
  have hk : (f ^ k) a.factor = b.factor := Nat.find_spec hreach
  let step (m : ℕ) := a.map ((f ^ m : Perm E))
  let p (m : ℕ) := List.ofFn (fun i : Fin m => step i.val)
  have tel (m : ℕ) : delta f (p m) = countV [step m] - countV [a] := by
    induction m with
    | zero =>
      have h : step 0 = a := by ext <;> simp [step]
      simpa only [p, List.ofFn_zero, h, sub_self] using d_nil f
    | succ m ih =>
      have r : p (m + 1) = p m ++ [step m] := by
        unfold p
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      have h : step (m + 1) = (step m).map f := by
        ext <;> simp [step, pow_succ']
      rw [r, d_app, ih, h, delta, List.map_singleton]
      abel
  have sk : step k = b := Letter.ext hk h.1
  refine ⟨p k, ?_, by rw [tel, sk]⟩

  unfold p
  rw [List.map_ofFn, List.Nodup, List.pairwise_ofFn]
  intro i j hij e
  change (f ^ i.val) a.factor = (f ^ j.val) a.factor at e
  have lt : k - j.val + i.val < k := by omega
  apply Nat.find_min hreach lt
  rw [pow_add, Perm.mul_apply, e, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel j.isLt.le, hk]


/-! ### Assemble padded paths -/

private abbrev Box (E : Type) := List (List (Letter E))

private structure Good (k : ℕ) (w : Box E) : Prop where
  count : ∀ a, w.flatten.count a = k
  nodup : ∀ p ∈ w, (p.map Letter.factor).Nodup

omit [Fintype E] in
private lemma Good.append {k l : ℕ} {w v : Box E} (h : Good k w) (h' : Good l v) :
    Good (k + l) (w ++ v) :=
  ⟨by simp [h.count, h'.count], fun p hp =>
    (List.mem_append.mp hp).elim (h.nodup p) (h'.nodup p)⟩

omit [Fintype E] in
private lemma good_nil : Good 0 ([] : Box E) := ⟨by simp, by simp⟩

omit [Fintype E] in
private lemma Good.flat {k : ℕ} {w : Box E} (h : Good k w) (f : Perm E) :
    delta f (w.flatMap Letter.pair) = 0 := by
  have inv (a : Letter E) : (a.map f.symm).map f = a := by ext <;> simp
  have hinj : Function.Injective (Letter.map f) := by
    refine Function.LeftInverse.injective (g := Letter.map f.symm) ?_
    intro a
    ext <;> simp
  rw [delta, sub_eq_zero]
  funext a
  have e := List.count_map_of_injective (w.flatMap Letter.pair) _ hinj (a.map f.symm)
  rw [inv] at e
  simp only [countV, e, Letter.count_pairs, h.count]

local instance : Fintype (Letter E) :=
  Fintype.ofSurjective (fun p : E × Bool => Letter.mk p.1 p.2) fun a => ⟨(a.factor, a.down), rfl⟩

private lemma segment (p : List (Letter E)) (hp : (p.map Letter.factor).Nodup) :
    ∃ w : Box E, Good 1 w ∧ p <+: w.flatMap Letter.pair := by
  let s := Finset.univ.filter (fun a => a ∉ p)
  let w := p :: s.toList.map (fun a => [a])
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · have e : w.flatten = p ++ s.toList := by
      simp [w]
      induction s.toList <;> simp [*]
    have nd : (p ++ s.toList).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.of_map _ hp, Finset.nodup_toList _, ?_⟩
      rintro a ha b hb rfl
      simp [s, ha] at hb
    rw [e]
    intro a
    apply List.nodup_iff_count_eq_one.mp nd
    simp [s, Classical.em]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      simp
  · unfold w
    rw [List.flatMap_cons, Letter.pair, List.append_assoc]
    exact List.prefix_append _ _

private lemma good (k : ℕ) : ∃ w : Box E, Good k w := by
  induction k with
  | zero => exact ⟨[], good_nil⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv, _⟩ := segment ([] : List (Letter E)) (by simp)
    exact ⟨w ++ v, hw.append hv⟩

private abbrev Request (E : Type) :=
  {x : Perm E × Letter E × Letter E // Related x.1 x.2.1 x.2.2}

private lemma requests (l : List (Request E)) :
    ∃ w : Box E, Good l.length w ∧
      ∀ x ∈ l, Corrects (w.flatMap Letter.pair) x.1.1 x.1.2.1 x.1.2.2 := by
  induction l with
  | nil => exact ⟨[], good_nil, by simp⟩
  | cons x l ih =>
    obtain ⟨w, hw, ih⟩ := ih
    obtain ⟨p, hp, hd⟩ := path _ _ _ x.2
    obtain ⟨v, hv, z, hz⟩ := segment p hp
    refine ⟨w ++ v, hw.append hv, ?_⟩
    rw [List.flatMap_append]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, ⟨z, by rw [List.append_assoc, hz]⟩, by rw [d_app, hw.flat, hd, zero_add]⟩
    · obtain ⟨q, hq, hd⟩ := ih y hy
      exact ⟨q, hq.trans (List.prefix_append _ _), hd⟩

private lemma many : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ w : Box E,
    Good k w ∧ HasPrefixCuts (w.flatMap Letter.pair) := by
  classical
  obtain ⟨w, hw, hall⟩ := requests (Finset.univ (α := Request E)).toList
  let c := (Finset.univ (α := Request E)).toList.length
  let c₄ := (c + c) + (c + c)
  refine ⟨c₄, ?_⟩
  intro k hk
  obtain ⟨t, ht⟩ := good (E := E) (k - c₄)
  refine ⟨(((w ++ w) ++ (w ++ w)) ++ t), ?_, ?_⟩
  · have h₂ := hw.append hw
    rw [← Nat.add_sub_of_le hk]
    exact (h₂.append h₂).append ht
  · simp only [List.flatMap_append]
    refine four_copies _ _ hw.flat ?_
    intro f a b h
    exact hall ⟨(f, a, b), h⟩ (by simp)

include inst in
private lemma build (n : ℕ) [NeZero n] :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, Even (n * L) → ∃ d : Lists n E, d.L = L := by
  obtain ⟨k, hk⟩ := many (E := E)
  refine ⟨k * 2 + 1, ?_⟩
  intro L hL he
  have h : L ≤ n * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨w, hw, hc⟩ := hk (n * L / 2) (by omega)
  obtain ⟨b, hb⟩ := good (E := E) L
  refine ⟨⟨L, b.flatten, w, by omega, he, ?_, ?_, hw.nodup, hc⟩, rfl⟩
  · intro i
    obtain rfl : i = inst := Subsingleton.elim _ _
    exact hb.count
  · intro i
    obtain rfl : i = inst := Subsingleton.elim _ _
    exact hw.count

end ListsExist

/-- Low and high lists with matching multiplicities and universal prefix-cut
property (`prop:prefix`). -/
public theorem listsExist : ListsExist := by
  classical
  intro n _ E _
  let := Fintype.ofFinite E
  exact ListsExist.build n

end OAI.NumberTheory.Langlands.ArithmeticShtukas
