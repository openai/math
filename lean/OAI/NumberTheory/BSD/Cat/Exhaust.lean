module

public import OAI.NumberTheory.BSD.C09.Chart.SubquotSq
public import Mathlib.Algebra.BigOperators.Fin
import OAI.NumberTheory.BSD.Cat.CutProd
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Exhaustive sequences of subquotients

The predicate `Consecutive` is a variant of `OAI.NumberTheory.BSD.Grading`
(`OAI.NumberTheory.BSD.C05.Flags.Basic`). It allows partial coverage, is unbundled, and
needs only order structure.

`q : ∀ i, A.Subquot (X i)` is called exhaustive when the steps
`[(q i).pull ⊥, (q i).pull ⊤]` are consecutive from bottom to top.
Every cut can be graded to a cut on each `X i`, preserving total length.

-/

@[expose] public section

namespace OAI.NumberTheory.BSD
variable {I L : Type*} [LinearOrder I] [Fintype I]

/-- A sequence of intervals stepping up from a to b. Repetitions allowed.
Use of a telescoping test follows `BSD.Grading`. -/
structure Consecutive [Preorder L] (a b : L) (lo hi : I → L) : Prop where
  le (i) : lo i ≤ hi i
  before : ∀ ⦃i j⦄, i < j → hi i ≤ lo j
  left (i) : a ≤ lo i
  right (i) : hi i ≤ b
  tele (f : L → ℝ) : ∑ i, (f (hi i) - f (lo i)) = f b - f a

namespace Consecutive
variable {a b : L} {lo hi : I → L}

section
variable [Preorder L] (h : Consecutive a b lo hi)
include h

theorem lo_mono : Monotone lo := fun _ _ hij =>
  hij.eq_or_lt.elim (by rintro rfl; exact le_rfl) (fun hlt => (h.le _).trans (h.before hlt))

theorem hi_mono : Monotone hi := fun _ _ hij =>
  hij.eq_or_lt.elim (by rintro rfl; exact le_rfl) (fun hlt => (h.before hlt).trans (h.le _))

theorem map {M : Type*} [Preorder M] {f : L → M} (hf : Monotone f) :
    Consecutive (f a) (f b) (fun i => f (lo i)) (fun i => f (hi i)) where
  le _ := hf (h.le _)
  before _ _ hij := hf (h.before hij)
  left _ := hf (h.left _)
  right _ := hf (h.right _)
  tele g := h.tele (g ∘ f)

theorem through {M : Type*} [Preorder M] (f : L → M) (hf : Monotone f)
    {u v : M} {d n : I → M}
    (ha : f a = u) (hb : f b = v)
    (hd : ∀ i, f (lo i) = d i) (hn : ∀ i, f (hi i) = n i) :
    Consecutive u v d n := by
  rw [← ha, ← hb, ← funext hd, ← funext hn]
  exact h.map hf

theorem ends_le : a ≤ b := by
  classical
  cases isEmpty_or_nonempty I with
  | inl _ =>
    by_cases eq : b = a
    · exact eq.ge
    · have := h.tele (fun x => if x = a then 1 else 0)
      simp [eq] at this
  | inr hn =>
    obtain ⟨i⟩ := hn
    exact (h.left i).trans ((h.le i).trans (h.right i))

end

section
variable [PartialOrder L] (h : Consecutive a b lo hi)
include h

theorem tele_at (c : L) (p : I → Prop) [DecidablePred p] (ha : a ≤ c) (hb : c ≤ b)
    (hl : ∀ i, p i → hi i ≤ c) (hr : ∀ i, ¬p i → c ≤ lo i) (f : L → ℝ) :
    ∑ i with p i, (f (hi i) - f (lo i)) = f c - f a := by
  classical
  let g (x) := if x ≤ c then f x else f c
  have gl {x} (hx : x ≤ c) : g x = f x := ite_eq_left hx
  have gr {x} (hx : c ≤ x) : g x = f c := by
    by_cases hxc : x ≤ c
    · rw [gl hxc, hx.antisymm' hxc]
    · exact ite_eq_right hxc
  rw [← gl ha, ← gr hb, ← h.tele g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : p i
  · rw [ite_eq_left hp, gl (hl i hp), gl ((h.le i).trans (hl i hp))]
  · rw [ite_eq_right hp, gr (hr i hp), gr ((hr i hp).trans (h.le i)), sub_self]

theorem tele_lo (i : I) (f : L → ℝ) :
    ∑ j with j < i, (f (hi j) - f (lo j)) = f (lo i) - f a :=
  h.tele_at _ _ (h.left i) ((h.le i).trans (h.right i)) (fun _ hlt => h.before hlt)
    (fun _ hn => h.lo_mono (not_lt.mp hn)) f

theorem tele_hi (i : I) (f : L → ℝ) :
    ∑ j with j ≤ i, (f (hi j) - f (lo j)) = f (hi i) - f a :=
  h.tele_at _ _ ((h.left i).trans (h.le i)) (h.right i) (fun _ hle => h.hi_mono hle)
    (fun _ hn => h.before (not_le.mp hn)) f

end


structure Chain (a b : L) (lo hi : I → L) (atPrefix : Finset I → L → Prop) : Prop where
  unique : ∀ ⦃s x y⦄, atPrefix s x → atPrefix s y → x = y
  empty : atPrefix ∅ a
  full : atPrefix Finset.univ b
  prev (i) : atPrefix {j | j < i} (lo i)
  next (i) : atPrefix {j | j ≤ i} (hi i)

variable {R : Finset I → L → Prop}

/-- Induct on coherent prefixes. -/
theorem Chain.induction (c : Chain a b lo hi R) (P : Finset I → L → Prop)
    (ha : P ∅ a)
    (step : ∀ i, P {j | j < i} (lo i) → P {j | j ≤ i} (hi i))
    {s x} (hs : ∀ ⦃i j⦄, i ≤ j → j ∈ s → i ∈ s) (hx : R s x) :
    P s x := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [c.unique hx c.empty]; exact ha
    obtain ⟨i, hi, hig⟩ := s.exists_max_image id hn
    have es : s = ({j | j ≤ i} : Finset I) := Finset.ext fun j =>
      (Iff.intro (hig j) (fun hj => hs hj hi)).trans (by simp)
    subst s
    rw [c.unique hx (c.next i)]
    apply step
    refine ih _ ?_ ?_ (c.prev i)
    · exact ⟨fun j hj => by simp at hj ⊢; exact hj.le, fun h => by simpa using h hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun j k hjk hki => lt_of_le_of_lt hjk hki

theorem Chain.tele (c : Chain a b lo hi R) (f : L → ℝ) :
    ∑ i, (f (hi i) - f (lo i)) = f b - f a := by
  refine c.induction (fun s x => ∑ i ∈ s, (f (hi i) - f (lo i)) = f x - f a)
    (by simp) ?_ (fun _ _ _ _ => Finset.mem_univ _) c.full
  intro i ih
  have : ({j | j ≤ i} : Finset I) = insert i ({j | j < i} : Finset I) :=
    Finset.ext fun j => by simp [le_iff_eq_or_lt]
  rw [this, Finset.sum_insert (by simp), ih, sub_add_sub_cancel]

theorem chain [PartialOrder L] (h : Consecutive a b lo hi) :
    ∃ R, Chain a b lo hi R := by
  classical
  refine ⟨fun s x => ∀ f : L → ℝ, ∑ i ∈ s, (f (hi i) - f (lo i)) = f x - f a,
    ?_, by intro; simp, h.tele, h.tele_lo, h.tele_hi⟩
  intro s x y hx hy
  by_contra hne
  let f (z) : ℝ := if z = y then 1 else 0
  have : f x = f y := sub_left_inj.mp ((hx f).symm.trans (hy f))
  simp [f, hne] at this

theorem prod [PartialOrder L] (h : Consecutive a b lo hi)
    {M : Type*} [PartialOrder M] {u v : M} {d n : I → M}
    (g : Consecutive u v d n) :
    Consecutive (a,u) (b,v) (fun i => (lo i, d i)) (fun i => (hi i, n i)) where
  le i := ⟨h.le i, g.le i⟩
  before _ _ hij := ⟨h.before hij, g.before hij⟩
  left i := ⟨h.left i, g.left i⟩
  right i := ⟨h.right i, g.right i⟩
  tele := by
    obtain ⟨R,r⟩ := h.chain
    obtain ⟨S,s⟩ := g.chain
    exact Chain.tele (R := fun t x => R t x.1 ∧ S t x.2)
      ⟨fun _ _ _ hx hy => Prod.ext (r.unique hx.1 hy.1) (s.unique hx.2 hy.2),
        ⟨r.empty,s.empty⟩, ⟨r.full,s.full⟩,
        fun i => ⟨r.prev i,s.prev i⟩, fun i => ⟨r.next i,s.next i⟩⟩

theorem pi {J : Type*} {M : J → Type*} [∀ j, PartialOrder (M j)]
    {u v : ∀ j, M j} {d n : ∀ j, I → M j}
    (g : ∀ j, Consecutive (u j) (v j) (d j) (n j)) :
    Consecutive u v (fun i j => d j i) (fun i j => n j i) where
  le i j := (g j).le i
  before _ _ hik j := (g j).before hik
  left i j := (g j).left i
  right i j := (g j).right i
  tele := by
    choose R r using fun j => (g j).chain
    exact Chain.tele (R := fun t x => ∀ j, R j t (x j))
      ⟨fun _ _ _ hx hy => funext fun j => (r j).unique (hx j) (hy j),
        fun j => (r j).empty, fun j => (r j).full,
        fun i j => (r j).prev i, fun i j => (r j).next i⟩

theorem fin [Preorder L] {n : ℕ} {u : Fin (n+1) → L} (hu : Monotone u) :
    Consecutive (u 0) (u (Fin.last n))
      (fun i : Fin n => u i.castSucc) (fun i => u i.succ) where
  le i := hu (show i.val ≤ i.val+1 from Nat.le_succ _)
  before i j h := hu (show i.succ ≤ j.castSucc from h)
  left i := hu (Fin.zero_le _)
  right i := hu (Fin.le_last _)
  tele f := by
    have ht := (Fin.sum_univ_succ (fun i => f (u i))).symm.trans
      (Fin.sum_univ_castSucc _)
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ht, add_comm]

end Consecutive
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
open HeckeWeil.AR BSD

variable {I : Type*} [LinearOrder I] [Fintype I]
variable {C D : Stage} {A : C.Obj} {X : I → C.Obj}

def Exhaust (q : ∀ i, A.Subquot (X i)) : Prop :=
  Consecutive ⊥ ⊤ (fun i => (q i).pull ⊥) (fun i => (q i).pull ⊤)

theorem exhaust_interval {n : ℕ} {u : Fin (n+1) → A.Cut}
    (hu : Monotone u) (h₀ : u 0 = ⊥) (h₁ : u (Fin.last n) = ⊤) :
    Exhaust (fun i : Fin n => interval (u i.castSucc) (u i.succ)) := by
  refine (Consecutive.fin hu).through (fun x => x) monotone_id h₀ h₁ ?_ ?_
  · intro i
    rw [pull_interval, Cut.pre_bot, inf_eq_right.mpr ((Consecutive.fin hu).le i)]
  · intro i
    rw [pull_interval, Cut.pre_top]

namespace Exhaust
variable {q : ∀ i, A.Subquot (X i)} (h : Exhaust q)
include h

theorem consecutive :
    Consecutive ⊥ ⊤ (fun i => (q i).pull ⊥) (fun i => (q i).pull ⊤) := h

theorem sum_len_part (U : A.Cut) : ∑ i, len ((q i).part U) = len U := by
  simpa only [len_part_sub, top_inf_eq, bot_inf_eq, Cut.len_bot, sub_zero]
    using h.tele (fun V => len (V ⊓ U))

theorem sum_vol : ∑ i, (X i).vol = A.vol := by
  simpa only [part_top, len_top] using h.sum_len_part ⊤

theorem sum_gap_part_le (U V : A.Cut) :
    ∑ i, gap ((q i).part U) ((q i).part V) ≤ gap U V := by
  simp only [gap_eq, Finset.sum_sub_distrib, h.sum_len_part]
  rw [← h.sum_len_part (U ⊓ V)]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _
  exact len_mono (le_inf ((q i).part_mono inf_le_left) ((q i).part_mono inf_le_right))

variable {B : C.Obj} {Y : I → C.Obj} {p : ∀ i, B.Subquot (Y i)}

theorem sum_len_map_le
    {f : B ⟶ₒ A} {g : ∀ i, Y i ⟶ₒ X i} (hs : ∀ i, (p i).Sq (q i) f (g i))
    (U : B.Cut) :
    ∑ i, len ((g i).map ((p i).part U)) ≤ len (f.map U) := by
  rw [← h.sum_len_part]
  exact Finset.sum_le_sum fun i _ => len_mono ((hs i).map_part_le U)

theorem sum_len_range_le
    {f : B ⟶ₒ A} {g : ∀ i, Y i ⟶ₒ X i} (hs : ∀ i, (p i).Sq (q i) f (g i)) :
    ∑ i, len (g i).range ≤ len f.range := by
  simpa only [part_top, Hom.map_top] using h.sum_len_map_le hs ⊤

theorem of_sqIso {e : A ≅ₒ B} {d : ∀ i, X i ≅ₒ Y i}
    (hs : ∀ i, (q i).SqIso (p i) e (d i)) : Exhaust p :=
  h.through e.cut e.cut.monotone (map_bot _) (map_top _)
    (fun i => (hs i).cut_bot) (fun i => (hs i).cut_top)

theorem prod (hp : Exhaust p) : Exhaust (fun i => (q i).prod (p i)) :=
  (h.consecutive.prod hp.consecutive).through (fun x => x.1.prod x.2)
    (fun _ _ h => Cut.prod_mono h.1 h.2)
    Cut.prod_bot_bot Cut.prod_top_top
    (fun _ => (prod_pull_bot ..).symm) (fun _ => (prod_pull_top ..).symm)


theorem map {B : D.Obj} {Y : I → D.Obj} {p : ∀ i, B.Subquot (Y i)}
    (f : A.Cut → B.Cut) (hf : Monotone f) (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤)
    (hl : ∀ i, f ((q i).pull ⊥) = (p i).pull ⊥)
    (hu : ∀ i, f ((q i).pull ⊤) = (p i).pull ⊤) :
    Exhaust p :=
  h.through f hf hb ht hl hu

end Exhaust

theorem Exhaust.pi {J : Type} [Finite J] {A : J → C.Obj} {X : J → I → C.Obj}
    {q : ∀ j i, (A j).Subquot (X j i)} (h : ∀ j, Exhaust (q j)) :
    Exhaust (fun i => Subquot.pi fun j => q j i) :=
  (Consecutive.pi (fun j => (h j).consecutive)).through
    Cut.pi Cut.pi_mono Cut.pi_bot Cut.pi_top
    (fun _ => (pi_pull_bot _).symm) (fun _ => (pi_pull_top _).symm)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
