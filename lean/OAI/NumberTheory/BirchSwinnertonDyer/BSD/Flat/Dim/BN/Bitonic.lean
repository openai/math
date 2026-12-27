module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Prod.Lex

/-! Bitonic sorting networks. Also common-shift versions on binary additive types. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.Flat.Dim.BN

open Function

structure Stage (I : Type) where
  mate : I → I
  hi : I → Bool
  mate_mate : ∀ i, mate (mate i) = i
  hi_mate : ∀ i, hi (mate i) = !(hi i)

attribute [simp] Stage.mate_mate Stage.hi_mate

variable {I J : Type} {α : Type} [LinearOrder α]

def Stage.run (s : Stage I) (x : I → α) : I → α := fun i ↦
  if s.hi i then max (x i) (x (s.mate i)) else min (x i) (x (s.mate i))

def Stage.route (s : Stage I) (x : I → α) : I → I := fun i ↦
  if (if s.hi i then x i < x (s.mate i) else x (s.mate i) < x i) then s.mate i else i

lemma Stage.route_involutive (s : Stage I) (x : I → α) : Involutive (s.route x) := by
  intro i
  unfold route
  split_ifs <;> simp_all

lemma Stage.run_apply (s : Stage I) (x : I → α) (i : I) : s.run x i = x (s.route x i) := by
  cases h : s.hi i <;> simp only [run, route, h] <;> split_ifs <;> grind

def run (l : List (Stage I)) (x : I → α) := l.foldl (fun x s ↦ s.run x) x


@[simp] lemma run_nil (x : I → α) : run [] x = x := rfl

@[simp] lemma run_cons (s : Stage I) (l) (x : I → α) : run (s :: l) x = run l (s.run x) := rfl

@[simp] lemma run_append (l l') (x : I → α) : run (l ++ l') x = run l' (run l x) :=
  List.foldl_append

lemma run_perm (l : List (Stage I)) (x : I → α) :
    ∃ e : I ≃ I, ∀ i, run l x i = x (e i) := by
  induction l generalizing x with
  | nil => exact ⟨.refl _, fun _ ↦ rfl⟩
  | cons s l ih =>
    obtain ⟨e, he⟩ := ih (s.run x)
    exact ⟨e.trans (s.route_involutive x).toPerm, fun i ↦ (he i).trans (s.run_apply ..)⟩

def Sorts [LinearOrder I] (l : List (Stage I)) : Prop :=
  ∀ {α : Type} [LinearOrder α] (x : I → α), Monotone (run l x)

end BSD.Flat.Dim.BN

end

namespace BSD.Flat.Dim.BN

variable {I J G : Type} {α : Type} [LinearOrder α]


abbrev half (b : Bool) (i : I) : Bool ×ₗ I := toLex (b,i)

section Bitonic

variable [LinearOrder I]

lemma half_mono (b : Bool) : Monotone (half (I:=I) b) :=
  fun _ _ h ↦ Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,h⟩)
lemma halves (i j : I) : half false i ≤ half true j :=
  Prod.Lex.toLex_le_toLex.mpr (.inl (show false < true from by decide))

def Interval (p : I → Prop) := ∀ ⦃i j k⦄, i ≤ j → j ≤ k → p i → p k → p j
def Arc (p : I → Prop) := Interval p ∨ Interval fun i ↦ ¬p i

lemma Arc.not {p : I → Prop} (h : Arc p) : Arc fun i ↦ ¬p i := by
  simpa [Arc] using h.symm

lemma Interval.pull [LinearOrder J] {p : I → Prop} (h : Interval p) {f : J → I}
    (hf : Monotone f) : Interval fun j ↦ p (f j) :=
  fun _ _ _ a b ↦ h (hf a) (hf b)

lemma Arc.join {p : Bool ×ₗ I → Prop} (h : Arc p) :
    Arc fun i ↦ p (half false i) ∨ p (half true i) := by
  rcases h with h|h
  · by_cases h₀ : ∃ i, p (half false i)
    · by_cases h₁ : ∃ i, p (half true i)
      · obtain ⟨i₀,h₀⟩ := h₀
        obtain ⟨i₁,h₁⟩ := h₁
        right
        rintro i j k ij jk hi hk (hj|hj)
        · exact hk (.inl (h (half_mono _ jk) (halves ..) hj h₁))

        · exact hi (.inr (h (halves ..) (half_mono _ ij) h₀ hj))
      · push Not at h₁
        left
        simpa only [h₁, or_false] using h.pull (half_mono false)
    · push Not at h₀
      left
      simpa only [h₀, false_or] using h.pull (half_mono true)
  · right
    simp only [not_or]
    exact fun _ _ _ ij jk hi hk ↦
      ⟨h.pull (half_mono false) ij jk hi.1 hk.1, h.pull (half_mono true) ij jk hi.2 hk.2⟩

lemma Arc.meet {p : Bool ×ₗ I → Prop} (h : Arc p) :
    Arc fun i ↦ p (half false i) ∧ p (half true i) := by
  simpa using h.not.join.not

lemma Interval.sep {p : Bool ×ₗ I → Prop} (h : Interval p) {i : I}
    (hi : p (half false i)) (hi' : p (half true i)) (j : I) :
    p (half false j) ∨ p (half true j) := by
  rcases le_total i j with ij|ij
  · exact .inl (h (half_mono _ ij) (halves ..) hi hi')
  · exact .inr (h (halves ..) (half_mono _ ij) hi hi')

lemma Arc.sep {p : Bool ×ₗ I → Prop} (h : Arc p) {i : I}
    (hi : p (half false i)) (hi' : p (half true i)) (j : I) :
    p (half false j) ∨ p (half true j) := by
  rcases h with h|h
  · exact h.sep hi hi' j
  · by_contra! H
    rcases h.sep H.1 H.2 i with H|H <;> contradiction


def Bitonic (x : I → α) := ∀ a : α, Arc fun i ↦ a ≤ x i

def Merges (l : List (Stage I)) : Prop :=
  ∀ {α : Type} [LinearOrder α] (x : I → α), Bitonic x → Monotone (run l x)

lemma bitonic {x : Bool ×ₗ I → α}
    (hl : Monotone fun i ↦ x (half false i))
    (hr : Antitone fun i ↦ x (half true i)) : Bitonic x := by
  intro a
  left
  intro i j k hij hjk hi hk
  obtain ⟨⟨b,j⟩,rfl⟩ := toLex.surjective j
  cases b
  · obtain ⟨⟨b,i⟩,rfl⟩ := toLex.surjective i
    cases b <;> simp [Prod.Lex.toLex_le_toLex, show ¬true < false from by decide] at hij
    exact hi.trans (hl hij)
  · obtain ⟨⟨b,k⟩,rfl⟩ := toLex.surjective k
    cases b <;> simp [Prod.Lex.toLex_le_toLex, show ¬true < false from by decide] at hjk
    exact hk.trans (hr hjk)

end Bitonic

def dup (flip : Bool) (s : Stage I) : Stage (Bool ×ₗ I) where
  mate i := half (ofLex i).1 (s.mate (ofLex i).2)
  hi i := if flip && (ofLex i).1 then !(s.hi (ofLex i).2) else s.hi (ofLex i).2
  mate_mate := by simp [half]
  hi_mate := by intro i; simp only [half, ofLex_toLex]; split <;> simp

def head : Stage (Bool ×ₗ I) where
  mate i := half (!(ofLex i).1) (ofLex i).2
  hi i := (ofLex i).1
  mate_mate := by simp [half]
  hi_mate := by intros; rfl


lemma dup_eq (l : List (Stage I)) (flip b : Bool) (h : ¬(flip && b) = true)
    (x : Bool ×ₗ I → α) :
    (fun i ↦ run (l.map (dup flip)) x (half b i)) = run l (fun i ↦ x (half b i)) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, run_cons]
    rw [ih]
    congr 1
    funext i
    simp only [dup, Stage.run, half, ofLex_toLex, h]
    rfl

lemma dup_dual (l : List (Stage I)) (x : Bool ×ₗ I → α) :
    (fun i ↦ run (l.map (dup true)) x (half true i)) =
      (run (α:=OrderDual α) l (fun i ↦ x (half true i))) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, run_cons]
    rw [ih]
    congr 1
    funext i
    cases h : s.hi i <;> simp [dup, Stage.run, half, h] <;> rfl

lemma head_false (x : Bool ×ₗ I → α) (i : I) :
    head.run x (half false i) = min (x (half false i)) (x (half true i)) := rfl

lemma head_true (x : Bool ×ₗ I → α) (i : I) :
    head.run x (half true i) = max (x (half false i)) (x (half true i)) := by
  rw [max_comm]; rfl


lemma Merges.double [LinearOrder I] {l : List (Stage I)} (h : Merges l) :
    Merges (head :: l.map (dup false)) := by
  intro α _ x hx
  let y b := fun i ↦ head.run x (half b i)
  have hm (b) : Monotone (run l (y b)) := by
    apply h
    intro a
    cases b
    · simpa only [y, head_false, le_min_iff] using (hx a).meet
    · simpa only [y, head_true, le_max_iff] using (hx a).join
  have hc (i j) : run l (y false) i ≤ run l (y true) j := by
    obtain ⟨e,he⟩ := run_perm l (y false)
    obtain ⟨f,hf⟩ := run_perm l (y true)
    rw [he,hf]
    simp only [y, head_false, head_true]
    exact le_max_iff.mpr ((hx _).sep (min_le_left ..) (min_le_right ..) _)
  simp only [run_cons]
  intro i j hij
  obtain ⟨⟨b,i⟩,rfl⟩ := toLex.surjective i
  obtain ⟨⟨c,j⟩,rfl⟩ := toLex.surjective j
  refine le_trans (congrFun (dup_eq l false b (by simp) (head.run x)) i).le ?_
  refine le_trans ?_ (congrFun (dup_eq l false c (by simp) (head.run x)) j).ge
  rcases Prod.Lex.toLex_le_toLex.mp hij with hbc|⟨hbc,hij⟩
  · change b < c at hbc
    cases b <;> cases c <;> try contradiction
    exact hc i j
  · change b = c at hbc
    subst c
    exact hm b hij


lemma Sorts.double [LinearOrder I] {l : List (Stage I)} {m : List (Stage (Bool ×ₗ I))}
    (h : Sorts l) (hm : Merges m) : Sorts (l.map (dup true) ++ m) := by
  intro α _ x
  rw [run_append]
  apply hm
  apply bitonic
  · rw [dup_eq l true false (by decide)]
    exact h _
  · rw [dup_dual]
    exact h (α:=OrderDual α) _

def Stage.map (e : I ≃ J) (s : Stage I) : Stage J where
  mate j := e (s.mate (e.symm j))
  hi j := s.hi (e.symm j)
  mate_mate := by simp
  hi_mate := by simp

lemma run_map (l : List (Stage I)) (e : I ≃ J) (x : J → α) (i : I) :
    run (l.map (Stage.map e)) x (e i) = run l (fun i ↦ x (e i)) i := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, run_cons, run_cons, ih]
    congr 2
    funext i
    simp [Stage.map, Stage.run]

variable [AddCommGroup G]

structure Good (G : Type) [AddCommGroup G] (n : ℕ) where
  I : Type
  [ord : LinearOrder I]
  [fin : Fintype I]
  card : Fintype.card I = 2 ^ n
  f : I → G
  inj : Function.Injective f
  closed : ∀ i j, f i + f j ∈ Set.range f
  m : List (Stage I)
  s : List (Stage I)
  mlen : m.length = n
  slen : s.length ≤ n ^ 2
  merges : Merges m
  sorts : Sorts s
  shifts : ∀ g, g ∈ m ∨ g ∈ s → ∃ d : G, ∀ i, f (g.mate i) = f i + d


attribute [local instance] Good.fin Good.ord

lemma good [Fintype G] (G2 : ∀ g : G, g + g = 0) (n : ℕ)
    (size : 2^n ≤ Fintype.card G) : Nonempty (Good G n) := by
  induction n with
  | zero =>
    exact ⟨{
      I := Fin 1, card := by simp, f := fun _ ↦ 0, inj := fun _ _ _ ↦ Subsingleton.elim ..,
      closed := fun i _ ↦ ⟨i,(zero_add _).symm⟩, m := [], s := [], mlen := rfl, slen := by decide,
      merges := fun _ _ i j _ ↦ le_of_eq (congrArg _ (Subsingleton.elim i j)),
      sorts := fun _ i j _ ↦ le_of_eq (congrArg _ (Subsingleton.elim i j)),
      shifts := by simp }⟩
  | succ n ih =>
    have hh : 2^n < Fintype.card G := by
      rw [pow_succ] at size
      have : 0 < 2^n := Nat.pow_pos (by decide)
      omega
    obtain ⟨g⟩ := ih hh.le
    have : ¬ Function.Surjective g.f := fun h ↦ by
      have := Fintype.card_le_of_surjective _ h
      rw [g.card] at this
      omega
    unfold Function.Surjective at this
    push Not at this
    obtain ⟨d, hd⟩ := this
    have ne (i j) : g.f i ≠ d + g.f j := by
      intro h
      obtain ⟨k,hk⟩ := g.closed i j
      rw [h, add_assoc, G2, add_zero] at hk
      exact hd k hk

    let f (x : Bool ×ₗ g.I) := (if (ofLex x).1 then d else 0) + g.f (ofLex x).2
    let m := head :: g.m.map (dup false)
    let : Fintype (Bool ×ₗ g.I) := Fintype.ofEquiv _ toLex
    refine ⟨{
      I := Bool ×ₗ g.I
      card := by rw [Fintype.card_congr ofLex]; simp [g.card, pow_succ']
      f := f
      inj := ?_
      closed := ?_
      m := m
      s := g.s.map (dup true) ++ m
      mlen := by simp [m,g.mlen]
      slen := by
        simp only [List.length_append, List.length_map, m, List.length_cons, g.mlen]
        have := g.slen
        simp only [sq, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at *
        omega
      merges := Merges.double g.merges
      sorts := Sorts.double g.sorts (Merges.double g.merges)
      shifts := ?_ }⟩
    · intro x y
      obtain ⟨⟨b,i⟩,rfl⟩ := toLex.surjective x
      obtain ⟨⟨c,j⟩,rfl⟩ := toLex.surjective y
      cases b <;> cases c <;> simp [f, g.inj.eq_iff, ne, fun i j ↦ Ne.symm (ne i j)]
    · intro x y
      obtain ⟨k,hk⟩ := g.closed (ofLex x).2 (ofLex y).2
      refine ⟨half ((ofLex x).1 ^^ (ofLex y).1) k, ?_⟩
      simp only [f, half, ofLex_toLex]
      rw [hk, add_add_add_comm (if (ofLex x).1 then d else 0)]
      congr 1
      cases (ofLex x).1 <;> cases (ofLex y).1 <;> simp [G2]

    · have h (s) (hs : s ∈ g.m ∨ s ∈ g.s) (b) :
          ∃ d : G, ∀ i, f ((dup b s).mate i) = f i + d := by
        obtain ⟨d',hd'⟩ := g.shifts _ hs
        exact ⟨d',fun i ↦ by simp [f,dup,half,hd',add_assoc]⟩
      intro s hs
      have : s ∈ m ∨ s ∈ _ := or_iff_not_imp_left.mpr fun hn ↦
        (List.mem_append.mp (hs.resolve_left hn)).resolve_right hn
      simp only [m,List.mem_cons,List.mem_map] at this
      rcases this with (rfl|⟨s,h',rfl⟩)|⟨s,h',rfl⟩
      · refine ⟨d, fun i ↦ ?_⟩
        rw [add_comm _ d]
        simp only [f,head,half,ofLex_toLex]
        rw [← add_assoc d]
        cases (ofLex i).1 <;> simp [G2]
      · exact h s (.inl h') _
      · exact h s (.inr h') _


public theorem exists_sorter (n : ℕ) (I : Type) [LinearOrder I] [Fintype I]
    (hc : Fintype.card I = 2^n) :
    ∃ l : List (Stage I), l.length ≤ n^2 ∧ Sorts l := by
  have h2 : ∀ g : Fin n → Fin 2, g + g = 0 := by
    intro g; funext i
    exact (show ∀ x : Fin 2, x+x=0 from by decide) (g i)
  obtain ⟨g⟩ := good h2 n (by simp)
  let e := (Fintype.orderIsoFinOfCardEq _ g.card).symm.trans
    (Fintype.orderIsoFinOfCardEq _ hc)
  refine ⟨_, (List.length_map (f:=Stage.map e.toEquiv)).le.trans g.slen, ?_⟩
  intro α _ x i j
  obtain ⟨i,rfl⟩ := e.toEquiv.surjective i
  obtain ⟨j,rfl⟩ := e.toEquiv.surjective j
  rw [run_map, run_map]
  exact fun hij ↦ g.sorts _ (e.le_iff_le.mp hij)

public theorem exists_sorter_xor (n : ℕ) (G : Type) [AddCommGroup G] [Fintype G]
    (hc : Fintype.card G = 2^n) (G2 : ∀ g : G, g + g = 0) :
    ∃ l : List (Stage G), ∃ rank : G ≃ Fin (2^n), l.length ≤ n^2 ∧
      (∀ s ∈ l, ∃ d : G, ∀ i, s.mate i = i + d) ∧
      (∀ {α : Type} [LinearOrder α] (x : G → α) (i j), rank i ≤ rank j →
        run l x i ≤ run l x j) := by

  obtain ⟨g⟩ := good G2 n hc.ge
  let e := Equiv.ofBijective g.f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨g.inj,g.card.trans hc.symm⟩)
  let r := (Fintype.orderIsoFinOfCardEq _ g.card).symm
  refine ⟨g.s.map (Stage.map e), e.symm.trans r.toEquiv, ?_, ?_, ?_⟩
  · simpa using g.slen
  · intro s hs
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp hs
    obtain ⟨d,hd⟩ := g.shifts s (.inr h)
    refine ⟨d, fun i ↦ ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    simp only [Stage.map, Equiv.symm_apply_apply]
    exact hd i
  · intro α _ x i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [run_map, run_map]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact fun hij ↦ g.sorts _ (r.le_iff_le.mp hij)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BN
