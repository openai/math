module

public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Generate
public import OAI.NumberTheory.Langlands.ED.Code.Slices

/-!
# Straightening argument for the unary pair presentation
-/

@[expose] public section

noncomputable section

/-!
## Words of theta translates
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

namespace Pair

/-- A possibly noncommutative word product. -/
def word {R : Type} [Monoid R] (F : P → R) (w : List P) : R :=
  (w.map F).prod

section
variable {R : Type} [Monoid R] (F : P → R)

@[simp] lemma word_nil : word F [] = 1 := rfl
@[simp] lemma word_cons (a w) : word F (a::w) = F a * word F w := rfl
@[simp] lemma word_append (w v) : word F (w++v) = word F w * word F v := by simp [word]

lemma word_perm (hc : ∀ x y, Commute (F x) (F y)) {w v} (h : w.Perm v) :
    word F w = word F v := by
  apply (h.map F).prod_eq'
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc

end

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]

attribute [local instance] finite

lemma bar_pair : IsPair (thetaBar : P → P → K0) where
  commute _ _ := mul_comm _ _
  deck x l hl := by
    funext y
    rw [Pi.smul_apply,smul_eq_mul,thetaBar,thetaBar, ← add_assoc, theta_deck _ hl,
      phase_add_right,phase_add_left]
    field_simp [phase_ne]
  relation u L := by
    apply slice_mem (F := fun x => thetaBar x * thetaBar (u-x)) _ L
    intro y
    have hp := UnaryProof.theta_shift y
    have hn := scale (UnaryProof.theta_shift (y+u)) (-1)
    have h := UnaryProof.mul hp hn
    norm_num at h
    convert Submodule.smul_mem _ ((phase u y)⁻¹) h using 1
    funext x
    simp only [Pi.mul_apply,thetaBar,Pi.smul_apply,smul_eq_mul]
    rw [← mul_div_mul_comm, ← phase_add_left, add_sub_cancel, add_comm y x,
      show y+(u-x) = -x + (y+u) by abel, div_eq_mul_inv, mul_comm _ (_⁻¹)]

abbrev bars := word (thetaBar : P → P → K0)

lemma bars_code (w : List P) : ∃ f ∈ code w.length w.sum, untwist w.sum f = bars w := by
  induction w with
  | nil =>
    simp only [List.length_nil,List.sum_nil, Nat.cast_zero]
    exact ⟨1,one_mem,untwist_zero _⟩
  | cons a w ih =>
    obtain ⟨f,hf,e⟩ := ih
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons, add_comm _ (1:ℤ)]
    refine ⟨_, UnaryProof.mul (UnaryProof.theta_shift a) hf, ?_⟩
    rw [untwist_mul,e]
    rfl

lemma bars_mem_int (w : List P) : bars w ∈ unary ((w.length:ℤ) : ℚ) := by
  obtain ⟨f,hf,e⟩ := bars_code w
  rw [← e]
  exact (mem_code.mp hf).2

lemma bars_op (w : List P) {l} (hl : Period l) :
    periodOp w.length l (bars w) = phase l w.sum ^ 2 • bars w := by
  obtain ⟨f,hf,e⟩ := bars_code w
  rw [← e, periodOp_untwist hf hl]

lemma bars_store {d : ℤ} {S : Submodule K0 (P → K0)}
    (h : ∀ w : List P, d = w.length → bars w ∈ S) : unary d ≤ S := by
  rcases lt_or_ge d 0 with hd|hd
  · rw [tower_neg (by exact_mod_cast hd : (d:ℚ) < 0)]
    exact bot_le
  have e : (d:ℚ) = Fintype.card (Fin d.toNat) := by
    rw [Fintype.card_fin]; exact_mod_cast (Int.toNat_of_nonneg hd).symm
  rw [e,tower_span,Submodule.span_le]
  rintro _ ⟨v,rfl⟩
  have hv := h (List.ofFn v) (by rw [List.length_ofFn]; omega)
  rw [SetLike.mem_coe]
  simpa only [bars,word,List.map_ofFn,List.prod_ofFn,Function.comp_apply] using hv

lemma bars_ext {R : Type} [AddCommGroup R] [Module K0 R] {d : ℤ}
    (L M : (P → K0) →ₗ[K0] R)
    (h : ∀ w : List P, d = w.length → L (bars w) = M (bars w))
    {f} (hf : f ∈ unary d) : L f = M f :=
  bars_store (S := L.eqLocus M) h hf

omit [Compatible] in
lemma bars_zero (w : List P) (x) :
    bars w x = 0 ↔ ∃ a ∈ w, Period (x+a) := by
  induction w with
  | nil => simp [bars]
  | cons a w ih =>
    change thetaBar a x * bars w x = 0 ↔ _
    rw [mul_eq_zero,ih,thetaBar_zero_iff]
    simp

end Pair

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Theta word anchors

For each possible weight class separately, choose d anchors with
different classes. We will represent words in the tower by a basis
of words with all anchors but one as factors. These words (for all
classes) are independent by evaluation at the negatives of the
anchors and by the period action.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

namespace Pair

structure Anchors (n : ℕ) (z : DeckMod) where
  u : P
  red_u : red u = z
  anchor : Fin n → P
  hi : Function.Injective (red ∘ anchor)
  ne : red (∑ i, anchor i) ≠ z

lemma Anchors.exists {n : ℕ} (hn : 0 < n) (z) : Nonempty (Anchors n z) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,hu⟩ := red_surjective z
  obtain ⟨a,h,h'⟩ := exists_generic_sum (Fin n) (gen_ne z)
  exact ⟨⟨u,hu,a,h,h'⟩⟩

namespace Anchors

variable {n : ℕ} {z : DeckMod} (A : Anchors n z)

def fixed (s : Finset (Fin n)) : List P :=
  sᶜ.toList.map A.anchor

def last (i : Fin n) : P :=
  A.u - (A.fixed {i}).sum

def standard (i : Fin n) : List P :=
  A.last i :: A.fixed {i}

lemma fixed_sum (s : Finset (Fin n)) :
    (∑ i ∈ s, A.anchor i) + (A.fixed s).sum = ∑ i, A.anchor i := by
  rw [fixed,Finset.sum_map_toList,Finset.sum_add_sum_compl]

lemma standard_sum (i : Fin n) : (A.standard i).sum = A.u := by
  rw [standard, List.sum_cons,last,sub_add_cancel]

lemma standard_length (i : Fin n) : (A.standard i).length = n := by
  rw [standard,fixed,List.length_cons,List.length_map,Finset.length_toList,Finset.card_compl,
    Fintype.card_fin,Finset.card_singleton]
  have := i.isLt
  omega

lemma fixed_step {s : Finset (Fin n)} {i} (hi : i ∈ s) :
    (A.fixed (s.erase i)).Perm (A.anchor i :: A.fixed s) := by
  have e : (s.erase i)ᶜ = insert i sᶜ := by ext; simp
  rw [fixed,e]
  exact (Finset.toList_insert (by simpa using hi : i ∉ sᶜ)).map _

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws]

lemma diagonal (i j : Fin n) :
    bars (A.standard j) (-A.anchor i) = 0 ↔ i ≠ j := by
  rw [bars_zero]
  constructor
  · rintro ⟨a,ha,h⟩ rfl
    rw [add_comm, ← sub_eq_add_neg, ← red_eq_iff] at h
    rcases List.mem_cons.mp ha with rfl|ha
    · apply A.ne
      rw [← A.fixed_sum {i},Finset.sum_singleton, map_add, ← h,
        ← map_add, last, sub_add_cancel, A.red_u]
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      have hne : j ≠ i := by simpa using hj
      exact hne (A.hi h)
  · intro hij
    refine ⟨A.anchor i, List.mem_cons.mpr (Or.inr ?_), by simp⟩
    exact List.mem_map.mpr ⟨i,by simpa using hij,rfl⟩

end Anchors

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]

lemma standards_independent {n} (A : ∀ z, Anchors n z) :
    LinearIndependent K0 (fun p : DeckMod × Fin n => bars ((A p.1).standard p.2)) := by
  let w (z : DeckMod) (l : lattice) := phase l (A z).u ^ 2
  have hw : Function.Injective w := by
    intro z z' he
    have h : red (A z).u = red (A z').u := by
      refine red_eq_iff.mpr ((detect _).mpr (fun l hl => ?_))
      have e : phase l (A z).u ^ 2 = phase l (A z').u ^ 2 := congrFun he ⟨l,hl⟩
      rw [phase_sub_right,div_pow,e,div_self (pow_ne_zero _ (phase_ne _ _))]
    simpa only [Anchors.red_u] using h
  apply eigen_separate (fun l : lattice => periodOp n l) (fun p => w p.1)
  · rintro l ⟨z,i⟩
    have h := bars_op ((A z).standard i) (mem_lattice.mp l.property)
    rwa [Anchors.standard_length,Anchors.standard_sum] at h
  · rintro ⟨z,i⟩
    refine ⟨LinearMap.proj (-(A z).anchor i),fun e => ((A z).diagonal i i).mp e rfl,?_⟩
    rintro ⟨z',j⟩ hne e
    have : z' = z := hw e
    subst z'
    exact ((A z).diagonal i j).mpr (fun he => hne (by rw [he]))

end Pair

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Pair straightening

Suppose the operators F satisfy the pair relations. If a linear map
on theta products sends every standard word to the corresponding word
in F, then it does this for every word. Indeed, if two or more factors
are still free, vary a pair of shifts with fixed sum: both expressions
restrict to sections of degree two. Interpolate at the anchors not yet
fixed, thereby fixing one more factor. With just two free factors,
the condition on the sum of the anchors ensures that the two samples
still suffice. With one free factor, we are done by a deck shift.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

namespace Pair

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]
variable {R : Type} [Ring R] [Algebra K0 R] {F : P → R} (h : IsPair F)
variable {M : (P → K0) →ₗ[K0] R}

include h

lemma step_deck {w : List P} {a b : P} (hab : red a = red b)
    (e : M (bars (b::w)) = word F (b::w)) :
    M (bars (a::w)) = word F (a::w) := by
  obtain ⟨l,hl,rfl⟩ : ∃ l, Period l ∧ a = b+l :=
    ⟨a-b,red_eq_iff.mp hab,(add_sub_cancel ..).symm⟩
  change M (thetaBar b * bars w) = F b * word F w at e
  change M (thetaBar (b+l) * bars w) = F (b+l) * word F w
  rw [bar_pair.deck b hl,h.deck b hl,smul_mul_assoc,smul_mul_assoc,map_smul,e]

lemma step_interp {v : P} {ι : Type} {t : ι → P} (hi : Function.Injective (eval 2 (-v) t))
    (w : List P)
    (e : ∀ i, M (bars (t i :: (v-t i) :: w)) = word F (t i :: (v-t i) :: w)) (x) :
    M (bars (x :: (v-x) :: w)) = word F (x :: (v-x) :: w) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K0 _).mp
  intro L
  let f y := L (M ((thetaBar y * thetaBar (v-y)) * bars w))
  let g y := L ((F y * F (v-y)) * word F w)
  have hf : f ∈ code 2 (-v) :=
    bar_pair.relation v ((L.comp M).comp (LinearMap.mulRight K0 (bars w)))
  have hg : g ∈ code 2 (-v) :=
    h.relation v (L.comp (LinearMap.mulRight K0 (word F w)))
  have he : (⟨f,hf⟩ : code 2 (-v)) = ⟨g,hg⟩ := by
    apply hi
    funext i
    change f (t i) = g (t i)
    unfold f g
    rw [mul_assoc,mul_assoc]
    exact congrArg L (e i)
  have hx : f x = g x := congrFun (congrArg Subtype.val he) x
  unfold f g at hx
  rw [mul_assoc,mul_assoc] at hx
  rw [map_sub,sub_eq_zero]
  exact hx

variable {n : ℕ} {z : DeckMod} (A : Anchors n z)

omit h in
lemma anchor_inj (s : Finset (Fin n)) (a b : P) (w : List P)
    (hc : w.length + 2 = s.card)
    (hw : red (a :: b :: (w ++ A.fixed s)).sum = z) :
    Function.Injective (eval 2 (-(a+b)) (fun i : s => A.anchor i)) := by
  have ht : Function.Injective (red ∘ fun i : s => A.anchor i) :=
    A.hi.comp Subtype.val_injective
  cases w with
  | cons _ _ =>
    refine eval_inj _ ht ?_
    rw [Fintype.card_coe, ← hc,List.length_cons]
    omega
  | nil =>
    have hc' : (2:ℤ) = Fintype.card s := by simp [← hc]
    apply (eval_iff _ ht hc').mpr
    rw [Finset.sum_coe_sort, ← red_eq_zero, map_add, map_neg]
    intro e
    apply A.ne
    rw [← A.fixed_sum s, map_add, neg_add_eq_zero.mp e |>.symm, ← map_add]
    simpa only [List.nil_append,List.sum_cons, ← add_assoc] using hw

lemma straighten (h0 : ∀ i, M (bars (A.standard i)) = word F (A.standard i))
    (s : Finset (Fin n)) (w : List P) (hc : w.length = s.card) (hp : 0 < s.card)
    (hw : red (w ++ A.fixed s).sum = z) :
    M (bars (w ++ A.fixed s)) = word F (w ++ A.fixed s) := by
  induction s using Finset.strongInductionOn generalizing w with | _ s ih =>
  rcases w with _ | ⟨a, _ | ⟨b,w⟩⟩
  · rw [List.length_nil] at hc; omega
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 from hc.symm)
    have he : red a = red (A.last i) := by
      rw [Anchors.last,map_sub,A.red_u,eq_sub_iff_add_eq, ← map_add]
      simpa using hw
    exact step_deck h he (h0 i)
  · have hi := anchor_inj A s a b w hc hw
    have e (i : s) :
        M (bars (A.anchor i :: (a+b-A.anchor i) :: (w ++ A.fixed s))) =
          word F (A.anchor i :: (a+b-A.anchor i) :: (w ++ A.fixed s)) := by
      let v := (a+b-A.anchor i) :: w
      have perm : (v ++ A.fixed (s.erase i)).Perm
          (A.anchor i :: (a+b-A.anchor i) :: (w ++ A.fixed s)) :=
        ((A.fixed_step i.property).append_left v).trans List.perm_middle
      have hc' : v.length = (s.erase i).card := by
        simp [v,Finset.card_erase_of_mem i.property,← hc]
      have he := ih (s.erase i) (Finset.erase_ssubset i.property)
        v hc' (by simp [← hc',v]) (by
          rw [perm.sum_eq,List.sum_cons,List.sum_cons, ← add_assoc,add_sub_cancel,add_assoc]
          simpa using hw)
      unfold bars at he
      rw [word_perm thetaBar bar_pair.commute perm, word_perm F h.commute perm] at he
      exact he
    simpa only [add_sub_cancel_left,List.cons_append] using step_interp h hi _ e a

lemma exists_word_eval (d : ℤ) :
    ∃ L : (P → K0) →ₗ[K0] R, ∀ w : List P, d = w.length → L (bars w) = word F w := by
  by_cases hd : 0 < d
  · have hn : 0 < d.toNat := by omega
    let B (z) := Classical.choice (Anchors.exists hn z)
    obtain ⟨L,hL⟩ := extend_independent (standards_independent B)
      (fun p => word F ((B p.1).standard p.2))
    refine ⟨L,fun w hw => ?_⟩
    let z := red w.sum
    have he : (B z).fixed Finset.univ = [] := by simp [Anchors.fixed]
    have hz := straighten (M := L) h (B z) (fun i => hL (z,i)) Finset.univ w
      (by rw [Finset.card_univ,Fintype.card_fin]; omega)
      (by simpa) (by rw [he,List.append_nil])
    rwa [he,List.append_nil] at hz
  · let L : (P → K0) →ₗ[K0] R :=
      (Algebra.linearMap K0 R).comp (LinearMap.proj 0)
    refine ⟨L,fun w hw => ?_⟩
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    change algebraMap K0 R 1 = 1
    exact map_one _

end Pair

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Pair presentation
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

namespace Pair

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]
variable {R : Type} [Ring R] [Algebra K0 R] {F : P → R}
variable {ev ev' : ℤ → (P → K0) →ₗ[K0] R}

lemma eval_word (h : Evaluates F ev) (w : List P) :
    ev w.length (bars w) = word F w := by
  induction w with
  | nil => simpa [bars] using h.one
  | cons a w ih =>
    have ha : thetaBar a ∈ unary ((1:ℤ):ℚ) := by simpa using bar_mem a
    change ev _ (thetaBar a * bars w) = F a * word F w
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℤ),
      h.mul ha (bars_mem_int w),h.theta,ih]

lemma eval_unique (h : Evaluates F ev) (h' : Evaluates F ev')
    {d : ℤ} {f} (hf : f ∈ unary d) : ev d f = ev' d f :=
  bars_ext _ _ (fun w hw => by rw [hw, eval_word h, eval_word h']) hf

lemma pair_forward (h : IsPair F) : ∃ ev, Evaluates F ev := by
  choose L hL using exists_word_eval h
  refine ⟨L, ?_, ?_, ?_⟩
  · exact hL 0 [] (by simp)
  · intro d e f g hf hg
    refine bars_ext ((L (d+e)).comp (LinearMap.mulRight K0 g))
      ((LinearMap.mulRight K0 (L e g)).comp (L d)) ?_ hf
    intro w hw
    change L _ (bars w * g) = L d (bars w) * L e g
    refine bars_ext ((L (d+e)).comp (LinearMap.mulLeft K0 (bars w)))
      ((LinearMap.mulLeft K0 (L d (bars w))).comp (L e)) ?_ hg
    intro v hv
    change L _ (bars w * bars v) = L d (bars w) * L e (bars v)
    rw [hL d w hw,hL e v hv]
    simpa [bars] using hL (d+e) (w++v) (by simp [hw,hv])
  · intro s
    simpa [bars] using hL 1 [s] (by simp)

lemma pair_back (h : Evaluates F ev) : IsPair F := by
  have p (x y) : ev 2 (thetaBar x * thetaBar y) = F x * F y := by
    rw [← h.theta x,← h.theta y]
    exact h.mul (d := 1) (e := 1) (by simpa using bar_mem x) (by simpa using bar_mem y)
  constructor
  · intro x y
    show F x * F y = F y * F x
    rw [← p, ← p, mul_comm]
  · intro x l hl
    rw [← h.theta,bar_pair.deck x hl,map_smul,h.theta]
  · intro u L
    simp_rw [← p]
    exact bar_pair.relation u (L.comp (ev 2))

end Pair

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code
