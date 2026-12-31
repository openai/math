module

public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.FinLaw.Map
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.Tables
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sparse shifts

A shift controlled from a register at temperature 0 into an anchor of
temperature 1 has bounded displacement when the driving variable has
alphabet of at most exponential size and exponentially rare non-default
values.

As in fixed:prediction we handle one block (small range relative to
rarity) by a diagonal table. Instead of the column-digit trick we use the
general postprocessing bound from `Tables`: the variable can be recovered
from a row plus a one-bit flag, at bounded cost when the row is hot. Likewise
for the column. Many blocks combined by postprocessing again.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Sparse

open Lab FinLaw

variable {A : Lab finiteKit} {G : Geo finiteKit}

/-- Every label admits an additive structure. -/
public theorem exists_addGroup (A : Lab finiteKit) : Nonempty (AddCommGroup A) := by
  let := Fintype.ofFinite A
  exact ⟨(Fintype.equivOfCardEq (ZMod.card (Fintype.card A)).symm).addCommGroup⟩

lemma embed {α β : Type} [Finite α] [Finite β]
    (h : Nat.card α ≤ Nat.card β) : Nonempty (α ↪ β) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  exact Function.Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card] using h)

abbrev fee (D : ALab finiteKit) (f : Map A D.lab) (x : State G A) : ℝ :=
  disp D f x (anchor G D.lab 1)

lemma post (C D : ALab finiteKit) (f : Map A C.lab) (g : Map A D.lab) (x : State G A)
    (r : C → D) (hr : ∀ a, r (f a) = g a) :
    fee D g x ≤ 16 * fee C f x := by
  let r' : Map C.lab D.lab := ⟨r, trivial⟩
  rw [show g = r'.comp f from (Map.ext hr).symm]
  have := control_finiteKit G
  exact Control.bound C f x 1 ((Shift.reg D).fiberGate.pull r')

lemma prod (C D : ALab finiteKit) (f : Map A C.lab) (g : Map A D.lab) (x : State G A) :
    fee (C.prod D) (f.pair g) x ≤ fee C f x + fee D g x := by
  unfold fee
  rw [anchor_prod G C.lab D.lab]
  exact disp_column_le ..

abbrev bit := ALab.ofFinite (ZMod 2)
def perDigit (G : Geo finiteKit) := 64 * √(rate G bit.lab)

lemma endpoint (S D : ALab finiteKit)
    (f r : Map S.lab D.lab) (d : D)
    (hf : ∀ a, f a ≠ d → r a = f a) (x : State G S.lab)
    (h : Low S (.id _) x (-1)) (hr : Low D r x 1) :
    fee D f x ≤ perDigit G := by
  classical
  let b : Map S.lab bit.lab := ⟨fun a => if f a = d then (0 : ZMod 2) else 1, trivial⟩
  calc
    fee D f x ≤ 16 * fee (D.prod bit) (r.pair b) x := by
      refine post _ _ _ _ _ (fun z => if z.2 = (0 : ZMod 2) then d else z.1) ?_
      intro a
      by_cases e : f a = d
      · rw [ite_eq_left]
        · exact e.symm
        · exact ite_eq_left e
      · rw [ite_eq_right]
        · exact hf a e
        · exact mt (fun hb => ((ite_eq_right e).symm.trans hb : (1 : ZMod 2) = 0)) one_ne_zero
    _ ≤ 16 * (fee D r x + fee bit b x) := by gcongr; exact prod ..
    _ ≤ perDigit G := by
      have := control_finiteKit G
      have H := (abs_le.mp (abs_disp_sub_le bit b x (anchor G _ 1) x (anchor G _ (-1)))).2
      rw [(h.all bit b).emit.disp_zero, dist_self, dist_anchor] at H
      norm_num at H
      unfold perDigit fee
      rw [hr.emit.disp_zero]
      linarith

lemma table (G : Geo finiteKit) (D : ALab finiteKit)
    (f : Map (A.prod (D.lab.prod D.lab)) D.lab) (d : D)
    (hf : ∀ a, f a ≠ d → a.2 = (f a, f a)) :
    fee D f (G := G) 0 ≤ perDigit G := by
  let := (exists_addGroup A).some
  -- Retain A.str literally. With ALab.ofFinite an auxiliary And.casesOn
  -- in the label can cause defeq trouble on private kernel recheck.
  let T : ALab finiteKit := { carrier := A, str := A.str, plus := .intro, minus := .intro }
  let S := T.prod (D.prod D)
  let x s t := anchor G A 0 ⊗ₑ anchor G D.lab s ⊗ₑ anchor G D.lab t
  let i := Map.id D.lab
  have hx s t (hs : -1 ≤ s) (ht : -1 ≤ t) : Low S (.id _) (x s t) (-1) :=
    (low_anchor G T (.id _) (by norm_num : (-1:ℝ) ≤ 0)).prod <|
      (low_anchor G D i hs).prod (low_anchor G D i ht)
  have hi := low_anchor G D i (le_refl (1:ℝ))
  have h₁ : fee D f (x 1 (-1)) ≤ perDigit G :=
    endpoint S D f ⟨fun a => a.2.1, trivial⟩ d (fun a h => congrArg Prod.fst (hf a h)) _
      (hx _ _ (by norm_num) le_rfl) ((hi.fst (anchor G D.lab (-1))).snd (anchor G A 0))
  have h₂ : fee D f (x (-1) 1) ≤ perDigit G :=
    endpoint S D f ⟨fun a => a.2.2, trivial⟩ d (fun a h => congrArg Prod.snd (hf a h)) _
      (hx _ _ le_rfl (by norm_num)) ((hi.snd (anchor G D.lab (-1))).snd (anchor G A 0))
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1:ℝ)/2 ≤ 1 := by norm_num
  have H := disp_interp_le D f (x 1 (-1)) (anchor G D.lab 1) (x (-1) 1)
    (anchor G D.lab 1) h0 h1
  have he : interp (x 1 (-1)) (x (-1) 1) (1/2) = 0 := by
    unfold x
    rw [interp_tens, interp_tens, interp_self, interp_anchor _ _ _ _ h0 h1,
      interp_anchor _ _ _ _ h0 h1]
    norm_num
  rw [he, interp_self] at H
  unfold fee at *
  linarith

lemma digit (G : Geo finiteKit) (D : ALab finiteKit) (f : Map A D.lab)
    (d : D) (s : Set A) (hf : ∀ a, f a ≠ d → a ∈ s)
    (hs : Nat.card s * (Nat.card D)^2 ≤ Nat.card A) :
    fee D f (G := G) 0 ≤ perDigit G := by
  let B := D.lab.prod D.lab
  let S := A.prod B
  have hb : Nat.card B = Nat.card D ^ 2 := (Nat.card_prod D D).trans (sq _).symm
  have : Nat.card (s × B) ≤ Nat.card A := by rwa [Nat.card_prod, hb]
  obtain ⟨j⟩ := embed this
  let i (a : s × B) : S := (a.1.1, a.2)
  let k (a : s × B) : S := (j a, (f a.1, f a.1))
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair i k
    (fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : S => z.2) h))
    (fun _ _ h => j.injective (congrArg Prod.fst h))
  let e' : Gate S S := ⟨e.symm, trivial⟩
  let g := f.comp (Map.fst A B)
  have hr (a : S) (ha : g (e.symm a) ≠ d) : a.2 = (g (e.symm a), g (e.symm a)) := by
    let b : s × B := (⟨_, hf _ ha⟩, (e.symm a).2)
    have : a = k b := (e.apply_symm_apply a).symm.trans (he b)
    exact congrArg Prod.snd this
  have h := table G D (g.comp e'.toMap) d hr
  unfold fee at h
  rw [← disp_push, push_zero, ← zero_tens_zero, disp_fst] at h
  exact h

lemma codes (G : Geo finiteKit) (s : Set A) (D : ALab finiteKit)
    (hs : Nat.card s * (Nat.card D)^2 ≤ Nat.card A)
    (m : ℕ) :
    ∃ C : ALab finiteKit, Nat.card C = Nat.card D ^ (m+1) ∧
      ∀ (f : Map A C.lab) (d : C), (∀ a ∉ s, f a = d) →
        fee C f (G := G) 0 ≤ (m+1 : ℝ) * perDigit G := by
  induction m with
  | zero =>
    refine ⟨D, by simp, fun f d h => ?_⟩
    simpa using digit G D f d s (fun a ha => by_contra fun e => ha (h a e)) hs
  | succ m ih =>
    obtain ⟨C, hc, h⟩ := ih
    refine ⟨C.prod D, ?_, fun f d hf => ?_⟩
    · exact (Nat.card_prod C D).trans (by rw [hc, ← pow_succ])
    · let f₁ : Map A C.lab := ⟨fun a => (f a).1, trivial⟩
      let f₂ : Map A D.lab := ⟨fun a => (f a).2, trivial⟩
      have h₁ := h f₁ d.1 (fun a ha => congrArg Prod.fst (hf a ha))
      have h₂ := digit G D f₂ d.2 s
        (fun a ha => by_contra fun e => ha (congrArg Prod.snd (hf a e))) hs
      exact (prod C D f₁ f₂ _).trans ((add_le_add h₁ h₂).trans_eq (by push_cast; ring))

lemma bound (G : Geo finiteKit) (T : ALab finiteKit) (f : Map A T.lab)
    (d : T) (m N : ℕ) (hN : 0 < N) (hc : Nat.card T ≤ N ^ (m+1))
    (hp : (unif A).prob {a | f a ≠ d} * N^2 ≤ 1) :
    disp T f 0 (anchor G T.lab 1) ≤ 16 * ((m+1 : ℝ) * perDigit G) := by
  let : NeZero N := ⟨hN.ne'⟩
  let D := ALab.ofFinite (ZMod N)
  have hD : Nat.card D = N :=
    (Nat.card_eq_fintype_card (α := ZMod N)).trans (ZMod.card N)
  let s := {a | f a ≠ d}
  obtain ⟨C, hC, h⟩ := codes G s D (by
    rw [prob_unif, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast Nat.card_pos),
      one_mul] at hp
    rw [hD]
    exact_mod_cast hp) m
  obtain ⟨i⟩ := embed (hc.trans_eq (by rw [hC, hD]) : Nat.card T ≤ Nat.card C)
  obtain ⟨r, hr⟩ := i.injective.hasLeftInverse
  let g : Map A C.lab := ⟨fun a => i (f a), trivial⟩
  exact (post C T g f 0 r (fun _ => hr _)).trans (mul_le_mul_of_nonneg_left
    (h g (i d) (fun a ha => congrArg i (not_not.mp ha))) (by positivity))

open _root_.Filter

public lemma round_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ Real.exp (a*n) ≤ N ∧ (N : ℝ) ≤ Real.exp (b*n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (b-a)))] with n hn
  refine ⟨_, Nat.ceil_pos.mpr (Real.exp_pos _), Nat.le_ceil _, ?_⟩
  refine (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_
  have h1 : 1 ≤ Real.exp (a*n) := Real.one_le_exp (by positivity)
  rw [show b*n = a*n + n*(b-a) by ring, Real.exp_add]
  have h2 : 2 ≤ Real.exp (n*(b-a)) := (Real.add_one_le_exp _).trans' (by
    linarith [(div_le_iff₀ (sub_pos.mpr hab)).mp hn])
  nlinarith

public theorem sparse_shift_bound (G : Geo finiteKit) {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (A : Lab finiteKit) (T : ALab finiteKit)
      (f : Map A T.lab) (d : T),
      (Nat.card T : ℝ) ≤ Real.exp (K*n) →
      (unif A).prob {a | f a ≠ d} ≤ Real.exp (-γ*n) →
      disp T f 0 (anchor G T.lab 1) ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (γ/4))
  rw [div_lt_iff₀ (by positivity)] at hm
  use 16 * ((m+1 : ℝ) * perDigit G)
  filter_upwards [round_exp (a := γ/4) (b := γ/2) (by positivity) (by linarith)] with
    n hn A T f d hT hp
  obtain ⟨N, hN, h₁, h₂⟩ := hn
  refine bound G T f d m N hN ?_ ?_
  · have : Real.exp (K*n) ≤ Real.exp (γ/4*n) ^ (m+1) := by
      rw [← Real.exp_nat_mul, ← mul_assoc, Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      linarith
    exact_mod_cast (hT.trans this).trans (pow_le_pow_left₀ (by positivity) h₁ (m+1))
  · refine (mul_le_mul hp (pow_le_pow_left₀ (by positivity) h₂ 2)
      (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -γ*n + (γ/2*n + γ/2*n) = 0 by ring,
      Real.exp_zero]

end OAI.NumberTheory.Langlands.EN.Sparse
