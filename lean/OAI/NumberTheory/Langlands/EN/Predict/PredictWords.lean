module

public import OAI.NumberTheory.Langlands.EN.PhysicalBasic
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
import OAI.NumberTheory.Langlands.EN.Predict.PredictMatching
import OAI.NumberTheory.Langlands.EN.Sparse.SparseShift
import OAI.NumberTheory.Langlands.FinLaw.AEP
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Reading codes on words

Independent repetition on both sides of the bridge
(finite probability and geometry).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Predict

open Lab FinLaw _root_.Filter

abbrev sp (A : Lab finiteKit) : ℝ := Real.log (Nat.card A)

variable {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C)

lemma sp_nonneg (A : Lab finiteKit) : 0 ≤ sp A :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos)

lemma exp_sp (A : Lab finiteKit) : Real.exp (sp A) = Nat.card A :=
  Real.exp_log (by exact_mod_cast Nat.card_pos)

lemma entropy (p : Piece A B) : (unif A).entropy p = sp B := by
  rw [FinLaw.entropy, p.map_unif, shannon_unif]

abbrev joint := (unif A).entropy (fun a => (p a, q a))

abbrev Word (A : Lab finiteKit) (n : ℕ) := Lab.ofFinite (Fin n → A)

def copies (n : ℕ) : Piece (Word A n) (Word B n) :=
  Piece.ofUnif (fun x i => p (x i)) (by
    change (unif (Fin n → A)).map _ = unif (Fin n → B)
    rw [unif_pi, unif_pi, map_pi _ (fun _ => p)]
    simp only [p.map_unif])

lemma sp_word (B : Lab finiteKit) (n : ℕ) :
    sp (Word B n) = sp B * n := by
  change Real.log (Nat.card (Fin n → B)) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, mul_comm]

abbrev padded (n : ℕ) (D : Lab finiteKit) : Piece ((Word A n).prod D) (Word B n) :=
  (copies p n).comp (.fst ..)

variable (G : Geo finiteKit)

private def tail (A : Lab finiteKit) (n : ℕ) : Gate (Word A (n+1)) (A.prod (Word A n)) :=
  ⟨(Fin.consEquiv (fun _ => A)).symm, trivial⟩

private lemma push_tail (n : ℕ) :
    push (tail A n) (tag G (copies p (n+1))) = tag G p ⊗ₑ tag G (copies p n) := by
  rw [← tag_prod]
  refine push_tag G _ _ _ fun x y => ?_
  exact (tail B n).toEquiv.injective.eq_iff.symm

lemma copies_pairing (n : ℕ) :
    pairing (tag G (copies p n)) (tag G (copies q n)) =
      pairing (tag G p) (tag G q) * n := by
  induction n with
  | zero =>
    rw [tag_eq G (copies p 0) (.empty _) (fun _ _ =>
      ⟨fun _ => rfl, fun _ => funext fun i => Fin.elim0 i⟩), tag_empty, zero_pairing,
      Nat.cast_zero, mul_zero]
  | succ n ih =>
    rw [← pairing_push (tail A n), push_tail, push_tail, pairing_tens, ih]
    push_cast; ring

lemma padded_pairing (n : ℕ) (D : Lab finiteKit) :
    pairing (tag G (padded p n D)) (tag G (padded q n D)) =
      pairing (tag G p) (tag G q) * n := by
  rw [tag_comp, tag_comp, pairing_push, pairing_tens, pairing_zero, add_zero, copies_pairing]

private lemma sizes {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Lab finiteKit, sp D ∈ Set.Icc (a*n) (b*n) := by
  filter_upwards [Sparse.round_exp ha h] with n hn
  obtain ⟨N,hN,h₁,h₂⟩ := hn
  let : NeZero N := ⟨hN.ne'⟩
  refine ⟨.ofFinite (Fin N), ?_, ?_⟩ <;>
    rw [← Real.exp_le_exp, exp_sp] <;>
    rw [show Nat.card ↑(Lab.ofFinite (Fin N)) = N from Nat.card_fin _]
  exact h₁
  exact h₂

private lemma add_errors {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-a*n) + √(Real.exp (-b*n)) ≤ Real.exp (-γ*n) := by
  let g := min a (b/2)
  have hg : 0 < g := lt_min ha (by positivity)
  refine ⟨g/2, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (g/2)))] with n hn
  rw [← Real.exp_half, show -b*n/2 = -(b/2)*n by ring]
  calc
    _ ≤ Real.exp (-g*n) + Real.exp (-g*n) := by
      have : g ≤ a := min_le_left ..
      have : g ≤ b/2 := min_le_right ..
      gcongr
    _ ≤ _ := by
      rw [← mul_two, show -(g/2)*n = -g*n + n*(g/2) by ring, Real.exp_add]
      gcongr
      exact le_trans (by linarith [(div_le_iff₀ (half_pos hg)).mp hn])
        (Real.add_one_le_exp _)

abbrev Reliable (x : Piece A B) (y : Piece A C) (m : ℝ) : Prop :=
  ∃ f : B → C, (unif A).prob {a | f (x a) ≠ y a} ≤ m

lemma joint_code {c : ℝ} (hc : joint p q < c) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,
      ∃ (D : Lab finiteKit) (r : Piece ((Word A n).prod D) D),
        sp D ≤ c*n ∧
        Reliable r (padded p n D) (Real.exp (-γ*n)) ∧
        Reliable r (padded q n D) (Real.exp (-γ*n)) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hc
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  have hb0 : 0 ≤ b := (entropy_nonneg ..).trans (ha.trans hb).le
  let j (x : A) := (p x, q x)
  obtain ⟨δ, hδ, he⟩ := aep_small_set_map.{0,0,0} (unif A) j ha
  obtain ⟨γ, hγ, he'⟩ := add_errors hδ (sub_pos.mpr hb)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [sizes hb0 hb', he'] with n hn he''
  obtain ⟨D, hl, hu⟩ := hn
  obtain ⟨s, hs, hs'⟩ := he (Fin n)
  rw [Fintype.card_fin, mul_comm] at hs
  rw [Fintype.card_fin, ← unif_pi, mul_comm _ δ, ← neg_mul] at hs'
  let X (x : Word A n) := fun i => j (x i)
  obtain ⟨R, f, hR, hf⟩ := pack X s D
  have hratio : (s.card : ℝ) / Nat.card D ≤ Real.exp (-(b-a)*n) := by
    rw [← exp_sp D, show -(b-a)*n = a*n - b*n by ring, Real.exp_sub]
    gcongr
  have herr := hf.trans ((add_le_add hs' (Real.sqrt_le_sqrt hratio)).trans he'')
  refine ⟨D, Piece.ofUnif R hR, hu, ⟨fun d i => (f d i).1, ?_⟩,
    ⟨fun d i => (f d i).2, ?_⟩⟩
  · refine le_trans (prob_mono _ ?_) herr
    exact fun _ h e => h (funext fun i => congrArg Prod.fst (congrFun e i))
  · refine le_trans (prob_mono _ ?_) herr
    exact fun _ h e => h (funext fun i => congrArg Prod.snd (congrFun e i))

private lemma large_mass {r : ℝ} (hr : r < joint p q) :
    ∃ δ > 0, ∀ n : ℕ,
      let t := (unif (Word A n)).map (fun x => (copies p n x, copies q n x))
      t.prob {z | Real.exp (-r*n) < t z} ≤ Real.exp (-δ*n) := by
  let j (x : A) := (p x, q x)
  let m := (unif A).map j
  obtain ⟨δ, hδ, h⟩ := aep_large_mass.{0,0} m hr
  refine ⟨δ, hδ, ?_⟩
  intro n t
  let e : (Fin n → B × C) ≃ (Word B n × Word C n) :=
    Equiv.arrowProdEquivProdArrow ..
  have hm : FinLaw.pi (fun _ : Fin n => m) =
      (unif (Word A n)).map (fun x i => j (x i)) := by
    rw [show unif (Word A n) = _ from unif_pi (fun _ : Fin n => A), map_pi _ (fun _ => j)]
  have ht : t = (FinLaw.pi (fun _ : Fin n => m)).map e := by
    rw [hm, FinLaw.map_map]
    rfl
  have hn := h (Fin n)
  rw [Fintype.card_fin, mul_comm _ δ, ← neg_mul δ, mul_comm _ r, ← neg_mul] at hn
  rw [ht, prob_map]
  refine le_trans (prob_mono _ ?_) hn
  intro z hz
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz
  rw [map_apply_of_injective _ _ e.injective] at hz
  exact hz.le

lemma independent_bin {a : ℝ} (ha : 0 ≤ a) (ha' : sp C + a < joint p q) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,
      ∃ (D : Lab finiteKit) (z : Piece ((Word A n).prod D) D),
        sp D ∈ Set.Icc (a*n) (joint p q * n) ∧
        (unif _).Indep (padded q n D) z ∧
        Reliable (padded p n D) z (Real.exp (-γ*n)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between ha'
  obtain ⟨b, hb, hb'⟩ := exists_between (by linarith : a < r - sp C)
  obtain ⟨δ, hδ, he⟩ := large_mass p q hr'
  obtain ⟨γ, hγ, he'⟩ := add_errors hδ (by linarith : 0 < r - sp C - b)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [sizes ha hb, he'] with n hn he''
  obtain ⟨D, hl, hu⟩ := hn
  obtain ⟨Z,f,hZ,hf⟩ := split_bin (copies p n) (copies q n) (copies q n).map_unif
    (Real.exp_pos (-r*n)).le D
  have hsize : (Nat.card (Word C n) : ℝ) * Nat.card D * Real.exp (-r*n) ≤
      Real.exp (-(r - sp C - b) * n) := by
    rw [← exp_sp, ← exp_sp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, sp_word]
    linarith
  have hunif : (unif (Word A n × D)).map Z = unif D :=
    (map_map _ (fun x => (copies q n x.1, Z x)) Prod.snd).symm.trans
      (by rw [hZ, map_unif_snd])
  refine ⟨D, Piece.ofUnif Z hunif, ⟨hl, hu.trans ?_⟩, (Piece.indep_iff ..).mpr hZ, f,
    hf.trans ((add_le_add (he n) (Real.sqrt_le_sqrt hsize)).trans he'')⟩
  exact mul_le_mul_of_nonneg_right (by linarith [sp_nonneg C]) (by positivity)

end OAI.NumberTheory.Langlands.EN.Predict
