module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Script
public import OAI.Geometry.Langlands.EF.TemplateAPI
import OAI.Geometry.Langlands.EF.Template.Lemmas
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Cycles
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Offers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# From templates to optimizer

Construct spectral tile rules (the remaining BlockAPI input to `script`).
Use rounded finite demand patterns and integral supply offers. Length-test
hypothesis follows by Cauchy (`Offers`). Extreme exponents in the resulting
templates have coarse width controlled by the shift cost, and at other
exponents widths are controlled by aggregated offers.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

open Template Finset
open scoped Classical

/-! ## Translate packets to rules -/

variable {t : Tile}

private def pad {E V : Type} {p : E → Bool → V} {x : E → ℕ} {v : V}
    (s : Tile.Socket p x v) : Pegs x :=
  fun e b => if h : p e b = v then s ⟨(e,b),h⟩ else fun _ => false

private abbrev Pack (t : Tile) (x) := Packet t.dport t.sport x

private def stamp {x} (p : Pack t x) (r : p.records) : t.Stamp x where
  p := r.val.1.toNat
  n := (-r.val.1).toNat
  y := r.val.2
  table v a b := (p.gates r).table v (pad a) (pad b)
  ternary _ _ _ := (p.gates r).bound ..

private theorem shift {x} (p : Pack t x) (r : p.records) :
    (stamp p r).p + (stamp p r).n = r.val.1.natAbs := by
  simp only [stamp]; omega

set_option backward.isDefEq.respectTransparency.types false in
private theorem value {x} (p : Pack t x) (r : p.records) (a : Pegs x) :
    (stamp p r).value a = (p.gates r).value a := by
  rw [Tile.Stamp.value, Gates.value, finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun b _ => ?_
  rw [finprod_eq_prod_of_fintype]
  refine prod_congr rfl fun v _ => ?_
  unfold stamp
  dsimp only
  exact (p.gates r).agree (fun e b' h => by simp [pad, h])
    (fun e b' h => by simp [pad, h, paired])

private structure Fits (ρ : ℝ) (C M B : ℕ) {x} (p : Pack t x) : Prop where
  card : p.records.card ≤ ((∑ d, x d) + 2) ^ B
  shift (r : p.records) : r.val.1.natAbs ≤ B * ((∑ d, x d) + 1)
  width (r : p.records) : ∑ s, r.val.2 s ≤ C * (∑ d, x d) + B
  fine (r : p.records) : Fine ρ C M B (stamp p r)

private theorem translate {ρ : ℝ} {C M B : ℕ}
    (h : ∀ x, ∃ p : Pack t x, Fits ρ C M B p) :
    ∃ u : t.Rule, u.OK C B ∧ ∀ x i, Fine ρ C M B (u.stamp x i) := by
  choose p hp using h
  let n := fun x => Fintype.card (p x).records
  let e (x) : Fin (n x) ≃ (p x).records := (Fintype.equivFin _).symm
  let u : t.Rule := ⟨n,fun x i => stamp (p x) (e x i)⟩
  refine ⟨u,?_,fun x i => (hp x).fine (e x i)⟩
  constructor
  · intro x
    simpa [u,n] using (hp x).card
  · intro x i
    exact (shift _ _).trans_le ((hp x).shift _)
  · intro x i
    exact (hp x).width (e x i)
  · intro x a
    have hw : Tile.delta a = wireId a := by simp [Tile.delta, wireId]
    rw [hw, (p x).identity, finsum_eq_sum_of_fintype]
    symm
    refine Fintype.sum_equiv (e x) _ _ fun i => ?_
    rw [← value]
    have eq : ((u.stamp x i).p:ℤ) - (u.stamp x i).n = (e x i).val.1 := by
      simp only [u, stamp]
      omega
    rw [eq]
  · intro x a P
    obtain ⟨z,hz⟩ := integral_group _ _ _ ((p x).identity a) P
    refine ⟨z, ?_⟩
    rw [hz, finsum_eq_sum_of_fintype]
    symm
    refine Fintype.sum_equiv (e x) _ _ fun i => ?_
    rw [← value]; rfl

/-! ## Applying templates -/

private theorem prob (t : Tile) : Prob t.prob := ⟨t.prob_pos,t.prob_le_one⟩

/-- Packet record bounds from aggregated or coarse estimates. -/
private structure Caps (ρ : ℝ) (m : t.Dem → ℕ) (D M n : ℕ) {x} (p : Pack t x) : Prop where
  exp (r : p.records) : r.val.1.natAbs ≤ M*n
  total (r : p.records) : (∑ s, r.val.2 s) ≤ D*n
  good (r : p.records) : r.val.1.natAbs < M*n →
    held t r.val.2 ≤ (n:ℝ)^2 * budget t.Sup ρ m

variable {W : Distances} {ρ : ℝ}

private theorem templates_one
    (wn : ∀ V d, W V d → ∀ u v, 0 ≤ d u v) (tp : TemplatePrinciple W)
    (hr : 0 < ρ) (hs : t.Spectral W ρ) (m : t.Dem → ℕ) :
    ∃ D : ℕ, ∀ M : ℕ, 0 < M →
      ∃ b : ℕ, 0 < b ∧ ∀ n : ℕ, 0 < n → b ∣ n →
        ∀ x, (∀ i, x i ≤ n*m i) → ∃ p : Pack t x, Caps ρ m D M n p := by
  let I := Offer t.prob ρ m
  have : Finite I := (prob t).finite_offer ..
  let := Fintype.ofFinite I
  have : Nonempty I := (prob t).nonempty_offer hr _
  let y : I → t.Sup → ℕ := Subtype.val
  have len : LengthTest t.dport t.sport W m y := by
    intro d hd
    simp only [length, finsum_eq_sum_of_fintype]
    exact (prob t).dominate hr m _ _ (fun _ => wn _ _ hd _ _) (hs d hd)
  have link : Linked t.sport Set.univ :=
    fun f h => t.linked f (fun e => h e (Set.mem_univ e))
  let U := univ.sup (fun i => ∑ᶠ s, y i s)
  let d := 2 * (∑ᶠ e, m e) + U + 2
  refine ⟨Fintype.card t.Sup * d, fun M hM => ?_⟩
  obtain ⟨b,hb,h⟩ := tp t.dport t.sport Set.univ Set.univ_nonempty link m y len
    U (fun i => le_sup (f := fun i => ∑ᶠ s, y i s) (mem_univ i)) M 1 hM zero_lt_one
  refine ⟨b,hb,fun n hn hd x hx => ?_⟩
  obtain ⟨p,hp⟩ := h n hn hd x hx
  refine ⟨p, fun r => (hp _ r.2).exp, fun r => ?_, fun r hk => ?_⟩
  · rw [mul_assoc, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun s _ => (hp _ r.2).width s
  · obtain ⟨f,hf,_⟩ := (hp _ r.2).good hk
    rw [Nat.div_one] at hf
    exact (prob t).average f _ hf

private theorem templates
    (wn : ∀ V d, W V d → ∀ u v, 0 ≤ d u v) (tp : TemplatePrinciple W)
    (hr : 0 < ρ) (hs : t.Spectral W ρ) (K : ℕ) :
    ∃ D : ℕ, ∀ M : ℕ, 0 < M →
      ∃ b : ℕ, 0 < b ∧ ∀ n : ℕ, 0 < n → b ∣ n →
        ∀ (m : Pattern t.Dem K) x, (∀ i, x i ≤ n*m.val i) →
          ∃ p : Pack t x, Caps ρ m.val D M n p := by
  have := finite_pattern t.Dem K
  let := Fintype.ofFinite (Pattern t.Dem K)
  choose D h using fun m : Pattern t.Dem K => templates_one wn tp hr hs m.val
  refine ⟨univ.sup D,fun M hM => ?_⟩
  choose b hb h using fun m => h m M hM
  refine ⟨∏ m, b m, prod_pos (fun m _ => hb m), fun n hn hd m x hx => ?_⟩
  obtain ⟨p,hp⟩ := h m n hn ((dvd_prod_of_mem b (mem_univ m)).trans hd) x hx
  exact ⟨p,hp.exp,fun r => (hp.total r).trans
    (Nat.mul_le_mul_right _ (le_sup (f := D) (mem_univ m))), hp.good⟩

/-! ## Resource accounting and conclusion -/

private theorem poly (a b : ℕ) :
    ∃ k : ℕ, ∀ z n : ℕ, n ≤ z+b → a*n+1 ≤ (z+2)^k := by
  let c := a*(b+1)
  refine ⟨c+1,fun z n hn => ?_⟩
  rw [pow_succ]
  have h : n ≤ (b+1)*(z+1) := hn.trans (by rw [mul_add, add_mul]; omega)
  calc
    _ ≤ a*((b+1)*(z+1))+1 := Nat.add_le_add (Nat.mul_le_mul_left _ h) le_rfl
    _ ≤ (c+1)*(z+1) := by
      rw [← mul_assoc, add_mul c, one_mul]
      exact Nat.add_le_add le_rfl (by omega)
    _ ≤ _ := Nat.mul_le_mul
      ((show c+1 ≤ 2^c from Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_left (by omega) _)) (by omega)

private theorem fits (hr : 0 < ρ) (D M b E : ℕ) (hm : 0 < M) :
    ∃ B : ℕ, ∀ (m x : t.Dem → ℕ) (n : ℕ),
      n ≤ (∑ i, x i) + b →
      (n:ℝ)^2 * budget t.Sup ρ m ≤ 1.0004 * (ρ * energy x) + E →
      ∀ p : Pack t x, Caps ρ m D M n p → Fits ρ (max D (D^2)) M B p := by
  obtain ⟨k,hk⟩ := poly (2*M) b
  obtain ⟨l,hl⟩ := poly D b
  let s := Nat.card t.Sup
  let C := max D (D^2)
  let B := k+l*s + M*(b+1) + D*b + E
  refine ⟨B, fun m x n hn hbudget p hp => ?_⟩
  let z := ∑ i, x i
  constructor
  · calc
      _ ≤ (2*(M*n)+1)*(D*n+1)^s := p.card_le (fun r hr =>
        ⟨hp.exp ⟨r,hr⟩,fun e =>
          (single_le_sum (f := r.2) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans
            (hp.total ⟨r,hr⟩)⟩)
      _ ≤ (z+2)^k * ((z+2)^l)^s := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul (hk z n hn) (Nat.pow_le_pow_left (hl z n hn) _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by unfold B; omega)
  · intro r
    calc
      _ ≤ M*((b+1)*(z+1)) := (hp.exp r).trans
        (Nat.mul_le_mul_left _ (hn.trans (by rw [mul_add, add_mul]; omega)))
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by unfold B; omega)
  · intro r
    apply ((hp.total r).trans (Nat.mul_le_mul_left _ hn)).trans
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (by unfold B; omega)
  · intro r
    change held t r.val.2 ≤ 1.0004 * (ρ * energy x) + C * cost M (stamp p r)^2 + B
    rcases (hp.exp r).lt_or_eq with hk|hk
    · exact ((hp.good r hk).trans hbudget).trans (add_le_add
        (le_add_of_nonneg_right (by positivity)) (Nat.cast_le.mpr (by unfold B; omega)))
    · have he := energy_nonneg x
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      rw [cost, ← Nat.cast_add, shift, hk, Nat.cast_mul,
        mul_div_cancel_left₀ _ (by positivity : (M:ℝ) ≠ 0)]
      calc
        _ ≤ volume r.val.2 ^ 2 := (held_le ..).trans (energy_le _)
        _ ≤ ((D:ℝ)*n)^2 := pow_le_pow_left₀ (volume_nonneg _) (by
          unfold volume; exact_mod_cast hp.total r) _
        _ ≤ _ := by
          rw [mul_pow, ← Nat.cast_pow]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) (sq_nonneg _)

private theorem blocks (wn : ∀ V d, W V d → ∀ u v, 0 ≤ d u v)
    (tp : TemplatePrinciple W) : BlockAPI W := by
  intro t ρ hr hs
  obtain ⟨K,hK⟩ := patterns t.Dem t.Sup hr
  obtain ⟨D,hD⟩ := templates wn tp hr hs K
  refine ⟨max D (D^2), fun M hm => ?_⟩
  obtain ⟨b,hb,ht⟩ := hD M hm
  obtain ⟨E,hE⟩ := hK b hb
  obtain ⟨B,hB⟩ := fits (t := t) hr D M b E hm
  refine ⟨B,translate (fun x => ?_)⟩
  obtain ⟨n,hn,hd,hv,m,hx,he⟩ := hE x
  obtain ⟨p,hp⟩ := ht n hn hd m x hx
  exact ⟨p,hB m.val x n hv he p hp⟩

/-- The estimate/optimization block. -/
public theorem optimizer (W : Distances) (wn : ∀ V d, W V d → ∀ u v, 0 ≤ d u v)
    (tp : TemplatePrinciple W) (shapes : ShapeAPI W) :
    Nonempty Script :=
  script shapes (blocks wn tp)

end OAI.Geometry.Langlands.EF.Shrink.Estimate
