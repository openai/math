module

public import OAI.ArithmeticGeometry.Langlands.Pack.Bell
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Denominator ledgers

Coordinate denominators (number and function cases) and estimates of
LCM cost. If year costs are cheap, fixed ceilings can be imposed on
all denominator letters simultaneously at little cost.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack

open Filter Finset Real

structure Ledger (J Λ : Type) where
  r : Tariff Λ
  bill : J → Nat.Primes → Tokens Λ

namespace Ledger

open Analysis.Langlands NumberTheory.Langlands

variable {J Λ : Type} (L : Ledger J Λ)

def level (x : J × Λ) (p : Nat.Primes) := L.bill x.1 p x.2

structure Fit (B : ℝ → ℝ) : Prop where
  mono : Monotone B
  one : ∀ T, 1 ≤ B T
  bound : ∀ j p, L.r.cost (L.bill j p) ≤ B (stamp p)
  poly : Poly B

def low (Y : Ports) (j : J) := L.r.cost (Y.sup (L.bill j))

variable [Fintype J]

def total (Y : Ports) := univ.sup (fun j => Y.sup (L.bill j))

def price (Y : Ports) := L.r.cost (L.total Y)

def Cheap (S : Mask) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ), Huge (U.cls T) →
    Subpower (U.cls T).exp (U.cls (fun i => L.price (masked S (window (T i)))))

theorem sup_le_total (Y : Ports) (j : J) : Y.sup (L.bill j) ≤ L.total Y :=
  le_sup (f := fun j => Y.sup (L.bill j)) (mem_univ j)

theorem bill_le {Y : Ports} (j : J) {p} (hp : p ∈ Y) : L.bill j p ≤ L.total Y :=
  (le_sup hp).trans (L.sup_le_total Y j)

theorem total_le {Y : Ports} {d : Tokens Λ} (h : ∀ p ∈ Y, ∀ j, L.bill j p ≤ d) :
    L.total Y ≤ d := Finset.sup_le fun _ _ => Finset.sup_le fun p hp => h p hp _

theorem price_mono {Y Z : Ports} (h : Y ⊆ Z) : L.price Y ≤ L.price Z :=
  L.r.mono (L.total_le fun _ hp j => L.bill_le j (h hp))

theorem nonneg (Y : Ports) : 0 ≤ L.price Y := L.r.nonneg _

theorem low_le (Y : Ports) (j : J) : L.low Y j ≤ L.price Y :=
  L.r.mono (L.sup_le_total Y j)

theorem cover_cost {Y : Ports} {ι : Type} (grid : Finset ι) (d : ι → Tokens Λ)
    (h : ∀ p ∈ Y, ∀ j, ∃ i ∈ grid, L.bill j p ≤ d i) :
    L.price Y ≤ ∑ i ∈ grid, L.r.cost (d i) := by
  rw [← map_sum]
  apply L.r.mono
  apply L.total_le
  intro p hp j
  obtain ⟨i,hi,hd⟩ := h p hp j
  exact hd.trans (single_le_sum (fun _ _ => bot_le) hi)

theorem cover {Y : Ports} {ι : Type} (grid : Finset ι) (s : ι → Ports)
    (h : ∀ p ∈ Y, ∃ i ∈ grid, p ∈ s i) :
    L.price Y ≤ ∑ i ∈ grid, L.price (s i) := by
  apply L.cover_cost grid (fun i => L.total (s i))
  intro p hp j
  obtain ⟨i,hi,hp⟩ := h p hp
  exact ⟨i,hi,L.bill_le j hp⟩

theorem price_le (Y : Ports) (C : ℝ) (h : ∀ j, L.low Y j ≤ C) :
    L.price Y ≤ Fintype.card J * C := by
  apply (L.cover_cost univ (fun j => Y.sup (L.bill j))
    (fun _ hp j => ⟨j,mem_univ _,le_sup hp⟩)).trans
  simpa only [nsmul_eq_mul, card_univ] using!
    (sum_le_card_nsmul univ (L.low Y) C (fun j _ => h j))

variable {L} {B : ℝ → ℝ}

omit [Fintype J] in
theorem Fit.low (fit : L.Fit B) {Y : Ports} {T : ℝ} (h : ∀ p ∈ Y, stamp p ≤ T)
    (j : J) : L.low Y j ≤ Y.card * B T := by
  calc
    _ ≤ ∑ p ∈ Y, L.r.cost (L.bill j p) := by
      rw [← map_sum]
      exact L.r.mono (Finset.sup_le fun _ hp => single_le_sum (fun _ _ => bot_le) hp)
    _ ≤ _ := by
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul Y (fun p => L.r.cost (L.bill j p)) (B T)
          (fun p hp => (fit.bound _ _).trans (fit.mono (h p hp)))

theorem Fit.band (fit : L.Fit B) (s t : ℝ) :
    L.price (band s t) ≤ Fintype.card J * (exp t * B t) :=
  L.price_le _ _ (fun j => (fit.low (fun _ hp => (band_bounds hp).2) j).trans
    (mul_le_mul_of_nonneg_right (band_card ..) (le_trans zero_le_one (fit.one _))))

theorem Fit.crude (fit : L.Fit B) :
    ∀ᶠ t in atTop, ∀ s, L.price (Pack.band s t) ≤ exp (2*t) := by
  have e : ∀ᶠ t in atTop, Fintype.card J * (exp t * B t) ≤ exp (2*t) := by
    apply Growth.atTopReal
    intro U _ ht
    growth [ht, fit.poly.moderate (fun t => zero_le_one.trans (fit.one t)) ht]
  filter_upwards [e] with t ht
  exact fun s => (fit.band s t).trans ht

variable (L)

/-- All violations in Y on a finite set Q of letters have small mass. -/
theorem union_bound (Y : Ports) (E : Ports) (δ : ℝ)
    (h : ∀ x, mass (violations Y (L.level x) E) ≤ δ)
    (Q : Finset Λ) :
    ∃ exc : Ports, mass exc ≤ Fintype.card J * (Q.card : ℝ) * δ ∧
      ∀ p ∈ Y, p ∉ exc → ∀ j, ∀ x ∈ Q, L.bill j p x ≤ (L.total E) x := by
  let G := univ (α := J) ×ˢ Q
  let v x := violations Y (L.level x) E
  refine ⟨G.biUnion v, ?_, fun p hp pe j x hx => ?_⟩
  · refine (mass_biUnion ..).trans ?_
    simpa [G] using sum_le_card_nsmul G (fun x => mass (v x)) δ (fun x _ => h x)
  · have lo : L.bill j p x ≤ E.sup (L.level (j,x)) := by
      by_contra! hi
      exact pe (mem_biUnion.mpr ⟨(j,x), mem_product.mpr ⟨mem_univ _,hx⟩,
        mem_violations.mpr ⟨hp,hi⟩⟩)
    exact lo.trans (Finset.sup_le fun _ hq => L.bill_le j hq x)

variable {L}

theorem Cheap.frozen {S : Mask} (cheap : L.Cheap S) (cap : Caps S L.level) :
    ∃ (d : Tokens Λ) (ε : ℝ), 0 < ε ∧ ∀ᶠ T in atTop, ∃ exc : Ports,
      mass exc ≤ exp (-ε*T) ∧
      ∀ p ∈ masked S (window T), p ∉ exc → ∀ j, L.bill j p ≤ d := by
  obtain ⟨E, ε, εp, hi⟩ := cap
  let Q T := (L.total (masked S (window T))).support
  have rate : ∀ᶠ T in atTop,
      Fintype.card J * ((Q T).card : ℝ) * exp (-ε*T) ≤ exp (-(ε/2)*T) := by
    apply Growth.atTopReal
    intro U _ ht
    have size : ∀ᶠ T in U.f, ((Q T).card : ℝ) ≤ 2 * L.price (masked S (window T)) :=
      Eventually.of_forall fun _ => L.r.count _
    growth [cheap _ U _ ht, size, εp, ht]
  refine ⟨L.total E, ε/2, half_pos εp, ?_⟩
  filter_upwards [rate, hi] with T ht hi
  obtain ⟨exc, he, lo⟩ := L.union_bound _ _ _ hi (Q T)
  refine ⟨exc, he.trans ht, fun p hp pe j x => ?_⟩
  by_cases hx : x ∈ Q T
  · exact lo p hp pe j x hx
  · refine (L.bill_le j hp x).trans ?_
    rw [Finsupp.notMem_support_iff.mp hx]
    exact Nat.zero_le _

end Ledger

end OAI.ArithmeticGeometry.Langlands.Pack
