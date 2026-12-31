module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp
public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
public import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis

/-!
# Polar shades; a parity & tensor stencil argument

Algebraic engine for mask amplification (`Slots`): deriving an
annihilating stencil from one-slot stencils by tensoring and a parity
trick. `Valid.amplify` puts it together.

## Polar shades

The double annihilator of multiplicative generator sets on a hyperfinite
set. In the quiet case, parity on arbitrarily large subcubes will annihilate
the generators.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth.Polar

section

open Analysis.AsymptoticField Set Filter
open scoped Topology FastCol

variable [Scale] {α : Type}

lemma bounded_on {S : Hyper (Finset α)} {f : Hyper α → 𝓡} (hf : NearlyInternalOn f S.carrier) :
    ∃ C, 0 < C ∧ ∀ x ∈ S, ‖f x‖ ≤ C := by
  by_cases ne : ∃ x, x ∈ S
  · obtain ⟨F, hF⟩ := NearlyInternalOn.representing hf
    obtain ⟨y, hy, h⟩ : ∃ y ∈ S, ∀ x ∈ S, |F x| ≤ |F y| := by
      transfer i [ne]
      exact Finset.exists_max_image _ _ ne
    refine ⟨‖f y‖ + 1, by positivity, fun x hx => ?_⟩
    have le : |f x| ≤ |f y| := (hF _ hx).abs.le (hF _ hy).abs (h x hx)
    exact le_trans (by simpa [norm_abs_eq_norm] using norm_mono (abs_nonneg _) le)
      (le_add_of_nonneg_right (a := ‖f y‖) zero_le_one)
  · exact ⟨1, one_pos, fun x hx => (ne ⟨x, hx⟩).elim⟩

/-- Multiplicatively closed generators. -/
structure Seeds (α : Type) where
  has : (Hyper α → 𝓡) → Weight → Prop
  ni {f w} : has f w → NearlyInternal f
  mono {f u v} : has f u → u ≤ v → has f v
  one : has (fun _ => 1) 0
  mul {f g u v} : has f u → has g v → has (fun i => f i * g i) (u + v)

namespace Seeds
variable [Nonempty α]
variable (H : Seeds α) (S : Hyper (Finset α))

def pair (c f : Hyper α → 𝓡) : 𝓡 := S.sum (fun i => c i * f i)

/-- Double annihilator, among NI functions, on a hyperfinite test set. -/
def Hull (f : Hyper α → 𝓡) (w : Weight) : Prop :=
  NearlyInternal f ∧ ∀ (c : Hyper α → 𝓡), NearlyInternal c →
    (∀ g, H.has g w → pair S c g = 0) → pair S c f = 0

variable {f g : Hyper α → 𝓡} {w u : Weight}

lemma hull (hf : H.has f w) : H.Hull S f w :=
  ⟨H.ni hf, fun _ _ h => h f hf⟩

lemma hull_mono (hf : H.Hull S f w) (le : w ≤ u) : H.Hull S f u :=
  ⟨hf.1, fun c hc h => hf.2 c hc (fun g hg => h g (H.mono hg le))⟩

lemma move (c f g : Hyper α → 𝓡) :
    pair S (fun i => c i * f i) g = pair S c (fun i => f i * g i) := by
  simp [pair, mul_assoc]

lemma hull_mul (hf : H.Hull S f w) (hg : H.Hull S g u) :
    H.Hull S (fun i => f i * g i) (w + u) := by
  refine ⟨hf.1.mul hg.1, fun c hc h => ?_⟩
  -- Test successively in g and f against the other factor times c.
  have swap (x y : Hyper α → 𝓡) :
      pair S (fun i => c i * x i) y = pair S (fun i => c i * y i) x := by
    simp only [pair, mul_right_comm]
  rw [← move]
  refine hg.2 _ (hc.mul hf.1) (fun y hy => ?_)
  rw [swap]
  refine hf.2 _ (hc.mul (H.ni hy)) (fun x hx => ?_)
  rw [swap, move]
  exact h _ (H.mul hx hy)

variable {S} (hS : S.card.Small)
include hS

lemma hull_zero (v) : H.Hull S (fun _ => 0) v :=
  ⟨NearlyInternalOn.const _, fun _ _ _ => by simp [pair, Hyper.sum_zero hS.poly]⟩

lemma hull_const (a) : H.Hull S (fun _ => a) 0 := by
  refine ⟨NearlyInternalOn.const _, fun c hc h => ?_⟩
  have sum : S.sum c = 0 := by simpa [pair] using h _ H.one
  simpa [pair, sum, mul_comm a] using Hyper.sum_smul hS.poly hc.onSet a

lemma hull_add (hf : H.Hull S f w) (hg : H.Hull S g w) :
    H.Hull S (fun i => f i + g i) w := by
  refine ⟨hf.1.add hg.1, fun c hc h => ?_⟩
  simp only [pair, mul_add]
  rw [Hyper.sum_add hS.poly (hc.mul hf.1).onSet (hc.mul hg.1).onSet,
      ← pair, ← pair, hf.2 c hc h, hg.2 c hc h, zero_add]

lemma hull_closed {F : ℕ → Hyper α → 𝓡}
    (hf : ∀ n, H.Hull S (F n) w) (ht : TendstoUniformly F g atTop) : H.Hull S g w := by
  have hg : NearlyInternal g := niOn_of_tendstoUniformlyOn (fun n => (hf n).1) ht.tendstoUniformlyOn
  refine ⟨hg, fun c hc h => ?_⟩
  obtain ⟨C, hC, hb⟩ := bounded_on (S := S) hc.onSet
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp ht _ (div_pos hε hC)).exists
  rw [← sub_zero (pair S c g), ← (hf n).2 c hc h]
  have a := (hc.mul hg).mono (subset_univ S.carrier)
  have b := (hc.mul (hf n).1).mono (subset_univ S.carrier)
  rw [pair, pair, ← Hyper.sum_sub hS.poly a b]
  refine hS.norm_sum_le (a.sub b) hε.le fun x hx => ?_
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)).trans ?_
  rw [mul_comm, ← le_div_iff₀ hC, ← dist_eq_norm_sub]
  exact (hn x).le

/-- Closure under integral and summation. -/
lemma aggregate {X : Type} {X₀ : ℕ → Type} [Model X X₀] {T : Set X}
    {F : Hyper α → X → 𝓡}
    (hf : ∀ x ∈ T, H.Hull S (fun i => F i x) w)
    (hn : NearlyInternalOn (fun p => F p.1 p.2) (univ ×ˢ T))
    (op : (X → 𝓡) → 𝓡)
    (ni : NearlyInternal (fun i => op (F i)))
    (mul : ∀ f, NearlyInternalOn f T → ∀ a : 𝓡, op (fun x => a • f x) = a • op f)
    (zero : ∀ f, EqOn f (fun _ => 0) T → op f = 0)
    (swap : ∀ g : X → Hyper α → 𝓡,
      NearlyInternalOn (fun p => g p.1 p.2) (T ×ˢ S.carrier) →
      op (fun x => S.sum (g x)) = S.sum fun i => op fun x => g x i) :
    H.Hull S (fun i => op (F i)) w := by
  refine ⟨ni, fun c hc h => ?_⟩
  let g x i := c i * F i x
  have hg : NearlyInternalOn (fun p => g p.1 p.2) (T ×ˢ S.carrier) :=
    (hc.liftRight.mul hn.swapPair).mono (fun _ hp => ⟨hp.1, trivial⟩)
  refine Eq.trans ?_ ((swap g hg).symm.trans (zero _ (fun x hx => (hf x hx).2 c hc h)))
  exact Hyper.sum_congr hS.poly (fun i _ => (mul _ (hn.holdLeft (mem_univ i)) _).symm)

/-- The polar shade. -/
def shade (H : Seeds α) (hS : S.card.Small) : Shade (Hyper α) where
  fit := H.Hull S
  mono := H.hull_mono S
  zero := H.hull_zero hS
  const := H.hull_const hS
  add := H.hull_add hS
  mul := H.hull_mul S
  closed := H.hull_closed hS
  ci hf hn _ := H.aggregate hS hf hn _ (hn.ci (NearlyInternalOn.const _) (NearlyInternalOn.const _))
    (fun _ => intervalIntegral_smul) (fun _ e => by rw [intervalIntegral_congr e]; simp)
    (fun _ => intervalIntegral_hyperSum hS.poly)
  isum hf hn _ := H.aggregate hS hf hn _ hn.isum
    (fun _ => isum_smul) (fun _ e => by rw [isum_congr e]; simp) (by
      intro g hg
      simp only [Hyper.sum_isum]
      exact isum_comm (hg.compRight S.niOn_enum fun _ hp => hS.poly.enum_mem hp))

lemma hull_sum {β : Type} [Nonempty β] {T : Hyper (Finset β)}
    (hT : T.card.Poly) {F : Hyper α → Hyper β → 𝓡}
    (hf : ∀ x ∈ T, H.Hull S (fun i => F i x) w)
    (hn : NearlyInternalOn (fun p => F p.1 p.2) (univ ×ˢ T.carrier)) :
    H.Hull S (fun i => T.sum (F i)) w :=
  H.aggregate hS hf hn _ (NearlyInternalOn.hyperSum hT hn) (fun _ => Hyper.sum_smul hT)
    (fun _ e => (Hyper.sum_congr hT (fun _ hx => e hx)).trans (Hyper.sum_zero hT))
    (fun _ => Hyper.sum_comm hT hS.poly)

end Seeds

/-! ## Parity on subcubes -/

abbrev Bits := Hyper (Finset ℕ)

def clean : Bits := ⌜(∅ : Finset ℕ)⌝

def cube (k : Hyper ℕ) : Hyper (Finset (Finset ℕ)) :=
  ⌜(Finset.range ↧k).powerset⌝

def toggle (r : ℕ) (x : Finset ℕ) : Finset ℕ :=
  if r ∈ x then x.erase r else insert r x

def flip (r : ℕ) (x : Bits) : Bits := ⌜toggle r ↧x⌝

def rawSign (x : Bits) : Hyper ℝ := ⌜(-1 : ℝ) ^ (↧x).card⌝

def sign (x : Bits) : 𝓡 := (rawSign x).col

/-- Generator monoid: invariance under all sufficiently late standard flips. -/
def quietSeeds : Seeds (Finset ℕ) where
  has f _ := NearlyInternal f ∧ Quiet flip f
  ni hf := hf.1
  mono hf _ := hf
  one := ⟨NearlyInternalOn.const _, Eventually.of_forall fun _ _ => rfl⟩
  mul hf hg := ⟨hf.1.mul hg.1, (hf.2.and hg.2).mono fun _ h i => by simp only [h.1 i, h.2 i]⟩

namespace Parity

omit [Scale] in
private lemma flip_bij {k : Hyper ℕ} {r : ℕ} (hr : Hyper.std r < k) :
    BijOn (flip r) (cube k).carrier (cube k).carrier := by
  have mem : MapsTo (flip r) (cube k).carrier (cube k).carrier := by
    intro x hx
    change x ∈ cube k at hx
    change flip r x ∈ cube k
    transfer i [hx, hr]
    rw [Finset.mem_powerset] at hx ⊢
    unfold toggle
    split
    · exact (Finset.erase_subset ..).trans hx
    · exact Finset.insert_subset (Finset.mem_range.mpr hr) hx
  have twice : Function.Involutive (flip r) := by
    intro x
    transfer i
    dsimp only [toggle]
    split <;> simp_all
  exact ⟨mem, twice.injective.injOn, fun x hx => ⟨_, mem hx, twice x⟩⟩

private lemma mod_sign (x) : (rawSign x).Moderate := by
  refine (Hyper.slow_one.of_abs_le ?_).moderate
  transfer i
  change |(-1 : ℝ) ^ _| ≤ |1|
  rw [abs_pow]
  simp

lemma ni_sign : NearlyInternal sign :=
  NearlyInternalOn.hcol (show NearlyInternal rawSign by ni_hyper) (fun _ _ => mod_sign _)

private lemma flip_sign (r x) : sign (flip r x) = -sign x := by
  have h : rawSign (flip r x) = -rawSign x := by
    transfer i
    unfold toggle
    split
    · rename_i h
      nth_rw 2 [← Finset.insert_erase h]
      rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), pow_succ]
      simp
    · rw [Finset.card_insert_of_notMem (by assumption), pow_succ]
      simp
  rw [sign, sign, h, (mod_sign x).col_neg]

variable {k : Hyper ℕ}

def alt (k : Hyper ℕ) (f : Bits → 𝓡) := Seeds.pair (cube k) sign f

private lemma alt_zero (hbig : k.Big) (hs : (cube k).card.Small)
    {f : Bits → 𝓡} {w} (hf : quietSeeds.Hull (cube k) f w) : alt k f = 0 := by
  refine hf.2 sign ni_sign (fun g hg => ?_)
  obtain ⟨r, hr⟩ := hg.2.exists
  let y x := sign x * g x
  -- Pair terms by this invariant flip: sign reverses.
  have ny := (ni_sign.mul hg.1).mono (subset_univ (cube k).carrier)
  have e : (cube k).sum (fun x => -y x) = (cube k).sum y := by
    refine Hyper.sum_bij hs.poly hs.poly (.std (toggle r)) (flip_bij (hbig.gt r)) ny ?_
    intro x _
    change -(sign x * g x) = sign (flip r x) * g (flip r x)
    rw [flip_sign, hr, neg_mul]
  rw [Hyper.sum_neg hs.poly ny] at e
  exact neg_eq_self.mp e

lemma cube_small {n k : Hyper ℕ} (hs : (cube n).card.Small) (le : k ≤ n) :
    (cube k).card.Small := by
  apply hs.mono
  transfer i [le]
  simp only [Finset.card_powerset, Finset.card_range]
  exact Nat.pow_le_pow_right (by decide) le

/-- A response in the polar quiet shade (for each subcube), vanishing whenever
a standard bit is set, vanishes at the clean input as well.

Its parity test through `k` bits is zero at infinite `k` by polarity.
At finite `k`, it is the clean value. Thus the test's first difference is
identically zero. Telescope using NI; no explicit choice by overspill. -/
lemma clean_zero {n : Hyper ℕ} (hn : n.Big) (hp : n.Poly) (hs : (cube n).card.Small)
    (f : Bits → 𝓡)
    (hf : ∀ k ≤ n, quietSeeds.Hull (cube k) f 0)
    (hz : ∀ x (r : ℕ), Hyper.std r ∈ x → f x = 0) :
    f clean = 0 := by
  let p k := alt k f
  have high k (le : k ≤ n) (big : k.Big) : p k = 0 :=
    alt_zero big (cube_small hs le) (hf k le)
  have low (k : ℕ) : p (.std k) = f clean := by
    have mem : clean ∈ cube (.std k) := by transfer i; simp
    dsimp only [p, alt, Seeds.pair]
    rw [Hyper.sum_eq_single (cube_small hs (hn k)).poly mem ?_]
    · have h : rawSign clean = 1 := by transfer i; simp
      simp [sign, h]
    intro x hx ne
    obtain ⟨r, hr, le⟩ : ∃ r ∈ x, r ≤ Hyper.std k := by
      transfer i [hx, ne]
      obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      exact ⟨r, hr, (Finset.mem_range.mp (Finset.mem_powerset.mp hx hr)).le⟩
    obtain ⟨j, rfl⟩ := Hyper.std_of_le_std le
    rw [hz x j hr, mul_zero]
  have ni : NearlyInternalOn p {k | k ≤ n} :=
    NearlyInternalOn.hyperSum_var (S := cube) (by ni_hyper)
      (fun _ hk => (cube_small hs hk).poly)
      ((ni_sign.mul (hf n le_rfl).1).comp NearlyInternalOn.id.snd (fun _ _ => trivial))
  have zero (k) (hk : k ∈ n.range) : p (k + 1) - p k = 0 := by
    have le : k + 1 ≤ n := by transfer i [hk]; exact Finset.mem_range.mp hk
    have lk : k ≤ k + 1 := by transfer i; omega
    rcases Hyper.big_or_std k with h | ⟨j, rfl⟩
    · rw [high _ le (h.mono lk), high _ (lk.trans le) h, sub_self]
    · rw [show Hyper.std j + 1 = .std (j + 1) by transfer i; rfl, low, low, sub_self]
  have e := Hyper.sum_range_sub hp ni
  rw [Hyper.sum_congr hp.card_range zero, Hyper.sum_zero hp.card_range,
      high _ le_rfl hn, show p 0 = f clean from low 0] at e
  exact (sub_eq_zero.mp e.symm).symm

end Parity

end

/-!
## Tensor stencils

Simultaneous stencil in many lengths, its slicing identity, and
identification with the power stencil if input depends only on total
length.

First `Raw`: finite-dimensional algebra on representatives. Index slot
lengths in a box by tuples extended by zero (to avoid dependent types when
lifting to hyper-objects).
-/

open Polynomial

abbrev Tuple := ℕ → ℕ

namespace Raw

open Finset

def extend (n) : (Fin n → ℕ) ↪ Tuple where
  toFun x i := if h : i < n then x ⟨i, h⟩ else 0
  inj' := by
    intro x y h
    funext i
    simpa [i.isLt] using congrFun h i.val

def box (n q : ℕ) : Finset Tuple :=
  (Fintype.piFinset fun _ => range (q + 1)).map (extend n)

lemma card_box (n q) : (box n q).card = (q + 1) ^ n := by
  simp [box]

lemma mem_box {n q} {x : Tuple} :
    x ∈ box n q ↔ (∀ i, x i ≤ q) ∧ ∀ i, n ≤ i → x i = 0 := by
  rw [box, mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    replace hy : ∀ i, y i ≤ q := by simpa [Nat.lt_succ_iff] using hy
    constructor
    · intro i; by_cases h : i < n <;> simp [extend, h, hy]
    · intro i hi; simp [extend, hi.not_gt]
  · rintro ⟨hx, h0⟩
    refine ⟨fun i => x i, by simp [hx], ?_⟩
    funext i; by_cases h : i < n <;> simp [extend, h]
    exact (h0 _ (not_lt.mp h)).symm

def mass (n : ℕ) (x : Tuple) : ℕ := ∑ i ∈ range n, x i

lemma mass_le {n q x} (hx : x ∈ box n q) : mass n x ≤ n * q :=
  calc
    _ ≤ ∑ _i ∈ range n, q := sum_le_sum (fun _ _ => (mem_box.mp hx).1 _)
    _ = _ := by simp

def prodCoeff (s : Finset ℕ) (p : ℝ[X]) (x : Tuple) : ℝ :=
  ∏ i ∈ s, p.coeff (x i)

lemma poly (n : ℕ) (p : ℝ[X]) :
    p ^ n = ∑ x ∈ box n p.natDegree,
      monomial (mass n x) (prodCoeff (range n) p x) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, Finset.sum_pow']
  rw [box, sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, ← C_mul_X_pow_eq_monomial]
  rw [mass, prodCoeff, ← Fin.sum_univ_eq_sum_range, ← Fin.prod_univ_eq_prod_range]
  simp [extend]

def dot (p : ℝ[X]) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (p.natDegree + 1), p.coeff i * f i

def table (n : ℕ) (p : ℝ[X]) (f : Tuple → ℝ) : ℝ :=
  ∑ x ∈ box n p.natDegree, prodCoeff (range n) p x * f x

/-- Tensor stencil on a response depending only on total length. -/
lemma dot_pow (n : ℕ) (p : ℝ[X]) (f : ℕ → ℝ) :
    dot (p ^ n) f = table n p (fun x => f (mass n x)) := by
  rw [dot, natDegree_pow, poly]
  simp only [finsetSum_coeff, coeff_monomial, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp [ite_mul, mass_le hx]

open Function

lemma update_mem {n q x} (hx : x ∈ box n q) {r a} (hr : r < n) (ha : a ≤ q) :
    update x r a ∈ box n q := by
  obtain ⟨hb, h0⟩ := mem_box.mp hx
  refine mem_box.mpr ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases h : i = r <;> simp [h, hb, ha]
  · rw [update_of_ne (ne_of_gt (hr.trans_le hi))]
    exact h0 i hi

def face (n q r : ℕ) : Finset Tuple := (box n q).filter (fun x => x r = 0)

lemma prod_update {n r} (hr : r < n) p x a :
    prodCoeff (range n) p (update x r a) =
      prodCoeff ((range n).erase r) p x * p.coeff a := by
  rw [prodCoeff, ← prod_erase_mul _ _ (mem_range.mpr hr), update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

/-- Apply tensor stencil first in coordinate r, then in all others. -/
lemma slice {n r} (hr : r < n) (p : ℝ[X]) (f : Tuple → ℝ) :
    table n p f = ∑ x ∈ face n p.natDegree r, prodCoeff ((range n).erase r) p x *
      dot p (fun a => f (update x r a)) := by
  symm
  simp only [dot, Finset.mul_sum]
  rw [← sum_product']
  refine sum_nbij' (fun x => update x.1 r x.2) (fun y => (update y r 0, y r)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    exact update_mem (mem_filter.mp h₁).1 hr (Nat.le_of_lt_succ (mem_range.mp h₂))
  · intro y hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨update_mem hy hr (Nat.zero_le _),
      update_self ..⟩, mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_box.mp hy).1 _))⟩
  · intro x hx
    rw [update_idem, update_self, ← (mem_filter.mp (mem_product.mp hx).1).2]
    simp
  · intros; simp
  · intros; rw [prod_update hr, mul_assoc]

lemma prod_bound {n s p C} (hs : s ⊆ range n) (hc : 1 ≤ C)
    (h : ∀ i, |p.coeff i| ≤ C) (x) :
    |prodCoeff s p x| ≤ C ^ n := by
  rw [prodCoeff, abs_prod]
  calc
    _ ≤ ∏ _i ∈ s, C := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => h _)
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_pow_right₀ hc (by simpa using card_le_card hs)

end Raw

open Analysis.AsymptoticField Set

/-! ### Hyperfinite and projected forms -/

def box (n : Hyper ℕ) (p : Hyper ℝ[X]) := ⌜Raw.box ↧n (↧p).natDegree⌝

def mass (n : Hyper ℕ) (x : Hyper Tuple) := ⌜Raw.mass ↧n ↧x⌝

def put (x : Hyper Tuple) (r a : Hyper ℕ) := ⌜Function.update ↧x ↧r ↧a⌝

def prodCoeff (s : Hyper (Finset ℕ)) (p : Hyper ℝ[X]) (x : Hyper Tuple) :=
  ⌜Raw.prodCoeff ↧s ↧p ↧x⌝

variable {n : Hyper ℕ} {p : Hyper ℝ[X]}

lemma mass_le {x} (hx : x ∈ box n p) : mass n x ≤ (p.ipow n).natDegree := by
  transfer i [hx]
  rw [natDegree_pow]
  exact Raw.mass_le hx

lemma put_mem {x} (hx : x ∈ box n p) {r a} (hr : r < n) (ha : a ≤ p.natDegree) :
    put x r a ∈ box n p := by transfer i [hx, hr, ha]; exact Raw.update_mem hx hr ha

variable [Scale]

/-- Enough slots, but slow size (of box × cube) and product coefficients slow. -/
structure Valid (n : Hyper ℕ) (p : Hyper ℝ[X]) : Prop where
  big : n.Big
  small : n.Small
  count : ((2 * (p.natDegree + 1)).ipow n).Small
  limit : ∃ C : Hyper ℝ, 1 ≤ C ∧ (C.ipow n).Slow ∧ ∀ i, |p.coeffAt i| ≤ C

namespace Valid

lemma of_slot {j} (st : Excursion.SlotBound n j p) (hn : n.Big) (hs : n.Small) (hj : j.Small) :
    Valid n p := by
  refine ⟨hn, hs, hj.mono (le_trans ?_ st.space), st.limit⟩
  have h := hn.pos
  transfer i [h]
  exact Nat.le_mul_of_pos_left _ h

variable (v : Valid n p)
include v

lemma cube_count : (cube n).card.Small := by
  apply v.count.mono
  transfer i
  rw [Finset.card_powerset, Finset.card_range]
  exact Nat.pow_le_pow_left (by omega) _

lemma box_count : (box n p).card.Small := by
  apply v.count.mono
  transfer i
  rw [Raw.card_box]
  exact Nat.pow_le_pow_left (by omega) _

lemma degree : (p.natDegree + 1).Small := by
  apply v.count.mono
  have h := v.big.pos
  transfer i [h]
  refine le_trans ?_ (Nat.le_self_pow (by omega) _)
  omega

lemma coeff (i) : (p.coeffAt i).Slow := by
  obtain ⟨C, hc, b, h⟩ := v.limit
  refine b.of_abs_le ((h i).trans ?_)
  have hn := v.big.pos
  transfer j [hc, hn]
  exact le_trans (le_self_pow₀ hc hn.ne') (le_abs_self _)

private lemma prod_slow' (s : Hyper (Finset ℕ))
    (hs : ⌜↧s ⊆ Finset.range ↧n⌝.truth) (x : Hyper Tuple) :
    (prodCoeff s p x).Slow := by
  obtain ⟨C, hc, b, h⟩ := v.limit
  refine b.of_abs_le ?_
  transfer i [hs, hc, h]
  exact (Raw.prod_bound hs hc h _).trans (le_abs_self _)

lemma prod_slow (x) : (prodCoeff n.range p x).Slow :=
  v.prod_slow' _ (by transfer i; exact Finset.Subset.refl _) x

end Valid

/-- Pairing with the full tensor coefficient (product taken before projection). -/
def table (n : Hyper ℕ) (p : Hyper ℝ[X]) (f : Hyper Tuple → 𝓡) : 𝓡 :=
  Seeds.pair (box n p) (fun x => (prodCoeff n.range p x).col) f

/-- Pairing with the one-slot coefficient. -/
def dot (p : Hyper ℝ[X]) (f : Hyper ℕ → 𝓡) : 𝓡 :=
  Seeds.pair (p.natDegree + 1).range (fun i => (p.coeffAt i).col) f

namespace Valid
variable (v : Valid n p)
include v

def rawSum {α : Type} (S : Hyper (Finset α)) (F : Hyper (α → ℝ)) : Hyper ℝ :=
  ⌜∑ x ∈ ↧S, (↧F) x⌝

lemma dot_rep {f : Hyper ℕ → 𝓡} (F : Hyper (ℕ → ℝ))
    (hF : ∀ i ≤ p.natDegree, (F i).ProjectsTo (f i)) :
    (p.stencilDot F).ProjectsTo (dot p f) := by
  let G := ⌜fun i => (↧p).coeff i * (↧F) i⌝
  have eq : p.stencilDot F = rawSum (p.natDegree + 1).range G := by transfer i; rfl
  rw [eq]
  refine Hyper.projectsTo_sum v.degree.poly.card_range (fun i hi => ?_)
  rw [show G i = p.coeffAt i * F i by transfer j; rfl]
  exact (v.coeff i).moderate.represents.mul (hF i (by
    transfer j [hi]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

lemma table_rep {f : Hyper Tuple → 𝓡} (F : Hyper (Tuple → ℝ))
    (hF : ∀ x ∈ box n p, (F x).ProjectsTo (f x)) :
    ⌜Raw.table ↧n ↧p ↧F⌝.ProjectsTo (table n p f) := by
  let G := ⌜fun x => Raw.prodCoeff (Finset.range ↧n) ↧p x * (↧F) x⌝
  rw [show ⌜Raw.table ↧n ↧p ↧F⌝ = rawSum (box n p) G by transfer i; rfl]
  refine Hyper.projectsTo_sum v.box_count.poly (fun x hx => ?_)
  rw [show G x = prodCoeff n.range p x * F x by transfer i; rfl]
  exact (v.prod_slow x).moderate.represents.mul (hF x hx)

lemma kill_of_table {f : Hyper Tuple → 𝓡} {g : Hyper ℕ → 𝓡}
    (hz : table n p f = 0) (he : ∀ x ∈ box n p, g (mass n x) = f x) :
    (p.ipow n).Kills g := by
  intro F hF
  let G := ⌜fun x => (↧F) (Raw.mass ↧n x)⌝
  rw [show (p.ipow n).stencilDot F = ⌜Raw.table ↧n ↧p ↧G⌝ by
    transfer i; exact Raw.dot_pow .., ← hz]
  refine v.table_rep G (fun x hx => ?_)
  rw [show G x = F (mass n x) by transfer i; rfl, ← he x hx]
  exact hF _ (mass_le hx)

/-- Tensor stencil vanishes if every slice in one slot is annihilated. -/
lemma table_zero {f : Hyper Tuple → 𝓡} (hf : NearlyInternalOn f (box n p).carrier)
    {r} (hr : r < n) (hz : ∀ x ∈ box n p, dot p (fun a => f (put x r (min a p.natDegree))) = 0) :
    table n p f = 0 := by
  obtain ⟨F, hF⟩ := NearlyInternalOn.representing hf
  -- Apply Raw.slice and descend, using size and product bounds.
  let S := ⌜Raw.face ↧n (↧p).natDegree ↧r⌝
  let E := ⌜(Finset.range ↧n).erase ↧r⌝
  let G := ⌜fun x => Raw.prodCoeff ↧E ↧p x *
    Raw.dot ↧p (fun a => (↧F) (Function.update x ↧r a))⌝
  have hs : S.card.Poly := by
    apply v.box_count.poly.mono
    transfer i
    exact Finset.card_le_card (Finset.filter_subset ..)
  have tv := v.table_rep F hF
  rw [show ⌜Raw.table ↧n ↧p ↧F⌝ = rawSum S G by transfer i [hr]; exact Raw.slice hr ..] at tv
  have z (x : Hyper Tuple) (hx : x ∈ S) : (G x).ProjectsTo 0 := by
    have xb : x ∈ box n p := by transfer i [hx]; exact (Finset.mem_filter.mp hx).1
    let R := ⌜fun a => (↧F) (Function.update ↧x ↧r a)⌝
    have d : (p.stencilDot R).ProjectsTo 0 := by
      rw [← hz x xb]
      refine v.dot_rep R (fun a ha => ?_)
      rw [min_eq_left ha, show R a = F (put x r a) by transfer i; rfl]
      exact hF _ (put_mem xb hr ha)
    rw [show G x = prodCoeff E p x * p.stencilDot R by transfer i; rfl]
    simpa using (v.prod_slow' E (by transfer i; exact Finset.erase_subset ..)
      x).moderate.represents.mul d
  rw [← tv.col, rawSum, (Hyper.projectsTo_sum hs z).col, Hyper.sum_zero hs]

/-- The parity and tensor argument, abstracting the geometry of the
masks. Here `f c x` is the response with bit mask controlled by `c` and
extra lengths `x`. For slicing we offer the one varying length clamped at
the degree (irrelevant to that stencil, useful for choosing a shade). -/
lemma amplify (f : Bits → Hyper Tuple → 𝓡)
    (hn : NearlyInternalOn (Function.uncurry f) (univ ×ˢ (box n p).carrier))
    (mask : ∀ x ∈ box n p, ∀ k ≤ n, quietSeeds.Hull (cube k) (fun c => f c x) 0)
    (gap : ∀ c (r : ℕ), Hyper.std r ∈ c → ∀ x ∈ box n p,
      dot p (fun a => f c (put x (.std r) (min a p.natDegree))) = 0)
    (g : Hyper ℕ → 𝓡) (he : ∀ x ∈ box n p, f clean x = g (mass n x)) :
    (p.ipow n).Kills g := by
  refine v.kill_of_table ?_ (fun x hx => (he x hx).symm)
  refine Parity.clean_zero v.big v.small.poly v.cube_count (fun c => table n p (f c)) ?_ ?_
  · intro k le
    have hs := Parity.cube_small v.cube_count le
    refine quietSeeds.hull_sum hs v.box_count.poly ?_ ?_
    · intro x hx
      exact (quietSeeds.shade hs).const_mul _ (mask x hx k le)
    · exact (NearlyInternalOn.hcol (by ni_hyper; exact NearlyInternalOn.id.snd)
        (fun _ _ => (v.prod_slow _).moderate)).mul hn
  · intro c r hr
    exact v.table_zero (hn.holdLeft (mem_univ c)) (v.big.gt r) (gap c r hr)

end Valid

end VorticityPreparation.LaunchDepth.Polar

end

end OAI.MathematicalPhysics.NavierStokes
