module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Prices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# One axis adapted: the row bases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Filter Matrix Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
open scoped Classical

abbrev Label (P : Pencil) (F : Level) := {x // P.Based x F}

variable {F : Level} {P : Pencil} {a : ℚ}

/-- Work over this (possibly non-normal) label field. -/
def labelField {E} (e : E ≤ F) (x : Label P F) : Shire where
  L := F
  K := E.toIntermediateField ⊔ home x.val
  le := sup_le (Level.le_iff.mp e) (home_le x.prop)

lemma finite_above (K : Type) [Field K] [NumberField K] [Places K] (p : Nat.Primes) :
    Set.Finite {v : FPlace K | v.below ℚ = ratPlace p} :=
  Set.finite_coe_iff.mp (inferInstance : Finite {v : FPlace K // v.below ℚ = ratPlace p})

def targets (K : Shire) (S : Finset Nat.Primes) :=
  (S.finite_toSet.biUnion (fun p _ ↦ finite_above K p)).toFinset


lemma targeted (K : Shire) {S : Finset Nat.Primes} {p} (hp : p ∈ S)
    (v : AbsPlace) (hv : v.base = .finite (ratPlace p)) :
    Target (targets K S) v := by
  obtain ⟨w,hw⟩ := K.finite (show ¬v.IsArch by simp [AbsPlace.IsArch,hv])
  refine ⟨w,?_,hw⟩
  rw [← K.below v,hw,Place.below_finite] at hv
  rw [targets,Set.Finite.mem_toFinset,Set.mem_iUnion₂]
  exact ⟨p,hp,Place.finite.inj hv⟩

/-- Fixed base and constant for the jet bases. -/
def base (h : P.IsFull) := (prices h).choose
def coeff (h : P.IsFull) := (prices h).choose_spec.choose
lemma fixed (h : P.IsFull) : Etalon P (base h) (coeff h) :=
  (prices h).choose_spec.choose_spec

/-- Charge through fraction y of jet depth, including a possible bounded tail at 1. -/
def quoteRate (h : P.IsFull) (x : P.Point) (a : ℚ) (y : ℝ) :=
  a * P.ht x + (a * y) * ((P.omegaHt x)⁺ + coeff h + 1 - log y)

/-- Coarser charge through fraction δ². -/
def rate (x : P.Point) (a : ℚ) (C δ : ℝ) := a * P.ht x + δ * C * (1+P.ht x)

lemma rate_nonneg {x : P.Point} {C δ : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    0 ≤ rate x a C δ := by
  have := P.ht_nonneg' x; unfold rate; positivity

def Markup (h : P.IsFull) (a : ℚ) (C : ℝ) :=
  ∀ x, ∀ δ ∈ Set.Ioc (0:ℝ) 1, quoteRate h x a (δ^2) ≤ rate x a C δ

lemma markup (h : P.IsFull) (ha : 0 < a) : ∃ C, 0 < C ∧ Markup h a C := by
  obtain ⟨B,p,b⟩ := h.omegaHt_le
  have := (fixed h).nonneg
  refine ⟨a * (B + coeff h + 2), by positivity, fun x δ hδ ↦ ?_⟩
  rw [quoteRate,rate,log_pow]
  have hl : δ * -log δ ≤ 1 - δ := by
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hδ.1)) hδ.1.le
    rwa [log_inv,mul_sub,mul_inv_cancel₀ hδ.1.ne',mul_one] at t
  have u := mul_le_of_le_one_left (posPart_nonneg (P.omegaHt x)) hδ.2
  have v := mul_le_of_le_one_left this hδ.2
  rw [add_le_add_iff_left]
  push_cast
  rw [pow_two, ← mul_assoc, mul_assoc (_ * δ), mul_comm (_:ℝ) δ, ← mul_assoc δ, mul_assoc (δ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ.1.le (by positivity))
  linarith [b x,hδ.1,P.ht_nonneg' x,mul_nonneg this (P.ht_nonneg' x)]


/-- Ready on a level with primes specified for local comparisons. -/
structure Drum (P : Pencil) (a : ℚ) (C : ℝ) (F : Level) (σ : Scale) (S : Finset Nat.Primes) where
  full : P.IsFull
  apos : 0 < a
  Cpos : 0 < C
  markup : Markup full a C
  le : base full ≤ F
  many : Nontrivial (Label P F)
  D : Label P F → ℕ
  R : Label P F → ℝ
  J : Label P F → ∀ n, Square P (P.power a (σ.k n))
  pos (x) : 0 < D x
  data (x n) : Engraved x.val (coeff full) (targets (labelField le x) S) (D x) (R x) (J x n)

theorem ready (h : P.IsFull) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ F in atTop, ∀ σ S, Nonempty (Drum P a C F σ S) := by
  obtain ⟨x,y,ne⟩ := exists_pair_ne P.Point
  obtain ⟨C,p,m⟩ := markup h ha
  refine ⟨C,p,?_⟩
  filter_upwards [eventually_ge_atTop (base h),P.eventually_based x,P.eventually_based y]
    with F le hx hy σ S
  choose D R pos get using fun z : Label P F ↦
    (fixed h).engrave (labelField le z) (targets _ S)
  choose J data using fun z n ↦ get z z.val le_rfl (P.power a (σ.k n))
  refine ⟨⟨h,ha,p,m,le,?_,D,R,J,pos,data⟩⟩
  exact ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun e ↦ ne (congrArg Subtype.val e)⟩⟩


namespace Drum

variable {σ : Scale} {C : ℝ} {S : Finset Nat.Primes} (d : Drum P a C F σ S)

def reel : Reel where
  a := a
  Label := Label P F
  many := d.many
  A n := P.HMon (P.power a (σ.k n))
  order _ := Fintype.equivFin _
  J := d.J

lemma defined (x n) : Defined F.toIntermediateField (d.J x n) :=
  fun i j ↦ (labelField d.le x).le ((d.data x n).over i j)

lemma unit (x n) {p} (hp : p ∈ S) (v : AbsPlace) (hv : v.base = .finite (ratPlace p)) :
    v.abs (d.J x n).det = 1 := (d.data x n).unit v (targeted _ hp v hv)

lemma unimodular {p} (hp : p ∈ S) : d.reel.Unimodular σ p :=
  fun x ↦ .of_forall (fun n ↦ d.unit x n hp)


lemma room {t : ℝ} (ht : t < a) :
    ∀ᶠ n in σ.f, σ.k n * t + (P.jetCost:ℝ) ≤ P.power a (σ.k n) * (P.deg:ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp σ.k_top).eventually
    (eventually_ge_atTop ((P.jetCost + (P.deg:ℝ)) / (a-t)))]
    with n hn
  rw [Function.comp_apply,div_le_iff₀ (sub_pos.mpr ht)] at hn
  linarith [P.power_lower a (σ.k n)]

lemma safe {t : ℝ} (ht : t < a) :
    ∀ᶠ n in σ.f, ⌊(σ.k n:ℝ)*t⌋₊ ≤ throughRows P (P.power a (σ.k n)) := by
  filter_upwards [room ht] with n hn
  unfold throughRows
  by_cases u : (σ.k n:ℝ)*t < 0
  · simp [Nat.floor_of_nonpos u.le]
  · exact Nat.le_sub_of_add_le (by
      exact_mod_cast (add_le_add (Nat.floor_le (le_of_not_gt u)) le_rfl).trans hn)


lemma picked (x : Label P F) {δ y : ℝ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hy : y ≤ δ ∨ δ = 1) :
    ∀ᶠ n in σ.f, ∀ i, d.reel.Pick σ y (n := n) i →
      (rung x.val i:ℝ) ≤ σ.k n * (a * δ) := by
  rcases hδ.2.eq_or_lt with rfl | lt
  · simp only [mul_one]
    exact .of_forall (fun n i _ ↦ calc
      _ ≤ (P.power a (σ.k n):ℝ) * P.deg := by exact_mod_cast (hit_rung _ _).le
      _ ≤ _ := (P.power_upper d.apos.le _).trans_eq (mul_comm ..))
  have le := hy.resolve_right lt.ne
  have ha : 0 < (a:ℝ) := by exact_mod_cast d.apos
  filter_upwards [safe (mul_lt_of_lt_one_right ha lt)] with n hn i pick
  have hi : index i < ⌊(σ.k n:ℝ)*((a:ℝ)*δ)⌋₊ :=
    lt_of_lt_of_le (pick.resolve_left (le.trans_lt lt).not_ge)
      (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left le ha.le) (Nat.cast_nonneg _)))
  rw [rung_eq d.full _ _ (hi.trans_le hn)]
  exact (Nat.cast_le.mpr hi.le).trans (Nat.floor_le (by have := hδ.1; positivity))


lemma rank_overhead (ha : 0 < a) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in σ.f, 2 * logRank P (P.power a (σ.k n)) + R ≤ σ.k n * ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (a:ℝ)
  have sl : Slow σ (fun n ↦ Fintype.card (P.HMon (P.power a (σ.k n)))) := by
    refine ((Slow.const σ b).mul σ.slow_k).mono ?_
    filter_upwards [(P.tendsto_card_hMon ha.le σ.k_top).eventually_le_const hb]
      with n hn
    rw [div_le_iff₀ (by exact_mod_cast σ.k_pos n)] at hn
    exact_mod_cast hn
  have t := ((Slow.iff_tendsto.mp sl).const_mul 2).add
    ((tendsto_const_nhds (x := R)).div_atTop σ.k_real)
  filter_upwards [t.eventually_le_const (show _ < ε by simpa)] with n hn
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by exact_mod_cast σ.k_pos n),
    mul_comm ε] at hn
  exact hn

lemma principal_le (x : Label P F) {δ : ℝ} (Pδ : 0 ≤ δ) (k : ℕ) :
    principal x.val (coeff d.full) (P.power a k) (k * (a * δ)) δ ≤
    k * quoteRate d.full x.val a δ := by
  have b := P.power_upper d.apos.le k
  have le := (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (show (1:ℝ) ≤ P.deg by exact_mod_cast P.deg_pos)).trans b
  rw [principal,quoteRate]
  linarith [mul_le_mul_of_nonneg_right b (P.ht_nonneg' x.val),mul_le_mul_of_nonneg_right le Pδ]


lemma costs_exact (x : Label P F) (y) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hy : y ≤ δ ∨ δ = 1) :
    d.reel.Costs σ F x y (quoteRate d.full x.val a δ) := by
  let M := d.reel.head σ x y
  have whole (n i j) (v : AbsPlace) (hv : ¬v.IsArch) : v.abs (M n i j) ≤ 1 := by
    unfold M Reel.head; rw [of_apply]
    split
    · exact (d.data x n).whole v hv i j
    · simp
  refine ⟨⟨.of_forall (fun n z ↦ ?_), ?_, ⟨{.infinite ratInf},.of_forall (fun n z w hw ↦
    whole _ _ _ _ (by simpa [AbsPlace.IsArch] using hw))⟩⟩,
    .of_forall (fun n i j ↦ isIntegral_of_abs_le_one (whole n i j))⟩
  · change M n _ _ ∈ _
    unfold M Reel.head; rw [of_apply]
    split
    · exact d.defined ..
    · simp
  intro v ε hε
  rw [Pole.smul_apply,Pole.H_inl]
  split
  · rw [mul_one]
    filter_upwards [d.picked x hδ hy,rank_overhead (P := P) d.apos (d.R x) ε hε] with n hn he z
    change v.abs (M n z.1 z.2) ≤ _
    unfold M Reel.head; rw [of_apply]
    split
    · rename_i hv hp
      refine ((d.data x n).price _ _ v hv _ (hn _ hp) δ hδ).trans (exp_le_exp.mpr ?_)
      linarith [d.principal_le x hδ.1.le (σ.k n)]
    · rw [map_zero]
      exact (σ.rad_pos ..).le
  · rename_i hv
    rw [mul_zero,zero_add]
    filter_upwards [σ.le_rad hε 1] with n hn z
    exact (whole _ _ _ _ hv).trans hn

lemma costs (x : Label P F) (y) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ≤ δ^2 ∨ δ = 1) :
    d.reel.Costs σ F x y (rate x.val a C δ) :=
  Allowed.mono (d.costs_exact x y ⟨pow_pos hδ.1 _, pow_le_one₀ hδ.1.le hδ.2⟩
    (hy.imp_right (fun h ↦ by rw [h,one_pow]))) (d.markup x.val _ hδ)

lemma costs_all (x : Label P F) (y) :
    d.reel.Costs σ F x y (rate x.val a C 1) :=
  d.costs x y ⟨zero_lt_one,le_rfl⟩ (.inr rfl)

lemma good : d.reel.Good σ F where
  pos := by change (0:ℝ) < a; exact_mod_cast d.apos
  card := P.tendsto_card_hMon d.apos.le σ.k_top
  allow x := by
    refine ⟨_, rate_nonneg (x := x.val) d.apos.le d.Cpos.le zero_le_one, ?_⟩

    rw [show d.reel.J x = d.reel.head σ x 1 by ext; simp [Reel.head,Reel.Pick]]
    exact d.costs_all x 1
  unit x := .of_forall (fun n ↦ (d.data x n).ne)
  free {ι} _ x y hx hy lt := by
    have ha : (0:ℝ) < a := by exact_mod_cast d.apos
    have sm (i) : y i < 1 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := y) (fun j _ ↦ hy j) (Finset.mem_univ i)) lt
    filter_upwards [room (P := P) (mul_lt_of_lt_one_right ha lt)] with n bound z
    let r (i : ι) := ⌊(σ.k n:ℝ)*((a:ℝ)*y i)⌋₊
    have cap : ∑ i, r i + P.jetCost ≤ P.power a (σ.k n) * P.deg := by
      have h : ∑ i, (r i:ℝ) ≤ (σ.k n:ℝ) * ((a:ℝ)*∑ i, y i) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ Nat.floor_le (by have : 0 ≤ y i := hy i; positivity)
      exact_mod_cast (add_le_add h le_rfl).trans bound
    obtain ⟨c,hc⟩ := interpolate d.full (Subtype.val_injective.comp hx)
      (fun i ↦ (d.data (x i) n).toFlag) r cap z
    exact ⟨c,fun i j hj ↦ hc _ _ (hj.resolve_left (sm i).not_ge)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Drum
