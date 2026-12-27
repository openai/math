module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Conv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Distant
import OAI.NumberTheory.BirchSwinnertonDyer.Variation


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

def shift (a : ℝ) (p : Profile) : Profile := p.U ⟨a,1⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase.shift (hp : Good F p) (a : ℝ) :
    Good F (shift a p) := hp.U _

theorem shift_zero (a : ℝ) : shift a 0 = 0 := U_zero _
theorem zero_shift (p : Profile) : shift 0 p = p := U_one _

theorem shift_shift (a b : ℝ) (p : Profile) : shift a (shift b p) = shift (a+b) p := by
  rw [shift, shift, shift, U_U]
  exact congrArg _ (TimeType.ext (add_comm ..) (one_mul _))

theorem shift_add (a : ℝ) (p q : Profile) : shift a (p + q) = shift a p + shift a q :=
  U_add ..

theorem convolve_shift (a : ℝ) (p q : Profile) :
    p.convolve (shift a q) = shift a (p.convolve q) := convolve_U ..

theorem shift_convolve (a : ℝ) (p q : Profile) :
    (shift a p).convolve q = shift a (p.convolve q) := U_time_convolve ..

/-! ### Support geometry -/

/-- Interval with center and radius. -/
def band (c R : ℝ) : Set ℝ := {x | |x - c| ≤ R}

theorem band_zero {x R : ℝ} : x ∈ band 0 R ↔ |x| ≤ R := by simp [band]

theorem on_shift {R : ℝ} (hp : p.RadialSupp R) (c : ℝ) :
    On (shift c p) (band c R) := by
  intro z hz
  rw [shift, U_apply] at hz
  exact hp _ (right_ne_zero_of_mul hz)

theorem on_band {R : ℝ} (hp : p.RadialSupp R) : On p (band 0 R) :=
  fun _ hz ↦ band_zero.mpr (hp _ hz)

theorem bands_apart (R S : ℝ) {a b : ℝ} (h : a ≠ b) :
    ∀ᶠ t in atTop, Disjoint (band (a*t) R) (band (b*t) S) := by
  have hab : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr h)
  filter_upwards [eventually_gt_atTop ((R+S)/|a-b|), eventually_ge_atTop 0] with t ht ht'
  refine Set.disjoint_left.mpr fun x hx hy ↦ not_lt_of_ge ?_ ((div_lt_iff₀' hab).mp ht)
  have hxy := abs_add_le (a*t-x) (x-b*t)
  rw [sub_add_sub_cancel, abs_sub_comm (a*t) x, ← sub_mul, abs_mul, abs_of_nonneg ht'] at hxy
  exact hxy.trans (add_le_add hx hy)

/-! ### Trains -/

variable {ι κ : Type*}

/-- A train of signals `f i`, with slopes `a i`. -/
def train [Fintype ι] (f : ι → Profile) (a : ι → ℝ) (t : ℝ) : Profile :=
  ∑ i, shift (a i * t) (f i)

variable {f : ι → Profile} {g : κ → Profile} {a : ι → ℝ} {b : κ → ℝ}

theorem good_train [Fintype ι] (hf : ∀ i, Good F (f i)) (a : ι → ℝ) (t) :
    Good F (train f a t) := Phase.sum fun i _ ↦ (hf i).shift _

theorem common_radius [Finite ι] (hf : ∀ i, Good F (f i)) :
    ∃ R, ∀ i, (f i).RadialSupp R := by
  choose r hr using fun i ↦ (hf i).compact
  obtain ⟨R,hR⟩ := (Set.finite_range r).bddAbove
  exact ⟨R, fun i ↦ RadialSupp.mono (hr i) (hR ⟨i,rfl⟩)⟩

theorem on_train [Fintype ι] {R : ℝ} (hf : ∀ i, (f i).RadialSupp R) (a : ι → ℝ) (t) :
    On (train f a t) (⋃ i, band (a i * t) R) := by
  intro z hz
  rw [train, Profile.sum_apply] at hz
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact Set.mem_iUnion.mpr ⟨i,on_shift (hf i) _ z hi⟩

/-! ### Pairing error -/

def err (F : Level) (P : Set Nat.Primes) (J : Set ℕ+) (p q : Profile) : ℝ :=
  primePair F P J p q - p.cross q

variable {J : Set ℕ+}

section

variable (P J)

theorem err_comm (p q) : err F P J p q = err F P J q p := by
  rw [err, primePair_comm, cross_comm, err]

theorem err_shift (p q) (a : ℝ) :
    err F P J (shift a p) (shift a q) = err F P J p q := by
  rw [err, shift, shift, primePair_U, cross_U, err]

theorem err_smul (hp : Good F p) (hq : Good F q) (c : ℝ) :
    err F P J (c • p) q = c * err F P J p q := by
  rw [err, primePair_smul_left,
    hp.bv.cross_smul_left hq.bv, err, mul_sub]

theorem err_zero (hp : Good F p) : err F P J 0 p = 0 := by
  simpa only [zero_smul, zero_mul] using err_smul P J hp hp 0

theorem err_add (hp : Good F p) (hq : Good F q) (hr : Good F r) :
    err F P J (p+q) r = err F P J p r + err F P J q r := by
  rw [err, primePair_add_left F P J hp.compact hq.compact hr.compact,
    hp.bv.cross_add_left hq.bv hr.bv, err, err]
  ring

theorem err_sum (hf : ∀ i, Good F (f i)) (hp : Good F p) (s : Finset ι) :
    err F P J (∑ i ∈ s, f i) p = ∑ i ∈ s, err F P J (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, err_zero P J hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      err_add P J (hf i) (Phase.sum fun j _ ↦ hf j) hp, ih]

end

variable (hP : Pᶜ.Finite) (hJ : {1,2} ⊆ J)
include hP hJ

theorem tendsto_err_shift (hp : Good F p) (hq : Good F q) (x y : ℝ) :
    Tendsto (fun t ↦ err F P J (shift (x*t) p) (shift (y*t) q))
      atTop (𝓝 (if x = y then err F P J p q else 0)) := by
  split
  next h =>
    subst y
    simp only [err_shift]
    exact tendsto_const_nhds
  next h =>
    have ht : Tendsto (fun t ↦ (y-x)*t) atTop (cocompact ℝ) := by
      rcases lt_or_gt_of_ne h with h|h
      · exact (tendsto_id.const_mul_atTop (sub_pos.mpr h)).mono_right atTop_le_cocompact
      · exact (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h)).mono_right atBot_le_cocompact
    apply ((hp.tendsto_primePair_sub_cross hq hP hJ).comp ht).congr'
    refine Eventually.of_forall fun t ↦ ?_
    change err F P J p (shift ((y-x)*t) q) = _
    rw [← err_shift P J p _ (x*t), shift_shift, sub_mul, add_sub_cancel]

variable [Fintype ι] [Fintype κ]

theorem tendsto_err_train_shift (hf : ∀ i, Good F (f i)) (hp : Good F p) (a : ι → ℝ) (x : ℝ) :
    Tendsto (fun t ↦ err F P J (shift (x*t) p) (train f a t))
      atTop (𝓝 (∑ i, if x = a i then err F P J p (f i) else 0)) := by
  apply (tendsto_finsetSum _ fun i _ ↦ tendsto_err_shift hP hJ hp (hf i) x (a i)).congr'
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [err_comm, train, err_sum P J (fun i ↦ (hf i).shift _) (hp.shift _)]
  exact Finset.sum_congr rfl fun i _ ↦ err_comm ..

theorem tendsto_err_train (hf : ∀ i, Good F (f i)) (hg : ∀ j, Good F (g j))
    (a : ι → ℝ) (b : κ → ℝ) :
    Tendsto (fun t ↦ err F P J (train f a t) (train g b t))
      atTop (𝓝 (∑ i, ∑ j, if a i = b j then err F P J (f i) (g j) else 0)) := by
  apply (tendsto_finsetSum _ fun i _ ↦ tendsto_err_train_shift hP hJ hg (hf i) b (a i)).congr'
  refine Eventually.of_forall fun t ↦ ?_
  exact (err_sum P J (fun i ↦ (hf i).shift _) (good_train hg b t) _).symm

theorem tendsto_err_train_cross (hf : ∀ i, Good F (f i)) (hg : ∀ j, Good F (g j))
    (hab : ∀ i j, a i ≠ b j) :
    Tendsto (fun t ↦ err F P J (train f a t) (train g b t)) atTop (𝓝 0) := by
  simpa [hab] using tendsto_err_train hP hJ hf hg a b

theorem tendsto_err_train_self (hf : ∀ i, Good F (f i)) (ha : Function.Injective a) :
    Tendsto (fun t ↦ err F P J (train f a t) (train f a t))
      atTop (𝓝 (∑ i, err F P J (f i) (f i))) := by
  classical
  simpa [ha.eq_iff] using tendsto_err_train hP hJ hf hf a a

end BSD.P2.Amplification


namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

open Set

/-! ### Half-unit grid -/

def bin (k : ℤ) : Set ℝ := Ico ((k:ℝ)/2) (((k:ℝ)+1)/2)

theorem mem_bin {x : ℝ} {k : ℤ} : x ∈ bin k ↔ ⌊2*x⌋ = k := by
  rw [bin, mem_Ico, Int.floor_eq_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

def piece (p : Profile) (k : ℤ) : Profile where
  toFun z := if ⌊2*z.t⌋ = k then p z else 0
  level' := by
    obtain ⟨K,hK⟩ := p.level
    refine ⟨K, fun {x y} h ↦ ?_⟩
    dsimp only
    rw [hK h, show x.t = y.t from congrArg (fun z : K.Time => z.t) h]
  meas g := Measurable.ite (by simp only [← mem_bin]; exact measurableSet_Ico)
    (p.meas g) measurable_const
  tail := p.tail.mono (fun z ↦ by split <;> simp)

theorem piece_apply (p k z) :
    piece p k z = if ⌊2*z.t⌋ = k then p z else 0 := rfl

theorem piece_ne {k : ℤ} {z : TimeAxis} (hz : piece p k z ≠ 0) :
    z.t ∈ bin k ∧ p z ≠ 0 := by
  rw [mem_bin]
  rw [piece_apply] at hz
  split at hz
  · exact ⟨by assumption, hz⟩
  · exact False.elim (hz rfl)

theorem piece_smul (p k) (c : ℝ) : piece (c • p) k = c • piece p k := by
  ext
  simp [piece_apply]

theorem good_piece (hp : Good F p) (k) : Good F (piece p k) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    rw [zero_apply, piece_apply]
    exact ite_nonneg (hp.nonneg z) le_rfl
  · obtain ⟨R,hR⟩ := hp.compact
    exact ⟨R, fun z hz ↦ hR z (piece_ne hz).2⟩
  · intro x y h
    have ht : x.t = y.t := congrArg (fun z : F.Time ↦ z.t) h
    rw [piece_apply, piece_apply, ht, hp.level h]
  · intro g
    apply (((hp.bv g).mono (subset_univ (bin k))).indicator ordConnected_Ico).congr
    intro t _
    simp [indicator, mem_bin, bal, piece_apply]

def grid (R : ℝ) : Finset ℤ := Finset.Icc ⌊2*(-R)⌋ ⌊2*R⌋

variable {R : ℝ}

theorem mem_grid {x : ℝ} (h : |x| ≤ R) : ⌊2*x⌋ ∈ grid R :=
  Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr; exact (abs_le.mp h).1),
    Int.floor_mono (by gcongr; exact (abs_le.mp h).2)⟩

theorem piece_out (hp : p.RadialSupp R) {k} (hk : k ∉ grid R) :
    piece p k = 0 := by
  ext z
  by_contra hz
  exact hk ((mem_bin.mp (piece_ne hz).1) ▸ mem_grid (hp z (piece_ne hz).2))

theorem sum_piece (hp : p.RadialSupp R) :
    ∑ k : grid R, piece p k = p := by
  rw [Finset.sum_coe_sort]
  ext z
  simp only [Profile.sum_apply, piece_apply, Finset.sum_ite_eq]
  by_cases hz : p z = 0
  · simp [hz]
  · exact _root_.ite_eq_left (mem_grid (hp z hz))

/-! ### Charges -/

/-- Sum of the piecewise constant terms (finite for profiles under consideration). -/
def charges (E : Profile → ℝ) (p : Profile) : ℝ :=
  ∑' k, ξ E (piece p k)

/-- Charge plus diagonal error for one car of a train. -/
def fare (F : Level) (A : Set Nat.Primes) (E : Profile → ℝ) (p : Profile) : ℝ :=
  charges E p + err F A univ p p / 2

namespace Bounds

variable (h : Bounds F P E) {A : Set Nat.Primes}
include h

private theorem val_zero : E 0 = 0 := by
  simpa using h.scale Phase.zero (le_refl 0)

theorem ξ_shift (hp : Good F p) (t : ℝ) : ξ E (shift t p) = ξ E p := by
  rw [ξ, shift, h.timeShift hp, mu_U, nu_U, mul_mul_mul_comm, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero, one_mul, ξ]

theorem charges_eq (hp : p.RadialSupp R) :
    charges E p = ∑ k : grid R, ξ E (piece p k) := by
  rw [charges, Finset.sum_coe_sort (grid R) (fun k ↦ ξ E (piece p k))]
  refine tsum_eq_sum fun k hk ↦ ?_
  simp [piece_out hp hk, ξ, h.val_zero]

theorem charges_scale (hp : Good F p) {c : ℝ} (hc : 0 ≤ c) :
    charges E (c • p) = c^2 * charges E p := by
  rw [charges, charges, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [piece_smul, ξ, h.scale (good_piece hp k) hc, mu_smul, nu_smul, ξ]
  ring

theorem fare_scale (A) (hp : Good F p) {c : ℝ} (hc : 0 ≤ c) :
    fare F A E (c • p) = c^2 * fare F A E p := by
  rw [fare, h.charges_scale hp hc, err_smul A _ hp (hp.smul hc),
    err_comm, err_smul A _ hp hp, fare]
  ring

variable {ι : Type} [Fintype ι] {f : ι → Profile} {a : ι → ℝ}

theorem extra_shifts {s : Set ℝ} {t : ι → Set ℝ}
    (hp : Good F p) (hf : ∀ i, Good F (f i))
    (hs : On p s) (ht : ∀ i, On (shift (a i) (f i)) (t i))
    (hst : ∀ i, Disjoint s (t i))
    (htt : Pairwise (fun i j ↦ Disjoint (t i) (t j)))
    (hA : A ⊆ P) (hd : ∀ l ∈ A, DeckFree (Real.log l) s) :
    let Y := ∑ i, shift (a i) (f i)
    E (p+Y) ≤ E p + primePair F A univ p Y + primePair F A univ Y Y / 2 +
      ∑ i, charges E (f i) := by
  obtain ⟨R,hR⟩ := common_radius hf
  let M (u : ι × (grid R)) := shift (a u.1) (piece (f u.1) u.2)
  let r (u : ι × (grid R)) := t u.1 ∩ {x | x - a u.1 ∈ bin u.2}
  have hY : ∑ u, M u = ∑ i, shift (a i) (f i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [M, shift, ← U_sum, sum_piece (hR i)]
  have hc : ∑ u, ξ E (M u) = ∑ i, charges E (f i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h.charges_eq (hR i)]
    exact Finset.sum_congr rfl fun k _ ↦ h.ξ_shift (good_piece (hf i) k) _
  dsimp only
  rw [← hY, ← hc]
  refine h.extra (M := M) (t := r) hp
    (fun u ↦ (good_piece (hf _) _).shift _) hs ?_
    (fun u ↦ (hst u.1).mono_right inter_subset_left) ?_ ?_ hA hd
  · intro u z hz
    simp only [M, shift, U_apply] at hz
    obtain ⟨ht',hne⟩ := piece_ne (right_ne_zero_of_mul hz)
    refine ⟨ht _ z ?_, ht'⟩
    rw [shift, U_apply]
    exact mul_ne_zero (Real.exp_ne_zero _) hne
  · rintro ⟨i,k⟩ ⟨j,l⟩ hne
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    by_cases hij : i = j
    · subst j
      have : k = l := Subtype.ext ((mem_bin.mp hx.2).symm.trans (mem_bin.mp hy.2))
      subst l
      exact hne rfl
    · exact Set.disjoint_left.mp (htt hij) hx.1 hy.1
  · intro u
    refine ⟨((u.2:ℤ):ℝ)/2 + a u.1, fun x hx ↦ ?_⟩
    have h' := hx.2
    simp only [_root_.Set.mem_ofPred_eq, bin, mem_Ico] at h'
    constructor <;> linarith

end Bounds

/-! ### Which primes to use -/

/-- Literal time support (pointwise; taking closure doesn't change diameter). -/
def times (p : Profile) : Set ℝ := {x | ∃ z, p z ≠ 0 ∧ z.t = x}

theorem on_times (p : Profile) : On p (times p) := fun z hz ↦ ⟨z,hz,rfl⟩

theorem times_zero : times 0 = ∅ := by ext; simp [times]

/-- Primes whose periods exceed the time diameter. -/
def long (P : Set Nat.Primes) (p : Profile) : Set Nat.Primes :=
  P ∩ {l | Metric.diam (times p) < Real.log l}

theorem long_zero (P) : long P 0 = P := by
  rw [long, times_zero, Metric.diam_empty, inter_eq_self_of_subset_left]
  intro l _
  exact Real.log_pos (by exact_mod_cast l.2.one_lt)

theorem cofinite_long (hP : Pᶜ.Finite) (p) : (long P p)ᶜ.Finite := by
  rw [long, compl_inter]
  refine hP.union ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (Metric.diam (times p)))
  refine ((finite_Iic n).preimage (f := fun l : Nat.Primes ↦ (l:ℕ))
    Subtype.val_injective.injOn).subset fun l hl ↦ ?_
  have := ((Real.log_le_iff_le_exp (by exact_mod_cast l.2.pos)).mp
    (not_lt.mp hl)).trans hn.le
  change (l:ℕ) ≤ n
  exact_mod_cast this

theorem deckFree_of_diam (hp : p.Compact) (l : Nat.Primes) (hl : l ∈ long P p) :
    DeckFree (Real.log l) (times p) := by
  have hd : 0 < Real.log l := Real.log_pos (by exact_mod_cast l.2.one_lt)
  have hb : Bornology.IsBounded (times p) := by
    obtain ⟨R,hR⟩ := hp
    apply (isCompact_Icc (a := -R) (b := R)).isBounded.subset
    rintro x ⟨z,hz,rfl⟩
    exact abs_le.mp (hR z hz)
  intro x hx y hy n hn
  have hxy := (Metric.dist_le_diam_of_mem hb hx hy).trans_lt hl.2
  rw [Real.dist_eq, hn, abs_mul, abs_of_pos hd] at hxy
  have : |(n:ℝ)| < 1 := (mul_lt_mul_iff_left₀ hd).mp (by simpa using hxy)
  have : |n| < 1 := by exact_mod_cast this
  rw [abs_lt] at this
  have : n = 0 := by omega
  subst n
  simpa [sub_eq_zero] using hn

/-! ### Defect and the fare estimate -/

def D (E : Profile → ℝ) (p : Profile) : ℝ :=
  E p - p.energy

namespace Bounds

variable (h : Bounds F P E)
include h

theorem D_zero : D E 0 = 0 := by rw [D, h.val_zero, energy_zero, sub_self]

theorem D_scale (hp : Good F p) {c : ℝ} (hc : 0 ≤ c) : D E (c • p) = c^2 * D E p := by
  rw [D, h.scale hp hc, energy_smul, D, mul_sub]

variable {ι : Type} [Fintype ι] {f : ι → Profile} {a : ι → ℝ}

theorem D_add_train (hp : Good F p) (hf : ∀ i, Good F (f i)) (ha : Function.Injective a)
    (hne : p = 0 ∨ ∀ i, 0 ≠ a i)
    {C : ℝ} (hC : D E p + ∑ i, fare F (long P p) E (f i) < C) :
    ∀ᶠ t in atTop, D E (p + train f a t) < C := by
  let A := long P p
  let d := err F A univ
  have hA : Aᶜ.Finite := cofinite_long h.cofinite p
  have hx : Tendsto (fun t ↦ d p (train f a t)) atTop (𝓝 0) := by
    have he (i) : (if 0 = a i then d p (f i) else 0) = 0 := by
      split
      next hi =>
        have hp0 : p = 0 := hne.resolve_right (fun hn ↦ hn i hi)
        subst p
        exact err_zero _ _ (hf i)
      next => rfl
    have := tendsto_err_train_shift hA (subset_univ _) hf hp a 0
    rw [Finset.sum_eq_zero (fun i _ ↦ he i)] at this
    simpa only [zero_mul, zero_shift] using this
  have hy := tendsto_err_train_self hA (subset_univ _) hf ha
  have hlt : ∀ᶠ t in atTop,
      D E p + d p (train f a t) + ((∑ i, charges E (f i)) + d (train f a t) (train f a t) / 2) < C := by
    apply ((hx.const_add _).add ((hy.div_const 2).const_add _)).eventually_lt_const
    simpa only [fare, Finset.sum_add_distrib, ← Finset.sum_div, add_zero] using hC
  obtain ⟨R,hR⟩ := common_radius hf
  have hp' : ∀ᶠ t in atTop, ∀ i, Disjoint (times p) (band (a i*t) R) := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases hne with h0|h0
    · simp [h0, times_zero]
    obtain ⟨S,hS⟩ := hp.compact
    filter_upwards [bands_apart S R (h0 i)] with t ht
    rw [zero_mul] at ht
    apply ht.mono_left
    rintro _ ⟨z,hz,rfl⟩
    exact on_band hS z hz
  have hf' : ∀ᶠ t in atTop, ∀ i j, i ≠ j → Disjoint (band (a i*t) R) (band (a j*t) R) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      eventually_all.mpr fun hij ↦ bands_apart _ _ (ha.ne hij)
  filter_upwards [hlt, hp', hf'] with t ht hpt hft
  apply lt_of_le_of_lt _ ht
  rw [D, D, energy_add]
  simp only [d, err, cross_self]
  have hbound := h.extra_shifts hp hf (on_times p) (fun i ↦ on_shift (hR i) (a i*t)) hpt
    (fun {_ _} ↦ hft _ _) (show A ⊆ P from inter_subset_left) (deckFree_of_diam hp.compact)
  change E (p + train f a t) ≤ E p + primePair F A univ p (train f a t) +
    primePair F A univ (train f a t) (train f a t)/2 + _ at hbound
  linarith only [hbound]

theorem D_train (hf : ∀ i, Good F (f i)) (ha : Function.Injective a)
    {C : ℝ} (hC : ∑ i, fare F P E (f i) < C) :
    ∀ᶠ t in atTop, D E (train f a t) < C := by
  simpa only [zero_add] using h.D_add_train Phase.zero hf ha (.inl rfl)
    (by rwa [long_zero, h.D_zero, zero_add])

end Bounds
end BSD.P2.Amplification

end OAI.NumberTheory.BirchSwinnertonDyer
