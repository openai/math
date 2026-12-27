module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.SetTheory.Cardinal.Finite

/-!
Counting lower sets by cells, after grouping variables into blocks.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Common.Intersection.Cells

def clip {α : Type*} (N : ℕ) (x : α → ℕ) : α → ℕ := fun i => min (x i) N

def Clips {α : Type*} (S : Set (α → ℕ)) (N : ℕ) : Prop :=
  ∀ x, clip N x ∈ S → x ∈ S

lemma exists_clips {α : Type*} [Fintype α] {S : Set (α → ℕ)} (hs : IsLowerSet S) :
    ∃ N, Clips S N := by
  unfold Clips
  by_contra! h
  choose x hx hn using h
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq x
  let n := Finset.univ.sup (x (g 0))
  have hle : x (g 0) ≤ clip (g n) (x (g n)) := fun i =>
    le_min (hg 0 n (Nat.zero_le _) i)
      ((Finset.le_sup (f := x (g 0)) (Finset.mem_univ i)).trans (g.strictMono.id_le n))
  exact hn _ (hs hle (hx _))

variable {ι : Type*} {κ : ι → Type*}

abbrev Exps {ι : Type*} (κ : ι → Type*) := Sigma κ → ℕ

def deg [∀ i, Fintype (κ i)] : Exps κ →+ (ι → ℕ) where
  toFun a i := ∑ j, a ⟨i,j⟩
  map_zero' := funext fun _ => Finset.sum_const_zero
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib

lemma deg_apply [∀ i, Fintype (κ i)] (a : Exps κ) (i : ι) :
    deg a i = ∑ j, a ⟨i,j⟩ := rfl

section

variable [Fintype ι] [∀ i, Fintype (κ i)]

lemma finite_deg (n : ι → ℕ) : {a : Exps κ | deg a = n}.Finite := by
  classical
  refine (Set.finite_Iic (fun v : Sigma κ => n v.1)).subset ?_
  rintro a (ha : deg a = n) ⟨i,j⟩
  rw [← ha]
  exact Finset.single_le_sum (f := fun j => a ⟨i,j⟩) (by intros; simp) (Finset.mem_univ j)

end

/-- The cells. Coordinates at threshold N are free to increase arbitrarily. -/
@[ext]
structure Cell (S : Set (Exps κ)) (N : ℕ) where
  base : Exps κ
  mem : base ∈ S
  le : ∀ v, base v ≤ N

instance [Fintype ι] [∀ i, Fintype (κ i)] (S : Set (Exps κ)) (N : ℕ) :
    Fintype (Cell S N) := by
  classical
  let f (c : Cell S N) : Set.Iic (fun _ => N) := ⟨c.base, c.le⟩
  exact Fintype.ofInjective f (fun _ _ h => Cell.ext (congrArg Subtype.val h))

namespace Cell

variable {S : Set (Exps κ)} {N : ℕ} (c : Cell S N)

lemma mem_of_clip (h : Clips S N) {a : Exps κ} (ha : clip N a = c.base) : a ∈ S :=
  h a (ha.symm ▸ c.mem)

/-- All vectors supported on free coordinates belong to the lower set. -/
lemma mem_of_supported (hs : IsLowerSet S) (h : Clips S N)
    (a : Exps κ) (ha : ∀ v, c.base v ≠ N → a v = 0) : a ∈ S :=
  h a (hs (show clip N a ≤ c.base from fun v => by
    change min _ _ ≤ _
    by_cases hv : c.base v = N
    · simp [hv]
    simp [ha v hv]) c.mem)

variable [∀ i, Fintype (κ i)]

def free (i : ι) : Finset (κ i) := Finset.univ.filter fun j => c.base ⟨i,j⟩ = N

abbrev Slice (n : ι → ℕ) := {a : Exps κ // deg a = n ∧ clip N a = c.base}

lemma card_slice [Fintype ι] (m : ι → ℕ) :
    Nat.card (c.Slice (deg c.base + m)) =
      ∏ i, ((c.free i).card + m i - 1).choose (m i) := by
  classical
  let B (i : ι) := (c.free i).finsuppAntidiag (m i)
  have memB (i : ι) (f : κ i →₀ ℕ) :
      f ∈ B i ↔ (∑ j, f j) = m i ∧ ∀ j, f j ≠ 0 → c.base ⟨i,j⟩ = N := by
    rw [Finset.mem_finsuppAntidiag', Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Finset.subset_iff, free]
  let emb (f : ∀ i, B i) : Exps κ := fun ⟨i,j⟩ => (f i).val j
  have he (f : ∀ i, B i) :
      deg (c.base + emb f) = deg c.base + m ∧ clip N (c.base + emb f) = c.base := by
    have hf i := (memB i _).mp (f i).property
    rw [map_add, show deg (emb f) = m from funext fun i => (hf i).1]
    refine ⟨rfl, ?_⟩
    funext ⟨i,j⟩
    change min (c.base ⟨i,j⟩ + (f i).val j) N = _
    have := c.le ⟨i,j⟩
    have := (hf i).2 j
    omega
  let e (f : ∀ i, B i) : c.Slice (deg c.base + m) := ⟨_, he f⟩
  have ei : Function.Injective e := by
    intro f g h
    have := add_left_cancel (show c.base + emb f = c.base + emb g from congrArg Subtype.val h)
    funext i
    exact Subtype.ext (Finsupp.ext (fun j => congrFun this ⟨i,j⟩))
  have es : Function.Surjective e := by
    rintro ⟨a,ha,h⟩
    have le : c.base ≤ a := by
      rw [← h]
      exact fun v => min_le_left _ _
    obtain ⟨b,rfl⟩ := exists_add_of_le le
    rw [map_add, add_right_inj] at ha
    let f (i : ι) : κ i →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => b ⟨i,j⟩)
    have hf (i : ι) : f i ∈ B i := by
      refine (memB ..).mpr ⟨congrFun ha i, ?_⟩
      intro j hj
      change b ⟨i,j⟩ ≠ 0 at hj
      have h' : min (c.base ⟨i,j⟩ + b ⟨i,j⟩) N = _ := congrFun h ⟨i,j⟩
      omega
    exact ⟨fun i => ⟨_, hf i⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨ei, es⟩), Nat.card_pi]
  simp only [Fintype.card_coe, Nat.card_eq_fintype_card, B, Finset.card_finsuppAntidiag_nat_eq_choose]

def power (i : ι) : ℕ := (c.free i).card - 1
def Active : Prop := ∀ i, 0 < (c.free i).card

lemma Active.power_self {c : Cell S N} (h : c.Active) (i : ι) :
    c.power i + 1 = (c.free i).card :=
  Nat.sub_add_cancel (h i)

lemma Active.power_lt {c : Cell S N} (h : c.Active) (i : ι) :
    c.power i < Fintype.card (κ i) :=
  Nat.succ_le_iff.mp (by rw [← Nat.add_one, h.power_self]; exact Finset.card_le_univ _)

lemma card_slice_active [Fintype ι] (h : c.Active) (m : ι → ℕ) :
    Nat.card (c.Slice (deg c.base + m)) =
      ∏ i, (m i + c.power i).choose (c.power i) := by
  rw [c.card_slice]
  apply Finset.prod_congr rfl
  intro i _
  rw [show (c.free i).card + m i - 1 = m i + c.power i by have := h.power_self i; omega,
    Nat.choose_symm_add]

lemma card_slice_inactive [Fintype ι] (h : ¬ c.Active) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    Nat.card (c.Slice (deg c.base + m)) = 0 := by
  rw [c.card_slice]
  unfold Active at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Nat.choose_eq_zero_of_lt (by have := hm i; omega))

end Cell

variable [Fintype ι] [∀ i, Fintype (κ i)]

lemma card_slice_total {S : Set (Exps κ)} {N : ℕ} (hs : IsLowerSet S) (h : Clips S N)
    (n : ι → ℕ) :
    Nat.card {a : Exps κ // deg a = n ∧ a ∈ S} =
      ∑ c : Cell S N, Nat.card (c.Slice n) := by
  have (c : Cell S N) : Finite (c.Slice n) :=
    ((finite_deg n).subset (t := {a : Exps κ | deg a = n ∧ clip N a = c.base})
      (fun _ hx => hx.1)).to_subtype
  let f : (Σ c : Cell S N, c.Slice n) → {a : Exps κ // deg a = n ∧ a ∈ S} :=
    fun ⟨c,a⟩ => ⟨a, a.prop.1, c.mem_of_clip h a.prop.2⟩
  have fi : Function.Injective f := by
    rintro ⟨c, a, ha, ha'⟩ ⟨d,b,hb,hb'⟩ e
    obtain rfl : a = b := congrArg Subtype.val e
    obtain rfl : c = d := Cell.ext (ha'.symm.trans hb')
    rfl
  have fs : Function.Surjective f := by
    rintro ⟨a,ha,has⟩
    let c : Cell S N := ⟨clip N a, hs (show clip N a ≤ a from fun _ => min_le_left ..) has,
      fun _ => min_le_right ..⟩
    exact ⟨⟨c, a, ha, rfl⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨fi, fs⟩), Nat.card_sigma]

open Topology

lemma tendsto_choose (z a k : ℕ) :
    Tendsto (fun n : ℕ => ((z + n*a + k).choose k : ℚ) / (n:ℚ)^k)
      atTop (𝓝 ((a:ℚ)^k / k.factorial)) := by
  have h (i : ℕ) :
      Tendsto (fun n : ℕ => ((z+n*a+1+i : ℕ) : ℚ) / n) atTop (𝓝 (a:ℚ)) := by
    have t := (tendsto_const_nhds (x := (a:ℚ))).add
      ((tendsto_const_nhds (x := (z:ℚ)+1+i)).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    push_cast
    field_simp
    ring
  have p := (tendsto_finsetProd (Finset.range k) (fun i _ => h i)).div_const (k.factorial:ℚ)
  rw [Finset.prod_const, Finset.card_range] at p
  refine p.congr fun n => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_right_comm,
    mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero)]

open Classical in
lemma Cell.tendsto_slice {S : Set (Exps κ)} {N : ℕ} (c : Cell S N)
    (d : ℕ) (bound : c.Active → ∑ i, c.power i ≤ d)
    (z : ℕ) (hz : ∀ i, deg c.base i < z) (a : ι → ℕ) :
    Tendsto (fun n : ℕ => (Nat.card (c.Slice (fun i => z + n*a i)) : ℚ) / (n:ℚ)^d)
      atTop (𝓝 (if c.Active ∧ ∑ i, c.power i = d then
        ∏ i, (a i:ℚ)^(c.power i) / (c.power i).factorial else 0)) := by
  let m i := z - deg c.base i
  have e (n : ℕ) : (fun i => z + n*a i) = deg c.base + fun i => m i + n*a i := by
    funext i
    rw [Pi.add_apply, ← add_assoc, Nat.add_sub_cancel' (hz i).le]
  simp_rw [e]
  by_cases hc : c.Active
  case neg =>
    have hzero (n : ℕ) :
        Nat.card (c.Slice (deg c.base + fun i => m i + n*a i)) = 0 :=
      c.card_slice_inactive hc _ fun i => by
        have := hz i
        dsimp [m]
        omega
    simp [hc, hzero]
  simp_rw [c.card_slice_active hc, Nat.cast_prod]
  have p := tendsto_finsetProd Finset.univ (fun i _ => tendsto_choose (m i) (a i) (c.power i))
  simp_rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] at p
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (bound hc)
  cases r with
  | zero =>
    simpa [hc, Finset.prod_div_distrib] using p
  | succ r =>
    rw [_root_.ite_eq_right (fun h => by have := h.2; omega)]
    simp_rw [pow_add _ (∑ i, c.power i), ← div_div]
    exact p.div_atTop ((tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop)

open Classical in
/-- Only top cells contribute to the limit on buffered rays. -/
lemma tendsto_total {S : Set (Exps κ)} {N : ℕ}
    (hs : IsLowerSet S) (h : Clips S N)
    (d : ℕ) (bound : ∀ c : Cell S N, c.Active → ∑ i, c.power i ≤ d)
    (a : ι → ℕ) :
    ∀ᶠ z : ℕ in atTop,
      Tendsto (fun n : ℕ =>
          (Nat.card {x : Exps κ // deg x = (fun i => z + n*a i) ∧ x ∈ S} : ℚ) / (n:ℚ)^d)
        atTop (𝓝 (
          ∑ c : {c : Cell S N // c.Active ∧ ∑ i, c.power i = d},
            ∏ i, (a i:ℚ)^(c.val.power i) / (c.val.power i).factorial)) := by
  have : ∀ᶠ z : ℕ in atTop, ∀ (c : Cell S N) i, deg c.base i < z :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [this] with z hz
  have p := tendsto_finsetSum Finset.univ (fun c _ =>
    Cell.tendsto_slice c d (bound c) z (hz c) a)
  rw [← Finset.sum_filter, Finset.sum_subtype
    (p := fun c => c.Active ∧ ∑ i, c.power i = d) _ (by simp)] at p
  simp_rw [card_slice_total hs h, Nat.cast_sum, Finset.sum_div]
  exact p

end BSD.Common.Intersection.Cells

end OAI.NumberTheory.BirchSwinnertonDyer
