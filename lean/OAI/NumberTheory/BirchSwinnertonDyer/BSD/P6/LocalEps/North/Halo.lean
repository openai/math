module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window.Iris
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Weight
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The two vertical discs at a separated width

The meeting circle is a field; here is the additive splitting
`split` and the multiplicative splitting `price_exists`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
open BSD.P6.LocalEps.Window

variable {p : Nat.Primes}

/-- Three models around a separated width. -/
structure Halo (p : Nat.Primes) where
  s : Size
  above : tiny p < s.d
  below : s.d < 1
  solo : Solo p s.d
  C : s.Circle ℚ_[p]
  D : s.Disc ℚ_[p]
  B : s⁻¹.Disc ℚ_[p]

namespace Halo

variable (h : Halo p)

lemma sep : h.s.t.separated ℚ_[p] := fun hu he ↦ h.solo _ _ _ _ hu he

lemma sepD : h.s.c.separated ℚ_[p] := by
  intro i j u v hu he
  have : (i : ℤ) = j := h.solo u v _ _ hu (by simp; exact he)
  exact_mod_cast this

lemma sepB : h.s⁻¹.c.separated ℚ_[p] := by
  intro i j u v hu he
  have : -(i : ℤ) = -j := h.solo u v _ _ hu (by simp [← inv_pow]; exact he)
  omega


abbrev F := h.C.R

instance nfield : NormedField h.C.R := h.C.field h.sep

abbrev w : h.F := h.C.w

lemma norm_w : ‖h.w‖ = h.s.d := h.C.norm_w

lemma w_ne : h.w ≠ 0 := h.C.w.ne_zero

lemma norm_win : ‖h.w⁻¹‖ = h.s⁻¹.d := by rw [norm_inv, norm_w]; rfl

lemma wpow (i) : h.w ^ i = h.C.term i :=
  (Units.val_zpow_eq_zpow_val _ _).symm.trans (h.C.zpow_w i)


def top : h.D.R →A[ℚ_[p]] h.F := h.D.see h.w h.norm_w.le
def rear : h.B.R →A[ℚ_[p]] h.F := h.B.see h.w⁻¹ h.norm_win.le

lemma top_X : h.top (h.D.term 1) = h.w := h.D.see_term _ _
lemma rear_X : h.rear (h.B.term 1) = h.w⁻¹ := h.B.see_term _ _

lemma norm_top (x) : ‖h.top x‖ = ‖x‖ := h.D.norm_see h.sepD h.w h.norm_w x
lemma norm_rear (y) : ‖h.rear y‖ = ‖y‖ := h.B.norm_see h.sepB h.w⁻¹ h.norm_win y

lemma top_inj : Function.Injective h.top := (isometry_iff_dist_eq.mpr fun x y => by
  rw [dist_eq_norm, ← map_sub, norm_top, dist_eq_norm]).injective


lemma apart (x : h.D.R) (y : h.B.R) (hy : h.B.center y = 0)
    (he : ‖x‖ = ‖y‖) : x = 0 := by
  by_contra hx
  obtain ⟨i,a,hi⟩ := h.D.hit x
  have ha : a ≠ 0 := by rintro rfl; simpa [hx] using hi.symm
  obtain ⟨z,rfl⟩ := (h.B.center_ker y).mp hy
  obtain ⟨j,b,hj⟩ := h.B.hit z
  rw [← hi, norm_mul, h.B.norm_X, ← hj] at he
  have : (i : ℤ) = - (j+1 : ℕ) := by
    apply h.solo a b _ _ ha
    simp only [zpow_neg, zpow_natCast, pow_succ]
    apply he.trans
    change h.s.d⁻¹ * (‖b‖ * h.s.d⁻¹ ^ j) = _
    ring
  omega

lemma norm_sum (x : h.D.R) (y : h.B.R) (hy : h.B.center y = 0) :
    ‖h.top x + h.rear y‖ = max ‖x‖ ‖y‖ := by
  by_cases he : ‖x‖ = ‖y‖
  · obtain rfl := h.apart x y hy he
    rw [map_zero, zero_add, norm_rear, he, max_self]
  rw [← h.norm_top, ← h.norm_rear] at he ⊢
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he

def tail : Submodule ℚ_[p] h.B.R := LinearMap.ker h.B.center.toLinearMap

instance : CompleteSpace h.tail :=
  (isClosed_eq h.B.center.continuous continuous_const).isComplete.completeSpace_coe

def join : (h.D.R × h.tail) →ₗᵢ[ℚ_[p]] h.F :=
  ⟨h.top.toLinearMap.coprod (h.rear.toLinearMap.comp h.tail.subtype),
    fun xy => h.norm_sum xy.1 xy.2 xy.2.prop⟩

lemma onto : Function.Surjective h.join := by
  intro z
  refine h.C.induction z h.join.isometry.isClosedEmbedding.isClosed_range ?_ ?_ ?_
  · intro i
    rw [← wpow]
    cases i with
    | ofNat i =>
      refine ⟨(h.D.term 1 ^ i, 0), ?_⟩
      change h.top (h.D.term 1 ^ i) + h.rear 0 = _ ^ (i : ℤ)
      rw [map_pow, top_X, map_zero, add_zero, zpow_natCast]
    | negSucc i =>
      refine ⟨(0,⟨h.B.term 1 ^ (i+1), ?_⟩), ?_⟩
      · change h.B.center _ = 0
        rw [map_pow, h.B.center_X, zero_pow (by omega)]
      · change h.top 0 + h.rear (h.B.term 1 ^ (i+1)) = _ ^ (-(i+1 : ℕ) : ℤ)
        rw [map_pow, rear_X, map_zero, zero_add, zpow_neg, zpow_natCast, inv_pow]
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,map_add _ x y⟩
  · rintro a _ ⟨x,rfl⟩
    exact ⟨_,map_smul _ a x⟩


def split : h.F ≃ₗᵢ[ℚ_[p]] (h.D.R × h.tail) :=
  (LinearIsometryEquiv.ofSurjective h.join h.onto).symm

lemma add_split (z : h.F) : h.top (h.split z).1 + h.rear (h.split z).2 = z :=
  h.split.symm_apply_apply _


/-- Step for factoring a principal unit. -/
def step (x : h.F) (y : h.tail) : h.tail :=
  -(h.split (x * (1 + h.rear y))).2

lemma step_dist (x : h.F) (y v) :
    dist (h.step x y) (h.step x v) ≤ ‖x‖ * dist y v := by
  rw [step, step, dist_neg_neg]
  have aux (a b : h.D.R × h.tail) : dist a.2 b.2 ≤ dist a b := le_max_right _ _
  apply le_trans (aux _ _)
  rw [h.split.isometry.dist_eq, dist_eq_norm, ← mul_sub, add_sub_add_left_eq_sub,
    ← map_sub, norm_mul, norm_rear, dist_eq_norm]
  exact le_rfl

lemma small_split {x : h.F} (hx : ‖x‖ < 1) :
    ∃ (r : h.D.R) (y : h.tail), ‖r‖ ≤ ‖x‖ ∧ ‖y‖ ≤ ‖x‖ ∧
      (1+x) * (1 + h.rear y) = 1 + h.top r := by
  have c : ContractingWith ‖x‖₊ (h.step x) :=
    ⟨hx, .of_dist_le_mul (h.step_dist x)⟩
  obtain ⟨y,hy⟩ : ∃ y, h.step x y = y := ⟨_, c.fixedPoint_isFixedPt⟩
  let z := x * (1 + h.rear y)
  have he : (h.split z).2 = -y := neg_eq_iff_eq_neg.mp hy
  have hy' : ‖y‖ ≤ ‖h.split z‖ := by simpa [he] using norm_snd_le (h.split z)
  have hz : ‖h.split z‖ ≤ ‖x‖ := by
    have hz' : ‖h.split z‖ ≤ ‖x‖ * max 1 ‖y‖ := by
      rw [h.split.norm_map]
      unfold z
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      rw [norm_one, norm_rear]
      exact le_rfl
    rcases le_total ‖y‖ 1 with hy | hy
    · rwa [max_eq_left hy, mul_one] at hz'
    rw [max_eq_right hy] at hz'
    exact False.elim <| (mul_lt_of_lt_one_left (zero_lt_one.trans_le hy) hx).not_ge
      (hy'.trans hz')
  refine ⟨_,y,(norm_fst_le _).trans hz, hy'.trans hz, ?_⟩
  have hsum := h.add_split z
  rw [he, Submodule.coe_neg, map_neg, ← sub_eq_add_neg] at hsum
  rw [add_mul, one_mul, add_assoc, add_comm (h.rear _), sub_eq_iff_eq_add.mp hsum]

/-- Birkhoff constant term via a fraction.
`u=0` allowed to extend multiplicatively to zero. -/
def Price (z : h.F) (c : ℚ_[p]) : Prop :=
  ∃ (i : ℤ) (u : h.D.R) (v : h.B.R),
    (u = 0 ∨ IsUnit u) ∧ IsUnit v ∧
    z * h.rear v = h.top u * h.w ^ i ∧
    c = h.D.center u / h.B.center v

namespace Price
variable {h : Halo p} {z z' : h.F} {c c' : ℚ_[p]}

lemma mul (hz : h.Price z c) (hz' : h.Price z' c') : h.Price (z*z') (c*c') := by
  obtain ⟨i,u,v,hu,hv,he,rfl⟩ := hz
  obtain ⟨j,r,s,hr,hs,he',rfl⟩ := hz'
  refine ⟨i+j,u*r,v*s,?_,hv.mul hs,?_,?_⟩
  · rcases hu with rfl|hu
    · simp
    rcases hr with rfl|hr
    · simp
    exact Or.inr (hu.mul hr)
  · rw [map_mul, map_mul, zpow_add₀ h.w_ne, mul_mul_mul_comm, he, he', mul_mul_mul_comm]
  · rw [div_mul_div_comm, map_mul, map_mul]


lemma at_zero (hz : h.Price 0 c) : c = 0 := by
  obtain ⟨i,u,v,rfl|hu,hv,he,rfl⟩ := hz
  · simp
  rw [zero_mul] at he
  exact absurd he.symm (mul_ne_zero (hu.map _).ne_zero (zpow_ne_zero _ h.w_ne))

lemma at_one (hz : h.Price 1 c) : c = 1 := by
  obtain ⟨i,u,v,hu,hv,he,rfl⟩ := hz
  rw [one_mul] at he
  rcases hu with rfl|hu
  · rw [map_zero, zero_mul] at he
    exact ((hv.map _).ne_zero he).elim
  have hv₀ := (hv.map h.B.center).ne_zero
  have hi : (0 : ℤ) = i := by
    apply h.solo _ (h.D.center u) _ _ hv₀
    rw [h.D.center_norm hu, h.B.center_norm hv, zpow_zero, mul_one,
      ← h.norm_rear, he, norm_mul, norm_top, norm_zpow, norm_w]
  rw [← hi, zpow_zero, mul_one] at he
  let a := h.B.center v
  have h0 : u - algebraMap _ _ a = 0 := by
    refine h.apart _ (v - algebraMap _ _ a) ?_ ?_
    · rw [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self_apply, sub_eq_zero]
    · rw [← h.norm_top, ← h.norm_rear, map_sub, map_sub, he, AlgHomClass.commutes, AlgHomClass.commutes]
  rw [sub_eq_zero.mp h0, AlgHomClass.commutes, Algebra.algebraMap_self_apply]
  exact div_self hv₀

end Price


lemma small_price {x : h.F} (hx : ‖x‖ < 1) :
    ∃ c, h.Price (1 + x) c ∧ ‖c - 1‖ ≤ ‖x‖ := by
  obtain ⟨r,y,hr,hy,he⟩ := h.small_split hx
  have hy0 : h.B.center y = 0 := y.prop
  refine ⟨1+h.D.center r, ⟨0,1+r,1+y, Or.inr ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Model.isUnit_center_near isUnit_one
    simpa using hr.trans_lt hx
  · apply Model.isUnit_center_near isUnit_one
    simpa using hy.trans_lt hx
  · simpa using he
  · simp [hy0]
  · rw [add_sub_cancel_left]
    exact (h.D.eval_le _ _).trans hr


lemma price_term (a : ℚ_[p]) (i : ℤ) : h.Price (a • h.C.term i) a := by
  refine ⟨i, algebraMap _ _ a, 1, ?_, isUnit_one, ?_, ?_⟩
  · rcases eq_or_ne a 0 with rfl|ha
    · simp
    exact Or.inr ((isUnit_iff_ne_zero.mpr ha).map _)
  · rw [Algebra.smul_def, map_one, mul_one, AlgHomClass.commutes, wpow]
  · rw [AlgHomClass.commutes, map_one, div_one, Algebra.algebraMap_self_apply]


lemma price_exists (z : h.F) : ∃ c, h.Price z c := by
  by_cases hz : z = 0
  · exact ⟨0, by simpa [hz] using h.price_term 0 0⟩
  obtain ⟨i,a,hi⟩ := h.C.dominant h.sep hz
  let y := a • h.C.term i
  have he : ‖y‖ = ‖z‖ := stable_norm (norm_sub_rev .. |>.trans_lt hi)
  have hy : 0 < ‖y‖ := by rw [he]; exact norm_pos_iff.mpr hz
  obtain ⟨c,hc,-⟩ := h.small_price (x := (z-y)/y) (by
    rw [norm_div, div_lt_one hy, he]; exact hi)
  rw [show z = (1 + (z-y)/y) * y from by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (norm_pos_iff.mp hy), add_sub_cancel]]
  exact ⟨_,hc.mul (h.price_term ..)⟩

lemma Price.unique {h : Halo p} {z : h.F} {a b : ℚ_[p]} (ha : h.Price z a)
    (hb : h.Price z b) : a = b := by
  by_cases hz : z = 0
  · subst z; rw [ha.at_zero, hb.at_zero]
  obtain ⟨c,hc⟩ := h.price_exists z⁻¹
  have HA := ha.mul hc
  have HB := hb.mul hc
  rw [mul_inv_cancel₀ hz] at HA HB
  exact (eq_inv_of_mul_eq_one_left HA.at_one).trans (eq_inv_of_mul_eq_one_left HB.at_one).symm

/-! ## The constant term -/

def ct : h.F →*₀ ℚ_[p] where
  toFun z := (h.price_exists z).choose
  map_one' := (h.price_exists _).choose_spec.at_one
  map_zero' := (h.price_exists _).choose_spec.at_zero
  map_mul' x y := (h.price_exists _).choose_spec.unique
    ((h.price_exists x).choose_spec.mul (h.price_exists y).choose_spec)

lemma ct_eq {z : h.F} {a} (hz : h.Price z a) : h.ct z = a :=
  (h.price_exists z).choose_spec.unique hz

lemma ct_w : h.ct h.w = 1 := by
  apply h.ct_eq
  simpa only [one_smul] using! h.price_term 1 1

lemma ct_top {u} (hu : IsUnit u) : h.ct (h.top u) = h.D.center u :=
  h.ct_eq ⟨0,u,1,Or.inr hu,isUnit_one, by simp, by simp⟩

lemma ct_rear {v} (hv : IsUnit v) : h.ct (h.rear v) = h.B.center v := by
  rw [← inv_inj, ← map_inv₀]
  exact h.ct_eq ⟨0,1,v,Or.inr isUnit_one,hv, by simp [(hv.map h.rear).ne_zero], by simp⟩


lemma ct_near {ε : ℝ} {x y : h.F} (he : ε < 1) (hxy : Near ε x y) :
    Near ε (h.ct x) (h.ct y) := by
  by_cases hy : y = 0
  · rw [hxy.eq_zero.mpr hy, hy, map_zero]; exact .zero
  let z := (x-y)/y
  have hz : ‖z‖ ≤ ε := by
    unfold z
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hy)]
    exact hxy.bound
  rw [show x = (1+z)*y by unfold z; rw [add_mul, one_mul, div_mul_cancel₀ _ hy, add_sub_cancel], map_mul]
  obtain ⟨c,hc,hd⟩ := h.small_price (hz.trans_lt he)
  have hh : Near ε c 1 := .of_bound he (by simpa using hd.trans hz)
  simpa [h.ct_eq hc] using hh.mul_right (h.ct y)

end Halo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
