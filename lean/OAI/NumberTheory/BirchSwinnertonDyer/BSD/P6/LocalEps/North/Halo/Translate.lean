module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Halo
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Motion and truncation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open BSD.P6.LocalEps.Window
open Brand

variable {p : Nat.Primes}

namespace Halo
variable (h : Halo p)

lemma norm_shift_w (n : ℤ) : ‖shift p n h.w‖ = h.s.d := by
  rw [norm_shift, norm_w]
  rw [norm_w]; exact h.above

def move (n : ℤ) : h.F →A[ℚ_[p]] h.F :=
  h.C.spin _ (h.norm_shift_w n)

lemma move_w (n) : h.move n h.w = shift p n h.w := h.C.spin_term _ _

lemma map_shift {A B : Type} [NormedCommRing A] [NormedCommRing B]
    [NormedAlgebra ℚ_[p] A] [NormedAlgebra ℚ_[p] B]
    (f : A →A[ℚ_[p]] B) (n) (x) :
    f (shift p n x) = shift p n (f x) := shift_map p f.toAlgHom n x

lemma move_add (m n) : h.move (m+n) = (h.move m).comp (h.move n) := by
  apply h.C.ext_int
  change h.move (m+n) h.w = h.move m (h.move n h.w)
  rw [move_w, move_w, map_shift, move_w, add_comm, shift_add]


def sample (n : ℤ) : h.D.R →A[ℚ_[p]] ℚ_[p] :=
  h.D.see _ ((norm_sub_G p n).trans h.above.le)

lemma sample_X (n : ℤ) : h.sample n (h.D.term 1) = G p ^ n - 1 :=
  h.D.see_term _ _

lemma ct_move_top (n) {u} (hu : IsUnit u) :
    h.ct (h.move n (h.top u)) = h.sample n u := by
  have le : ‖shift p n (h.D.term 1)‖ ≤ h.s.d :=
    (shift_le ..).trans (max_le h.above.le h.D.norm_X.le)
  let f := h.D.see _ le
  have fx : f (h.D.term 1) = _ := h.D.see_term _ le
  have e : (h.move n).comp h.top = h.top.comp f := by
    apply h.D.ext_nat
    rw [ContinuousAlgHom.comp_apply, ContinuousAlgHom.comp_apply, fx, map_shift, top_X, move_w]
  have e' : h.D.center.comp f = h.sample n := by
    apply h.D.ext_nat
    rw [sample_X, ContinuousAlgHom.comp_apply, fx, map_shift, h.D.center_X]
    simp [shift]
  rw [← ContinuousAlgHom.comp_apply, e, ContinuousAlgHom.comp_apply,
    ct_top h (hu.map f), ← ContinuousAlgHom.comp_apply, e']


lemma outside (n) : ∃ v : h.B.R, IsUnit v ∧ h.B.center v = G p ^ n ∧
    h.move n h.w = h.w * h.rear v := by
  refine ⟨algebraMap _ _ (G p ^ n) + (G p ^ n - 1) • h.B.term 1, ?_, ?_, ?_⟩
  · apply Model.isUnit_center_near
      ((isUnit_iff_ne_zero.mpr (zpow_ne_zero n (G_ne p))).map (algebraMap _ _))
    rw [add_sub_cancel_left, norm_smul, h.B.norm_X, norm_algebraMap, norm_zpow, norm_G, one_zpow]
    rw [norm_one, mul_one, show h.s⁻¹.d = h.s.d⁻¹ from rfl, ← div_eq_mul_inv]
    exact (div_lt_one h.s.pos).mpr ((norm_sub_G ..).trans_lt h.above)
  · rw [map_add, map_smul, h.B.center_X, smul_zero, add_zero, AlgHomClass.commutes,
      Algebra.algebraMap_self_apply]
  · rw [map_add, map_smul, AlgHomClass.commutes, move_w, shift, Algebra.smul_def,
      Algebra.smul_def, rear_X, map_sub, map_one]
    rw [mul_add h.w, mul_left_comm h.w, mul_inv_cancel₀ h.w_ne]
    ring


lemma ct_move_w (n) : h.ct (h.move n h.w) = G p ^ n := by
  obtain ⟨v,hv,e,e'⟩ := h.outside n
  rw [e', map_mul, ct_w, ct_rear h hv, e, one_mul]

lemma ct_move_rear (n) {z} (hz : IsUnit z) :
    h.ct (h.move n (h.rear z)) = h.B.center z := by
  obtain ⟨v,hv,_,e⟩ := h.outside n
  obtain ⟨u,hu⟩ := hv.exists_right_inv
  let y := h.B.term 1 * u
  have hy : h.rear y = (h.move n h.w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    unfold y
    rw [map_mul, rear_X, e, mul_mul_mul_comm, mul_inv_cancel₀ h.w_ne, one_mul,
      ← map_mul, hu, map_one]
  have le : ‖y‖ ≤ h.s⁻¹.d := by
    rw [← h.norm_rear, hy, norm_inv, move_w, norm_shift_w]
    exact le_rfl
  let f := h.B.see _ le
  have fx : f (h.B.term 1) = y := h.B.see_term _ le
  have e : (h.move n).comp h.rear = h.rear.comp f := by
    apply h.B.ext_nat
    rw [ContinuousAlgHom.comp_apply, ContinuousAlgHom.comp_apply, fx, hy, rear_X, map_inv₀]
  have e' : h.B.center.comp f = h.B.center := by
    apply h.B.ext_nat
    rw [ContinuousAlgHom.comp_apply, fx]
    unfold y
    rw [map_mul, h.B.center_X, zero_mul]
  rw [← ContinuousAlgHom.comp_apply, e, ContinuousAlgHom.comp_apply,
    ct_rear h (hz.map f), ← ContinuousAlgHom.comp_apply, e']


/-- Exact profile on a single separated circle. -/
lemma profile (z : h.F) (hz : z ≠ 0) :
    ∃ (i : ℤ) (u : h.D.R) (_ : IsUnit u) (b : ℚ_[p]) (_ : b ≠ 0), ∀ n,
      h.ct (h.move n z) * b = h.sample n u * (G p ^ n) ^ i := by
  obtain ⟨_,i,u,v,rfl|hu,hv,e,_⟩ := h.price_exists z
  · rw [map_zero, zero_mul] at e
    exact absurd e (mul_ne_zero hz (hv.map h.rear).ne_zero)
  refine ⟨i,u,hu,_,(hv.map h.B.center).ne_zero, fun n => ?_⟩
  rw [← ct_move_rear h n hv, ← map_mul, ← map_mul, e, map_mul, map_mul,
    ct_move_top h n hu, map_zpow₀, map_zpow₀, ct_move_w]

/-! ## Move the circle up to improve accuracy -/

structure Full (p : Nat.Primes) (ε r : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < 1
  above : tiny p < r
  gap (i : ℕ) : tiny p < r^i ∨ tiny p ^ i ≤ ε * r^i

lemma tiny_pos (p : Nat.Primes) : 0 < tiny p :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

open Topology Filter

lemma full (p : Nat.Primes) {ε : ℝ} (ep : 0 < ε) (el : ε < 1) :
    ∃ s : ℝ, s < 1 ∧ ∀ r, s < r → r < 1 → Full p ε r := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one ep (tiny_lt p)
  have e : ∀ᶠ r : ℝ in 𝓝 1,
      tiny p < r ∧ tiny p < r^N ∧ tiny p ^ N < ε * r^N :=
    (eventually_gt_nhds (tiny_lt p)).and
      (((continuous_id.pow N).continuousAt.eventually
        (eventually_gt_nhds (by simpa using tiny_lt p))).and
        ((continuous_const.mul (continuous_id.pow N)).continuousAt.eventually
          (eventually_gt_nhds (by simpa))))
  obtain ⟨s,hs,e⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds e)
  refine ⟨s,hs, fun r hr hr1 => ?_⟩
  obtain ⟨h1,h2,h3⟩ := e ⟨hr,hr1⟩
  refine ⟨ep,el,h1,fun i => ?_⟩
  have rp := (tiny_pos p).trans h1
  rcases le_total i N with hi|hi
  · exact Or.inl (h2.trans_le (pow_le_pow_of_le_one rp.le hr1.le hi))
  right
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, pow_add, ← mul_assoc]
  exact mul_le_mul h3.le (pow_le_pow_left₀ (tiny_pos p).le h1.le i)
    (pow_nonneg (tiny_pos p).le _) (by positivity)


variable {ε : ℝ}

def Mold (ε : ℝ) (x : h.D.R) : Prop :=
  ∃ y, ∀ n, ‖h.sample n x - ev p n y‖ ≤ ε

lemma add {x z : h.D.R} (hx : h.Mold ε x) (hz : h.Mold ε z) : h.Mold ε (x+z) := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨w,hw⟩ := hz
  refine ⟨y+w, fun n => ?_⟩
  rw [map_add, map_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hy n) (hw n))

lemma small {x : h.D.R} (hx : ‖x‖ ≤ ε) : h.Mold ε x := by
  refine ⟨0, fun n => ?_⟩
  rw [map_zero, sub_zero]
  exact (h.D.eval_le _ _).trans hx

lemma monomial (e : Full p ε h.s.d) (i : ℕ) (a : ℚ_[p]) (ha : ‖a‖ * h.s.d ^ i ≤ 1) :
    h.Mold ε (a • h.D.term i) := by
  rw [show h.D.term i = h.D.term 1 ^ i by rw [Model.term_pow]; simp]
  rcases e.gap i with h1 | h2
  · have ha' : ‖a‖ ≤ 1 := by
      rw [← zpow_zero (p : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, zero_add, zpow_one]
      apply lt_of_le_of_lt ((le_div_iff₀ (pow_pos h.s.pos i)).mpr ha)
      rw [one_div]
      apply lt_of_lt_of_eq (inv_strictAnti₀ (tiny_pos p) h1)
      simp [tiny, Padic.norm_p]
    let b : ℤ_[p] := ⟨a,ha'⟩
    refine ⟨PowerSeries.C b * PowerSeries.X ^ i, fun n => ?_⟩
    rw [map_mul, ev_C, map_pow, ev_X, map_smul, smul_eq_mul, map_pow, sample_X]
    change ‖_ - a * _‖ ≤ _
    rw [sub_self, norm_zero]
    exact e.pos.le
  · refine ⟨0, fun n => ?_⟩
    rw [map_zero, sub_zero, map_smul, norm_smul, map_pow, sample_X, norm_pow]
    apply (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_G p n) i).trans h2) (norm_nonneg a)).trans
    rw [mul_left_comm]
    exact mul_le_of_le_one_right e.pos.le ha

lemma mold (e : Full p ε h.s.d) (x : h.D.R) (hx : ‖x‖ = 1) : h.Mold ε x := by
  obtain ⟨f,hf⟩ := h.D.dense.exists_dist_lt x e.pos
  rw [dist_eq_norm] at hf
  have hi : ‖h.D.ι f‖ = ‖x‖ := by
    apply stable_norm
    rw [norm_sub_rev, hx]
    exact hf.trans e.lt
  rw [Model.gauss, hx] at hi
  rw [← sub_add_cancel x (h.D.ι f)]
  apply h.add (h.small hf.le)
  rw [← f.sum_coeff_single, Finsupp.sum, map_sum]
  refine Finset.sum_induction _ (h.Mold ε) (fun _ _ => h.add)
    (h.small (by rw [norm_zero]; exact e.pos.le)) (fun i _ => ?_)
  rw [Model.ι_single]
  exact h.monomial e i _ ((h.s.c.bound f i).trans hi.le)

lemma approximation (e : Full p ε h.s.d) (u : h.D.R) (hu : IsUnit u) :
    ∃ (a : ℚ_[p]) (_ : a ≠ 0) (y : (Λ p)ˣ), ∀ n, Near ε (a * h.sample n u) (ev p n y) := by
  let a := (h.D.center u)⁻¹
  have h0 := (hu.map h.D.center).ne_zero
  have he : ‖a‖ * ‖u‖ = 1 := by
    rw [norm_inv, ← h.D.center_norm hu, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  obtain ⟨y,hy⟩ := h.mold e (a • u) (by rw [norm_smul, he])
  have hn (n) : ‖a * h.sample n u‖ = 1 := by
    have : ‖h.sample n u‖ = ‖u‖ := h.D.norm_eval_unit _ hu
    rw [norm_mul,this,he]
  have near (n) : Near ε (a * h.sample n u) (ev p n y) := by
    apply Near.symm
    apply Near.of_bound e.lt
    rw [hn, mul_one, norm_sub_rev, ← smul_eq_mul, ← map_smul]
    exact hy n
  have uy : IsUnit y := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← weight_zero, PadicInt.isUnit_iff]
    exact (near 0).norm_eq.symm.trans (hn 0)
  exact ⟨a,inv_ne_zero h0,uy.unit,near⟩

lemma ev_pow (p : Nat.Primes) (i : ℤ) :
    ∃ y : (Λ p)ˣ, ∀ n, ev p n y = (G p ^ n) ^ i := by
  let x := Brand.char (0 : Branch p) (γ p)
  refine ⟨x ^ i, fun n => ?_⟩
  let f := Units.map (ev p n).toMonoidHom
  have fx : (f x).val = G p ^ n := by
    change ev p n (Brand.char _ _).val = _
    rw [char_γ, map_add, map_one, ev_X, add_sub_cancel]
  change (f _).val = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val, fx]

lemma translate (e : Full p ε h.s.d) (m : ℤ) (g : h.F) (hg : g ≠ 0) :
    ∃ (c : ℚ_[p]) (_ : c ≠ 0) (u : (Λ p)ˣ), ∀ n : ℤ,
      Near ε (h.ct (h.move (n-m) g)) (c * ev p n u) := by
  obtain ⟨i,u,hu,b,hb,hp⟩ := h.profile (h.move (-m) g) ((map_ne_zero _).mpr hg)
  obtain ⟨a,ha,y,hy⟩ := h.approximation e u hu
  obtain ⟨w,hw⟩ := ev_pow p i
  refine ⟨(a*b)⁻¹, inv_ne_zero (mul_ne_zero ha hb), y*w, fun n => ?_⟩
  rw [sub_eq_add_neg, move_add, ContinuousAlgHom.comp_apply, Units.val_mul, map_mul, hw]
  have hh := ((hy n).mul_right ((G p ^ n) ^ i)).mul_left (a*b)⁻¹
  rw [mul_assoc a, ← hp, mul_left_comm a, ← mul_assoc, mul_right_comm _ _ (a*b),
    inv_mul_cancel₀ (mul_ne_zero ha hb), one_mul] at hh
  exact hh

end Halo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
