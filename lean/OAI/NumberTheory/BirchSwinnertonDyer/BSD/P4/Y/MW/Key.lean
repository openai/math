module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs.Inputs

/-!
# Mordell window: Keys
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common Filter

/-!
All algebraic curves are the fixed Y (`curve`). We write `E K` for its
base change and `T K` for the point group. We allow the `Algebra ℚ K` parameter
to be general: though of course a subsingleton, it facilitates working at
an embedding Ω ↪ K (use the composite structural map ℚ → Ω → K).

We will write in additive notation for T, including natural multipliers.
-/

abbrev Ω := AlgebraicClosure ℚ

variable (K F : Type) [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F]

@[instance_reducible]
def E : EC K where
  toAV := curve.toAV.bc (algebraMap ℚ K)
  dim_eq_one := (curve.toAV.dim_bc _).trans curve.dim_eq_one

abbrev T := (E K).pts K

variable {K F}

def liftT (e : K →+* F) : T K →+ T F :=
  curve.map e (Subsingleton.elim ..)

lemma liftT_injective (e : K →+* F) : Function.Injective (liftT e) :=
  curve.map_injective_sep e.injective _

structure Dyad where
  a : ℕ
  large : 4 ≤ a

variable (M : Dyad)

namespace Dyad

def m := 2 ^ M.a

lemma m_pos : 0 < M.m := by unfold m; positivity

lemma m_ge : 16 ≤ M.m :=
  pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) M.large

lemma sixteen_dvd : 16 ∣ M.m := pow_dvd_pow 2 M.large

lemma two_dvd : 2 ∣ M.m := dvd_trans (by decide) M.sixteen_dvd

lemma half_pos : 0 < M.m / 2 := Nat.div_pos (by have := M.m_ge; omega) (by decide)

lemma twice_half : 2 * (M.m / 2) = M.m := Nat.mul_div_cancel' M.two_dvd

instance : NeZero M.m := ⟨M.m_pos.ne'⟩

end Dyad

/-- A full grid, i.e. an indexing of one [m]-fiber, over a point killed by m. -/
structure Grid (M : Dyad) (K : Type) [Field K] [Algebra ℚ K] (I : Type) where
  q : T K
  tors : M.m • q = 0
  p : I → T K
  inj : Function.Injective p
  mul i : M.m • p i = q
  card : Nat.card I = M.m ^ 2

lemma card_fiber [IsAlgClosed K] (n : ℕ) (hn : 0 < n) (q : T K) :
    Nat.card {x : T K // n • x = q} = n ^ 2 := by
  have : NeZero (n : K) := ⟨by
    rw [← map_natCast (algebraMap ℚ K)]
    exact (map_ne_zero _).mpr (by exact_mod_cast hn.ne')⟩
  obtain ⟨x₀, rfl⟩ := (E K).surjective_nsmul (algebraMap K K) n q
  let e : {x : T K // n • x = n • x₀} ≃ ntors (T K) n :=
    { toFun := fun x => ⟨x.val - x₀, ntors.mem_iff.mpr (by rw [smul_sub, x.property, sub_self])⟩
      invFun := fun y => ⟨y.val + x₀, by rw [smul_add, ntors.mem_iff.mp y.property, zero_add]⟩
      left_inv := fun _ => Subtype.ext (sub_add_cancel ..)
      right_inv := fun _ => Subtype.ext (add_sub_cancel_right ..) }
  rw [Nat.card_congr e, (E K).card_ntors _ _, (E K).dim_eq_one, mul_one]

lemma finite_fiber [IsAlgClosed K] (n : ℕ) (hn : 0 < n) (q : T K) :
    Finite {x : T K // n • x = q} :=
  Nat.finite_of_card_ne_zero (by rw [card_fiber _ hn]; positivity)

namespace Grid

variable {M} {I : Type} (R : Grid M K I)

lemma kill (i : I) : M.m ^ 2 • R.p i = 0 := by
  rw [sq, mul_smul, R.mul, R.tors]

lemma kill_sub (i j : I) : M.m • (R.p i - R.p j) = 0 := by
  rw [smul_sub, R.mul, R.mul, sub_self]

include R in
lemma finite : Finite I :=
  Nat.finite_of_card_ne_zero (by rw [R.card]; have := M.m_pos; positivity)

include R in
lemma nonempty : Nonempty I :=
  (Nat.card_pos_iff.mp (by rw [R.card]; have := M.m_pos; positivity)).1

include R in
lemma card_eq [Fintype I] : Fintype.card I = M.m ^ 2 :=
  Nat.card_eq_fintype_card.symm.trans R.card

def map (e : K →+* F) : Grid M F I where
  q := liftT e R.q
  tors := by rw [← map_nsmul, R.tors, map_zero]
  p i := liftT e (R.p i)
  inj := (liftT_injective e).comp R.inj
  mul i := by rw [← map_nsmul, R.mul]
  card := R.card

lemma map_p (e : K →+* F) (i : I) : (R.map e).p i = liftT e (R.p i) := rfl

lemma full [IsAlgClosed K] {x : T K} (hx : M.m • x = R.q) : ∃ i, R.p i = x := by
  have := R.finite
  have := finite_fiber _ M.m_pos R.q
  let f : I → {x : T K // M.m • x = R.q} := fun i => ⟨_, R.mul i⟩
  have h : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ e => R.inj (congrArg Subtype.val e), by rw [R.card, card_fiber _ M.m_pos]⟩
  obtain ⟨i, hi⟩ := h.2 ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

end Grid

/-! ## Archimedean coordinates -/

abbrev κ : Type := letter.obj.ι
abbrev Box := κ → ℝ

lemma card_κ : Fintype.card κ = 2 := by
  simpa [Module.finrank_pi, Complex.finrank_real_complex] using period.finrank_eq

def expC : ℂ →+ T ℂ :=
  (curve.expOver ℂ).comp z.symm.toLinearMap.toAddMonoidHom

def roll : Box →+ T ℂ :=
  expC.comp period.toLinearMap.toAddMonoidHom

lemma roll_apply (v) : roll v = expC (period v) := rfl

lemma expC_apply (w) : expC w = curve.expOver ℂ (z.symm w) := rfl

lemma expC_surjective : Function.Surjective expC :=
  (OneMotive.Inputs.endpoints curve.toGS).exp_surjective.comp z.symm.surjective

lemma roll_surjective : Function.Surjective roll :=
  expC_surjective.comp period.surjective

lemma roll_eq_zero (v) :
    roll v = 0 ↔ ∃ b : κ → ℤ, v = fun i => (b i : ℝ) := by
  obtain ⟨_, _⟩ := OneMotive.Inputs.finite_free curve.toGS
  rw [roll_apply, expC_apply, ← curve.mem_betti]
  constructor
  · intro h
    refine ⟨curve.ofBetti ⟨_, h⟩, period.injective ?_⟩
    rw [period_cast, GS.perZ_ofBetti, Subtype.coe_mk, LinearEquiv.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    rw [period_cast, LinearEquiv.symm_apply_apply]
    exact (curve.toBetti b).property

/-- Distance to zero, in Betti coordinates with sup norm. -/
def rad (x : T ℂ) : ℝ :=
  ⨅ v : {v // roll v = x}, ‖v.val‖

lemma rad_le (v : Box) : rad (roll v) ≤ ‖v‖ :=
  ciInf_le (f := fun v : {u // roll u = roll v} => ‖v.val‖)
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ ⟨v, rfl⟩

lemma rad_small {v : Box} (hv : ‖v‖ ≤ 1/2) : rad (roll v) = ‖v‖ := by
  refine (rad_le _).antisymm ?_
  have : Nonempty {w // roll w = roll v} := ⟨v, rfl⟩
  apply le_ciInf
  rintro ⟨w, he⟩
  change _ ≤ ‖w‖
  obtain ⟨b, hb⟩ := (roll_eq_zero (v-w)).mp (by rw [map_sub, he, sub_self])
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i =>
    le_trans ?_ (norm_le_pi_norm w i)
  have hx := (norm_le_pi_norm v i).trans hv
  have hi : v i - w i = (b i : ℝ) := congrFun hb i
  by_cases e : b i = 0
  · rw [e, Int.cast_zero] at hi
    rw [sub_eq_zero.mp hi]
  · have h : 1 ≤ ‖v i - w i‖ := by
      rw [hi, Real.norm_eq_abs]
      exact_mod_cast (show 1 ≤ |b i| by have := abs_pos.mpr e; omega)
    linarith [norm_sub_le (v i) (w i)]

lemma exists_small (x : T ℂ) : ∃ v, roll v = x ∧ ‖v‖ ≤ 1/2 := by
  obtain ⟨v, rfl⟩ := roll_surjective x
  let b i := round (v i)
  refine ⟨v - (fun i => (b i : ℝ)), ?_, ?_⟩
  · rw [map_sub, (roll_eq_zero _).mpr ⟨b, rfl⟩, sub_zero]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => abs_sub_round (v i)

lemma exists_min (x : T ℂ) : ∃ v, roll v = x ∧ ‖v‖ = rad x := by
  obtain ⟨v, rfl, hv⟩ := exists_small x
  exact ⟨v, rfl, (rad_small hv).symm⟩

lemma rad_nonneg (x : T ℂ) : 0 ≤ rad x := by
  obtain ⟨v, rfl, hv⟩ := exists_min x
  exact (norm_nonneg v).trans hv.le

lemma rad_bound (x : T ℂ) : rad x ≤ 1/2 := by
  obtain ⟨v, rfl, hv⟩ := exists_small x
  exact (rad_le _).trans hv

@[simp] lemma rad_zero : rad 0 = 0 := by
  simpa using rad_small (v := 0) (by simp)

@[simp] lemma rad_eq_zero {x} : rad x = 0 ↔ x = 0 := by
  obtain ⟨v, rfl, hv⟩ := exists_min x
  constructor
  · intro h
    rw [norm_eq_zero.mp (hv.trans h), map_zero]
  · intro h; rw [h, rad_zero]

lemma rad_pos {x} : 0 < rad x ↔ x ≠ 0 :=
  (rad_nonneg x).lt_iff_ne'.trans (not_congr rad_eq_zero)

@[simp] lemma rad_neg (x) : rad (-x) = rad x := by
  obtain ⟨v, rfl, hv⟩ := exists_small x
  rw [← map_neg, rad_small (by simpa using hv : ‖-v‖ ≤ 1/2), norm_neg, rad_small hv]

lemma rad_sub_comm (x y) : rad (x - y) = rad (y - x) := by
  rw [← rad_neg (x-y), neg_sub]

lemma rad_add_le (x y) : rad (x + y) ≤ rad x + rad y := by
  obtain ⟨v, rfl, hv⟩ := exists_min x
  obtain ⟨w, rfl, hw⟩ := exists_min y
  rw [← hv, ← hw, ← map_add]
  exact (rad_le _).trans (norm_add_le ..)

lemma rad_sub_le (x y) : rad (x - y) ≤ rad x + rad y := by
  simpa [sub_eq_add_neg] using rad_add_le x (-y)

lemma rad_triangle (x y z) : rad (x-z) ≤ rad (x-y) + rad (y-z) := by
  simpa using rad_add_le (x-y) (y-z)

lemma rad_nsmul_le (n : ℕ) (x) : rad (n • x) ≤ n * rad x := by
  obtain ⟨v, rfl, hv⟩ := exists_min x
  rw [← hv, ← map_nsmul]
  exact (rad_le _).trans (norm_nsmul_le ..)

lemma rad_nsmul (n : ℕ) {x} (hx : n * rad x ≤ (1:ℝ)/2) :
    rad (n • x) = n * rad x := by
  obtain ⟨v, rfl, hv⟩ := exists_min x
  have : ‖n • v‖ = n * rad (roll v) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hv, Real.norm_natCast]
  rw [← this] at hx ⊢
  rw [← map_nsmul, rad_small hx]

lemma sep_tors {n : ℕ} (hn : 0 < n) {x : T ℂ} (hx : n • x = 0) (h : x ≠ 0) :
    1 ≤ n * rad x := by
  by_contra! hnr
  obtain ⟨v, rfl, hv⟩ := exists_min x
  obtain ⟨b, hb⟩ := (roll_eq_zero _).mp (by rw [map_nsmul]; exact hx : roll (n • v) = 0)
  have e : ‖n • v‖ = n * rad (roll v) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hv, Real.norm_natCast]
  rw [hb] at e
  have eb (i) : b i = 0 := by
    have hii : |(b i : ℝ)| < 1 :=
      (norm_le_pi_norm (fun i => (b i : ℝ)) i).trans_lt (e.trans_lt hnr)
    have : |b i| < 1 := by exact_mod_cast hii
    rw [abs_lt] at this; omega
  rw [show (fun i => (b i : ℝ)) = 0 by ext; simp [eb], norm_zero] at e
  exact ne_of_gt (mul_pos (by exact_mod_cast hn) (rad_pos.mpr h)) e.symm

lemma continuous_rad_roll : Continuous (fun v => rad (roll v)) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h (x y : Box) : rad (roll x) - rad (roll y) ≤ dist x y := by
    rw [sub_le_iff_le_add, dist_eq_norm]
    apply le_trans _ (add_le_add (rad_le _) le_rfl)
    simpa using rad_add_le (roll (x-y)) (roll y)
  exact abs_sub_le_iff.mpr ⟨h x y, (h y x).trans_eq (dist_comm ..)⟩

def scale : ℝ :=
  max 1 (max ‖period.toContinuousLinearEquiv.toContinuousLinearMap‖
    ‖period.symm.toContinuousLinearEquiv.toContinuousLinearMap‖)

lemma one_le_scale : 1 ≤ scale := le_max_left ..

lemma norm_period_le (v) : ‖period v‖ ≤ scale * ‖v‖ :=
  (period.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (norm_nonneg _))

lemma norm_period_symm_le (z) : ‖period.symm z‖ ≤ scale * ‖z‖ :=
  (period.symm.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) (norm_nonneg _))

lemma roll_symm (z) : roll (period.symm z) = expC z := by simp [roll_apply]

lemma rad_expC_le (z) : rad (expC z) ≤ scale * ‖z‖ := by
  rw [← roll_symm]
  exact (rad_le _).trans (norm_period_symm_le z)

lemma le_rad_expC {z} (h : scale * ‖z‖ ≤ 1/2) : ‖z‖ ≤ scale * rad (expC z) := by
  rw [← roll_symm, rad_small ((norm_period_symm_le _).trans h)]
  simpa using norm_period_le (period.symm z)

/-! ## Digits -/

abbrev Cell (n : ℕ) := κ → Fin n

variable {n : ℕ}

def center (v : Box) (d : Cell n) : T ℂ :=
  roll (fun j => ((d j).val + v j) / n)

open Classical in
lemma card_cell : Nat.card (Cell n) = n^2 := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := κ), card_κ, Nat.card_fin]

lemma mul_center (hn : 0 < n) (v : Box) (d : Cell n) : n • center v d = roll v := by
  rw [center, ← map_nsmul, ← sub_eq_zero, ← map_sub, roll_eq_zero]
  refine ⟨fun j => (d j).val, ?_⟩
  ext j
  simp [mul_div_cancel₀, hn.ne']

lemma center_inj (hn : 0 < n) (v : Box) :
    Function.Injective (center (n := n) v) := by
  intro d d' he
  rw [center, center, ← sub_eq_zero, ← map_sub, roll_eq_zero] at he
  obtain ⟨b, hb⟩ := he
  funext j
  have e : ((d j).val + v j) / n - ((d' j).val + v j) / n = (b j : ℝ) := congrFun hb j
  rw [← sub_div, add_sub_add_right_eq_sub, div_eq_iff (by positivity)] at e
  have ee : ((d j).val : ℤ) - (d' j).val = b j * n := by exact_mod_cast e
  exact Fin.ext (by
    rcases lt_trichotomy (b j) 0 with h|h|h
    · have := mul_le_mul_of_nonneg_right (show b j ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · rw [h, zero_mul] at ee
      omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ b j by omega) (Int.natCast_nonneg n)
      omega)

lemma center_full (hn : 0 < n) (v : Box) (x : T ℂ) (hx : n • x = roll v) :
    ∃ d : Cell n, center v d = x := by
  have := finite_fiber n hn (roll v)
  let f : Cell n → {x : T ℂ // n • x = roll v} := fun d => ⟨_, mul_center hn v d⟩
  have h : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ e => center_inj hn v (congrArg Subtype.val e),
        by rw [card_cell, card_fiber _ hn]⟩
  obtain ⟨d, hd⟩ := h.2 ⟨x, hx⟩
  exact ⟨d, congrArg Subtype.val hd⟩

lemma center_shift (d : Cell n) (v w : Box) :
    center (v+w) d = center v d + roll ((n:ℝ)⁻¹ • w) := by
  rw [center, center, ← map_add]
  congr 1
  ext
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Grid.digits {M : Dyad} {I : Type} (R : Grid M ℂ I) {v : Box}
    (hv : R.q = roll v) :
    ∃ d : I ≃ Cell M.m, ∀ i, R.p i = center v (d i) := by
  have := R.finite
  choose d hd using fun i => center_full M.m_pos v _ ((R.mul i).trans hv)
  have h : Function.Bijective d := by
    refine (Nat.bijective_iff_injective_and_card d).mpr ⟨?_, by rw [R.card, card_cell]⟩
    intro i j he
    exact R.inj (by rw [← hd, ← hd, he])
  exact ⟨Equiv.ofBijective d h, fun i => (hd i).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
