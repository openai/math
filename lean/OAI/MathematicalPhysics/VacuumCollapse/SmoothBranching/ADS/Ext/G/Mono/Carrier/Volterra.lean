module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Weighted Volterra contraction

In the transport ode, an integrating factor absorbs a potentially
large-divergence cost. There remains a connection matrix with simple-pole
bounds on either side (coming from the small-radius geometry, and from
conformal rescaling near the wall). Its Gronwall cost fits within budget,
though the wall side need not be free.

Here we use a weight w for which dividing the unknown by w makes the
integral equation contractive in sup norm. This is not a price contraction.
Nevertheless we get exact liftable solutions by the Peano and rendering
theorems, and analyticity by implicit interpolation.

We only need zero initial data and a forward interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Set
open ZoomCalc.Cart (size)

variable [Zoom]

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R]

/-- Twice the Lipschitz rate as log derivative of w. -/
structure Whistle (F : K → A → A) (w L : K → K) (a b : K) : Prop where
  le : a ≤ b
  span : Price 0 (b-a)
  liftF : LiftsOn (Function.uncurry F) (Icc a b ×ˢ univ)
  liftW : LiftsOn w (Icc a b)
  liftL : LiftsOn L (Icc a b)
  pos {t} : t ∈ Icc a b → 0 < w t
  price {t} : t ∈ Icc a b → Price 0 (w t)⁻¹
  dif {t} : t ∈ Icc a b → HasDifZ w t 1 (L t * w t)
  nonneg {t} : t ∈ Icc a b → 0 ≤ L t
  lip {t} : t ∈ Icc a b → ∀ x y, size (F t x - F t y) ≤ L t / 2 * size (x-y)

namespace Whistle

variable {F : K → A → A} {w L : K → K} {a b : K} {y z : K → A}

/-- Normalize a path by dividing by w. -/
@[expose] def cool (w : K → K) (x : K → A) (t : K) : A := (w t)⁻¹ • x t

/-- Normalized integral equation map. -/
@[expose] def map (F : K → A → A) (w : K → K) (a : K) (y : K → A) (t : K) : A :=
  (w t)⁻¹ • ∫ᶻ s in a..t, F s (w s • y s)

lemma left (h : Whistle F w L a b) : a ∈ Icc a b := ⟨le_rfl, h.le⟩

lemma right (h : Whistle F w L a b) : b ∈ Icc a b := ⟨h.le, le_rfl⟩

lemma shorter (h : Whistle F w L a b) {t} (ht : t ∈ Icc a b) :
    Whistle F w L a t := by
  have e : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have p := h.span.of_le (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _)
  exact ⟨ht.1, p, h.liftF.mono (prod_mono e .rfl), h.liftW.mono e, h.liftL.mono e,
    fun hs => h.pos (e hs), fun hs => h.price (e hs), fun hs => h.dif (e hs), fun hs => h.nonneg (e hs),
    fun hs => h.lip (e hs)⟩

lemma lifts_rhs (h : Whistle F w L a b) (hy : LiftsOn y (Icc a b)) :
    LiftsOn (fun t => F t (y t)) (Icc a b) :=
  h.liftF.comp (.pair .id hy) (fun _ ht => ⟨ht, trivial⟩)

variable [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

private lemma major {f : K → A} {g : K → K}
    (hab : a ≤ b) (hf : LiftsOn f (Icc a b)) (hg : LiftsOn g (Icc a b))
    (hle : ∀ t ∈ Icc a b, size (f t) ≤ g t) :
    size (∫ᶻ t in a..b, f t) ≤ ∫ᶻ t in a..b, g t := by
  have hm : 0 ≤ (boxZ a b).mass := by rw [boxZ_mass_k]; exact sub_nonneg.mpr hab
  rw [← uIcc_of_le hab, ← boxZ_set_k] at hf hg hle
  have := pos_of_mass_nonneg hm
  apply (size_integralZ_le_integralZ_size
    ⟨hf, .of_compact (boxZ a b).compact_set f⟩).trans
  exact integralZ_mono_finite hm
    (Cart.lifts_size.comp hf (mapsTo_univ ..)) hg hle

omit [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
private lemma wFTC (h : Whistle F w L a b) :
    (∫ᶻ s in a..b, L s * w s) = w b - w a := by
  have e : uIcc a b ⊆ Icc a b := (uIcc_of_le h.le).subset
  exact integralZ_eq_sub (h.liftW.mono e) ((h.liftL.mul h.liftW).mono e)
    (fun _ ht => h.dif (e (uIoo_subset_uIcc_self ht)))

private lemma tail (h : Whistle F w L a b)
    (hy : LiftsOn y (Icc a b)) (hz : LiftsOn z (Icc a b))
    {M : K} (hle : ∀ t ∈ Icc a b, size (y t - z t) ≤ M) :
    size (map F w a y b - map F w a z b) ≤ M / 2 := by
  have hm := (Cart.size_nonneg _).trans (hle a h.left)
  rw [map, map, ← smul_sub, Cart.size_smul, abs_inv,
    abs_of_pos (h.pos h.right), inv_mul_le_iff₀ (h.pos h.right),
    ← integralZ_sub]
  refine (major h.le ((h.lifts_rhs (h.liftW.smul hy)).sub (h.lifts_rhs (h.liftW.smul hz)))
    ((h.liftL.mul h.liftW).mul (.const (M/2))) ?_).trans ?_
  · intro t ht
    apply (h.lip ht ..).trans
    rw [← smul_sub, Cart.size_smul, abs_of_pos (h.pos ht)]
    have : L t / 2 * (w t * size (y t - z t)) ≤ L t / 2 * (w t * M) := by
      have := h.nonneg ht
      have := h.pos ht
      gcongr; exact hle t ht
    linear_combination this
  · rw [integralZ_mul_const, h.wFTC]
    gcongr
    exact sub_le_self _ (h.pos h.left).le

private lemma pivot (h : Whistle F w L a b)
    (hy : LiftsOn y (Icc a b)) (hz : LiftsOn z (Icc a b)) :
    ∃ t ∈ Icc a b, ∀ s ∈ Icc a b,
      size (y s - z s) ≤ size (y t - z t) ∧
      size (map F w a y s - map F w a z s) ≤ size (y t - z t) / 2 := by
  have hc := (boxZ a b).compact_set
  rw [boxZ_set_k, uIcc_of_le h.le] at hc
  obtain ⟨t,ht,hm⟩ := hc.exists_isMaxOn ⟨a,h.left⟩
    (Cart.lifts_size.comp (hy.sub hz) (mapsTo_univ ..))
  refine ⟨t,ht,fun s hs => ⟨hm hs, ?_⟩⟩
  have e : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  exact (h.shorter hs).tail (hy.mono e) (hz.mono e) (fun _ hu => hm (e hu))

variable {p : ℝ}

/-- Inverse estimate via residual. Here y equals its image under map. -/
lemma inverse (h : Whistle F w L a b)
    (hy : LiftsOn y (Icc a b)) (hz : LiftsOn z (Icc a b))
    (eq : EqOn (map F w a y) y (Icc a b))
    (defect : ∀ t ∈ Icc a b, Price p (map F w a z t - z t)) :
    ∀ t ∈ Icc a b, Price p (y t - z t) := by
  obtain ⟨t,ht,hp⟩ := h.pivot hy hz
  have e := (hp t ht).2
  rw [eq ht] at e
  have d := Cart.size_add_le (y t - map F w a z t) (map F w a z t - z t)
  rw [sub_add_sub_cancel] at d
  intro s hs
  have r := Cart.price_size.mpr (defect t ht)
  refine Cart.price_size.mp
    ((r.add r).of_le (Cart.size_nonneg _) ((hp s hs).1.trans ?_))
  linarith

/-- Price nonexpansion. -/
lemma forward (h : Whistle F w L a b)
    (hy : LiftsOn y (Icc a b)) (hz : LiftsOn z (Icc a b))
    (hp : ∀ t ∈ Icc a b, Price p (y t - z t)) :
    ∀ t ∈ Icc a b, Price p (map F w a y t - map F w a z t) := by
  obtain ⟨t,ht,hm⟩ := h.pivot hy hz
  intro s hs
  exact Cart.price_size.mp ((Cart.price_size.mpr (hp t ht)).of_le (Cart.size_nonneg _)
    ((hm s hs).2.trans (half_le_self (Cart.size_nonneg _))))

lemma zero (h : Whistle F w L a b)
    (hp : ∀ t ∈ Icc a b, Price p (F t 0)) :
    ∀ t ∈ Icc a b, Price p (map F w a (fun _ => 0) t) := by
  intro t ht
  have ht' := h.shorter ht
  have e : (boxZ a t).set ⊆ Icc a b := by
    rw [boxZ_set_k, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hi := price_integralZ_finite (p:=0) (by rw [boxZ_mass_k]; exact ht'.span)
    ((h.lifts_rhs (.const 0)).mono e) (fun _ hs => hp _ (e hs))
  simpa only [zero_add, map, smul_zero] using (h.price ht).smul hi

omit [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma segment (h : Whistle F w L a b) :
    MapsTo (fun t => a+t*(b-a)) (Icc 0 1) (Icc a b) := by
  rintro t ⟨t0,t1⟩
  have := sub_nonneg.mpr h.le
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg t0 this)
  · nlinarith

omit [IntegrationTheory] in
lemma compress (h : Whistle F w L a b) :
    Whistle
      (fun t x => (b-a) • F (a+t*(b-a)) x)
      (fun t => w (a+t*(b-a))) (fun t => (b-a)*L (a+t*(b-a))) 0 1 := by
  have lift : LiftsOn (fun t => a+t*(b-a)) (Icc 0 1) :=
    .add (.const _) (.mul .id (.const _))
  have hp := sub_nonneg.mpr h.le
  refine ⟨zero_le_one, .sub .one .zero, ?_,
    h.liftW.comp lift h.segment, .mul (.const _) (h.liftL.comp lift h.segment),
    fun ht => h.pos (h.segment ht), fun ht => h.price (h.segment ht), ?_,
    fun ht => mul_nonneg hp (h.nonneg (h.segment ht)), ?_⟩
  · exact .smul (.const _) (h.liftF.comp
      (.pair (lift.comp (.fst .id) (fun _ hu => hu.1)) (.snd .id))
      (fun _ hu => ⟨h.segment hu.1, trivial⟩))
  · intro t ht
    rw [mul_assoc, ← smul_eq_mul]
    apply ((h.dif (h.segment ht)).dir_smul (b-a)).congr_line
    refine Filter.Eventually.of_forall fun s => congrArg w ?_
    simp only [smul_eq_mul]
    ring
  · intro t ht x y
    rw [← smul_sub, Cart.size_smul, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (h.lip (h.segment ht) x y) hp).trans (le_of_eq (by ring))

end Whistle

/-! ## Power weights for simple-pole costs -/

/-- Simple-pole majorant on the interval (0,c). -/
@[expose] def cost (c : K) (m n : ℕ) (t : K) : K :=
  m/t + n/(c-t)

@[expose] def weight (a c : K) (m n : ℕ) (t : K) : K :=
  (t / a)^m / (c-t)^n

section Weight

variable {a b c t : K} (m n : ℕ)

lemma weight_dif (ha : a ≠ 0) (ht : t ≠ 0) (hc : c-t ≠ 0) :
    HasDifZ (weight a c m n) t 1 (cost c m n t * weight a c m n t) := by
  have e : HasDifZ (fun s => s/a) t 1 ((1/t) * (t/a)) := by
    apply (HasDifZ.id.div (.const _) ha).congr_value
    field_simp; ring
  have r : HasDifZ (fun s => c-s) t 1 ((-1/(c-t)) * (c-t)) := by
    apply ((HasDifZ.const c).sub .id).congr_value
    field_simp
    ring
  have pow {f : K → K} {r : K} (h : HasDifZ f t 1 (r*f t)) (n : ℕ) :
      HasDifZ (fun s => f s ^ n) t 1 (n * r * f t^n) := by
    apply (h.pow n).congr_value
    cases n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  apply ((pow e m).div (pow r n) (pow_ne_zero _ hc)).congr_value
  unfold cost weight
  field_simp; ring

lemma price_weight {p : ℝ} (ha : Low p a) (ht : Price 0 t) (hc : Low 0 (c-t)) :
    Price (-(m*p)) (weight a c m n t) := by
  simpa [weight] using ((ht.div ha).pow m).div (hc.pow n)

lemma arc_weight [ArcTheory] {z : K → K} {p : ℝ} (hz : Arc z)
    (ex : ∀ u ∈ delta, ExactPrice p (z u))
    (ec : ∀ u ∈ delta, ExactPrice 0 (c-z u)) (a : K) :
    Arc (fun u => weight a c m n (z u)) ∧ Arc (fun u => (weight a c m n (z u))⁻¹) := by
  have zi := hz.inv (fun u hu => (ex u hu).price) (ex 0 zero_mem_delta).low
  have s := (Arc.const c).sub hz
  have si := s.inv (fun u hu => (ec u hu).price) (ec 0 zero_mem_delta).low
  simp only [weight, div_eq_mul_inv, ← inv_pow, mul_inv_rev, inv_inv]
  exact ⟨((hz.mul (.const _)).pow m).mul (si.pow n),
    (s.pow n).mul (((Arc.const a).mul zi).pow m)⟩

lemma whistle_power
    {F : K → A → A} (ha : 0 < a) (hab : a ≤ b) (hc : b < c) (pc : Price 0 c)
    (hf : LiftsOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hl : ∀ t ∈ Icc a b, ∀ x y, size (F t x - F t y) ≤ cost c m n t / 2 * size (x-y)) :
    Whistle F (weight a c m n) (cost c m n) a b := by
  have hp : ∀ t ∈ Icc a b, 0 < t := fun _ ht => ha.trans_le ht.1
  have hq : ∀ t ∈ Icc a b, 0 < c-t := fun _ ht => sub_pos.mpr (ht.2.trans_lt hc)
  refine ⟨hab, pc.of_le (by linarith) (by linarith), hf, ?_, ?_, ?_, ?_, ?_, ?_,
    fun ht => hl _ ht⟩
  · exact .div ((LiftsOn.id.div (.const a) (fun _ _ => ha.ne')).pow m)
      ((LiftsOn.sub (.const _) .id).pow n) (fun _ ht => pow_ne_zero _ (hq _ ht).ne')
  · exact .add (.div (.const _) .id (fun _ ht => (hp _ ht).ne'))
      (.div (.const _) (.sub (.const _) .id) (fun _ ht => (hq _ ht).ne'))
  · intro t ht; exact div_pos (pow_pos (div_pos (hp _ ht) ha) _) (pow_pos (hq _ ht) _)
  · intro t ht
    have P : Price 0 (a/t) := Price.one.of_le (div_nonneg ha.le (hp t ht).le)
      ((div_le_one (hp t ht)).mpr ht.1)
    have Q : Price 0 (c-t) := pc.of_le (hq t ht).le (sub_le_self _ (hp t ht).le)
    rw [weight, inv_div, div_eq_mul_inv, ← inv_pow, inv_div]
    simpa using (Q.pow n).mul (P.pow m)
  · intro t ht; exact weight_dif m n ha.ne' (hp _ ht).ne' (hq _ ht).ne'
  · intro t ht
    have := hp t ht
    have := hq t ht
    unfold cost
    positivity

end Weight

namespace Whistle

variable {F : K → A → A} {w L : K → K} {a b : K} {x y : K → A} {p : ℝ}
variable [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-! ## IVP -/

omit [IntegrationTheory] [GenericTheory] in
lemma lifts_cool (h : Whistle F w L a b) (hx : LiftsOn x (Icc a b)) :
    LiftsOn (cool w x) (Icc a b) :=
  (h.liftW.inv (fun _ ht => (h.pos ht).ne')).smul hx

omit [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma warm (h : Whistle F w L a b) {t} (ht : t ∈ Icc a b) (x : K → A) :
    w t • cool w x t = x t :=
  smul_inv_smul₀ (h.pos ht).ne' _

omit [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma fixed (h : Whistle F w L a b)
    (hx : SolvesZ F x (Icc a b)) (hx0 : x a = 0) :
    EqOn (map F w a (cool w x)) (cool w x) (Icc a b) := by
  intro t ht
  have hs : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have e := hx.sub hs
  rw [hx0, sub_zero] at e
  conv_rhs => rw [cool,e]
  rw [map]
  congr 1
  apply integralZ_congr'
  rw [boxZ_set_k]
  exact fun _ hu => congrArg (F _) (h.warm (hs hu) x)

lemma price_cool (h : Whistle F w L a b)
    (hp : ∀ t ∈ Icc a b, Price p (F t 0))
    (hx : SolvesZ F x (Icc a b)) (hx0 : x a = 0) :
    ∀ t ∈ Icc a b, Price p (cool w x t) := by
  simpa only [sub_zero] using
    h.inverse (h.lifts_cool hx.lifts) (.const 0) (h.fixed hx hx0)
      (by simpa only [sub_zero] using h.zero hp)

lemma unique (h : Whistle F w L a b)
    (hx : SolvesZ F x (Icc a b)) (hx0 : x a = 0)
    (hy : SolvesZ F y (Icc a b)) (hy0 : y a = 0) :
    EqOn x y (Icc a b) := by
  intro t ht
  have e : cool w x t = cool w y t := by
    apply sub_eq_zero.mp
    exact zero_of_price fun p =>
      h.inverse (h.lifts_cool hx.lifts) (h.lifts_cool hy.lifts) (h.fixed hx hx0)
        (fun s hs => by rw [h.fixed hy hy0 hs, sub_self]; exact .zero) _ ht
  rw [← h.warm ht x, ← h.warm ht y, e]

open Classical in
/-- Canonical solution endpoint (when the whistle conditions hold). -/
def endpt (F : K → A → A) (a b : K) : A :=
  if h : ∃ x, SolvesZ F x (Icc a b) ∧ x a = 0 then h.choose b else 0

lemma endpt_eq (h : Whistle F w L a b)
    (hx : SolvesZ F x (Icc a b)) (hx0 : x a = 0) :
    EqOn (endpt F a) x (Icc a b) := by
  intro t ht
  have hx' := hx.mono (Icc_subset_Icc le_rfl ht.2)
  have e : ∃ x, SolvesZ F x (Icc a t) ∧ x a = 0 := ⟨x, hx', hx0⟩
  rw [endpt, dite_eq_left e]
  exact (h.shorter ht).unique e.choose_spec.1 e.choose_spec.2 hx' hx0 ⟨ht.1, le_rfl⟩

omit [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma endpt_self (F : K → A → A) (a : K) : endpt F a a = 0 := by
  rw [endpt]
  split
  · rename_i h; exact h.choose_spec.2
  · rfl

variable [SolveTheory]

theorem solves (h : Whistle F w L a b) :
    SolvesZ F (endpt F a) (Icc a b) := by
  have hc := (boxZ a b).compact_set
  rw [boxZ_set_k, uIcc_of_le h.le] at hc
  obtain ⟨p,hp⟩ := hc.exists_price_image (h.lifts_rhs (.const 0))
  let r := fun t => w t * mon (p - 1)
  have hr (t : K) (ht : t ∈ Icc a b) : 0 < r t := mul_pos (h.pos ht) (mon_pos _)
  have hu := (uIcc_of_le h.le).subset
  refine Exists.elim (exists_solvesZ (F:=F) (r:=r) (x:=0)
    (.const 0) ((h.liftW.mul (.const _)).mono hu) (fun t ht => hr t (hu ht))
    (h.liftF.mono (fun _ ht => ⟨hu ht.1, trivial⟩))
    (by rw [sub_zero, Cart.size_zero]; exact hr _ h.left) ?_) ?_
  · intro t ht y hy hy0 _
    rw [uIcc_of_le (hu ht).1] at hy
    have hp' := (h.shorter (hu ht)).price_cool
      (fun _ hs => hp _ (Icc_subset_Icc le_rfl (hu ht).2 hs)) hy hy0
      t ⟨(hu ht).1, le_rfl⟩
    rw [sub_zero, ← h.warm (hu ht) y, Cart.size_smul, abs_of_pos (h.pos (hu ht))]
    apply mul_lt_mul_of_pos_left _ (h.pos (hu ht))
    exact lt_of_abs_lt ((Cart.price_size.mpr hp').high (sub_one_lt p)).abs_lt_mon
  · rintro x ⟨hx,hx0,_⟩
    rw [uIcc_of_le h.le] at hx
    exact hx.congr (h.endpt_eq hx hx0).symm

/-- No loss on top of that of w. -/
theorem price_endpt (h : Whistle F w L a b)
    (hp : ∀ t ∈ Icc a b, Price p (F t 0))
    {q : ℝ} (hq : Price q (w b)) :
    Price (p+q) (endpt F a b) := by
  rw [← h.warm h.right (endpt F a), add_comm]
  exact hq.smul (h.price_cool hp h.solves (endpt_self ..) _ h.right)

/-- Liftability even as endpoints vary. Note the weights needn't be joint lifts.
The renderer sees only endpoints and ode data. -/
theorem lifts_endpt
    {P S : Type} [Reps P S] {U : Set P}
    {F : P → K → A → A} {a b : P → K}
    (ha : LiftsOn a U) (hb : LiftsOn b U)
    (h : ∀ p ∈ U, ∃ w L, Whistle (F p) w L (a p) (b p))
    (hl : LiftsOn (fun z : P × K × A => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ U ∧ z.2.1 ∈ Icc (a z.1) (b z.1)}) :
    LiftsOn (fun p => endpt (F p) (a p) (b p)) U := by
  refine ⟨fun q => Render.flow (fun t z => hl.model (q, t, z)) (ha.model q) 0 (hb.model q), ?_⟩
  intro p hp q hq
  obtain ⟨w,L,ok⟩ := h p hp
  have hu := (uIcc_of_le ok.le).subset
  exact (ok.solves.mono hu).reads_of_unique (D := fun _ => univ)
    (fun t ht z hz hz0 => by
      rw [endpt_self] at hz0
      rw [uIcc_of_le (hu ht).1] at hz
      exact ((ok.shorter (hu ht)).endpt_eq hz hz0 ⟨(hu ht).1, le_rfl⟩).symm)
    (fun _ hm _ hr => hl.models ⟨hp,hu hm.1⟩ (hq.pair hr))
    ⟨1, zero_lt_one, fun _ _ _ _ => trivial⟩
    (ha.models hp hq) (by rw [endpt_self]; exact .zero) (hb.models hp hq)

/-! ## Analytic dependence -/

variable [ArcTheory]

omit [SolveTheory] in
private theorem arc_cool {F : K → K → A → A} {w L : K → K → K}
    {x : K → K → A}
    (h : ∀ r ∈ delta, Whistle (F r) (w r) (L r) a b)
    (hx : ∀ r ∈ delta, SolvesZ (F r) (x r) (Icc a b))
    (hx0 : ∀ r ∈ delta, x r a = 0)
    (hp : ∀ r ∈ delta, ∀ t ∈ Icc a b, Price p (F r t 0))
    (hw : ∀ t ∈ Icc a b, Arc (fun r => w r t) ∧ Arc (fun r => (w r t)⁻¹))
    (hf : ∀ t ∈ Icc a b, ∀ z, Arc z → Arc (fun r => F r t (z r))) :
    Arc (fun r => x r b) := by
  let y := fun r => cool (w r) (x r)
  let U := {v : K → A | LiftsOn v (Icc a b) ∧ ∀ t ∈ Icc a b, Price p (v t)}
  have hy (r) (hr : r ∈ delta) : y r ∈ U :=
    ⟨(h r hr).lifts_cool (hx r hr).lifts, (h r hr).price_cool (hp r hr) (hx r hr) (hx0 r hr)⟩
  have hy' (r) (hr : r ∈ delta) : EqOn (map (F r) (w r) a (y r)) (y r) (Icc a b) :=
    (h r hr).fixed (hx r hr) (hx0 r hr)
  have impl : ArcImplicitZ y U
      (fun z => (∀ r ∈ delta, z r ∈ U) ∧ ∀ t ∈ Icc a b, Arc (fun r => z r t))
      (fun (t : Icc a b) r v => map (F r) (w r) a v t - v t) (fun _ => p) := by
    constructor
    · exact ⟨fun _ => y 0, ⟨fun _ _ => hy _ zero_mem_delta, fun _ _ => .const _⟩, rfl⟩
    · rintro z ⟨hz,hza⟩ v ⟨hv,hvp⟩ c hc hc0 _
      refine ⟨fun r hr => ⟨(hz r hr).1.add ((LiftsOn.const _).smul hv), ?_⟩,
        fun t ht => (hza t ht).add (hc.smul (.const _))⟩
      intro t ht
      refine (hz r hr).2 t ht |>.add ?_
      simpa only [zero_add, Pi.smul_apply] using (mem_delta.mp (hc0 hr)).price.smul (hvp t ht)
    · intro t r hr; rw [hy' r hr t.2, sub_self]
    · intro z hz t
      refine Arc.sub ((hw _ t.2).2.smul ?_) (hz.2 _ t.2)
      have e : (boxZ a t.val).set ⊆ Icc a b := by
        rw [boxZ_set_k, uIcc_of_le t.2.1]; exact Icc_subset_Icc le_rfl t.2.2
      exact arc_integralZ_finite
        (fun s hs => hf s (e hs) _ ((hw _ (e hs)).1.smul (hz.2 _ (e hs))))
        (fun r hr => ((h r hr).lifts_rhs ((h r hr).liftW.smul (hz.1 r hr).1)).mono e)
    · intro z hz t r hr
      have d := (h r hr).forward (hz.1 r hr).1 (hy r hr).1
        (fun s hs => ((hz.1 r hr).2 s hs).sub ((hy r hr).2 s hs)) _ t.2
      rw [hy' r hr t.2] at d
      have v := d.add ((hy r hr).2 _ t.2)
      rw [sub_add_cancel] at v
      exact v.sub ((hz.1 r hr).2 _ t.2)
    · intro z hz r hr q _ hd
      refine ⟨(LiftsOn.const _).smul ((hy r hr).1.sub (hz.1 r hr).1), fun t ht => ?_⟩
      have d := (h r hr).inverse (hy r hr).1 (hz.1 r hr).1 (hy' r hr)
        (fun s hs => hd ⟨s,hs⟩) t ht
      simpa only [show -q + (p+q) = p by ring, Pi.smul_apply, Pi.sub_apply] using (Price.mon (-q)).smul d
  have hb := (h _ zero_mem_delta).right
  have yy : Arc (fun r => y r b) := impl.arc_linear (LinearMap.proj b)
    (fun _ hz => hz.2 b hb) (fun _ hv => hv.2 b hb)
  exact ((hw _ hb).1.smul yy).congr fun _ hr => (h _ hr).warm hb _

/-- Analyticity. Compress to fixed times. It suffices to have arc hypotheses
at each fixed interpolation fraction. -/
theorem arc_endpt {F : K → K → A → A} {w L : K → K → K} {a b : K → K}
    (h : ∀ r ∈ delta, Whistle (F r) (w r) (L r) (a r) (b r))
    (hab : Arc (fun r => b r - a r))
    (hp : ∀ r ∈ delta, ∀ t ∈ Icc (a r) (b r), Price p (F r t 0))
    (hw : ∀ u ∈ Icc 0 1, Arc (fun r => w r (a r + u*(b r-a r))) ∧
      Arc (fun r => (w r (a r + u*(b r-a r)))⁻¹))
    (hf : ∀ u ∈ Icc 0 1, ∀ z, Arc z → Arc (fun r => F r (a r + u*(b r-a r)) (z r))) :
    Arc (fun r => endpt (F r) (a r) (b r)) := by
  let x := fun r u => endpt (F r) (a r) (a r + u*(b r-a r))
  suffices Arc (fun r => x r 1) by simpa [x] using this
  refine arc_cool (p:=p) (x:=x) (fun r hr => (h r hr).compress)
    (fun r hr => (h r hr).solves.affine (h r hr).segment)
    (fun r _ => by simp [x, endpt_self]) ?_ hw (fun _ hu z hz => hab.smul (hf _ hu z hz))
  intro r hr t ht
  simpa only [zero_add] using (h r hr).span.smul (hp r hr _ ((h r hr).segment ht))

end Whistle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier
