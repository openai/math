module
public import OAI.NumberTheory.BSD.AG.Metric.Defs
public import OAI.NumberTheory.BSD.AG.Stage.Basic
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.RankCircuits.EC.World
import OAI.NumberTheory.ShaFiniteness.Green.Local

public section

/-!
The predicate `Thetalike`, and basic facts about building metrics,
before proving invariance.
-/

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E G : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
variable {E' : Geo} {B : Type} [CommRing B] {t' : Bool} {I : Scope}

local notation "X" => stage E A t J
local notation "Y" => stage E' B t' I
local notation "dbl" => mul E A t J 2
local notation "dbl'" => mul E' B t' I 2

variable {L M : Line (stage E A t J)}
variable {m : World → stage E A t J (.of ℂ) → ℝ}

lemma Builds.pull (h : Builds L m)
    {g : Hom Y X} (hg : g.comp dbl' = (dbl).comp g) :
    Builds (L.pull g) (fun w x => m w (g x)) := by
  induction h with
  | zero => rw [Line.zero_pull]; exact .zero
  | add _ _ i j => rw [Line.add_pull]; exact i.add j
  | neg _ i => rw [Line.neg_pull]; exact i.neg
  | @theta G f hf =>
    apply Builds.theta (f := f.comp g)
    rw [Hom.comp_assoc, hg, ← Hom.comp_assoc, hf]
    rfl

lemma Builds.pos (h : Builds L m) (w : World) (x) : 0 < m w x := by
  induction h with
  | zero => exact zero_lt_one
  | add _ _ i j => exact mul_pos i j
  | neg _ i => exact inv_pos.mpr i
  | @theta G f _ =>
    dsimp only
    unfold green
    split
    · exact zero_lt_one
    · exact G.delta_pos w ‹_›

lemma comp_origin_zero_of_dbl {f : Hom X (Curve G)}
    (hf : f.comp dbl = (2 : ℤ) • f) : f.comp (origin E A t J) = 0 := by
  apply Hom.ext
  intro R p
  have h := congrArg (fun g => Hom.app g (origin E A t J p)) hf
  simp only [Hom.comp_apply, mul_origin, two_smul, Hom.add_apply] at h
  exact add_left_cancel ((h.symm).trans (add_zero _).symm)

lemma Builds.origin_val (h : Builds L m) (w : World) (e : A →+* ℂ) :
    m w (e, 0) = 1 := by
  induction h with
  | zero => rfl
  | add _ _ i j => simp [i,j]
  | neg _ i => exact inv_eq_one.mpr i
  | @theta G f hf =>
    change green G w (Curve.toPt G ((f.comp (origin E A t J)) e)) = 1
    simp [comp_origin_zero_of_dbl hf, green]

lemma Builds.thetalike (h : Builds L m) : Thetalike L := ⟨_,h⟩

namespace Thetalike

lemma builds (h : Thetalike L) : Builds L (metric L) := by
  unfold metric
  rw [dite_eq_left h]
  exact h.choose_spec

lemma zero : Thetalike (0 : Line X) := Builds.zero.thetalike

lemma add (h : Thetalike L) (k : Thetalike M) : Thetalike (L + M) :=
  (h.builds.add k.builds).thetalike

lemma neg (h : Thetalike L) : Thetalike (-L) := h.builds.neg.thetalike

lemma sub (h : Thetalike L) (k : Thetalike M) : Thetalike (L - M) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

private def subgroup : AddSubgroup (Line X) where
  carrier := Set.ofPred Thetalike
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

lemma nsmul (h : Thetalike L) (n : ℕ) : Thetalike (n • L) := subgroup.nsmul_mem h n
lemma zsmul (h : Thetalike L) (n : ℤ) : Thetalike (n • L) := subgroup.zsmul_mem h n

lemma sum {ι : Type*} {s : Finset ι} {l : ι → Line X}
    (h : ∀ i ∈ s, Thetalike (l i)) : Thetalike (∑ i ∈ s, l i) :=
  subgroup.sum_mem h

lemma theta {f : Hom X (Curve G)} (hf : f.comp dbl = (2 : ℤ) • f) :
    Thetalike ((Curve.θ G).pull f) :=
  (Builds.theta hf).thetalike

lemma theta_coord (i : Axis) :
    Thetalike ((Curve.θ _).pull (stage.coord E A t J i)) :=
  theta (coord_comp_mul ..)

lemma pull (h : Thetalike L) {g : Hom Y X}
    (hg : g.comp dbl' = (dbl).comp g) : Thetalike (L.pull g) :=
  (h.builds.pull hg).thetalike

lemma pull_change (h : Thetalike L) (φ : A →+* B) :
    Thetalike (L.pull (stage.change E φ t J)) :=
  h.pull rfl

lemma pull_field (h : Thetalike L) {K : Type} [Field K]
    (p : Hom (Spec K) X) : L.pull p = 0 := by
  obtain ⟨m,h⟩ := h
  induction h with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | neg _ i => simp [i]
  | theta => rw [← Line.pull_comp, Curve.θ_pull_field]

lemma pull_origin (h : Thetalike L) : L.pull (origin E A t J) = 0 := by
  obtain ⟨m,h⟩ := h
  induction h with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | neg _ i => simp [i]
  | theta hf =>
    rw [← Line.pull_comp, comp_origin_zero_of_dbl hf, Curve.θ_pull_zero]

end Thetalike

lemma metric_pos (L : Line X) (w : World) (x) : 0 < metric L w x := by
  by_cases h : Thetalike L
  · exact h.builds.pos w x
  · simp [metric, h]

lemma metric_origin (L : Line X) (w : World) (e : A →+* ℂ) :
    metric L w (e,0) = 1 := by
  by_cases h : Thetalike L
  · exact h.builds.origin_val w e
  · simp [metric, h]

end OAI.NumberTheory.BSD.AG.stage

/-!
# Invariance API
-/

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness

/-- Invariance of built metrics, boundedness on sections, adelic upper bound. -/
class MetricAPI : Prop where
  invariant {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
    {L M : Line (stage E A t J)} {m n}
    (hL : Builds L m) (hM : Builds M n) (i : L.Iso M) (w : World)
    (x : stage E A t J (.of ℂ)) (h : i.val (x.1, 0) = 1) :
    w.v (i.val x) * n w x = m w x
  bddAbove_fee {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
    {L : Line (stage E A t J)} (hL : Thetalike L)
    {s} (hs : L.Section s) (e : A →+* ℂ) (w : World) :
    BddAbove (Set.range fun x => fee L w s (e, x))
  adelic {E : Geo} {t : Bool} {J : Scope}
    {L : Line (stage E alg t J)} (hL : Thetalike L)
    {s} (hs : L.Section s) :
    ∃ d : ℕ, 0 < d ∧
      (∀ g, sNorm L (algebraMap alg ℂ) (.inf g) s ≤ d) ∧
      (∀ (p : Nat.Primes) (g : ℂ ≃+* Cp p),
        (World.fin g).v d * sNorm L (algebraMap alg ℂ) (.fin g) s ≤ 1)

end OAI.NumberTheory.BSD.AG.stage

/-!
# Metrics at a point

Via invariance.
-/

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E G : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
variable {E' : Geo} {B : Type} [CommRing B] {t' : Bool} {I : Scope}

local notation "X" => stage E A t J
local notation "Y" => stage E' B t' I
local notation "dbl" => mul E A t J 2
local notation "dbl'" => mul E' B t' I 2

variable {L M : Line (stage E A t J)}

section
variable (L) (w : World)

lemma fee_nonneg (s : Val X) (x) : 0 ≤ fee L w s x :=
  mul_nonneg (w.v.nonneg _) (metric_pos ..).le

lemma fee_eq_zero (s : Val X) (x) : fee L w s x = 0 ↔ s x = 0 := by
  simp [fee, (metric_pos ..).ne']

lemma fee_zero (x) : fee L w 0 x = 0 := by
  simp [fee_eq_zero]

lemma fee_neg (s : Val X) (x) : fee L w (-s) x = fee L w s x := by
  simp [fee]

lemma fee_add_le (s r : Val X) (x) :
    fee L w (s+r) x ≤ fee L w s x + fee L w r x := by
  unfold fee
  rw [Val.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (w.v.add_le ..) (metric_pos ..).le

lemma fee_add_le_max [Mist.Ultra w.v] (s r : Val X) (x) :
    fee L w (s+r) x ≤ max (fee L w s x) (fee L w r x) := by
  unfold fee
  rw [Val.add_apply, ← max_mul_of_nonneg _ _ (metric_pos ..).le]
  exact mul_le_mul_of_nonneg_right (Mist.Ultra.na ..) (metric_pos ..).le

lemma fee_sum_le_loss {ι : Type*} (s : Finset ι) (f : ι → Val X) (x)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, fee L w (f i) x ≤ b) :
    fee L w (∑ i ∈ s, f i) x ≤ w.loss s.card * b := by
  change w.v (Val.eval x _) * _ ≤ _
  rw [map_sum, ← le_div_iff₀ (metric_pos ..), mul_div_assoc]
  exact w.v_sum _ _ (div_nonneg hb (metric_pos ..).le)
    fun i hi => (le_div_iff₀ (metric_pos ..)).mpr (h i hi)

lemma fee_smul (a : A) (s : Val X) (x) :
    fee L w (a • s) x = w.v (x.1 a) * fee L w s x := by
  rw [fee, Algebra.smul_def, Val.mul_apply, map_mul, mul_assoc]
  rfl

end

variable [MetricAPI]

lemma Builds.metric_eq {m} (h : Builds L m) : metric L = m := by
  funext w x
  simpa using MetricAPI.invariant h h.thetalike.builds (.refl L) w x rfl

lemma metric_zero (w : World) (x : X (.of ℂ)) : metric 0 w x = 1 := by
  rw [Builds.zero.metric_eq]

lemma metric_add (hL : Thetalike L) (hM : Thetalike M) (w : World) (x) :
    metric (L+M) w x = metric L w x * metric M w x := by
  rw [(hL.builds.add hM.builds).metric_eq]

lemma metric_neg (hL : Thetalike L) (w : World) (x) :
    metric (-L) w x = (metric L w x)⁻¹ := by
  rw [hL.builds.neg.metric_eq]

lemma metric_sub (hL : Thetalike L) (hM : Thetalike M) (w : World) (x) :
    metric (L-M) w x = metric L w x / metric M w x := by
  rw [sub_eq_add_neg, metric_add hL hM.neg, metric_neg hM, div_eq_mul_inv]

lemma metric_nsmul (hL : Thetalike L) (n : ℕ) (w : World) (x) :
    metric (n • L) w x = metric L w x ^ n := by
  induction n with
  | zero => rw [zero_smul, metric_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, metric_add (hL.nsmul _) hL, ih, pow_succ]

lemma metric_zsmul (hL : Thetalike L) (n : ℤ) (w : World) (x) :
    metric (n • L) w x = metric L w x ^ n := by
  cases n with
  | ofNat n => simpa using metric_nsmul hL n w x
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ : ℤ) from rfl, neg_smul, natCast_zsmul, metric_neg (hL.nsmul _),
      metric_nsmul hL, zpow_neg, zpow_natCast]

lemma metric_sum {ι : Type*} {s : Finset ι} {l : ι → Line X}
    (h : ∀ i ∈ s, Thetalike (l i)) (w : World) (x) :
    metric (∑ i ∈ s, l i) w x = ∏ i ∈ s, metric (l i) w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [metric_zero]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi, metric_add h.1 (.sum h.2), ih h.2]

lemma metric_theta {f : Hom X (Curve G)} (hf : f.comp dbl = (2 : ℤ) • f)
    (w : World) (x) :
    metric ((Curve.θ G).pull f) w x = green G w (Curve.toPt G (f x)) := by
  rw [(Builds.theta hf).metric_eq]

lemma metric_theta_coord (i : Axis) (w : World) (x) :
    metric ((Curve.θ _).pull (coord E A t J i)) w x =
      green (i.color.geo E) w (Curve.toPt _ (coord E A t J i x)) :=
  metric_theta (coord_comp_mul ..) w x

lemma metric_pull (hL : Thetalike L)
    {g : Hom Y X} (hg : g.comp dbl' = (dbl).comp g)
    (w : World) (x) :
    metric (L.pull g) w x = metric L w (g x) := by
  rw [(hL.builds.pull hg).metric_eq]

lemma metric_pull_change (hL : Thetalike L) (φ : A →+* B) (w : World) (x) :
    metric (L.pull (stage.change E φ t J)) w x =
      metric L w (stage.change E φ t J x) :=
  metric_pull hL (change_comp_mul ..) ..

lemma metric_iso (hL : Thetalike L) (hM : Thetalike M)
    (i : L.Iso M) (hi : (origin E A t J).val i.val = 1)
    (w : World) (x : X (.of ℂ)) :
    w.v (i.val x) * metric M w x = metric L w x :=
  MetricAPI.invariant hL.builds hM.builds i w x
    (congrArg (fun u => Val.app u x.1) hi)

lemma fee_one (w : World) (x : X (.of ℂ)) : fee 0 w 1 x = 1 := by
  simp [fee, metric_zero]

lemma fee_mul (hL : Thetalike L) (hM : Thetalike M)
    (w : World) (s r : Val X) (x) :
    fee (L+M) w (s*r) x = fee L w s x * fee M w r x := by
  unfold fee
  rw [Val.mul_apply, map_mul, metric_add hL hM, mul_mul_mul_comm]

lemma fee_pow (hL : Thetalike L) (n : ℕ) (w : World) (s : Val X) (x) :
    fee (n • L) w (s^n) x = fee L w s x ^ n := by
  unfold fee
  rw [Val.pow_apply, map_pow, metric_nsmul hL, mul_pow]

lemma fee_prod {ι : Type*} {s : Finset ι} {l : ι → Line X}
    (h : ∀ i ∈ s, Thetalike (l i))
    (w : World) (f : ι → Val X) (x) :
    fee (∑ i ∈ s, l i) w (∏ i ∈ s, f i) x = ∏ i ∈ s, fee (l i) w (f i) x := by
  change w.v (Val.eval x _) * _ = _
  rw [map_prod, map_prod, metric_sum h, ← Finset.prod_mul_distrib]
  rfl

lemma fee_pull (hL : Thetalike L)
    {g : Hom Y X} (hg : g.comp dbl' = (dbl).comp g)
    (w : World) (s : Val X) (x) :
    fee (L.pull g) w (g.val s) x = fee L w s (g x) := by
  simp [fee, metric_pull hL hg]

lemma fee_change (hL : Thetalike L) (φ : A →+* B) (w : World) (s : Val X) (x) :
    fee (L.pull (stage.change E φ t J)) w ((stage.change E φ t J).val s) x =
      fee L w s (stage.change E φ t J x) :=
  fee_pull hL (change_comp_mul ..) ..

lemma fee_iso (hL : Thetalike L) (hM : Thetalike M)
    (i : L.Iso M) (hi : (origin E A t J).val i.val = 1)
    (w : World) (s : Val X) (x) :
    fee M w (i.val * s) x = fee L w s x := by
  unfold fee
  rw [Val.mul_apply, mul_comm (i.val x), map_mul, mul_assoc, metric_iso hL hM i hi]

end OAI.NumberTheory.BSD.AG.stage

/-!
# Sup norm on sections
-/

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
variable {E' : Geo} {B : Type} [CommRing B] {t' : Bool} {I : Scope}

local notation "X" => stage E A t J
local notation "Y" => stage E' B t' I
local notation "dbl" => mul E A t J 2
local notation "dbl'" => mul E' B t' I 2

variable {L M : Line (stage E A t J)}

lemma sNorm_nonneg (L : Line X) (e : A →+* ℂ) (w : World) (s) :
    0 ≤ sNorm L e w s :=
  Real.iSup_nonneg fun _ => fee_nonneg ..

lemma sNorm_zero (L : Line X) (e : A →+* ℂ) (w : World) :
    sNorm L e w 0 = 0 := by
  simp [sNorm, fee_zero]

lemma sNorm_neg (L : Line X) (e : A →+* ℂ) (w : World) (s) :
    sNorm L e w (-s) = sNorm L e w s := by
  simp [sNorm, fee_neg]

lemma sNorm_smul (L : Line X) (e : A →+* ℂ) (w : World) (a : A) (s) :
    sNorm L e w (a • s) = w.v (e a) * sNorm L e w s := by
  unfold sNorm
  rw [Real.mul_iSup_of_nonneg (w.v.nonneg _)]
  simp [fee_smul]

lemma sNorm_le {s} {e : A →+* ℂ} {w : World} {b : ℝ}
    (h : ∀ x, fee L w s (e,x) ≤ b) : sNorm L e w s ≤ b :=
  ciSup_le h

variable [MetricAPI]

lemma sNorm_one (e : A →+* ℂ) (w : World) :
    sNorm (0 : Line X) e w 1 = 1 := by
  simp [sNorm, fee_one]

lemma sNorm_pow (hL : Thetalike L) (n : ℕ) (e : A →+* ℂ) (w : World) (s) :
    sNorm (n • L) e w (s^n) = sNorm L e w s ^ n := by
  unfold sNorm
  rw [Real.iSup_pow (fun _ => fee_nonneg ..)]
  simp [fee_pow hL]

lemma sNorm_iso (hL : Thetalike L) (hM : Thetalike M)
    (i : L.Iso M) (hi : (origin E A t J).val i.val = 1)
    (e : A →+* ℂ) (w : World) (s) :
    sNorm M e w (i.val * s) = sNorm L e w s := by
  simp [sNorm, fee_iso hL hM i hi]

lemma sNorm_change (hL : Thetalike L)
    (φ : A →+* B) (f : B →+* ℂ) (w : World) (s) :
    sNorm (L.pull (stage.change E φ t J)) f w ((stage.change E φ t J).val s) =
      sNorm L (f.comp φ) w s := by
  unfold sNorm
  simp only [fee_change hL]
  rfl

variable {s r : Val (stage E A t J)}

lemma fee_le_sNorm (hL : Thetalike L) (hs : L.Section s)
    (e : A →+* ℂ) (w : World) (x) :
    fee L w s (e,x) ≤ sNorm L e w s :=
  le_ciSup (MetricAPI.bddAbove_fee hL hs e w) x

lemma sNorm_le_iff (hL : Thetalike L) (hs : L.Section s)
    (e : A →+* ℂ) (w : World) (b : ℝ) :
    sNorm L e w s ≤ b ↔ ∀ x, fee L w s (e,x) ≤ b :=
  ⟨fun h x => (fee_le_sNorm hL hs e w x).trans h, sNorm_le⟩

lemma sNorm_eq_zero_iff (hL : Thetalike L) (hs : L.Section s)
    (e : A →+* ℂ) (w : World) :
    sNorm L e w s = 0 ↔ ∀ x, s ((e,x) : X (.of ℂ)) = 0 := by
  rw [← (sNorm_nonneg L e w s).ge_iff_eq', sNorm_le_iff hL hs]
  exact forall_congr' fun x => (fee_nonneg ..).ge_iff_eq'.trans (fee_eq_zero ..)

lemma sNorm_mul_le (hL : Thetalike L) (hM : Thetalike M)
    (hs : L.Section s) (hr : M.Section r) (e : A →+* ℂ) (w : World) :
    sNorm (L+M) e w (s*r) ≤ sNorm L e w s * sNorm M e w r := by
  refine sNorm_le fun x => ?_
  rw [fee_mul hL hM]
  exact mul_le_mul (fee_le_sNorm hL hs e w x) (fee_le_sNorm hM hr e w x)
    (fee_nonneg ..) (sNorm_nonneg ..)

lemma sNorm_add_le (hL : Thetalike L)
    (hs : L.Section s) (hr : L.Section r) (e : A →+* ℂ) (w : World) :
    sNorm L e w (s+r) ≤ sNorm L e w s + sNorm L e w r :=
  sNorm_le fun x => (fee_add_le ..).trans <|
    add_le_add (fee_le_sNorm hL hs e w x) (fee_le_sNorm hL hr e w x)

lemma sNorm_add_le_max (hL : Thetalike L)
    (hs : L.Section s) (hr : L.Section r) (e : A →+* ℂ) (w : World) [Mist.Ultra w.v] :
    sNorm L e w (s+r) ≤ max (sNorm L e w s) (sNorm L e w r) :=
  sNorm_le fun x => (fee_add_le_max ..).trans <|
    max_le_max (fee_le_sNorm hL hs e w x) (fee_le_sNorm hL hr e w x)

lemma sNorm_sum_le_loss (hL : Thetalike L)
    {ι : Type*} (s : Finset ι) (f : ι → Val X)
    (hf : ∀ i ∈ s, L.Section (f i)) (e : A →+* ℂ) (w : World)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, sNorm L e w (f i) ≤ b) :
    sNorm L e w (∑ i ∈ s, f i) ≤ w.loss s.card * b :=
  sNorm_le fun x => fee_sum_le_loss L w s f _ hb fun i hi =>
    (fee_le_sNorm hL (hf i hi) e w x).trans (h i hi)

lemma sNorm_pull_le (hL : Thetalike L) (hs : L.Section s)
    {g : Hom Y X} (hg : g.comp dbl' = (dbl).comp g)
    {e : A →+* ℂ} {f : B →+* ℂ}
    (hb : ∀ x, (g ((f,x) : Y (.of ℂ))).1 = e) (w : World) :
    sNorm (L.pull g) f w (g.val s) ≤ sNorm L e w s := by
  refine sNorm_le fun x => ?_
  rw [fee_pull hL hg, ← hb x]
  exact fee_le_sNorm hL hs _ w (g ((f,x) : Y (.of ℂ))).2

lemma sNorm_pull (hL : Thetalike L)
    {g : Hom Y X} (hg : g.comp dbl' = (dbl).comp g)
    {e : A →+* ℂ} {f : B →+* ℂ}
    (hb : ∀ x, (g ((f,x) : Y (.of ℂ))).1 = e)
    (hsurj : Function.Surjective fun x => (g ((f,x) : Y (.of ℂ))).2) (w : World) (s) :
    sNorm (L.pull g) f w (g.val s) = sNorm L e w s := by
  unfold sNorm
  conv_rhs => rw [← hsurj.iSup_comp]
  congr 1
  funext x
  rw [fee_pull hL hg, ← hb x]
  rfl

end OAI.NumberTheory.BSD.AG.stage

/-!
# Metric and field automorphisms
-/

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}

local notation "X" => stage E A t J

variable {L : Line (stage E A t J)}

lemma Thetalike.eval_map (hL : Thetalike L) {s} (hs : L.Section s)
    {K : Type} [Field K] {R : LR} (x : X (.of K)) (g : K →+* R) :
    s ((X).map (S := R) g x) = g (s x) := by
  have h := hs.pull (test x)
  rw [hL.pull_field, Line.zero_section_iff] at h
  obtain ⟨a,ha⟩ := h (spec_plot_id K)
  simp only [Hom.val_apply] at ha
  have eq : s x = a := by
    rw [← test_id x]
    exact ha (.of K) (RingHom.id K)
  rw [eq]
  exact ha R g

private lemma map_pair (x : power E t J (.of ℂ)) (e : A →+* ℂ) (g : ℂ →+* ℂ) :
    (X).map (S := .of ℂ) g ((e,x) : X (.of ℂ)) =
      (g.comp e, (power E t J).map (S := .of ℂ) g x) := by
  have eTest : test (R := .of ℂ) ((e,x) : X (.of ℂ)) = (Spec.map e).pair (test x) := by
    apply test_ext
    rw [test_id]
    change (e,x) = (e, _)
    rw [test_id]
  exact congrArg (fun f => Hom.app f (R := .of ℂ) g) eTest

private lemma map_surj (S : Space) (g : AutC) :
    Function.Surjective (S.map (R := .of ℂ) (S := .of ℂ) g.toRingHom) := by
  intro x
  refine ⟨S.map g.symm.toRingHom x, ?_⟩
  rw [← S.map_comp, show g.toRingHom.comp g.symm.toRingHom = RingHom.id ℂ from
    RingHom.ext (fun _ => g.apply_symm_apply _), S.map_id]

variable [Curve.PtAPI]

lemma Builds.wact_val {m} (h : Builds L m)
    (w : World) (g : AutC) (x) :
    m (wact w g) x = m w ((X).map g.toRingHom x) := by
  induction h with
  | zero => rfl
  | add _ _ i j => simp only [i,j]
  | neg _ i => simp only [i]
  | @theta G f _ =>
    dsimp only
    rw [f.naturality, green_wact]
    rw [← Curve.toPt_test_auto]
    rfl

lemma metric_wact (hL : Thetalike L)
    (w : World) (g : AutC) (x) :
    metric L (wact w g) x = metric L w ((X).map g.toRingHom x) :=
  hL.builds.wact_val w g x

lemma fee_wact (hL : Thetalike L) {s} (hs : L.Section s)
    (w : World) (g : AutC) (x) :
    fee L (wact w g) s x = fee L w s ((X).map g.toRingHom x) := by
  unfold fee
  rw [metric_wact hL, v_wact, hL.eval_map hs]
  rfl

lemma sNorm_wact (hL : Thetalike L) {s} (hs : L.Section s)
    (e : A →+* ℂ) (w : World) (g : AutC) :
    sNorm L e (wact w g) s = sNorm L (g.toRingHom.comp e) w s := by
  unfold sNorm
  conv_rhs => rw [← (map_surj _ g).iSup_comp]
  congr 1
  funext x
  rw [fee_wact hL hs, map_pair]

lemma over_sNorm {F : Amb} {L : Line (stage E F t J)}
    (hL : Thetalike L) {s} (hs : L.Section s) :
    ShaFiniteness.Over F (fun w => sNorm L (algebraMap F ℂ) w s) := by
  refine over_iff.mpr fun w g hg => ?_
  have he : g.toRingHom.comp (algebraMap F ℂ) = algebraMap F ℂ :=
    RingHom.ext fun x => hg _ x.property
  rw [sNorm_wact hL hs, he]

end OAI.NumberTheory.BSD.AG.stage
