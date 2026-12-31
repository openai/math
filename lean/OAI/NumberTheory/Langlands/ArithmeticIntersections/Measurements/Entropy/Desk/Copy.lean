module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Tag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Angular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab

/-!
# Per log-width debit functions

For copying, we pay integration over a frequency slab. Keep
track of the cost per unit log-width, just using carrier wedges
where the shell coordinate is positive.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open MeasureTheory Thin
open scoped ENNReal RealInnerProductSpace
open Real (log exp)

structure Debit (u : Plane) (f : Plane → ℝ≥0∞) (c : ℝ) : Prop where
  meas : Measurable f
  clears ⦃a b⦄ : 0 < a → a ≤ b →
    Clears (∫⁻ q in slab u a b, f q ∂Λ Plane) (log (b/a) * c)

namespace Debit

variable {u : Plane} {f g : Plane → ℝ≥0∞} {c d : ℝ}

lemma nonneg (h : Debit u f c) : 0 ≤ c := by
  simpa using (h.clears zero_lt_one (Real.one_lt_exp_iff.mpr zero_lt_one).le).nonneg

lemma mul (h : Debit u f c) {k} (hk : 0 ≤ k) :
    Debit u (fun q => ENNReal.ofReal k * f q) (k*c) where
  meas := measurable_const.mul h.meas
  clears _ _ ha hab := by
    rw [lintegral_const_mul _ h.meas,mul_left_comm _ k]
    exact (Clears.ofReal hk).mul (h.clears ha hab)

lemma zero : Debit u (fun _ => 0) 0 :=
  ⟨measurable_const,fun _ _ _ _ => ⟨by simp,by simp⟩⟩


lemma add (h : Debit u f c) (k : Debit u g d) :
    Debit u (fun q => f q + g q) (c+d) where
  meas := h.meas.add k.meas
  clears _ _ ha hab := by
    rw [lintegral_add_left h.meas,mul_add]
    exact (h.clears ha hab).add (k.clears ha hab)

lemma sub (h : Debit u f c) (k : Debit u g d) (le : g ≤ f) :
    Debit u (fun q => f q - g q) (c-d) where
  meas := h.meas.sub k.meas
  clears _ _ ha hab := by
    rw [mul_sub]
    refine Clears.cancel ?_ (k.clears ha hab)
    simp_rw [← lintegral_add_right _ k.meas, tsub_add_cancel_of_le (le _)]
    exact h.clears ha hab

lemma sum {J : Type*} {F : J → Plane → ℝ≥0∞} {C : J → ℝ} (s : Finset J)
    (h : ∀ i ∈ s, Debit u (F i) (C i)) :
    Debit u (fun q => ∑ i ∈ s, F i q) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (u := u)
  | insert i s hi ih =>
    simp only [Finset.mem_insert,forall_eq_or_imp] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

end Debit

/-- Wedge debit function. -/
def pen (o : Pole) (S : Set ℝ) (v : Plane) : Plane → ℝ≥0∞ :=
  (o.wedge S).indicator fun q => ENNReal.ofReal ⟪v,q⟫


lemma pen_on {o : Pole} {S : Set ℝ} (v : Plane) {q} (h : q ∈ o.wedge S) :
    pen o S v q = ENNReal.ofReal ⟪v,q⟫ := Set.indicator_of_mem h _

lemma pen_off {o : Pole} {S : Set ℝ} (v : Plane) {q} (h : q ∉ o.wedge S) :
    pen o S v q = 0 := Set.indicator_of_notMem h _

lemma debit_pen {u : Plane} {o : Pole} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ x ∈ S, 0 < ⟪u,o.slice x⟫) (v : Plane) :
    Debit u (pen o S v) (omega o S v) where
  meas := .indicator (by fun_prop) (o.measurable_wedge hS)
  clears a b ha hab := by
    have hk : ∀ x ∈ S, 0 < |⟪u,o.slice x⟫| := fun x hx => abs_pos.mpr (hp x hx).ne'
    rw [pen,lintegral_indicator (o.measurable_wedge hS),
      Measure.restrict_restrict (o.measurable_wedge hS)]
    unfold slab
    change Clears (∫⁻ q in _ ∩ (fun q => |⟪u,q⟫|) ⁻¹' Set.Ioo a b, _ ∂Λ Plane) _
    rw [o.lintegral_wedge_shell hS (by fun_prop) _ (by fun_prop) _ hk ha hab]
    · exact (Clears.ofReal (Real.log_nonneg ((one_le_div ha).mpr hab))).mul (clears_omega ..)
    · intro x _ t ht
      rw [real_inner_smul_right,ENNReal.ofReal_mul ht.le]
    · intro x _ t ht
      rw [real_inner_smul_right,abs_mul,abs_of_pos ht]


lemma omega_axis (o : Pole) (C : Cone) :
    omega o (Set.Ioo C.l C.h) o.axis = C.arch := by
  simp only [omega,Pole.inner_axis,Pole.moment_v]
  exact C.clears.toReal

lemma debit_arch (o : Pole) (C : Cone) :
    Debit o.axis (pen o (Set.Ioo C.l C.h) o.axis) C.arch := by
  rw [← omega_axis o]
  exact debit_pen measurableSet_Ioo (by simp) _

lemma Debit.except_band {u : Plane} {f : Plane → ℝ≥0∞} {c a b B : ℝ} (h : Debit u f c)
    (ha : 0 < a) (hb : a ≤ b) (hB : b ≤ B) :
    Clears (∫⁻ q in slab u a B, (slab u a b)ᶜ.indicator f q ∂Λ Plane)
      ((log (B/a) - log (b/a)) * c) := by
  rw [sub_mul]
  let S := slab u a b
  have m : MeasurableSet S := measurableSet_slab
  have sub : S ⊆ slab u a B := fun _ hx => ⟨hx.1,hx.2.trans_le hB⟩
  have hc : Clears (∫⁻ q in slab u a B, S.indicator f q ∂Λ Plane) (log (b/a) * c) := by
    rw [lintegral_indicator m, Measure.restrict_restrict m,
      Set.inter_eq_self_of_subset_left sub]
    exact h.clears ha hb
  refine Clears.cancel ?_ hc
  rw [← lintegral_add_right _ (h.meas.indicator m)]
  convert! h.clears ha (hb.trans hB) using 1
  apply lintegral_congr; intro q
  change Sᶜ.indicator _ _ + _ = _
  by_cases h : q ∈ S <;> simp [h]


/-- Bill mass on a set. -/
structure KeepsTotal (S : Set Plane) (f : Plane → ℝ≥0∞) (c : ℝ) : Prop where
  meas : Measurable f
  clears : Clears (∫⁻ q in S, f q ∂Λ Plane) c

variable {S : Set Plane} {f g : Plane → ℝ≥0∞} {c d : ℝ}

lemma KeepsTotal.add (h : KeepsTotal S f c) (k : KeepsTotal S g d) :
    KeepsTotal S (fun q => f q + g q) (c+d) :=
  ⟨h.meas.add k.meas,by rw [lintegral_add_left h.meas]; exact h.clears.add k.clears⟩

lemma KeepsTotal.mul (h : KeepsTotal S f c) {k : ℝ} (hk : 0 ≤ k) :
    KeepsTotal S (fun q => ENNReal.ofReal k * f q) (k*c) := by
  refine ⟨measurable_const.mul h.meas, ?_⟩
  rw [lintegral_const_mul _ h.meas]
  exact (Clears.ofReal hk).mul h.clears

lemma Debit.slab_mass {u} (h : Debit u f c) {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) :
    KeepsTotal (slab u a (p*a)) f (log p * c) := by
  refine ⟨h.meas, ?_⟩
  simpa [mul_div_cancel_right₀ _ ha.ne'] using h.clears ha (le_mul_of_one_le_left ha.le hp)


lemma Debit.total_except {u} (h : Debit u f c) {a b p : ℝ} (ha : 0 < a)
    (hb : a ≤ b) (hp : b ≤ p*a) :
    KeepsTotal (slab u a (p*a)) ((slab u a b)ᶜ.indicator f) ((log p - log (b/a))*c) := by
  refine ⟨h.meas.indicator measurableSet_slab.compl,?_⟩
  simpa [mul_div_cancel_right₀ _ ha.ne'] using h.except_band ha hb hp

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

/-!
# Copying bounds

We use W SaveAPI at a whole view. Trimming full and branch
needs by debit functions. A coupon also makes branch need zero on
a designated slab.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open scoped ENNReal RealInnerProductSpace
variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]

open Thin NumberField MeasureTheory

open Real (log)

namespace View
variable [Nonempty L] (w : View V) (s : Raster V L)

/-- Coverage to target g with unmet need ≤ f, uniformly over styli. -/
def Trim {A : Type} [AddCommGroup A] (q : Plane) (y : L → A)
    (g : ℝ) (f : ℝ≥0∞) :=
  ∃ d : ℝ, ENNReal.ofReal g ≤ f + ENNReal.ofReal d ∧ ∀ r, w.Deep s r q d y

variable {w s} {P : Palette} {v q : Plane} {g : ℝ} {f : ℝ≥0∞}
  {A : Type} [AddCommGroup A] {y : L → A}

lemma Trim.ofDeep (hy : ∀ r, w.Deep s r q g y) :
    w.Trim s q y g f :=
  ⟨g,by simp,hy⟩

lemma Trim.full (hy : w.Home s (info y)) (hf : ENNReal.ofReal g ≤ f) :
    w.Trim s q y g f :=
  ⟨0,by simpa, fun _ => deep_nonpos hy le_rfl⟩

lemma Trim.stylus (h : w.Trim s q y g f) (r : Stylus w.p A) :
    ENNReal.ofReal g - w.depth s r y q ≤ f :=
  let ⟨_,h,k⟩ := h
  tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl (k r).bound))


lemma Trim.integer (h : w.Trim s q y g f) (e : A →+ ℤ) :
    ENNReal.ofReal g ≤ f + (w.spectrum s).full V.ap 0
      (Set.rangeFactorization y) (fun j => e j.val) q := by
  obtain ⟨d,dg,h⟩ := h
  refine dg.trans (add_le_add le_rfl (le_iInf ?_))
  exact fun k => (h (Stylus.digit w.p k e)).bound

lemma Trim.box {y : L → 𝓞 P.F} (h : w.Trim s q y g f) :
    ENNReal.ofReal g - (⨅ j, (w.spectrum s).full V.ap 0
      (Set.rangeFactorization y) (fun i => P.basis.repr i.val j) q) ≤ f := by
  obtain ⟨d,dg,h⟩ := h
  apply tsub_le_iff_right.mpr
  refine dg.trans (add_le_add le_rfl (le_iInf fun j => le_iInf fun k => ?_))
  exact (h (Stylus.digit w.p k (P.basis.coord j).toAddMonoidHom)).bound

omit [Nonempty L] [AddCommGroup A] in
lemma gap_dot :
    w.gap s (dot (V.ap.site v) (info y)) =
    w.window.gap (w.screen s) (w.window.record (V.ap.atTime 0 v) (Set.rangeFactorization y)) := by
  rw [show info y = info (Set.rangeFactorization y) from Setoid.ext fun _ _ =>
    ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩, gap, dots, atZero]


lemma p_gt (w : View V) : 1 < (w.p.val : ℝ) := by exact_mod_cast w.p.prop.one_lt
lemma p_log (w : View V) : 0 < log w.p.val := Real.log_pos w.p_gt

variable [SaveAPI]
variable {u : Plane} {N m : ℕ} {a b c : ℝ}

lemma save_int {y : L → ℤ} (hy : w.Home s (info y)) (hu : u ≠ 0) (ha : 0 < a)
    (hn : 0 < N) (box : ∃ i : ℤ, ∀ j, y j ∈ Set.Ico i (i+N))
    {F} (db : Debit u F c)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u a (w.p.val * a) → w.Trim s q y ⟪v,q⟫ (F q)) :
    w.Covers s (dot (V.ap.site v) (info y)) (log N * c) := by
  have nl : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast hn)
  let x := Set.rangeFactorization y
  have box' : ∃ i : ℤ, ∀ j : Set.range y, j.val ∈ Set.Ico i (i+N) :=
    box.imp fun _ g => by rintro ⟨_,l,rfl⟩; exact g l
  refine ⟨mul_nonneg nl db.nonneg,?_⟩
  rw [gap_dot]
  refine (w.window.save_int hy.range.held _ _ hu ha hn.ne' Subtype.val box' x
    (fun _ _ => Subtype.ext)).trans ?_

  have eq := ((db.slab_mass w.p_gt.le ha).mul (div_nonneg nl w.p_log.le)).clears.eq
  rw [← mul_assoc,div_mul_cancel₀ _ w.p_log.ne'] at eq
  rw [← eq]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_slab).mpr ?_)
  filter_upwards [h] with q hq sq
  exact mul_le_mul' le_rfl (tsub_le_iff_right.mpr ((hq sq).integer (.id ℤ)))

lemma raw_box {y : L → 𝓞 P.F} (hy : w.Home s (info y)) (hu : u ≠ 0) (ha : 0 < a)
    (hn : 0 < N) (dvd : w.p.val ^ m ∣ N) (box : P.Box y N)
    {F G c'} (df : KeepsTotal (slab u a (w.p.val * a)) F c)
    (dg : KeepsTotal (slab u a (w.p.val * a)) G c')
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u a (w.p.val * a) →
      w.Trim s q y ⟪v,q⟫ (F q) ∧
      ENNReal.ofReal ⟪v,q⟫ - w.depth s (w.beam P m) y q ≤ G q) :
    w.Covers s (dot (V.ap.site v) (info y))
      ((P.d * log N / log w.p.val - m)*c + m*c') := by
  have co : 0 ≤ P.d * log N / log w.p.val - m := by
    have nl : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast hn)
    rw [sub_nonneg, le_div_iff₀ w.p_log, ← Real.log_pow]
    exact (Real.log_le_log (pow_pos (zero_lt_one.trans w.p_gt) _)
      (show (w.p.val : ℝ)^m ≤ N from by exact_mod_cast Nat.le_of_dvd hn dvd)).trans
      (le_mul_of_one_le_left nl (by exact_mod_cast P.F.d_pos))
  let x := Set.rangeFactorization y
  have box' : P.Box (Subtype.val (p := Set.range y)) N :=
    fun j => (box j).imp fun _ h => by rintro ⟨_,l,rfl⟩; exact h l

  have total := ((df.mul co).add (dg.mul (Nat.cast_nonneg' m))).clears
  refine ⟨total.nonneg,?_⟩
  rw [gap_dot, ← total.eq]
  have bound := w.window.save_box hy.range.held V.ap v hu ha (w.emb P) P.basis m hn.ne'
    dvd Subtype.val box' x (fun _ _ => Subtype.ext)
  rw [show Nat.card (Axis P.F) = P.d from P.card] at bound
  refine bound.trans (lintegral_mono_ae ((ae_restrict_iff' measurableSet_slab).mpr ?_))
  filter_upwards [h] with q hq sq
  rw [ENNReal.ofReal_natCast]
  exact add_le_add (mul_le_mul' le_rfl ((hq sq).1.box (P := P)))
    (mul_le_mul' le_rfl (hq sq).2)

lemma save_box {y : L → 𝓞 P.F} (hy : w.Home s (info y)) (hu : u ≠ 0)
    (ha : 0 < a) (hb : a ≤ b) (hp : b ≤ w.p.val * a)
    (hn : 0 < N) (dvd : w.p.val ^ m ∣ N) (box : P.Box y N)
    {F} (db : Debit u F c)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u a (w.p.val * a) →
      w.Trim s q y ⟪v,q⟫ (F q) ∧
      (q ∈ slab u a b → w.Deep s (w.beam P m) q ⟪v,q⟫ y)) :
    w.Covers s (dot (V.ap.site v) (info y)) ((P.d * log N - m * log (b/a))*c) := by
  have pl := w.p_log.ne'
  rw [show (P.d * log N - m * log (b/a))*c =
    (P.d * log N / log w.p.val - m)*(log w.p.val * c) +
      m*((log w.p.val-log (b/a))*c) by field_simp; ring]
  apply raw_box hy hu ha hn dvd box (db.slab_mass w.p_gt.le ha) (db.total_except ha hb hp)
  filter_upwards [h] with q hq sq
  refine ⟨(hq sq).1,?_⟩
  by_cases low : q ∈ slab u a b
  · rw [tsub_eq_zero_of_le ((hq sq).2 low).bound]; exact zero_le
  · rw [Set.indicator_of_mem (show q ∈ (slab u a b)ᶜ from low)]
    exact (hq sq).1.stylus _


variable {o : Pole} {C : Cone} {d : ℝ}

lemma Typed.trim (h : w.Typed s o C (info y)) (hd : 0 ≤ d) :
    ∀ᵐ q ∂Λ Plane, w.Trim s q y ⟪d • o.axis,q⟫
      (ENNReal.ofReal d * pen o (Set.Ioo C.l C.h) o.axis q) := by
  filter_upwards [h.off] with q hq
  by_cases g : q ∈ C.wedge o
  · apply Trim.full h.home
    rw [pen_on _ g,real_inner_smul_left, ENNReal.ofReal_mul hd]
  · exact Trim.ofDeep (fun r => hq g r _)

lemma Typed.int {y : L → ℤ} (h : w.Typed s o C (info y)) (hd : 0 ≤ d) (hn : 0 < N)
    (box : ∃ i : ℤ, ∀ j, y j ∈ Set.Ico i (i+N)) :
    w.Covers s (dot (V.ap.site (d • o.axis)) (info y)) (d * C.arch * log N) := by
  rw [mul_comm _ (log _)]
  apply save_int h.home (axis_ne o) zero_lt_one hn box ((debit_arch o C).mul hd)
  exact (h.trim hd).mono fun _ k _ => k

lemma Typed.box {y : L → 𝓞 P.F} (h : w.Typed s o C (info y)) (hd : 0 ≤ d)
    (ha : 0 < a) (hb : a ≤ b) (hp : b ≤ w.p.val * a)
    (hn : 0 < N) (dvd : w.p.val ^ m ∣ N) (box : P.Box y N) (tag : w.Tag s P o a b m y) :
    w.Covers s (dot (V.ap.site (d • o.axis)) (info y))
      (d * C.arch * (P.d * log N - m * log (b/a))) := by

  rw [mul_comm _ (_ - _)]
  apply save_box h.home (axis_ne o) ha hb hp hn dvd box ((debit_arch o C).mul hd)
  filter_upwards [h.trim hd] with q hq _
  refine ⟨hq, fun g => ?_⟩
  rw [real_inner_smul_left, o.inner_axis]
  rcases le_or_gt (o.v q) 0 with hz | hz
  · exact deep_nonpos h.home (mul_nonpos_of_nonneg_of_nonpos hd hz)
  · simp only [slab,o.inner_axis,abs_of_pos hz, Set.mem_ofPred_eq] at g
    exact tag.deep ⟨hz,g⟩ _

end View

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
