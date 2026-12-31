module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tools for high-order tame estimates

## Energy bound on a box

Suppose a smooth current on a box has nonnegative time component E
and divergence bounded by a multiple of E. Suppose also there are
lower-order energies with each first derivative controlled by
the next energy (ending in E). We show pointwise bounds for the
lowest energy in terms of boundary data (bounds for all energies and
current components) off the top.

We use the divergence theorem for the energy estimate itself (with
an exponential weight) and also for the Sobolev estimate: we
can cut a slice at a point in one coordinate, trimming the hierarchy
each time. We thus need a hierarchy as deep as the number of spatial coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
namespace Box

open MeasureTheory _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {n : ℕ}

def unit (n : ℕ) : Set (V n) := Icc (fun _ => -1) (fun _ => 1)

def Side (a b x : V n) : Prop :=
  ∃ i, x i = a i ∨ (x i = b i ∧ i.val ≠ 0)

def div (g : Fin n → V n → ℝ) (x : V n) :=
  ∑ i, pd i (g i) x

variable {a b : V (n+1)} {g : Fin (n+1) → V (n+1) → ℝ}

private lemma integDiv (h : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x) :
    IntegrableOn (div g) (Icc a b) volume := by
  apply ContinuousOn.integrableOn_Icc
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold div
  exact ContDiffAt.continuousAt (ContDiffAt.sum
    (fun i _ => (h i x hx).pd i (by decide : (0 : ℕ∞ω) + 1 ≤ 1)))

private def face (a b : V (n+1)) (g : Fin (n+1) → V (n+1) → ℝ) (i) (s : ℝ) :=
  ∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i), g i (i.insertNth s y)

private lemma gauss (le : a ≤ b) (h : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x) :
    ∫ x in Icc a b, div g x = ∑ i, (face a b g i (b i) - face a b g i (a i)) :=
  integral_divergence_of_hasFDerivAt_off_countable' a b le g (fun i => fderiv ℝ (g i)) ∅
    countable_empty (fun i _ hx => (h i _ hx).continuousAt.continuousWithinAt)
    (fun x hx i => ((h i x ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩)
      |>.differentiableAt one_ne_zero).hasFDerivAt) (integDiv h)
variable {B : ℝ}

private lemma face_le (le : a ≤ b) (sub : Icc a b ⊆ unit (n+1)) (p : 0 ≤ B)
    (bd : ∀ x ∈ Icc a b, Side a b x → ∀ i, |g i x| ≤ B)
    (i) (s : ℝ) (hs : s = a i ∨ (s = b i ∧ (i : Fin (n+1)).val ≠ 0)) :
    |face a b g i s| ≤ B * volume.real (unit n) := by
  let D := Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)
  suffices |face a b g i s| ≤ B * volume.real D by
    refine this.trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun y hy => ?_)
      isCompact_Icc.measure_lt_top.ne) p)
    exact ⟨fun j => ((sub (left_mem_Icc.mpr le)).1 _).trans (hy.1 j),
      fun j => (hy.2 j).trans ((sub (right_mem_Icc.mpr le)).2 _)⟩
  unfold face
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro y hy
  have s' : s ∈ Icc (a i) (b i) := by
    rcases hs with rfl|⟨rfl,_⟩
    · exact left_mem_Icc.mpr (le _)
    · exact right_mem_Icc.mpr (le _)
  refine bd _ ⟨?_,?_⟩ ⟨i, by rwa [Fin.insertNth_apply_same]⟩ i
  · intro j; cases j using Fin.succAboveCases i
    · rw [Fin.insertNth_apply_same]; exact s'.1
    · rw [Fin.insertNth_apply_succAbove]; exact hy.1 _
  · intro j; cases j using Fin.succAboveCases i
    · rw [Fin.insertNth_apply_same]; exact s'.2
    · rw [Fin.insertNth_apply_succAbove]; exact hy.2 _
private def cost (n : ℕ) := (1 + n * 2) * volume.real (unit n)

private lemma top (le : a ≤ b) (sub : Icc a b ⊆ unit (n+1))
    (h : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x)
    (p : 0 ≤ B) (bd : ∀ x ∈ Icc a b, Side a b x → ∀ i, |g i x| ≤ B) :
    ∫ y in Icc (sp a) (sp b), g 0 (tx (b 0) y) ≤ cost n * B + ∫ x in Icc a b, div g x := by
  let f := face a b g
  let M := B * volume.real (unit n)
  have low i : f i (a i) ≤ M := (abs_le.mp (face_le le sub p bd i _ (Or.inl rfl))).2
  have high (i : Fin n) : -M ≤ f i.succ (b i.succ) :=
    (abs_le.mp (face_le le sub p bd _ _ (Or.inr ⟨rfl,Nat.succ_ne_zero _⟩))).1
  have bound : n * (-M - M) ≤ ∑ i : Fin n, (f i.succ (b i.succ) - f i.succ (a i.succ)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin n) _ => sub_le_sub (high i) (low i.succ)))
  have e : (∫ y in Icc (sp a) (sp b), g 0 (tx (b 0) y)) = f 0 (b 0) := by
    simp only [f, face, Fin.insertNth_zero', Fin.succAbove_zero]
    rfl
  rw [e, gauss le h, Fin.sum_univ_succ, show cost n * B = (1 + n * 2) * M by unfold cost M; ring]
  linarith only [bound, low 0]
private lemma slice (le : a ≤ b) (sub : Icc a b ⊆ unit (n+1))
    (h : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x)
    (p : 0 ≤ B) (bd : ∀ x ∈ Icc a b, Side a b x → ∀ i, |g i x| ≤ B)
    {D : ℝ} (d : ∀ c, Icc a c ⊆ Icc a b → ∫ x in Icc a c, div g x ≤ D)
    {t : ℝ} (ht : t ∈ Icc (a 0) (b 0)) :
    ∫ y in Icc (sp a) (sp b), g 0 (tx t y) ≤ cost n * B + D := by
  let c := tx t (sp b)
  have ac : a ≤ c := fun i => Fin.cases ht.1 (fun _ => le _) i
  have cb : c ≤ b := fun i => Fin.cases ht.2 (fun _ => le_rfl) i
  have s := Icc_subset_Icc (le_refl a) cb
  refine (top ac (s.trans sub) (fun i _ hx => h i _ (s hx)) p ?_).trans
    (by gcongr; exact d _ s)
  rintro x hx ⟨i,e|⟨e,ne⟩⟩
  · exact bd x (s hx) ⟨i,.inl e⟩
  · cases i using Fin.cases
    · exact (ne rfl).elim
    · exact bd x (s hx) ⟨_,.inr ⟨e,ne⟩⟩

/-! ## Hierarchy -/

/-- Scalar energy hierarchy: each energy controls the first derivatives
of its predecessor. Side bounds are included. -/
structure Tower (m : ℕ) (C B : ℝ) (a b : V n) (e : ℕ → V n → ℝ) : Prop where
  le : a ≤ b
  sub : Icc a b ⊆ unit n
  cd : ∀ j ≤ m, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (e j) x
  good : ∀ j ≤ m, ∀ x ∈ Icc a b, 0 ≤ e j x
  pd_le : ∀ j < m, ∀ x ∈ Icc a b, ∀ i, pd i (e j) x ≤ C * e (j+1) x
  bd : ∀ x ∈ Icc a b, Side a b x → ∀ j ≤ m, e j x ≤ B

variable {m : ℕ} {C t D : ℝ} {e : ℕ → V (n+1) → ℝ}

private lemma Tower.slice (h : Tower m C B a b e) {k} (hk : k ≤ m)
    (ht : t ∈ Icc (a 0) (b 0)) :
    Tower k C B (sp a) (sp b) (fun j y => e j (tx t y)) := by
  have s : MapsTo (tx t) (Icc (sp a) (sp b)) (Icc a b) :=
    fun _ hy => ⟨fun i => Fin.cases ht.1 hy.1 i, fun i => Fin.cases ht.2 hy.2 i⟩
  refine ⟨fun i => h.le i.succ, fun _ hy =>
    ⟨fun i => (h.sub (s hy)).1 i.succ, fun i => (h.sub (s hy)).2 i.succ⟩,
    fun _ hj _ hy => (h.cd _ (hj.trans hk) _ (s hy)).comp _ (contDiffAt_const.tx contDiffAt_id),
    fun _ hj _ hy => h.good _ (hj.trans hk) _ (s hy), ?_, ?_⟩
  · intro j hj y hy i
    rw [pd_tx_right ((h.cd j (hj.le.trans hk) _ (s hy)).differentiableAt one_ne_zero)]
    exact h.pd_le j (hj.trans_le hk) _ (s hy) _
  · rintro y hy ⟨i,side⟩ j hj
    refine h.bd _ (s hy) ⟨i.succ,?_⟩ j (hj.trans hk)
    exact side.imp id fun h => ⟨h.1,Nat.succ_ne_zero _⟩

private lemma trace (h : Tower (n+1) C B a b e) (p : 0 ≤ B) (q : 0 ≤ C)
    (d : ∫ x in Icc a b, e (n+1) x ≤ D)
    (ht : t ∈ Icc (a 0) (b 0)) :
    ∫ y in Icc (sp a) (sp b), e n (tx t y) ≤ cost n * B + C * D := by
  let g (i : Fin (n+1)) : V (n+1) → ℝ := Fin.cases (e n) (fun _ => 0) i
  have cd : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x := by
    rintro i x hx; cases i using Fin.cases
    · exact h.cd _ (Nat.le_succ _) x hx
    · exact contDiffAt_const
  refine slice h.le h.sub cd p ?_ ?_ ht
  · intro x hx side i
    cases i using Fin.cases
    · exact (abs_of_nonneg (h.good _ (Nat.le_succ _) x hx)).trans_le
        (h.bd x hx side _ (Nat.le_succ _))
    · exact (abs_zero).trans_le p
  intro c s
  have it : IntegrableOn (fun x => C * e (n+1) x) (Icc a b) volume :=
    ContinuousOn.integrableOn_Icc fun _ hx =>
      (continuousAt_const.mul (h.cd _ le_rfl _ hx).continuousAt).continuousWithinAt
  calc
    _ ≤ ∫ x in Icc a c, C * e (n+1) x := by
      refine setIntegral_mono_on ((integDiv cd).mono_set s) (it.mono_set s) measurableSet_Icc
        fun x hx => ?_
      rw [div, Fin.sum_univ_succ]
      simpa [g, pd] using h.pd_le n (Nat.lt_succ_self n) _ (s hx) 0
    _ ≤ ∫ x in Icc a b, C * e (n+1) x :=
      setIntegral_mono_set it ((ae_restrict_mem measurableSet_Icc).mono fun _ hx =>
        mul_nonneg q (h.good _ le_rfl _ hx)) (.of_forall fun _ hx => s hx)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left d q
private lemma sob (q : 0 ≤ C) (n : ℕ) (D : ℝ) :
    ∃ K : ℝ, ∀ {B : ℝ} {a b : V n} {e : ℕ → V n → ℝ}, 0 ≤ B → Tower n C B a b e →
      (∫ x in Icc a b, e n x ≤ D * B) → ∀ x ∈ Icc a b, e 0 x ≤ K * B := by
  induction n generalizing D with
  | zero =>
    refine ⟨D, ?_⟩
    intro B a b e _ _ d x hx
    have vol : volume.real (Icc a b) = 1 := by simp [Measure.real, Real.volume_Icc_pi]
    rw [show e 0 = fun _ => e 0 x from funext fun _ => congrArg _ (Subsingleton.elim _ x),
      setIntegral_const, vol, one_smul] at d
    exact d
  | succ n ih =>
    obtain ⟨K, k⟩ := ih (cost n + C * D)
    refine ⟨K, ?_⟩
    intro B a b e p h d x hx
    have ht : x 0 ∈ Icc (a 0) (b 0) := ⟨hx.1 _,hx.2 _⟩
    rw [← tx_sp x]
    exact k p (h.slice (Nat.le_succ _) ht)
      (by rw [add_mul, mul_assoc]; exact trace h p q d ht) (sp x)
      ⟨fun i => hx.1 i.succ, fun i => hx.2 i.succ⟩
private lemma weighted (le : a ≤ b) (sub : Icc a b ⊆ unit (n+1))
    (h : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x)
    (p : 0 ≤ B) (bd : ∀ x ∈ Icc a b, Side a b x → ∀ i, |g i x| ≤ B)
    (q : 0 ≤ C) (d : ∀ x ∈ Icc a b, div g x ≤ C * g 0 x)
    (ht : t ∈ Icc (a 0) (b 0)) :
    ∫ y in Icc (sp a) (sp b), g 0 (tx t y) ≤ (cost n * Real.exp (C * 2)) * B := by
  let w (x : V (n+1)) := Real.exp (-C * (x 0 - t))
  have pos x : 0 < w x := Real.exp_pos _
  have cd : ContDiff ℝ 1 w := (contDiff_const.mul ((contDiff_apply ..).sub contDiff_const)).exp
  have pdw i x : pd i w x = if i = 0 then w x * (-C) else 0 := by
    let L : V (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have dd := (((L.hasFDerivAt (x := x)).sub_const t).const_smul (-C)).exp
    change HasFDerivAt w _ x at dd
    rw [pd, dd.fderiv]
    change w x * (-C * (Pi.single i 1 : V (n+1)) 0) = _
    simp [Pi.single_apply, eq_comm]
  have eq y : (w * g 0) (tx t y) = g 0 (tx t y) := by simp [w]
  simp_rw [← eq]
  rw [mul_assoc, ← add_zero (cost n * _)]
  refine slice (g := fun i => w * g i) le sub (fun i _ hx => cd.contDiffAt.mul (h i _ hx))
    (mul_nonneg (Real.exp_pos _).le p) ?_ ?_ ht
  · intro x hx side i
    have t' := ht.2.trans ((sub (right_mem_Icc.mpr le)).2 _)
    have x' : -1 ≤ x 0 := (sub hx).1 _
    have b : w x ≤ Real.exp (C * 2) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [x', t']) q
    rw [Pi.mul_apply, abs_mul, abs_of_pos (pos x)]
    exact mul_le_mul b (bd x hx side i) (abs_nonneg _) (Real.exp_pos _).le
  intro c s
  refine integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
  simp only [div, pd_mul (cd.differentiable one_ne_zero x)
    ((h _ x (s hx)).differentiableAt one_ne_zero), pdw, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [mul_assoc, ← mul_add, neg_mul, neg_add_eq_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (pos x).le (sub_nonpos.mpr (d x (s hx)))

theorem energy (n : ℕ) (C : ℝ) (q : 0 ≤ C) :
    ∃ K : ℝ, ∀ {B : ℝ} {a b : V (n+1)} {e : ℕ → V (n+1) → ℝ}
      {g : Fin (n+1) → V (n+1) → ℝ}, 0 ≤ B → Tower n C B a b e →
      (∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (g i) x) →
      g 0 = e n → (∀ x ∈ Icc a b, div g x ≤ C * g 0 x) →
      (∀ x ∈ Icc a b, Side a b x → ∀ i, |g i x| ≤ B) →
      ∀ x ∈ Icc a b, e 0 x ≤ K * B := by
  obtain ⟨K, k⟩ := sob q n (cost n * Real.exp (C * 2))
  refine ⟨K, ?_⟩
  intro B a b e g p tower h eq d bd x hx
  have ht : x 0 ∈ Icc (a 0) (b 0) := ⟨hx.1 _,hx.2 _⟩
  rw [← tx_sp x]
  exact k p (tower.slice le_rfl ht) (eq ▸ weighted tower.le tower.sub h p bd q d ht) (sp x)
    ⟨fun i => hx.1 i.succ, fun i => hx.2 i.succ⟩
/-! ## Use with nonstandard estimates -/

end Box

open Ultra _root_.Filter _root_.Set
open scoped FastInstances FastInstances.Normed

namespace Box

variable {n : ℕ} {a b : Hy (V (n+1))} {g : Hy (Fin (n+1) → V (n+1) → ℝ)}
  {B : Hy ℝ} {e : Hy (ℕ → V (n+1) → ℝ)}

private lemma pay {x y C : Hy ℝ} (c : Near atTop C) (h : x ≲ y) (p : Ev (0 ≤ y)) :
    Ev (x ≤ C * y) := by
  obtain ⟨d, _, h⟩ := h
  filter_upwards [h,p,c.ev (eventually_ge_atTop d)] with i hi pi ci
  rw [abs_of_nonneg pi] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_right ci pi))

theorem hyper
    (le : Ev (a ≤ b))
    (sub : Ev (Icc a b ⊆ unit (n+1)))
    (p : Ev (0 ≤ B))
    (eq : Ev (g 0 = e n))
    (h : ∀ x : Hy (V (n+1)), Ev (x ∈ Icc a b) →
      (∀ j ≤ n, Ev (ContDiffAt ℝ 1 (e j) x ∧ 0 ≤ e j x)) ∧
      (∀ j < n, ∀ i, pd i (e j) x ≲ e (j+1) x) ∧
      (∀ i, Ev (ContDiffAt ℝ 1 (g i) x)) ∧
      div g x ≲ g 0 x ∧
      (Ev (Side a b x) → (∀ j ≤ n, e j x ≲ B) ∧ ∀ i, g i x ≲ B)) :
    ∀ x : Hy (V (n+1)), Ev (x ∈ Icc a b) → e 0 x ≲ B := by
  let P : Hy (ℝ → Prop) := fun C => ∀ x ∈ Icc a b,
    (∀ j ≤ n, ContDiffAt ℝ 1 (e j) x ∧ 0 ≤ e j x) ∧
    (∀ j < n, ∀ i, pd i (e j) x ≤ C * e (j+1) x) ∧
    (∀ i, ContDiffAt ℝ 1 (g i) x) ∧
    div g x ≤ C * g 0 x ∧
    (Side a b x → (∀ j ≤ n, e j x ≤ C * B) ∧ ∀ i, |g i x| ≤ C * B)
  have claim (C : Hy ℝ) (c : Near atTop C) : Ev (P C) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨reg,diff,cd,d,side⟩ := h x hx
    rw [ev_and, ev_and, ev_and, ev_and, ev_imp]
    refine ⟨(eventually_all_finite (finite_Iic n)).mpr reg,
      (eventually_all_finite (finite_Iio n)).mpr (fun j hj => eventually_all.mpr
        fun i => pay c (diff j hj i) (reg _ hj).right),
      eventually_all.mpr cd, pay c d ?_, fun hs => ev_and.mpr
        ⟨(eventually_all_finite (finite_Iic n)).mpr (fun j hj => pay c ((side hs).1 j hj) p),
        eventually_all.mpr fun i => pay c ((side hs).2 i).abs p⟩⟩
    filter_upwards [eq, (reg n le_rfl).right] with i he hi
    rwa [he]
  obtain ⟨s,t,hs⟩ := exists_set_of_near P claim
  obtain ⟨C,q,hC⟩ := ((eventually_ge_atTop (0:ℝ)).and (eventually_mem_set.mpr t)).exists
  obtain ⟨K,k⟩ := energy n C q
  intro x hx
  refine Bound.of_at (K*C) ?_
  filter_upwards [le, sub, p, eq, hx, hs] with i le sub p eq hx hs
  have s := hs C hC
  have tower : Tower n C (C*B) a b e :=
    ⟨le, sub, fun _ hj _ h => ((s _ h).1 _ hj).1, fun _ hj _ h => ((s _ h).1 _ hj).2,
      fun _ hj _ h => (s _ h).2.1 _ hj, fun _ h side => ((s _ h).2.2.2.2 side).1⟩
  rw [abs_of_nonneg p, abs_of_nonneg (tower.good _ (Nat.zero_le n) _ hx), mul_assoc]
  exact k (mul_nonneg q p) tower (fun i _ h => (s _ h).2.2.1 i) eq
    (fun _ h => (s _ h).2.2.2.1) (fun _ h side => ((s _ h).2.2.2.2 side).2) x hx

end Box

/-! ## Partial derivatives and estimates

We need some product and commutator estimates with nonuniform scales
(individual pointwise bounds assigned to derivative orders).
-/

open scoped Topology _root_.ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Small (u : Hy E) (A : Hy ℝ) := ‖u‖ ≲ A

namespace Small

variable {u v : Hy E} {A B : Hy ℝ}

section
omit [NormedSpace ℝ E]

lemma zero : Small (E := E) 0 A :=
  Bound.of_abs_le (.of_forall (by intro; simp))

lemma bound (h : Small u A) : ‖u‖ ≲ A := h

lemma of (u : Hy E) : Small u ‖u‖ := Bound.rfl

lemma mono (h : Small u A) (g : A ≲ B) : Small u B := h.bound.trans g

lemma of_le (h : Ev (‖u‖ ≤ A)) : Small u A :=
  Bound.of_le (.of_forall (by intro; exact norm_nonneg _)) h

lemma congr (h : Small u A) (g : Ev (u = v)) : Small v A :=
  (Small.of_le (g.mono (by intro _ eq; exact (congrArg norm eq.symm).le))).mono h

lemma add (h : Small u A) (g : Small v A) : Small (u + v) A :=
  (Small.of_le (.of_forall (by intro; exact norm_add_le ..))).mono (h.bound.add g.bound)

lemma sub (h : Small u A) (g : Small v A) : Small (u - v) A :=
  (Small.of_le (.of_forall (by intro; exact norm_sub_le ..))).mono (h.bound.add g.bound)
lemma sum {ι : Type} {f : Hy (ι → E)} {s : Finset ι}
    (h : ∀ i ∈ s, Small (f i) A) : Small (∑ i ∈ s, f i) A :=
  (Small.of_le (.of_forall (by intro; exact norm_sum_le ..))).mono (Bound.sum h)

omit [NormedSpace ℝ F] in
lemma prod {v : Hy F} (h : Small u A) (g : Small v A) : Small (u,v) A :=
  (Small.of_le (.of_forall (by intro; exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))).mono (h.bound.add g.bound)

lemma real {u : Hy ℝ} : Small u A ↔ u ≲ A :=
  ⟨fun h => (abs_same u).symm.bound.trans h.bound, fun h => h.abs⟩

end

lemma app_raw (f : Hy (E →L[ℝ] F)) (u : Hy E) : Small (f u) (‖f‖ * ‖u‖) :=
  .of_le (.of_forall (by intro; exact ContinuousLinearMap.le_opNorm ..))

lemma app {f : Hy (E →L[ℝ] F)} (h : Small f A) (g : Small u B) : Small (f u) (A*B) :=
  (app_raw f u).mono (h.bound.mul g.bound)

end Small

/-- Convenient smoothness. -/
def Smooth (f : Hy (V 4 → E)) (x : Hy (V 4)) := Ev (ContDiffAt ℝ ∞ f x)

abbrev Seq := List (Fin 4)

variable {g : Hy (V 4 → E)} {f : Hy (V 4 → E →L[ℝ] F)} {x : Hy (V 4)}
  {A : Hy ℝ}

lemma Smooth.pd (h : Smooth g x) (i : Fin 4) : Smooth (pd i g) x :=
  Ev.mono h (by intro _ d; exact d.pd i (by decide))

lemma finite {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → E} {x : X} (h : ContDiffAt ℝ ∞ g x) {n : ℕ} : ContDiffAt ℝ n g x :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

lemma Smooth.ev (h : Smooth g x) : Ev (ContDiffAt ℝ ∞ g x) := h

lemma Smooth.app (hf : Smooth f x) (hg : Smooth g x) :
    Smooth (fun y => f y (g y)) x := by
  filter_upwards [hf.ev,hg.ev] with _ a b using a.clm_apply b

lemma prod_rule (hf : Smooth f x) (hg : Smooth g x) (l : Seq) (i : Fin 4) :
    Ev (pds (l ++ [i]) (fun y => f y (g y)) x =
      pds l (fun y => pd i f y (g y)) x + pds l (fun y => f y (pd i g y)) x) := by
  filter_upwards [hf.ev,hg.ev] with _ a b
  rw [pds_append, ←pds_fun_add (finite ((a.pd i (by decide)).clm_apply b))
    (finite (a.clm_apply (b.pd i (by decide))))]
  apply Filter.EventuallyEq.pds_eq
  filter_upwards [(a.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide),
    (b.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide)]
    with _ p q using pd_clm_apply (p.differentiableAt one_ne_zero) (q.differentiableAt one_ne_zero)

lemma product (hf : Smooth f x) (hg : Smooth g x) (l : Seq)
    (b : ∀ s t : Seq, s.length + t.length = l.length →
      Small (pds s f x (pds t g x)) A) :
    Small (pds l (fun y => f y (g y)) x) A := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => exact b [] [] rfl
  | append_singleton l i ih =>
    refine Small.congr ((ih (hf.pd i) hg ?_).add (ih hf (hg.pd i) ?_))
      ((prod_rule hf hg l i).mono (by intros; symm; assumption))
    · intro s t e
      simpa only [pds_append,pds_cons,pds_nil] using b (s ++ [i]) t (by simp; omega)
    · intro s t e
      simpa only [pds_append,pds_cons,pds_nil] using b s (t ++ [i]) (by simp; omega)

lemma commutator (hf : Smooth f x) (hg : Smooth g x) (l : Seq)
    (b : ∀ s t : Seq, s.length + t.length = l.length → 0 < s.length →
      Small (pds s f x (pds t g x)) A) :
    Small (pds l (fun y => f y (g y)) x - f x (pds l g x)) A := by
  induction l using List.reverseRecOn generalizing g with
  | nil => simpa only [pds_nil, sub_self] using (Small.zero (E := F) (A := A))
  | append_singleton l i ih =>
    refine Small.congr ((product (hf.pd i) hg l ?_).add (ih (hg.pd i) ?_)) ?_
    · intro s t e
      simpa only [pds_append,pds_cons,pds_nil] using b (s ++ [i]) t (by simp; omega) (by simp)
    · intro s t e p
      simpa only [pds_append,pds_cons,pds_nil] using b s (t ++ [i]) (by simp; omega) p
    · filter_upwards [prod_rule hf hg l i] with _ h
      rw [h, pds_append, add_sub_assoc]; rfl

structure Rule (w : ℕ → Hy ℝ) (k : ℕ) : Prop where
  unit : 1 ≲ w 0
  split {a b j : ℕ} : j ≤ k → a ≤ j → b ≤ j → a+b ≤ j+1 → w a * w b ≲ w j

structure Rated (w : ℕ → Hy ℝ) (k : ℕ) (g : Hy (V 4 → E)) (x : Hy (V 4)) : Prop where
  smooth : Smooth g x
  at_word (l : Seq) : l.length ≤ k → Small (pds l g x) (w l.length)

variable {w : ℕ → Hy ℝ} {k : ℕ}

lemma Rated.prev (h : Rated w (k+1) g x) : Rated w k g x :=
  ⟨h.smooth, fun l b => h.at_word l (Nat.le_succ_of_le b)⟩

lemma Rule.prev (h : Rule w (k+1)) : Rule w k :=
  ⟨h.unit, fun hk => h.split (Nat.le_succ_of_le hk)⟩

lemma Rated.end_pd (h : Rated w k g x) (l : Seq) (i) (b : l.length < k) :
    Small (pds l (pd i g) x) (w (l.length+1)) := by
  simpa [pds_append,pds_cons,pds_nil] using h.at_word (l ++ [i]) (by simpa)

omit [NormedSpace ℝ E] in
lemma Small.near {u : Hy E} {z : E} (h : Near (𝓝 z) u) : Small u 1 :=
  bound_one_iff.mpr ⟨_, h.ev (continuous_norm.abs.continuousAt.eventually
    (ge_mem_nhds (lt_add_one |‖z‖|)))⟩

variable {z : E} {φ : E → F}

lemma Smooth.post (hg : Smooth g x) (hz : Near (𝓝 z) (g x))
    (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ φ y) :
    Smooth (φ ∘ g) x := by
  filter_upwards [hg.ev,hz.ev hφ] with _ h d using d.comp _ h

lemma Rated.post (hg : Rated w k g x) (r : Rule w k) (hz : Near (𝓝 z) (g x))
    (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ φ y) :
    Rated w k (φ ∘ g) x := by
  induction k generalizing F with
  | zero =>
    refine ⟨hg.smooth.post hz hφ, fun l b => ?_⟩
    obtain rfl : l = [] := by simpa using b
    exact (Small.near (hz.map hφ.self_of_nhds.continuousAt)).mono r.unit
  | succ k ih =>
    refine ⟨hg.smooth.post hz hφ, fun l b => ?_⟩
    induction l using List.reverseRecOn with
    | nil => exact (Small.near (hz.map hφ.self_of_nhds.continuousAt)).mono r.unit
    | append_singleton l i _ =>
      have h := ih (φ := fderiv ℝ φ) hg.prev r.prev
        (hφ.mono fun _ d => d.fderiv_right (by decide))
      simp only [pds_append, pds_cons, pds_nil, List.length_append, List.length_singleton] at b ⊢
      refine Small.congr (product h.smooth (hg.smooth.pd i) l ?_) ?_
      · intro s t e
        exact ((h.at_word s (by omega)).app (hg.end_pd t i (by omega))).mono
          (r.split b (by omega) (by omega) (by omega))
      · filter_upwards [hg.smooth.ev,hz.ev hφ.eventually_nhds] with _ a d
        apply Filter.EventuallyEq.pds_eq
        filter_upwards [(a.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide),
          a.continuousAt.eventually d] with _ a d using
            (pd_comp (d.differentiableAt (by decide)) (a.differentiableAt one_ne_zero)).symm
lemma Rated.prod {f : Hy (V 4 → F)} (hg : Rated w k g x) (hf : Rated w k f x) :
    Rated w k (fun y => (g y, f y)) x := by
  constructor
  · filter_upwards [hg.smooth.ev,hf.smooth.ev] with _ a b using a.prodMk b
  · intro l b
    refine ((hg.at_word l b).prod (hf.at_word l b)).congr ?_
    filter_upwards [hg.smooth.ev,hf.smooth.ev] with _ a b using
      (pds_prodMk (finite a) (finite b)).symm

lemma principal_estimate
    {A : Hy (Fin 4 → V 4 → E →L[ℝ] F)} {rhs : Hy (V 4 → F)}
    (r : Rule w k) (hg : Rated w k g x) (ha : ∀ i, Rated w k (A i) x)
    (hf : Rated w k rhs x)
    (eq : Ev (∀ᶠ y in 𝓝 x, ∑ i, A i y (pd i g y) = rhs y))
    (l : Seq) (b : l.length ≤ k) :
    Small (∑ i, A i x (pd i (pds l g) x)) (w l.length) := by
  let P : Hy (Fin 4 → V 4 → F) := fun i y => A i y (pd i g y)
  have sm i : Smooth (P i) x := (ha i).smooth.app (hg.smooth.pd i)
  have comm i : Small (pds l (P i) x - A i x (pd i (pds l g) x)) (w l.length) := by
    refine Small.congr (commutator (ha i).smooth (hg.smooth.pd i) l ?_) ?_
    · intro s t e p
      exact (((ha i).at_word s (by omega)).app (hg.end_pd t i (by omega))).mono
        (r.split b (by omega) (by omega) (by omega))
    · filter_upwards [hg.smooth.ev] with _ d
      rw [pds_pd_comm (d.of_le ?_)]
      · exact_mod_cast (WithTop.coe_le_coe.mpr le_top : ((l.length+1 : ℕ) : ℕ∞ω) ≤ ∞)
  refine Small.congr ((hf.at_word l b).sub (Small.sum (s := Finset.univ) fun i _ => comm i)) ?_
  have reg : Ev (∀ i, ContDiffAt ℝ ∞ (P i) x) := eventually_all.mpr fun i => (sm i).ev
  filter_upwards [eq,reg] with _ e h
  rw [Finset.sum_sub_distrib, ← pds_fun_sum (fun i _ => finite (h i)),
    Filter.EventuallyEq.pds_eq (g := rhs) e, sub_sub_cancel]
/-- Weight used at the induction step from n−1 to n. M covers a few
more orders in the energy estimate and also covers the target at n. -/
def price (T : Hy ℝ) (n : ℕ) (M : Hy ℝ) (j : ℕ) : Hy ℝ :=
  if j < n then T ^ (j-40) else M

variable {n : ℕ} {T M : Hy ℝ}

lemma price_low (T M : Hy ℝ) {j} (h : j < n) :
    Ev (price T n M j = T ^ (j-40)) := .of_forall (by intro; exact ite_eq_left h)

lemma price_high (T M : Hy ℝ) {j} (h : n ≤ j) :
    Ev (price T n M j = M) := .of_forall (by intro; exact ite_eq_right h.not_gt)

lemma pow_mono (t : Ev (1 ≤ T)) {i j : ℕ} (h : i ≤ j) : T ^ i ≲ T ^ j :=
  Bound.of_le (t.mono (by intro _ t; exact pow_nonneg (zero_le_one.trans t) _))
    (t.mono (by intro _ t; exact pow_le_pow_right₀ t h))

lemma price_cap (t : Ev (1 ≤ T)) (m : T^(n-40) ≲ M) (j : ℕ) : price T n M j ≲ M := by
  rcases lt_or_ge j n with h|h
  · exact (Bound.of_ev_eq (price_low _ _ h)).trans ((pow_mono t (by omega)).trans m)
  · exact Bound.of_ev_eq (price_high _ _ h)

lemma price_input (t : Ev (1 ≤ T)) (m : T^(n-40) ≲ M) {j : ℕ} (h : j ≤ n+3) :
    T^(j-50) ≲ price T n M j := by
  by_cases b : j < n
  · simpa only [price, ite_eq_left b] using pow_mono t (by omega : j-50 ≤ j-40)
  · simpa only [price, ite_eq_right b] using (pow_mono t (by omega : j-50 ≤ n-40)).trans m

theorem price_rule (t : Ev (1 ≤ T)) (m : T^(n-40) ≲ M)
    (big : 40 < n) (bk : k ≤ n+3) : Rule (price T n M) k := by
  constructor
  · simp only [price, ite_eq_left (by omega : 0 < n), Nat.zero_sub, pow_zero]
    exact Bound.rfl
  intro a b j hj ha hb s
  by_cases h : j < n
  · simp only [price, ite_eq_left h, ite_eq_left (ha.trans_lt h), ite_eq_left (hb.trans_lt h), ← pow_add]
    exact pow_mono t (by omega)
  by_cases p : a < n
  · by_cases q : b < n
    · simp only [price, ite_eq_right h, ite_eq_left p, ite_eq_left q, ← pow_add]
      exact (pow_mono t (by omega)).trans m
    · simp only [price, ite_eq_right h, ite_eq_left p, ite_eq_right q, show a-40=0 by omega, pow_zero, one_mul]
      exact Bound.rfl
  · simp only [price, ite_eq_right h, ite_eq_right p, ite_eq_left (show b < n by omega), show b-40=0 by omega,
      pow_zero, mul_one]
    exact Bound.rfl

abbrev Pairing (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def Coercive (Q : Hy (Pairing E)) : Prop :=
  ∀ u : Hy E, ∃ C : ℝ, 0 < C ∧ Ev (‖u‖^2 ≤ C * Q u u)

variable {Q : Hy (Pairing E)} {u : Hy E}

lemma Coercive.nonneg (h : Coercive Q) (u : Hy E) : Ev (0 ≤ Q u u) := by
  obtain ⟨_,p,e⟩ := h u
  exact e.mono (by intro _ e; exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans e) p)

lemma Coercive.sq (h : Coercive Q) (u : Hy E) : ‖u‖^2 ≲ Q u u := by
  obtain ⟨C,p,e⟩ := h u
  exact (Bound.of_le (.of_forall (by intro; exact sq_nonneg _)) e).trans (.const_mul _ .rfl)

lemma Coercive.undo (h : Coercive Q) (g : Small (Q u) A) : Small u A := by
  obtain ⟨C,p,e⟩ := h u
  refine Small.mono (Small.of_le ?_) (g.bound.const_mul C)
  filter_upwards [e] with _ e
  rcases (norm_nonneg u).eq_or_lt with z|z
  · rw [←z]; positivity
  apply le_of_mul_le_mul_right _ z
  rw [← pow_two, mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((Q u).le_opNorm u)) p.le)

lemma coercive [FiniteDimensional ℝ E] {q : Pairing E} (pos : ∀ v, v ≠ 0 → 0 < q v v)
    (h : Near (𝓝 q) Q) : Coercive Q := by
  intro u
  by_cases z : Ev (u = 0)
  · exact ⟨1, zero_lt_one, z.mono (by intro _ z; simp [z])⟩
  have n := ev_not.mpr z
  let v : Hy E := ‖u‖⁻¹ • u
  have s : Ev (v ∈ Metric.sphere 0 1) := by
    filter_upwards [n] with _ n
    simp [v,norm_smul,n]
  obtain ⟨a,sa,va⟩ := near_of_isCompact (isCompact_sphere _ _) s
  obtain ⟨d,p,b⟩ := exists_between (pos a (by rintro rfl; simp at sa))
  have ct : Continuous (fun x : Pairing E × E => x.1 x.2 x.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have pair : Near (𝓝 (q,a)) (Q,v) := h.tendsto.prodMk_nhds va.tendsto
  have there : Near (𝓝 (q a a)) (Q v v) := pair.map (f := fun z => z.1 z.2 z.2) ct.continuousAt
  refine ⟨d⁻¹, inv_pos.mpr p, ?_⟩
  filter_upwards [n, there.ev (le_mem_nhds b)] with _ n b
  simp only [v, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq, inv_pow] at b
  rw [le_inv_mul_iff₀ p,mul_comm d]
  exact (le_inv_mul_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr n))).mp b

lemma unsquare {a b : Hy ℝ} (h : a^2 ≲ b^2) : a ≲ b := by
  obtain ⟨C,p,g⟩ := h
  refine Bound.of_at (Real.sqrt C) ?_
  filter_upwards [g] with _ g
  simpa [Real.sqrt_mul p.le,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt g
lemma Small.app_one {f : Hy (E →L[ℝ] F)} (h : Small f 1) (g : Small u A) :
    Small (f u) A := by
  simpa only [one_mul] using h.app g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame
