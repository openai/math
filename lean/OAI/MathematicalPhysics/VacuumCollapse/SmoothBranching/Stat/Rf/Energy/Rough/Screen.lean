module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Moser

/-!
# Time-regularity and spatial roughness of the lower slot

To apply the rough energy, one needs a controlled parameter field z with
controlled first and second spatial derivatives and a time-Lipschitz
estimate. `Cable` below. Here we reduce this to conditions just on
the input trajectory from which z is read, and verify them in the
applications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll

section

open Micro Ultra
open Moser
open scoped FastInstances

variable {I J : Type}
variable {Pa : Paint} [Pa.Law]

def eye (x : V 3) : Op (Λ 3 × I) I := LinearMap.proj x ∘ₗ vsynth

variable {r : ℝ}

lemma eye_maps [Finite I] (x : V 3) (hr : (3:ℝ)/2 < r) :
    Maps (vsob r) 1 (eye x (I := I)) := by
  obtain ⟨D,hD⟩ := (show FinSupp (1 : Arr I) from Set.toFinite _).fits 1
  have h := ball_one_sob (n := 3) (s := r) (by exact_mod_cast hr)
  refine ⟨_, mul_nonneg hD.nonneg h.nonneg, fun {y a} hy => ?_⟩
  rw [mul_assoc, mul_comm D]
  refine hD.dom_mul (mul_nonneg h.nonneg hy.nonneg) fun i => ?_
  simp only [Wt.one_apply, one_mul, Pi.one_apply, norm_one, mul_one]
  exact (hy.pr i).synth_le h x

lemma read_fin {T : Set ℝ} {y y' : ℝ → Arr I} {S : Set I} (hs : S.Finite)
    (p : PathDerivOn T y y')
    (hy : ∀ t ∈ T, Supported S (y t)) (hy' : ∀ t ∈ T, Supported S (y' t))
    (A : Op I J) :
    PathDerivOn T (fun t => A (y t)) (fun t => A (y' t)) := by
  let := hs.fintype
  intro j t ht
  dsimp only
  rw [← (hy' t ht).sum_unit, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  refine (HasDerivWithinAt.fun_sum (fun (i : S) _ => (p i t ht).mul_const _)).congr_of_mem ?_ ht
  intro s h
  calc
    _ = A (∑ i : S, y s i • unit (i : I)) j := by rw [(hy s h).sum_unit]
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable [Fintype I] [Fintype J]

lemma probe_path {M : ℝ → Arr I} {D : ℝ → Arr I} {T : Set ℝ}
    (d : PathDerivOn T M D) (hT : Convex ℝ T)
    (C : ℝ) (h : ∀ t ∈ T, ‖D t‖ ≤ C) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    ‖M t - M s‖ ≤ C * |t-s| :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h t ht)) (abs_nonneg _))).mpr
    (fun i => hT.norm_image_sub_le_of_norm_hasDerivWithin_le (d i)
      (fun u hu => (norm_le_pi_norm (D u) i).trans (h u hu)) hs ht)

lemma trace_path {T : Hy (Set ℝ)} {M D : Hy (ℝ → Arr I)}
    (hT : Ev (Convex ℝ T)) (d : Ev (PathDerivOn T M D))
    {C : Hy ℝ} (cost : ∀ t : Hy ℝ, Ev (t ∈ T) → ‖D t‖ ≲[sharp] C)
    {t s : Hy ℝ} (ht : Ev (t ∈ T)) (hs : Ev (s ∈ T)) :
    ‖M t - M s‖ ≲[sharp] C * (t-s) := by
  obtain ⟨B,ok,_,h⟩ := sharp.uniform (fun t => t ∈ T)
    (fun t => ‖D t‖) (fun _ => C) cost
  refine sharp.of_at ok ?_
  exact filter_all _i => by
    rw [abs_norm, abs_mul, ← mul_assoc]
    exact probe_path ¡d ¡hT _ (fun u hu => (le_abs_self _).trans ((¡h) u hu)) ¡ht ¡hs

variable {m : ℝ} {a : Hy (FSeq 3 I)}
variable {S : Hy (Slot I J)}

/-- Moving a slot on a fixed finite input, under pointwise estimates only. -/
lemma turn [QTAPI] (h : SmoothSlot Pa m S)
    (fin : Ev (FinSupp a)) (x : Hy (V 3)) {B : Hy ℝ}
    (cost : ∀ A : Hy (FOp 3 I J), InkOp Pa sharp m A →
      ‖vsynth (A a) x‖ ≲[sharp] B) (t s : Hy ℝ) :
    ‖S.read t a x - S.read s a x‖ ≲[sharp] B * (t-s) := by
  obtain ⟨D, der, dd⟩ := DChain.next (h.smooth 1)
  have op := DChain.head dd
  obtain ⟨_,_,_,hb⟩ := (opGauge_evValid _ _).uniform
    (fun _ => True) D (fun _ => 1) (fun t _ => (op t).ord.bd 2)
  have path : Ev (PathDerivOn Set.univ (fun u => S.read u a x)
      (fun u => vsynth (D u a) x)) :=
    filter_all _i => by
      have md : MapsOn Set.univ (vsob (2+m)) (vsob 2) D := ⟨_,fun u _ => (¡hb) u trivial⟩
      exact (eye_maps x (by norm_num : (3:ℝ)/2 < 2)).path ((¡der).apFin ¡fin) (convex_univ)
        (md.ap (.const ((¡fin).fits _)))
  exact trace_path (.of_forall (by intro; exact convex_univ)) path (fun t _ => cost _ (op t))
    (.of_forall (Set.mem_univ _)) (.of_forall (Set.mem_univ _))

local notation "time" T:arg => Set.Icc 0 T

/-- A trajectory with slot estimates. `A` is free to include any standard
cutoffs on input. -/
structure Line (Pa : Paint) (N L T : Hy ℝ) (a : Hy (ℝ → FSeq 3 I)) : Prop where
  clock : Ev (T ∈ Set.Icc 0 1)
  fin {t : Hy ℝ} : Ev (t ∈ time T) → Ev (FinSupp (a t))
  low {t : Hy ℝ} {J : Type} [Fintype J] {A : Hy (FOp 3 I J)}
    (ht : Ev (t ∈ time T))
    (h : InkOp Pa sharp (-1) A) (x : Hy (V 3)) :
    ‖vsynth (A (a t)) x‖ ≲[sharp] L/N
  mid {t : Hy ℝ} {J : Type} [Fintype J] {A : Hy (FOp 3 I J)}
    (ht : Ev (t ∈ time T))
    (h : InkOp Pa sharp 0 A) (x : Hy (V 3)) :
    ‖vsynth (A (a t)) x‖ ≲[sharp] L
  high {t : Hy ℝ} {J : Type} [Fintype J] {A : Hy (FOp 3 I J)}
    (ht : Ev (t ∈ time T))
    (h : InkOp Pa sharp 1 A) (x : Hy (V 3)) :
    ‖vsynth (A (a t)) x‖ ≲[sharp] L*N
  lip {t s : Hy ℝ} {J : Type} [Fintype J] {A : Hy (FOp 3 I J)}
    (ht : Ev (t ∈ time T)) (hs : Ev (s ∈ time T))
    (h : InkOp Pa sharp (-1) A) (x : Hy (V 3)) :
    ‖vsynth (A (a t)) x - vsynth (A (a s)) x‖ ≲[sharp] L * (t-s)

variable {N L T t s K : Hy ℝ} {a : Hy (ℝ → FSeq 3 I)}

lemma Line.cap [QTAPI] (h : Line Pa N L T a) (p : Ev (1 ≤ K)) :
    Line Pa N L T (fun t => lpLow K (a t)) where
  clock := h.clock
  fin _ := p.mono fun g => (supported_lpLow g _).finSupp (finite_fball _)
  low := by
    intro t J j A ht op
    have w := h.low ht ((op.comp (.lpLow (from_one p))).cong_order (add_zero _))
    simpa only [LinearMap.comp_apply] using w
  mid := by
    intro t J j A ht op
    have w := h.mid ht ((op.comp (.lpLow (from_one p))).cong_order (add_zero _))
    simpa only [LinearMap.comp_apply] using w
  high := by
    intro t J j A ht op
    have w := h.high ht ((op.comp (.lpLow (from_one p))).cong_order (add_zero _))
    simpa only [LinearMap.comp_apply] using w
  lip := by
    intro t s J j A ht hs op
    have w := h.lip ht hs ((op.comp (.lpLow (from_one p))).cong_order (add_zero _))
    simpa only [LinearMap.comp_apply] using w

structure Rates (N L : Hy ℝ) : Prop where
  oneN : Ev (1 ≤ N)
  oneL : Ev (1 ≤ L)
  safe : L ≲[sharp] N

lemma Rates.bounded (r : Rates N L) : L/N ≲[sharp] 1 := by fgrow [r.oneN, r.oneL, r.safe]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Lower field for the rough analysis. -/
structure Cable (N L T : Hy ℝ) (z : Hy (ℝ → V 3 → P)) : Prop where
  rates : Rates N L
  clock : Ev (T ∈ Set.Icc 0 1)
  edge {t : Hy ℝ} : Ev (t ∈ time T) → Edge sharp N L (z t)
  size {t : Hy ℝ} (ht : Ev (t ∈ time T)) (x : Hy (V 3)) :
    ‖z t x‖ ≲[sharp] L/N
  change {t s : Hy ℝ} (ht : Ev (t ∈ time T)) (hs : Ev (s ∈ time T)) (x : Hy (V 3)) :
    ‖z t x - z s x‖ ≲[sharp] L * (t-s)

lemma Line.edge [QTAPI] (h : Line Pa N L T a) (r : Rates N L)
    (ht : Ev (t ∈ time T)) {A : Hy (FOp 3 I J)} (u : InkOp Pa sharp (-1) A) :
    Edge sharp N L (vsynth (A (a t))) := by
  have nice := ink_nice u (u := a t) (fun _ => (h.fin ht).mono fun q => q.fits _)
  refine ⟨nice.vsynth.per, by simpa using nice.vsynth.smooth 2,
    fun x => (h.low ht u x).trans r.bounded, ?_, ?_, ?_⟩
  · intro x y
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))).trans
      ((h.low ht u x).add (h.low ht u y))
  · intro i x
    refine (by_eq ?_).trans (h.mid ht (((InkOp.diff (a := Pa) i).comp u).cong_order (by norm_num)) x)
    exact (nice.pd_vsynth i).mono fun e => by rw [e, LinearMap.comp_apply]
  · intro i j x
    refine (by_eq ?_).trans (h.high ht (((ink_diffs [i,j]).comp u).cong_order (by norm_num)) x)
    exact (nice.pds_vsynth [i,j]).mono fun e => by rw [LinearMap.comp_apply, ← e, pds_cons, pds_cons, pds_nil]

lemma Line.cable [QTAPI] (h : Line Pa N L T a) (r : Rates N L) (g : SmoothSlot Pa (-1) S) :
    Cable N L T (fun t => S.read t (a t)) where
  rates := r
  clock := h.clock
  edge ht := h.edge r ht (g.ink _)
  size ht := h.low ht (g.ink _)
  change := by
    intro t s ht hs x
    have m := h.lip ht hs (g.ink t) x
    have d := turn g (h.fin hs) x
      (B := L) (fun _ u => h.mid hs (u.mono_order (by norm_num)) x) t s
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))).trans (m.add d)

variable {z : Hy (ℝ → V 3 → P)}
lemma Cable.hyclm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Cable N L T z) (D : Hy (P →L[ℝ] F)) (hD : ‖D‖ ≲[sharp] 1) :
    Cable N L T (fun t x => D (z t x)) where
  rates := h.rates
  clock := h.clock
  edge ht := (h.edge ht).hyclm D hD
  size ht x := (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (D.le_opNorm _))).trans
    (.mul_left hD (h.size ht x))
  change ht hs x := by
    simp_rw [← map_sub]
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (D.le_opNorm _))).trans
      (.mul_left hD (h.change ht hs x))

lemma Cable.clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Cable N L T z) (D : P →L[ℝ] F) : Cable N L T (fun t x => D (z t x)) :=
  h.hyclm D (.const _)

/-- A global graph for lower fields in a unit box. -/
def Narrow (T : Hy ℝ) (z : Hy (ℝ → V 3 → P)) : Prop :=
  ∀ {t : Hy ℝ}, Ev (t ∈ time T) → Ev (∀ x, ‖z t x‖ ≤ 1)

lemma Cable.narrow (h : Cable N L T z) :
    ∃ c : Hy ℝ, (∀ [UIdx], 1 ≤ c) ∧ c ≲[sharp] 1 ∧
      Cable N L T (fun t x => c⁻¹ • z t x) ∧ Narrow T (fun t x => c⁻¹ • z t x) := by
  obtain ⟨a, ha, _, lim⟩ := sharp.uniform
    (fun p : ℝ × V 3 => p.1 ∈ time T) (fun p => ‖z p.1 p.2‖) (fun _ => 1)
    (fun _ ht => (h.edge ht).val _)
  let c : Hy ℝ := 1 + |a|
  have one : ∀ [UIdx], 1 ≤ c := le_add_of_nonneg_right (abs_nonneg _)
  have size : a ≲[sharp] 1 := (sharp.bound_one.mpr ha)
  refine ⟨c, one, (Budget.Bound.refl _).add size.abs, ?_, ?_⟩
  · apply h.hyclm (c⁻¹ • ContinuousLinearMap.id ℝ P)
    simp only [norm_smul, Real.norm_eq_abs]
    exact .mul_right (Budget.Bound.of_le (.of_forall (abs_nonneg _)) (.of_forall (by
      intro
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le one))]
      exact inv_le_one_of_one_le₀ one))) (.const _)
  · intro t ht
    simp only [abs_norm, abs_one, mul_one] at lim
    exact filter_all _i => fun x => by
      have pos := zero_lt_one.trans_le one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos, mul_one]
      exact ((¡lim) (_, x) ¡ht).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

variable {X : Indices} {r : Hy (Sys I X)}

lemma Line.read [QTAPI] (h : Line Pa N L T a) (g : Core Pa r) (p : Rates N L) :
    Cable N L T (fun t => r.b t (a t)) :=
  (h.cable p g.L).clm takeReal

lemma Cable.range (h : Cable N L T z) (q : L ≺[sharp] N) (ht : Ev (t ∈ time T))
    {R : Hy ℝ} (hr : Ev (0 ≤ R)) (b : 1 ≲[sharp] R) :
    Ev (∀ x, ‖z t x‖ ≤ R) := by
  refine ev_forall.mpr fun x => ?_
  fgrow [hr, b, h.size ht x, q, h.rates.oneN, h.rates.oneL]

/-! ## Nonlinear high energy inputs -/

variable [Freq]

lemma quietTop [Later] : lace ≺[sharp] Freq.N :=
  fun e => lace_slow ((sharp.of_bound (log_self Freq.huge)).trans e)

lemma topRates [Later] : Rates Freq.N lace where
  oneN := Freq.huge.one_lt.mono le_of_lt
  oneL := lace_one
  safe := quietTop.bound

lemma topLine [QTAPI] (h : TopSetup r K T a) :
    Line Pa Freq.N lace T a where
  clock := h.time
  fin ht := (fibers h ht).fin
  low ht op x := by simpa only [div_eq_mul_inv] using (fibers h ht).small op x
  mid ht op x := (fibers h ht).zero op x
  high ht op x := (fibers h ht).first op x
  lip := by
    intro t s J _ A ht hs op x
    by_cases p : Ev (0 < T)
    · refine trace_path (.of_forall (by intro; exact convex_Icc _ _))
        (D := fun t => vsynth (A (r.gal K t (a t))) x)
        (M := fun t => vsynth (A (a t)) x) ?_
        (fun t ht => (tangent h ht p).velocity op x) ht hs
      exact filter_all _i =>
        read_fin (finite_fball _) ¡h.eqn ¡h.supp
          (fun t _ => by rw [Sys.gal]; exact supported_lpLow ¡(cutoff_one h) _)
          (eye x ∘ₗ A)
    · refine (by_eq (b := 0) ?_).trans .zero
      exact filter_all _i => by
        have e : t = s := le_antisymm
          ((¡ht).2.trans ((not_lt.mp ¡(ev_not.mpr p)).trans (¡hs).1))
          ((¡hs).2.trans ((not_lt.mp ¡(ev_not.mpr p)).trans (¡ht).1))
        rw [e, sub_self, norm_zero]

/-! ## Potential inputs -/

variable (f : Flavor)

local notation "N₀" => Freq.N
local notation "R₀" => radius N₀
local notation "ε" => R₀ / N₀

lemma mu_large : 1 ≺ₛ f.mu N₀ := by
  cases f <;> simp only [Flavor.mu] <;> fgrow [big, Freq.large]

lemma crisp [Later] {A B : Hy ℝ} (h : A ≺ₛ B) : A ≺[sharp] B :=
  fun e => h (e.mono sharp_le)

lemma bottomRates [Later] : Rates (f.mu N₀) 1 :=
  ⟨mu_one f, .of_forall le_rfl, (crisp (mu_large f)).bound⟩

lemma sand_nu [Later] : ε * f.nu N₀ ≺[sharp] 1 :=
  crisp (by fgrow [nu_freq f, radius_soft, big])

lemma sand_cube [Later] : (ε)^3 * N₀^2 ≺[sharp] 1 :=
  crisp (by fgrow [Freq.large, radius_soft, big])

abbrev SoftInput (v : Hy (FSeq 3 I)) := Thin (f.mu N₀) v ε

variable {f} {B : Hy ℝ} {v : Hy (FSeq 3 I)}

omit [Fintype I] in
lemma SoftInput.cap (h : SoftInput f v) (K : Hy ℝ) : SoftInput f (lpLow K v) where
  supp := h.supp.mono fun g => g.lpLow _
  sob := (RBd.of_ball (.of_forall (lpLow_bd K _))).ap₁ h.sob

lemma SoftInput.fin (h : SoftInput f v) : Ev (FinSupp v) :=
  h.supp.mono fun g => g.finSupp (finite_fball _)

lemma SoftInput.nice (h : SoftInput f v) : NiceSeq v :=
  fun _ => h.fin.mono fun g => g.fits _

omit [Fintype I] in
lemma soft_pay {m p : ℝ} (supp : Ev (Supported (fball (3*f.mu N₀)) v))
    (h : OBall sharp (vsob m) v B) (e : p = m+1) :
    OBall sharp (vsob p) v (f.mu N₀ * B) := by
  subst p
  have w := RBd.of_ball (b := sharp) ((mu_one f).mono fun g =>
    fball_raises (I := I) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans g)) m)
  exact ((w.ap h).congr (supp.mono fun h => h.proj)).trans (.mul (.mul_left (.const _) .rfl) .rfl)

omit [Freq] in
lemma eye_out (h : OBall sharp (vsob 1.5025) v B) (x : Hy (V 3)) :
    ‖vsynth v x‖ ≲[sharp] B := by
  have g := ball_one_sob (n := 3) (s := 1.5025) (by norm_num)
  obtain ⟨c,hc,le⟩ := h
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hc.mono fun h =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg g.nonneg h.nonneg)).mpr
      (fun i => (h.pr i).synth_le g x))).trans (.mul_left (.const _) le)

variable {A : Hy (FOp 3 I J)}

omit [Freq] in
lemma eye_ink [QTAPI] {p : ℝ} (op : InkOp Pa sharp m A) (h : OBall sharp (vsob p) v B)
    (g : 1.5025 + m ≤ p) (x : Hy (V 3)) :
    ‖vsynth (A v) x‖ ≲[sharp] B :=
  (eye_out ((op.ord.bd_le g).ap h) x).trans (.mul_left .rfl .rfl)

lemma SoftInput.slot [QTAPI] (h : SoftInput f v) (op : InkOp Pa sharp (-1) A) (x : Hy (V 3)) :
    ‖vsynth (A v) x‖ ≲[sharp] ε :=
  eye_ink op h.sob (by norm_num) x

variable [Later]

omit [Fintype I] in
lemma SoftInput.midSob (h : SoftInput f v) : OBall sharp (vsob 1.5025) v 1 :=
  (soft_pay h.supp h.sob (by norm_num)).trans (mu_small f).bound

lemma SoftInput.middle [QTAPI] (h : SoftInput f v) (op : InkOp Pa sharp 0 A) (x : Hy (V 3)) :
    ‖vsynth (A v) x‖ ≲[sharp] 1 :=
  eye_ink op h.midSob (by norm_num) x

lemma SoftInput.upper [QTAPI] (h : SoftInput f v) (op : InkOp Pa sharp 1 A) (x : Hy (V 3)) :
    ‖vsynth (A v) x‖ ≲[sharp] f.mu N₀ :=
  (eye_ink op (soft_pay h.supp h.midSob rfl) le_rfl x).trans (.mul_right .rfl .rfl)

omit [Fintype I] [Later] in
lemma insured_soft (f : Flavor) (h : InsInput v) : SoftInput f (low f N₀ v) :=
  Thin.of_input f h

omit [Fintype I] in
lemma move_low (f : Flavor) (h : Ev (Admissible N₀ R₀ T a))
    (ht : Ev (t ∈ time T)) (hs : Ev (s ∈ time T)) :
    OBall sharp (vsob 0.505) (low f N₀ (a t - a s)) (t-s) := by
  have p : OBall sharp (vsob (-0.495)) (a t - a s) ((R₀^2 / N₀) * |t-s|) :=
    .of_ball (filter_all _i => (¡h).lip t ¡ht s ¡hs)
  refine (soft_pay (big.mono fun g => supported_low f g _)
    ((RBd.of_ball (.of_forall (low_bd f N₀ _))).ap p) (by norm_num)).trans ?_
  simp only [one_mul, ← mul_assoc]
  exact (crisp (by fgrow [radius_soft, big, mu_nu f, nu_freq f])).bound.mul_left
    (Budget.Bound.refl _).abs

lemma bottomLine [QTAPI] (f : Flavor) (h : Ev (Admissible N₀ R₀ T a)) :
    Line Pa (f.mu N₀) 1 T (fun t => low f N₀ (a t)) where
  clock := h.mono Admissible.time
  fin ht := (insured_soft f (insInput_of h ht)).fin
  low ht op x := ((insured_soft f (insInput_of h ht)).slot op x).trans
    (by fgrow [mu_one f, mu_small f])
  mid ht := (insured_soft f (insInput_of h ht)).middle
  high ht op x := by simp only [one_mul]; exact (insured_soft f (insInput_of h ht)).upper op x
  lip ht hs op x := by
    simpa only [map_sub, Pi.sub_apply, one_mul] using
      eye_ink op (move_low f h ht hs) (by norm_num) x

end

/-!
# Principal rough model for both energies

Both generators will be compared with the capped two-row quasilinear
operator. Represent its full model and the symmetrizer at the same height,
with arguments furnished by the lower-field cable.
-/

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set

/-! ## Lifting parameterized symbols -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {I J : Type} [Fintype I] [Fintype J]

structure Color (f : Hy (Palette P I J)) : Prop where
  per : Ev (∀ p ξ, TPer fun x => f p (x,ξ))
  zoom (p : Hy P) (x ξ : Hy (V 3)) :
    AllJetAt sharp 1 (fun w => f w.1 (w.2.1, ξ + brk ξ • w.2.2)) (p, x, (0:V 3))

lemma color_hom {f : Hy (Palette P I J)} (h : HomGood 0 f) :
    Color (fun p => homCut (f p)) where
  per := h.cut_per
  zoom p x ξ := by simpa only [Real.rpow_zero] using h.cut_zoom p x ξ

lemma color_field {f : Hy (ℝ → V 3 → P → Matrix J I ℂ)} (h : MacroParam f) :
    Color (fun (p : ℝ × P) z => f p.1 z.1 p.2) where
  per := h.per.mono fun g p _ x k => congrFun (g p.1 x k) p.2
  zoom p x ξ := by
    have i := ShiftJet.id (b := sharp) (x := (p,x,(0:V 3)))
    exact ((i.fst.fst.prodMk i.snd.fst).prodMk i.fst.snd).post (h.jet _)

namespace Color

variable {f : Hy (Palette P I J)}

lemma slice (h : Color f) (p : Hy P) : FlatSym (f p) where
  periodic _ := h.per.mono fun g => g p
  jetAt z _ k _ := by
    have i := ShiftJet.id (b := sharp) (E := PS 3) (x := 0)
    have hs := (ShiftJet.const (c := p)).prodMk
      (((ShiftJet.const (c := z.1)).add i.fst).prodMk i.snd)
    have j := (h.zoom p z.1 z.2).congr_point (y := (p, z.1 + 0, 0)) (.of_forall (by simp))
    simpa only [symZoom, Micro.zoom, neg_zero, Real.rpow_zero, Real.rpow_one, one_smul] using hs.post j k

lemma diff (h : Color f) : Ev (Differentiable ℝ (Function.uncurry f)) := by
  unfold Differentiable
  refine ev_forall.mpr fun w => ?_
  let ξ : Hy (V 3) := w.2.2
  let Y : Hy (P × PS 3 → P × PS 3) :=
    fun z => (z.1, z.2.1, (brk ξ)⁻¹ • (z.2.2 - ξ))
  have j := (h.zoom w.1 w.2.1 ξ).congr_point (y := Y w) (.of_forall (by simp [Y,ξ]))
  filter_upwards [(j 1).cd] with _ g
  have d : DifferentiableAt ℝ Y w := differentiableAt_fst.prodMk
    (differentiableAt_snd.fst.prodMk
      ((differentiableAt_const (brk ξ)⁻¹).smul (differentiableAt_snd.snd.sub_const ξ)))
  have h' := (g.differentiableAt (by simp)).comp w d
  simp only [Y, Function.comp_def, smul_inv_smul₀ (brk_pos ξ).ne', add_sub_cancel,
    Prod.mk.eta] at h'
  exact h'

def turn (v : P) (k : Palette P I J) : Palette P I J :=
  fun p z => fderiv ℝ (fun p => k p z) p v

lemma drift (h : Color f) (v : P) : Ev (Drift v f (turn v f)) := by
  filter_upwards [h.diff] with _ g p z t
  have d : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
  have e : DifferentiableAt ℝ (fun p => f p z) (p + t • v) :=
    (g _).comp _ (differentiableAt_id.prodMk (differentiableAt_const z))
  exact e.hasFDerivAt.comp_hasDerivAt t d

lemma part (h : Color f) (v : P) : Color (turn v f) where
  per := by
    filter_upwards [h.per] with _ g p ξ x k
    simp only [turn, g _ ξ x k]
  zoom p x ξ := by
    have j := h.zoom p x ξ
    have d := j.fderiv.clm_apply_const (c := (v,0)) (.const _)
    simp only [one_mul] at d
    refine d.congr ?_
    filter_upwards [(j 1).cd] with _ g
    filter_upwards [g.eventually (by simp)] with w gw
    exact congrArg (· v) ((gw.differentiableAt (by simp)).hasFDerivAt.comp w.1 (f := fun p => (p,w.2))
      ((hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 _))).fderiv

lemma crate : Crate (Color (P := P) (I := I) (J := J)) where
  cont h := h.diff.mono fun g => g.continuous
  slice := slice
  part h v := ⟨_, h.part v, h.drift v⟩

end Color

/-! ## The cable packs the time and lower-field arguments -/

variable {κ : Type} [Fintype κ]

def pin (t : ℝ) (z : κ → ℝ) : Option κ → ℝ
  | none => t
  | some i => z i

def unpin : (Option κ → ℝ) →L[ℝ] ℝ × (κ → ℝ) :=
  (ContinuousLinearMap.proj none).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (some i))

namespace Cable

variable {S : Shop} {T t s : Hy ℝ} {z : Hy (ℝ → V 3 → κ → ℝ)}

lemma thread (h : Cable S.N S.s.L T z) (width : Narrow T z) (ht : Ev (t ∈ Icc 0 T)) :
    S.Thread (fun x => pin t (z t x)) := by
  have interval : Ev (t ∈ Rough.unitI) := filter_all _i =>
    ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (¡ht).1, (¡ht).2.trans (¡h.clock).2⟩
  have soft (i : Option κ) : S.Soft (fun x => pin t (z t x) i) := by
    cases i with
    | none => exact .const (.of_le (.of_forall (norm_nonneg _))
        (interval.mono fun a => abs_le.mpr a))
    | some i => exact (h.edge ht).clm (ContinuousLinearMap.proj i)
  refine ⟨⟨?_,?_⟩, soft⟩
  · filter_upwards [(h.edge ht).two] with _ e
    exact continuous_pi fun
      | none => continuous_const
      | some i => (continuous_apply i).comp e.continuous
  · have small := width ht
    filter_upwards [small, interval] with _ b g x
    exact fun
      | none => g
      | some i => abs_le.mp ((norm_le_pi_norm (z t x) i).trans (b x))

variable [QTAPI] {f : Hy (Palette (ℝ × (κ → ℝ)) I J)}

omit [QTAPI] in
lemma rescale (g : Color f) {c : Hy ℝ} (hc : c ≲[sharp] 1) :
    Color (fun p : ℝ × (κ → ℝ) => f (p.1, c • p.2)) where
  per := g.per.mono fun v p => v _
  zoom p x ξ := by
    have i := ShiftJet.id (b := sharp) (x := (p,x,(0:V 3)))
    exact ((i.fst.fst.prodMk (i.fst.snd.csmul hc)).prodMk i.snd).post (g.zoom _ _ ξ)

lemma hull (h : Cable S.N S.s.L T z) (ht : Ev (t ∈ Icc 0 T)) (g : Color f) :
    S.bench.Hull (fun a => f (t, z t a.1) a) := by
  classical
  obtain ⟨c, one, hc, h', w⟩ := h.narrow
  have d := Color.crate.hull unpin S (rescale g hc) (h'.thread w ht)
  change S.bench.Hull (fun a => f (t, c • (c⁻¹ • z t a.1)) a) at d
  have e : ∀ [UIdx] (v : κ → ℝ), c • (c⁻¹ • v) = v := smul_inv_smul₀ (zero_lt_one.trans_le one).ne'
  simpa only [e] using d

open Trace in
lemma swingSmall (h : Cable S.N S.s.L T z) (w : Narrow T z) (ht : Ev (t ∈ Icc 0 T)) (hs : Ev (s ∈ Icc 0 T))
    (g : Color f) (p : Hy ℝ) :
    MaxFee (sketch p (fun a => f (t, z t a.1) a) - sketch p (fun a => f (s, z s a.1) a))
      (S.s.L * (t-s)) := by
  classical
  have d (i : Option κ) (x : Hy (V 3)) :
      pin t (z t x) i - pin s (z s x) i ≲[sharp] S.s.L * (t-s) := by
    cases i with
    | none =>
      simp only [pin]
      simpa only [one_mul] using S.price.mul (.refl (t-s))
    | some i => exact forget_norm ((h.clm (ContinuousLinearMap.proj i)).change ht hs x)
  have w := Color.crate.change unpin g (h.thread w hs).toSpot (h.thread w ht).toSpot d p
  exact w

open Trace in
lemma swing (h : Cable S.N S.s.L T z) (ht : Ev (t ∈ Icc 0 T)) (hs : Ev (s ∈ Icc 0 T))
    (g : Color f) (p : Hy ℝ) :
    MaxFee (sketch p (fun a => f (t, z t a.1) a) - sketch p (fun a => f (s, z s a.1) a))
      (S.s.L * (t-s)) := by
  obtain ⟨c, one, hc, h', w⟩ := h.narrow
  have e : ∀ [UIdx] (v : κ → ℝ), c • (c⁻¹ • v) = v := smul_inv_smul₀ (zero_lt_one.trans_le one).ne'
  simpa only [e] using
    h'.swingSmall w ht hs (rescale g hc) p

end Cable

/-! ## Shop height

The cutoff K enters *in the height*. With j the low-pass multiplier,
height = j · Cut(|ξ|). Thus absorbing the height into a capped degree-one
slot leaves its /degree-zero/ symbol without low pass. The full symbol for
the model, divided by height, will have **one** j from the remaining slot.
-/

def taper (ξ : V 3) : ℝ := 1 - lpLowSym 1 ξ

def arch (K : ℝ) (ξ : V 3) : ℝ :=
  lpLowSym K ξ * (taper ξ * eucl ξ)

lemma arch_range {K : ℝ} (hK : 0 < K) (ξ : V 3) :
    arch K ξ ∈ Icc 0 (2*K) := by
  by_cases e : lpLowSym K ξ = 0
  · rw [arch, e, zero_mul]
    exact ⟨le_rfl, by positivity⟩
  have u := lpLowSym_nonneg K ξ
  have t : 0 ≤ taper ξ := sub_nonneg.mpr (lpLowSym_le_one ..)
  have b := eucl_nonneg ξ
  refine ⟨mul_nonneg u (mul_nonneg t b), ?_⟩
  exact (mul_le_of_le_one_left (mul_nonneg t b) (lpLowSym_le_one ..)).trans
    ((mul_le_of_le_one_left b (sub_le_self _ (lpLowSym_nonneg ..))).trans
      (lpLowSym_support hK e).le)

def archRuler (K L : ℝ) : Ruler where
  h k := arch K (freq k)
  L := L

lemma arch_valid {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (archRuler K L).Valid :=
  let p := zero_lt_one.trans_le hK
  ⟨fun _ => (arch_range p _).1, ⟨2*K, mul_nonneg (by norm_num) p.le,
    fun _ => (arch_range p _).2⟩, hL⟩

lemma arch_cover {K L : ℝ} (hK : 1 ≤ K) :
    Covered (archRuler K L) (1+2*K) :=
  fun k hk => (brk_le_one_add_eucl _).trans (by
    gcongr
    exact (lpLowSym_support (zero_lt_one.trans_le hK) (left_ne_zero_of_mul hk)).le)

open Moser

variable {N L K : Hy ℝ}

lemma arch_sym (p : Ev (1 ≤ K)) :
    Symb sharp 1 0 1 (fun z : PS 3 => arch K z.2) :=
  ((symb_lpLow (from_one p)).mul (homGood_eucl.cut_sym (0:Hy ℝ))).cong_order (zero_add _)

def display (p : Ev (1 ≤ K)) (r : Rates N L) : Shop where
  s := archRuler K L
  valid := filter_all _i => arch_valid ¡p ¡r.oneL
  p := 1 + 2*K
  cover := filter_all _i => arch_cover ¡p
  N := N
  one := r.oneN
  bound := r.safe
  key z := arch K z.2
  height := Leading.diag (q := fun ξ => Complex.ofReal (arch K ξ)) ((arch_sym p).map Complex.ofRealCLM)

/-! ## Capped slots -/

def hazy (K : ℝ) (S : Slot I J) (t : ℝ) (a : PS 3) :=
  lpLowSym K a.2 • homCut (S.top t) a

def clear (S : Slot I J) (t : ℝ) : MSym 3 I J :=
  homCut (fun a => (eucl a.2)⁻¹ • S.top t a)

variable [QTAPI]
variable (p : Ev (1 ≤ K)) (r : Rates N L) {S : Hy (Slot I J)} {t : Hy ℝ}

variable {Pa : Paint} [Pa.Law]

namespace Shop

variable {T : Hy (FOp 3 I J)} {a q : Hy (MSym 3 I J)}

lemma fee (t : InkOp Pa sharp 0 T) : MaxFee T 1 := by
  simpa only [zero_add, vsob_zero] using t.ord.bd 0

lemma lead_rep (D : Shop) (h : Lead Pa sharp 0 T a) : D.bench.Rep T a := by
  classical
  apply (D.hull h.sym).rep_full.via
  refine ⟨⟨fee h.ink, ?_⟩, D.smooth (h.sym.std 0), ?_⟩
  · exact (fee ((h.comm D.height D.height).cong_order (by norm_num))).trans D.price
  · exact (fee ((h.sub_qt.comp (.of_std D.height.std)).cong_order (by norm_num))).trans D.price

lemma lead_high (D : Shop) (h : Lead Pa sharp 1 T q) (ha : FlatSym a)
    (e : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (q z = D.key z • a z)) :
    D.High T a := by
  obtain ⟨U, model, rep⟩ := D.high h.qt_left ha e
  refine ⟨U, ⟨model.regular, ?_⟩, rep⟩
  simpa only [sub_add_sub_cancel] using
    ((fee (h.sub_qt.cong_order (sub_self _))).trans D.price).add model.fee

end Shop

include p

lemma hazy_left {m : ℝ} {A : Hy (FOp 3 I J)}
    (g : Lead Pa sharp m A (homCut (S.top t))) :
    Lead Pa sharp m (lpLow K ∘ₗ A) (hazy K S t) := by
  classical
  refine (((Lead.of_leading (.lpLow (from_one p))).comp g).cong_order (zero_add _)).congr_sym ?_
  exact .of_forall (by intro; funext a; rw [Matrix.smul_mul, Matrix.one_mul]; rfl)

lemma hazy_right {m : ℝ} {A : Hy (FOp 3 I J)}
    (g : Lead Pa sharp m A (homCut (S.top t))) :
    Lead Pa sharp m (A ∘ₗ lpLow K) (hazy K S t) := by
  classical
  refine ((g.comp (.of_leading (.lpLow (from_one p)))).cong_order (add_zero _)).congr_sym ?_
  exact .of_forall (by intro; funext a; rw [Matrix.mul_smul, Matrix.mul_one]; rfl)

lemma hazy_clear (g : SmoothSlot Pa 1 S) {A : Hy (FOp 3 I J)}
    (h : Lead Pa sharp 1 A (hazy K S t)) :
    (display p r).High A (clear S t) := by
  apply (display p r).lead_high h
  · exact ((homGood_inv_eucl.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) g.top).cong_degree
      (neg_add_cancel _)).cut_sym t
  · intro a b
    filter_upwards [eucl_ge_of_high b 2] with _ e
    change _ = arch K a.2 • clear S t a
    have u : eucl a.2 ≠ 0 := ((by norm_num : (0:ℝ)<2).trans_le e).ne'
    rw [hazy, arch, taper, lpLowSym_one_large e, sub_zero, one_mul,
      clear, homCut_eq e, homCut_eq e, mul_smul, smul_inv_smul₀ u]

omit p

/-! ## Model symbol -/

variable {X : Indices}

def label (K : ℝ) (F : Sys I X) (t : ℝ) (z : V 3 → X.Low) (a : PS 3) :=
  let e := eucl a.2
  let j := lpLowSym K a.2
  let χ := taper a.2
  (j * (χ * (χ * e⁻¹))) • F.G t (z a.1) a

omit [QTAPI] in
lemma label_eq (K : ℝ) (F : Sys I X) (t : ℝ) (z : V 3 → X.Low) (a : PS 3) :
    label K F t z a =
      clear F.V₁ t a * (F.c₀ t a.1 (z a.1) * hazy K F.U₀ t a) +
      hazy K F.V₀ t a * (F.c₁ t a.1 (z a.1) * clear F.U₁ t a) := by
  dsimp only [label, taper, Sys.G, clear, hazy]
  simp only [homCut_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, smul_add]
  ring_nf

lemma Shop.High.switch {D : Shop}
    {A B : Hy (FOp 3 I J)} {a b : Hy (MSym 3 I J)}
    (h : D.High A a) (e : Ev (A = B)) (q : ∀ [UIdx], a = b) : D.High B b := by
  have : @a = @b := by funext _; exact q
  subst a
  exact h.congr e

variable {F : Hy (Sys I X)} {T : Hy ℝ} {z : Hy (ℝ → V 3 → X.Low)}

include p in
lemma high_model (g : Core Pa F) (h : Cable N L T z) (ht : Ev (t ∈ Icc 0 T)) :
    (display p h.rates).High (model F K t (z t)) (label K F t (z t)) := by
  let D := display p h.rates
  have s : Cable D.N D.s.L T z := h
  have a := hazy_clear p h.rates g.V₁ (hazy_left p (g.leadV₁ t))
  have b := D.vmul (f := fun x => F.c₀ t x (z t x)) (s.hull ht (color_field g.c₀.toMacroParam))
  obtain ⟨U, adj, lead⟩ := g.leadU₀ t
  have c := D.lead_rep (hazy_right p lead)
  have d := D.lead_rep (hazy_left p (g.leadV₀ t))
  have e := D.vmul (f := fun x => F.c₁ t x (z t x)) (s.hull ht (color_field g.c₁.toMacroParam))
  have f := hazy_clear p h.rates g.U₁ (hazy_right p (g.leadU₁ t))
  apply ((a.pre (b.comp c)).add ((f.post e).post d)).switch
  · filter_upwards [adj] with i h
    rw [model, principalPart, LinearMap.add_comp, LinearMap.comp_add]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, h.vmul]
  · intro
    exact funext fun x => (label_eq K F t (z t) x).symm

def rootJ [DecidableEq I] (K : ℝ) : MSym 3 I I :=
  fun a => lpLowRoot K a.2 • 1

omit [QTAPI] in
include p in
lemma root_sym [DecidableEq I] : FlatSym (rootJ (I := I) K) :=
  (symb_lpLowRoot (from_one p)).map (ContinuousLinearMap.toSpanSingleton ℝ (1 : Matrix I I ℂ))

omit [QTAPI] in
lemma label_dissip [DecidableEq I] {F : Sys I X} {z : V 3 → X.Low}
    {a : PS 3} {t : ℝ} (h : Perturbed F t (z a.1) a) (e : 2 ≤ eucl a.2) (K : ℝ) :
    let R := homCut (F.R t (z a.1)) a
    let w := Rᴴ * R * label K F t z a
    let q := homCut (F.D t (z a.1)) a * rootJ (I := I) K a
    homCut (F.Rinv t (z a.1)) a * R = 1 ∧ w + wᴴ + qᴴ * q = 0 := by
  simp only [homCut_eq e]
  refine ⟨h.left_inv, ?_⟩
  have u : eucl a.2 ≠ 0 := ((by norm_num : (0:ℝ)<2).trans_le e).ne'
  dsimp only [label]
  rw [taper, lpLowSym_one_large e, sub_zero, one_mul, one_mul, Matrix.mul_smul,
    Matrix.conjTranspose_smul, star_trivial, ← smul_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Sys.symm,
    h.dissip]
  rw [smul_neg, mul_smul, inv_smul_smul₀ u, rootJ, Matrix.mul_smul, Matrix.mul_one,
    Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, lpLowSym, neg_add_cancel]

def reflector (K : ℝ) (F : Sys I X) (t : ℝ) (z : V 3 → X.Low) : FOp 3 I X.Energy :=
  sketch (1 + 2*K) (fun a => homCut (F.R t (z a.1)) a)

/-- Symbol identities on the graph, the only place we use them. -/
def Test (F : Hy (Sys I X)) (T : Hy ℝ) (z : Hy (ℝ → V 3 → X.Low)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
    Ev (∀ a, a.2 ≠ 0 → Perturbed F t (z t a.1) a)

omit [Pa.Law] [QTAPI] in
lemma Cable.test (h : Cable N L T z) (g : Core Pa F) (q : L ≺[sharp] N) :
    Test F T z := by
  obtain ⟨R, pos, size, v⟩ := g.perturbed
  intro t ht
  have small := h.range q ht (pos.mono le_of_lt) size.2
  exact filter_all _i => fun _ => (¡v) t _ _ ((¡small) _)

include p in
lemma plated (g : Core Pa F) (h : Cable N L T z) (test : Test F T z)
    (ht : Ev (t ∈ Icc 0 T)) :
    ∃ (B : Hy (FOp 3 I I)) (U : Hy (FOp 3 X.Energy I)) (Q : Hy (FOp 3 I X.Diss)),
      Plate (archRuler K L) (model F K t (z t)) B (reflector K F t (z t)) U Q := by
  classical
  let D := display p h.rates
  have s : Cable D.N D.s.L T z := h
  have r := s.hull ht (color_hom g.R)
  have ri := s.hull ht (color_hom g.Rinv)
  have q := (s.hull ht (color_hom g.D)).mul (D.hull (root_sym p))
  refine D.plate (high_model p g h ht) r.rep ri q ?_
  filter_upwards [test t ht] with _ v k hk x
  have u : freq k ≠ 0 := by
    intro e
    change arch K (freq k) ≠ 0 at hk
    apply hk
    simp [arch, e, eucl]
  have n : k ≠ 0 := by rintro rfl; exact u (by simp)
  exact label_dissip (z := z t) (v (x,freq k) u) (two_le_freq_eucl n) K

include p

lemma meter (g : Core Pa F) (h : Cable N L T z) (test : Test F T z)
    {S : Hy (Set (Λ 3 × I))} (hs : Ev S.Finite) :
    ∃ E : Hy (ℝ → FOp 3 I I), Meter S T L (fun t => model F K t (z t)) E := by
  let D := display p h.rates
  have s : Cable D.N D.s.L T z := h
  refine ⟨_, armor_meter (R := fun t => reflector K F t (z t)) D.valid hs
    (fun t ht => plated p g h test ht) ?_⟩
  intro a b u v
  have w := s.swing v u (color_hom g.R) (1+2*K)
  exact w

lemma model_order (g : Core Pa F) (h : Cable N L T z) (ht : Ev (t ∈ Icc 0 T)) :
    OBd sharp (vsob 1) 1 (model F K t (z t)) L := by
  classical
  let D := display p h.rates
  obtain ⟨U,m,_⟩ := high_model p g h ht
  have b : OBd sharp (vsob 1) 1 (LinearMap.id : Hy (FOp 3 I I)) 1 := by
    simpa only [zero_add, vsob_zero] using
      ((StdOp.id (I := I)).mono_order zero_le_one).ord.bd 0
  have a := m.fee.comp b
  have d := D.height (I := I)
  have c := d.ord.bd 0
  simp only [zero_add, vsob_zero] at c
  have e := m.regular.fee.comp c
  simp only [LinearMap.comp_id, mul_one] at a e
  exact (a.add (e.trans D.price)).congr (.of_forall (sub_add_cancel ..))

omit p

/-! ## Top-order propagation -/

lemma top_energy [Freq] [Later] (g : Core Pa F)
    {u : Hy (ℝ → FSeq 3 I)} (h : TopSetup F K T u)
    (ht : Ev (t ∈ Icc 0 T)) (j : ℕ) :
    OBall subpow (vsob j) (u t) (Freq.N ^ j) ∧
    OBall subpow (vsob j) (F.gal K t (u t)) (Freq.N ^ (j + 1)) := by
  have hk := cutoff_one h
  have c := ((topLine h).cap hk).read g topRates
  have ds : Ev (∀ t ∈ Icc 0 T,
      Supported (fball (3*K)) (u t) ∧ Supported (fball (3*K)) (F.gal K t (u t))) :=
    filter_all _i => fun t b => ⟨(¡h.supp) t b, by rw [Sys.gal]; exact supported_lpLow ¡hk _⟩
  obtain ⟨E,m⟩ := meter hk g c (c.test g quietTop)
    (S := fball (3*K)) (.of_forall (finite_fball _))
  refine TopMeter.propagate ⟨m, Freq.huge.one_lt.mono le_of_lt, ?_, ?_⟩
    (accepts_sub lace_slow) (h.time.mono fun e => e.2) h.eqn ds h.init ht j
  · intro s r; exact model_order hk g c r
  · intro s A b ha i n hu
    exact sewn g h b n (List.length_replicate ..) ha hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough
