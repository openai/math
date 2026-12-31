module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-dimensional analysis for the Penrose planes

Tools for proving `PlaneTheory`. We have a profile in the zoom field
and one on the real line. The zoom profile is holomorphic at
some width and the real one can be less regular, for example C⁶.
The profiles are related by standard part through the orders of
interest.

* `ShadowJet`: elementary operations, differentiation, composition.
* `shadow_box`, `ShadowJet.integral`: integration.
* Periodicity for a primitive; includes all integer translates.
* Inverse clocks.
* Fourier pivot from nonconstancy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Plane

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Set

variable [Zoom] {n : ℕ} {f g : K → K} {F G : ℝ → ℝ}

/-- Models through order n; both sides appropriately regular. -/
structure ShadowJet (n : ℕ) (f : K → K) (F : ℝ → ℝ) : Prop where
  hol (s : K) : HolAt f s
  smooth : ContDiff ℝ n F
  iter (j : ℕ) (hj : j ≤ n) {s : K} {t : ℝ} : Shadows s t →
    Shadows (iterZ j f s (fun _ => 1)) (iteratedDeriv j F t)

namespace ShadowJet

theorem mono (hf : ShadowJet n f F) {m : ℕ} (h : m ≤ n) :
    ShadowJet m f F :=
  ⟨hf.hol, hf.smooth.of_le (by exact_mod_cast h), fun j hj => hf.iter j (hj.trans h)⟩

theorem lower (hf : ShadowJet (n+1) f F) : ShadowJet n f F :=
  hf.mono (Nat.le_succ _)

theorem value (hf : ShadowJet n f F) {s : K} {t : ℝ} (h : Shadows s t) :
    Shadows (f s) (F t) := by
  simpa only [iterZ_zero, iteratedDeriv_zero] using hf.iter 0 (Nat.zero_le _) h

theorem differentiable (hf : ShadowJet (n+1) f F) : Differentiable ℝ F := by
  have h := hf.smooth
  rw [Nat.cast_succ, contDiff_succ_iff_deriv] at h
  exact h.1

theorem congr (hf : ShadowJet n f F) (e : ∀ s, f s = g s) (e' : ∀ t, F t = G t) :
    ShadowJet n g G :=
  funext e ▸ funext e' ▸ hf

theorem of_dif (hol : ∀ s, HolAt f s) (smooth : ContDiff ℝ n F)
    (value : ∀ {s : K} {t : ℝ}, Shadows s t → Shadows (f s) (F t))
    (dif : ∀ m, n = m+1 → ShadowJet m (fun s => difZ f s 1) (deriv F)) :
    ShadowJet n f F := by
  refine ⟨hol, smooth, ?_⟩
  rintro (_|j) hj s t h
  · simpa only [iterZ_zero, iteratedDeriv_zero] using value h
  · cases n
    · contradiction
    · rw [iterZ_succ', iteratedDeriv_succ']
      exact (dif _ rfl).iter j (Nat.le_of_succ_le_succ hj) h

theorem const {a : K} {b : ℝ} (h : Shadows a b) :
    ShadowJet n (fun _ => a) (fun _ => b) := by
  refine ⟨fun _ => .const _, contDiff_const, ?_⟩
  rintro (_|j) _ s t _
  · simpa only [iterZ_zero, iteratedDeriv_zero] using h
  · rw [iterZ_const_succ, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _)]
    exact .zero

variable [ArcTheory]

theorem dif (hf : ShadowJet (n+1) f F) :
    ShadowJet n (fun s => difZ f s 1) (deriv F) := by
  have h := hf.smooth
  rw [Nat.cast_succ, contDiff_succ_iff_deriv] at h
  refine ⟨fun s => (hf.hol s).holAt_difZ_const 1, h.2.2, ?_⟩
  intro j hj s t hs
  simpa only [iterZ_succ', iteratedDeriv_succ'] using hf.iter (j+1) (Nat.succ_le_succ hj) hs

theorem add (hf : ShadowJet n f F) (hg : ShadowJet n g G) :
    ShadowJet n (fun s => f s + g s) (fun t => F t + G t) := by
  induction n using Nat.strong_induction_on generalizing f g F G with
  | h n ih =>
    refine of_dif (fun s => (hf.hol s).add (hg.hol s)) (hf.smooth.add hg.smooth)
      (fun h => (hf.value h).add (hg.value h)) ?_
    rintro m rfl
    exact (ih m (Nat.lt_succ_self _) hf.dif hg.dif).congr
      (fun s => ((hf.hol s).difZ_add (hg.hol s) 1).symm)
      (fun t => (deriv_fun_add (hf.differentiable t) (hg.differentiable t)).symm)

theorem mul (hf : ShadowJet n f F) (hg : ShadowJet n g G) :
    ShadowJet n (fun s => f s * g s) (fun t => F t * G t) := by
  induction n using Nat.strong_induction_on generalizing f g F G with
  | h n ih =>
    refine of_dif (fun s => (hf.hol s).mul (hg.hol s)) (hf.smooth.mul hg.smooth)
      (fun h => (hf.value h).mul (hg.value h)) ?_
    rintro m rfl
    have lt := Nat.lt_succ_self m
    exact ((ih m lt hf.dif hg.lower).add (ih m lt hf.lower hg.dif)).congr
      (fun s => ((hf.hol s).difZ_mul (hg.hol s) 1).symm)
      (fun t => (deriv_fun_mul (hf.differentiable t) (hg.differentiable t)).symm)

theorem neg (hf : ShadowJet n f F) :
    ShadowJet n (fun s => -f s) (fun t => -F t) := by
  simpa only [neg_one_mul] using (const Shadows.one.neg).mul hf

theorem sub (hf : ShadowJet n f F) (hg : ShadowJet n g G) :
    ShadowJet n (fun s => f s - g s) (fun t => F t - G t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : ShadowJet n f F) (m : ℕ) :
    ShadowJet n (fun s => f s ^ m) (fun t => F t ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact .const .one
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem inv (hf : ShadowJet n f F) (nz : ∀ s, f s ≠ 0) (nz' : ∀ t, F t ≠ 0) :
    ShadowJet n (fun s => (f s)⁻¹) (fun t => (F t)⁻¹) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine of_dif (fun s => (hf.hol s).inv (nz s)) (hf.smooth.inv nz')
      (fun h => (hf.value h).inv (nz' _)) ?_
    rintro m rfl
    refine (hf.dif.neg.mul ((ih m (Nat.lt_succ_self _) hf.lower).pow 2)).congr ?_ ?_
    · intro s
      rw [(hf.hol s).difZ_inv (nz s), inv_pow, div_eq_mul_inv]
    · intro t
      rw [((hf.differentiable t).hasDerivAt.fun_inv (nz' t)).deriv, inv_pow, div_eq_mul_inv]

theorem div (hf : ShadowJet n f F) (hg : ShadowJet n g G)
    (nz : ∀ s, g s ≠ 0) (nz' : ∀ t, G t ≠ 0) :
    ShadowJet n (fun s => f s / g s) (fun t => F t / G t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv nz nz')

theorem comp (hf : ShadowJet n f F) (hg : ShadowJet n g G) :
    ShadowJet n (fun s => f (g s)) (fun t => F (G t)) := by
  induction n using Nat.strong_induction_on generalizing f F with
  | h n ih =>
    refine of_dif (fun s => (hf.hol _).comp (hg.hol s)) (hf.smooth.comp hg.smooth)
      (fun h => hf.value (hg.value h)) ?_
    rintro m rfl
    refine ((ih m (Nat.lt_succ_self _) hf.dif hg.lower).mul hg.dif).congr ?_ ?_
    · intro s
      rw [(hf.hol _).difZ_comp (hg.hol s),
        (hf.hol _).difZ_eq_smul (difZ g s 1), smul_eq_mul, mul_comm]
    · exact fun t => (deriv_comp t (hf.differentiable _) (hg.differentiable t)).symm

end ShadowJet

/-! ## Integration -/

section
variable [IntegrationTheory]

theorem mean_value (lift : Lifts f) (hd : ∀ s, HasDifZ f s 1 (g s)) (a b : K) :
    ∃ x ∈ uIcc a b, f b - f a = g x * (b - a) := by
  rcases lt_trichotomy a b with h|rfl|h
  · obtain ⟨x, hx, e⟩ := mean_valueZ h (lift.mono (subset_univ _)) (fun s _ => hd s)
    rw [uIcc_of_le h.le]
    exact ⟨x, ⟨hx.1.le, hx.2.le⟩, e⟩
  · exact ⟨a, left_mem_uIcc, by rw [sub_self, sub_self, mul_zero]⟩
  · obtain ⟨x, hx, e⟩ := mean_valueZ h (lift.mono (subset_univ _)) (fun s _ => hd s)
    rw [uIcc_of_ge h.le]
    refine ⟨x, ⟨hx.1.le, hx.2.le⟩, ?_⟩
    rw [← neg_sub (f a), e, ← mul_neg, neg_sub]

theorem hasDif_primitive (lift : Lifts f) (a s : K) :
    HasDifZ (fun y => integralZ (boxZ a y) f) s 1 (f s) :=
  hasDifZ_primitive lift (subset_univ _) .univ

theorem lifts_primitive (lift : Lifts f) (a : K) :
    Lifts (fun y => integralZ (boxZ a y) f) :=
  liftsOn_boxZ (.const _) .id (LiftsOn.id.snd.post lift)

theorem primitive_base (lift : Lifts f) (a : K) :
    integralZ (boxZ a a) f = 0 :=
  add_left_cancel ((boxZ_add_k (lift.mono (subset_univ _))).trans (add_zero _).symm :
    integralZ (boxZ a a) f + _ = _)

open Filter
open scoped Topology

/-- A shadow passes through box integration, for scalar functions.
Use the zoom-field MVT on the primitive. -/
theorem shadow_box (lift : Lifts f) (ct : Continuous F)
    (val : ∀ {s : K} {t : ℝ}, Shadows s t → Shadows (f s) (F t))
    {a b : K} {A B : ℝ} (ha : Shadows a A) (hb : Shadows b B) :
    Shadows (integralZ (boxZ a b) f) (∫ t in A..B, F t) := by
  let p (s : K) := integralZ (boxZ a s) f
  have mv {s t : K} {x y : ℝ} (hs : Shadows s x) (ht : Shadows t y) :
      ∃ z ∈ uIcc x y, Shadows (p t - p s) (F z * (y - x)) := by
    obtain ⟨u, hu, e⟩ :=
      mean_value (f := p) (lifts_primitive lift a) (hasDif_primitive lift a) s t
    have lo := hs.min ht
    have hi := hs.max ht
    obtain ⟨z, hz⟩ := lo.limited.squeeze hi.limited hu.1 hu.2
    rw [e]
    exact ⟨z, ⟨lo.le hz hu.1, hz.le hi hu.2⟩, (val hz).mul (ht.sub hs)⟩
  have base : p a = 0 := primitive_base lift a
  have lm (x : ℝ) : Limited (p (K.real x)) := by
    obtain ⟨_, _, h⟩ := mv ha (.real x)
    rw [base, sub_zero] at h
    exact h.limited
  choose P hP using lm
  have hP' {s : K} {x : ℝ} (hs : Shadows s x) : Shadows (p s) (P x) := by
    obtain ⟨_, _, h⟩ := mv (.real x) hs
    simpa only [sub_add_cancel, sub_self, mul_zero, zero_add] using h.add (hP x)
  have der (x : ℝ) : HasDerivAt P (F x) x := by
    have ex (y : ℝ) : ∃ z ∈ uIcc x y, P y - P x = F z * (y - x) := by
      obtain ⟨z, hz, h⟩ := mv (.real x) (.real y)
      exact ⟨z, hz, ((hP y).sub (hP x)).uniq h⟩
    choose z hz ez using ex
    have lim : Tendsto z (𝓝 x) (𝓝 x) := by
      have hx := tendsto_const_nhds (x := x) (f := 𝓝 x)
      have lo := hx.min tendsto_id
      have hi := hx.max tendsto_id
      rw [min_self] at lo
      rw [max_self] at hi
      exact lo.squeeze hi (fun y => (hz y).1) (fun y => (hz y).2)
    rw [hasDerivAt_iff_tendsto_slope]
    refine (((ct.tendsto x).comp lim).mono_left nhdsWithin_le_nhds).congr' ?_
    refine eventually_nhdsWithin_of_forall fun y hy => ?_
    rw [slope_def_field, ez, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy)]
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => der x) (ct.intervalIntegrable _ _)]
  simpa only [base, sub_zero] using (hP' hb).sub (hP' ha)

theorem hol_primitive {w : ℝ} {s : K} (lift : Lifts f) (hol : Hol f (disc w s)) (a : K) :
    Hol (fun y => integralZ (boxZ a y) f) (disc w s) := by
  intro y arc inside
  have localArc : Arc (fun t => integralZ (boxZ s (y t)) f) := by
    refine arc_boxZ (.const s) arc (fun _ _ => lift.mono (subset_univ _)) ?_
    intro x hx
    rw [unitZ_set_k] at hx
    change Arc (fun t => f (s + (y t - s) * x))
    have px : Price 0 x := Price.one.of_le hx.1 hx.2
    refine hol (Arc.add (.const _) ((arc.sub (.const _)).mul (.const _))) ?_
    intro t ht
    rw [mem_disc, add_sub_cancel_left]
    simpa only [add_zero] using (mem_disc.mp (inside ht)).mul_price px
  exact ((Arc.const (integralZ (boxZ a s) f)).add localArc).congr
    (fun _ _ => boxZ_add_k (lift.mono (subset_univ _)))

theorem uniform_primitive {w : ℝ} (h : UniformZ w f) (a : K) :
    UniformZ w (fun y => integralZ (boxZ a y) f) :=
  ⟨lifts_primitive h.lifts _, fun s => hol_primitive h.lifts (h.hol s) _⟩

theorem ShadowJet.integral (hf : ShadowJet n f F) (lift : Lifts f)
    {a : K} {A : ℝ} (ha : Shadows a A) :
    ShadowJet (n+1) (fun s => integralZ (boxZ a s) f) (fun t => ∫ x in A..t, F x) := by
  have ct := hf.smooth.continuous
  have der (t : ℝ) : HasDerivAt (fun u => ∫ x in A..u, F x) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable _ _)
      (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt
  apply of_dif
  · exact fun s =>
      let ⟨w, hw⟩ := hf.hol s
      ⟨w, hol_primitive lift hw _⟩
  · rw [Nat.cast_succ, contDiff_succ_iff_deriv,
      show deriv (fun u => ∫ x in A..u, F x) = F from funext fun t => (der t).deriv]
    exact ⟨fun t => (der t).differentiableAt, by simp, hf.smooth⟩
  · exact fun h => shadow_box lift ct hf.value ha h
  · rintro m h
    cases Nat.succ.inj h
    exact hf.congr (fun s => (hasDif_primitive lift a s).difZ.symm)
      (fun t => (der t).deriv.symm)

end

/-! ## Periodic functions and quasi-periodic primitives -/

section
variable [IntegrationTheory]

private theorem unit_period (lift : Lifts f) (period : Function.Periodic f 1)
    {i j : K} (hi : IntK i) (hj : IntK j) (le : i ≤ j) : f j = f i := by
  have telescope := gridBoxZ_telescope hi hj le (lift.mono (subset_univ _))
  rw [show (fun x => f (x+1) - f x) = fun _ => 0 from
    funext fun x => sub_eq_zero.mpr (period x), integralZ_zero] at telescope
  exact sub_eq_zero.mp telescope.symm

/-- One (additive) period propagates to arbitrary integer multiples
by liftability alone. -/
theorem int_period (lift : Lifts f) {t a : K}
    (period : ∀ s, f (s+t) = f s + a) (s i : K) (hi : IntK i) :
    f (s+i*t) = f s + i*a := by
  let g (x : K) := f (s+x*t) - x*a
  have lift' : Lifts g :=
    ((LiftsOn.add (.const s) (.mul .id (.const t))).post lift).sub (.mul .id (.const a))
  have per : Function.Periodic g 1 := by
    intro x
    unfold g
    rw [add_mul, one_mul, ← add_assoc, period, add_mul, one_mul, add_sub_add_right_eq_sub]
  have e : g i = g 0 := by
    rcases le_total 0 i with h|h
    · exact unit_period lift' per .zero hi h
    · exact (unit_period lift' per hi .zero h).symm
  simpa only [g, zero_mul, add_zero, sub_zero, sub_eq_iff_eq_add] using e

theorem primitive_period (lift : Lifts f) {t : K}
    (period : Function.Periodic f t) (s i : K) (hi : IntK i) :
    integralZ (boxZ 0 (s+i*t)) f = integralZ (boxZ 0 s) f + i * integralZ (boxZ 0 t) f := by
  apply int_period (lifts_primitive lift 0) _ s i hi
  intro x
  have e := boxZ_translate (a := 0) (b := x) (t := t) (lift.mono (subset_univ _))
  rw [show (fun y => f (y+t)) = f from funext period, zero_add] at e
  rw [e, add_comm _ (integralZ _ _), boxZ_add_k (lift.mono (subset_univ _))]

theorem primitive_odd (lift : Lifts f) (even : Function.Even f) :
    Function.Odd (fun s => integralZ (boxZ 0 s) f) := by
  have e (s : K) : integralZ (boxZ 0 s) f =
      s * integralZ unitZ (fun x => f (s * x)) := by
    have c (x : K) : Cart.boxMap 0 s x = s * x := by
      change 0 + (s - 0) * x = _
      rw [sub_zero, zero_add]
    rw [boxZ_eq_unitZ (lift.mono (subset_univ _)), Cart.content_k, sub_zero]
    simp only [smul_eq_mul, c]
  intro s
  simp only [e, neg_mul, even _]

end

theorem ShadowJet.models (hf : ShadowJet 6 f F) : ModelsSix f F :=
  fun j hj _ _ => hf.iter j hj

theorem ModelsSix.jet {w : ℝ} (m : ModelsSix f F) (hf : Reg f w) (hF : Model.Reg F) :
    ShadowJet 6 f F :=
  ⟨fun s => ⟨w, hf.hol s⟩, hF.smooth, fun j hj => m j hj _ _⟩

theorem ModelsSix.limited (m : ModelsSix f F) (wrap : Wraps f) : LimitedSix f where
  value := wrap.ind_limited (P := Limited) (fun _ ⟨_, h⟩ => (m.value h).limited)
  dif := wrap.dif.ind_limited (P := Limited) (fun _ ⟨_, h⟩ => (m.dif h).limited)
  iter j hj := (wrap.iter j).ind_limited (P := Limited)
    (fun _ ⟨_, h⟩ => (m j hj _ _ h).limited)

theorem ModelsSix.appreciable (m : ModelsSix f F) (wrap : Wraps f)
    (pos : ∀ t, 0 < F t) (s : K) : Appreciable (f s) :=
  wrap.ind_limited (P := Appreciable)
    (fun _ ⟨_, h⟩ => ⟨_, m.value h, (pos _).ne'⟩) s

theorem ModelsSix.limited_shift (m : ModelsSix f F) {c : K} (hc : Limited c)
    (quasi : ∀ s i, IntK i → f (s + i * (2 * K.pi)) = f s + i * (c * (2 * K.pi)))
    (s : K) : Limited (f s - c * s) := by
  have wrap : Wraps (fun t => f t - c * t) := by
    intro t i hi
    dsimp only
    rw [quasi t i hi]
    ring
  refine wrap.ind_limited (P := Limited) ?_ s
  rintro t ⟨_, h⟩
  exact (m.value h).limited.sub (hc.mul h.limited)

/-! ## Inverse clocks -/

structure Rising (f : K → K) (w : ℝ) : Prop where
  uniform : UniformZ w f
  odd : Function.Odd f
  quasi (s i : K) : IntK i → f (s + i * (2 * K.pi)) = f s + i * (2 * K.pi)
  pos (s : K) : 0 < difZ f s 1
  appreciable (s : K) : Appreciable (difZ f s 1)

namespace Rising

variable {w : ℝ}

open Function

theorem hol (h : Rising f w) (s : K) : HolAt f s := ⟨w, h.uniform.hol s⟩

variable [IntegrationTheory]

theorem surj (h : Rising f w) : Surjective f := by
  intro s
  let t := 2 * K.pi
  have e (i : K) (hi : IntK i) : f (i*t) = i*t := by
    simpa only [h.odd.map_zero, zero_add] using h.quasi 0 i hi
  obtain ⟨i, hi, lo, top⟩ := IntK.exists_floor (s / t)
  have between : s ∈ uIcc (f (i*t)) (f ((i+1)*t)) := by
    rw [e _ hi, e _ (hi.add .one)]
    exact Icc_subset_uIcc ⟨(le_div_iff₀ two_kpi_pos).mp lo, (div_le_iff₀ two_kpi_pos).mp top.le⟩
  obtain ⟨x, _, eq⟩ := intermediate_valueZ (h.uniform.lifts.mono (subset_univ _)) between
  exact ⟨x, eq⟩

theorem right (h : Rising f w) (s : K) : f (invFun f s) = s :=
  rightInverse_invFun h.surj s

variable [ArcTheory]

theorem increment (h : Rising f w) (s t : K) :
    ∃ c : K, Appreciable c ∧ 0 < c ∧ f s - f t = c * (s - t) :=
  let ⟨x, _, e⟩ := mean_value h.uniform.lifts (fun x => (h.hol x).hasDifZ 1) t s
  ⟨_, h.appreciable x, h.pos x, e⟩

theorem strictMono (h : Rising f w) : StrictMono f := by
  intro s t lt
  obtain ⟨_, _, pos, e⟩ := h.increment t s
  exact sub_pos.mp (e.symm ▸ mul_pos pos (sub_pos.mpr lt))

theorem secant (h : Rising f w) (s t : K) (ne : s ≠ t) :
    Appreciable ((f s - f t) / (s - t)) := by
  obtain ⟨_, hc, _, e⟩ := h.increment s t
  rwa [e, mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]

theorem bijective (h : Rising f w) : Bijective f := ⟨h.strictMono.injective, h.surj⟩

theorem left (h : Rising f w) (s : K) : invFun f (f s) = s :=
  h.bijective.injective (h.right _)

theorem inv_odd (h : Rising f w) : Function.Odd (invFun f) := by
  intro s
  apply h.bijective.injective
  rw [h.right, h.odd _, h.right]

theorem inv_quasi (h : Rising f w) (s i : K) (hi : IntK i) :
    invFun f (s + i * (2 * K.pi)) = invFun f s + i * (2 * K.pi) := by
  apply h.bijective.injective
  rw [h.right, h.quasi _ _ hi, h.right]

theorem price_iff (h : Rising f w) {s t : K} {p : ℝ} :
    Price p (f s - f t) ↔ Price p (s - t) := by
  obtain ⟨_, hc, _, e⟩ := h.increment s t
  rw [e]
  constructor
  · intro hp
    simpa only [inv_mul_cancel_left₀ hc.ne, zero_add] using hc.inv.price.mul hp
  · intro hp
    simpa only [zero_add] using hc.price.mul hp

theorem inv_lifts (h : Rising f w) : Lifts (invFun f) := by
  have l₁ : LiftsOn (fun t : K × K => t.1) (univ ×ˢ univ) := .fst .id
  have l₂ : LiftsOn (fun t : K × K => f t.2) (univ ×ˢ univ) :=
    LiftsOn.id.snd.post h.uniform.lifts
  apply liftsOn_iff_graph.mpr
  constructor
  · refine (DetectOn.lt l₂ l₁).congr (fun t _ => ?_)
    simpa only [h.right] using (h.strictMono.lt_iff_lt (a := t.2) (b := invFun f t.1))
  · refine (DetectOn.lt l₁ l₂).congr (fun t _ => ?_)
    simpa only [h.right] using (h.strictMono.lt_iff_lt (a := invFun f t.1) (b := t.2))

theorem inv_uniform (h : Rising f w) : UniformZ w (invFun f) := by
  refine ⟨h.inv_lifts, ?_⟩
  intro s y arc inside
  refine arc_implicit w w (fun t z => f z - y t) (.const (invFun f (y 0)))
    mem_disc_self (fun t _ => sub_eq_zero.mpr (h.right _)) ?_ ?_ ?_
  · exact fun z az hz => (h.uniform.hol _ az (fun {_} ht => hz _ ht)).sub arc
  · intro t ht z hz
    have p : Price w (f z - y 0) := by
      simpa only [h.right] using h.price_iff.mpr (mem_disc.mp hz).price
    have q : y t ∈ disc w (y 0) := by
      rw [disc_eq (inside zero_mem_delta)]
      exact inside ht
    simpa only [sub_sub_sub_cancel_right] using p.sub (mem_disc.mp q).price
  · intro t _ z _ _ _ hp
    exact h.price_iff.mp (by rw [h.right]; exact hp.sub_symm)

theorem inv_hol (h : Rising f w) (s : K) : HolAt (invFun f) s :=
  ⟨w, h.inv_uniform.hol s⟩

theorem inv_dif (h : Rising f w) (s : K) : difZ (invFun f) s 1 = (difZ f (invFun f s) 1)⁻¹ := by
  have e := (h.hol _).difZ_comp (h.inv_hol s) 1
  rw [show (fun x => f (invFun f x)) = (fun x => x) from funext h.right,
    difZ_id, (h.hol _).difZ_eq_smul, smul_eq_mul] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem inv_shadow (h : Rising f w) (hf : ShadowJet n f F)
    {s : K} {t : ℝ} (hs : Shadows s (F t)) :
    Shadows (invFun f s) t := by
  obtain ⟨c, hc, _, e⟩ := h.increment (invFun f s) (K.real t)
  obtain ⟨_, hci, _⟩ := hc.inv
  have e' := hci.mul (hs.sub (hf.value (.real t)))
  rw [h.right] at e
  rw [e, inv_mul_cancel_left₀ hc.ne, sub_self, mul_zero] at e'
  simpa only [sub_add_cancel, zero_add] using e'.add (.real t)

theorem inv_jet (h : Rising f w) (hf : ShadowJet n f F)
    (smooth : ContDiff ℝ n G) (rightInv : ∀ x, F (G x) = x)
    (der : ∀ x, deriv G x = (deriv F (G x))⁻¹) (nz : ∀ x, deriv F x ≠ 0) :
    ShadowJet n (invFun f) G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine .of_dif h.inv_hol smooth
      (fun hs => h.inv_shadow hf (by rw [rightInv]; exact hs)) ?_
    rintro m rfl
    have lt := Nat.lt_succ_self m
    have prev := ih m lt hf.lower (smooth.of_le (by exact_mod_cast lt.le))
    exact ((hf.dif.inv (fun _ => (h.pos _).ne') nz).comp prev).congr
      (fun s => (h.inv_dif s).symm) (fun x => (der x).symm)

end Rising

/-! ## A Fourier test of nonconstancy -/

section
omit [Zoom]

local notation "τ" => 2 * Real.pi

open intervalIntegral

private theorem coeff_vanish {u : AddCircle (τ) → ℂ} [Fact (0 < τ)]
    (lift : ∀ x : ℝ, u x = F x) (cont : Continuous F) (odd : Function.Odd F)
    (per : Function.Periodic F (τ))
    (vanish : ∀ k : ℤ, ∫ x in (0:ℝ)..(τ), F x * Real.sin (k * x) = 0)
    (j : ℤ) : fourierCoeff u j = 0 := by
  let k := -j
  let a (x : ℝ) := F x * Real.cos (k * x)
  let b (x : ℝ) := F x * Real.sin (k * x)
  have za : ∫ x in (0:ℝ)..(τ), a x = 0 := by
    rw [← neg_eq_self, ← integral_neg]
    have e (x : ℝ) : -a x = a (τ - x) := by
      unfold a
      rw [mul_sub, Real.cos_int_mul_two_pi_sub, sub_eq_add_neg, add_comm (τ),
        per, odd _, neg_mul]
    simp only [e, integral_comp_sub_left, sub_self, sub_zero]
  have zb : ∫ x in (0:ℝ)..(τ), b x = 0 := vanish k
  have rewrite_integrand (x : ℝ) :
      fourier k (x : AddCircle (τ)) • u x = a x + b x * Complex.I := by
    have phase : (2:ℂ) * Real.pi * Complex.I * k * x / (↑(τ):ℂ) =
        ((k * x : ℝ) : ℂ) * Complex.I := by
      have ne : (↑(τ):ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [div_eq_iff ne]
      push_cast
      ring
    unfold a b
    rw [smul_eq_mul, fourier_coe_apply, phase, lift, Complex.exp_ofReal_mul_I,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have angle : Continuous (fun x : ℝ => k * x) := continuous_const.mul continuous_id'
  have ca : Continuous (fun x => (a x : ℂ)) :=
    Complex.continuous_ofReal.comp (cont.mul (Real.continuous_cos.comp angle))
  have cb : Continuous (fun x => (b x : ℂ)) :=
    Complex.continuous_ofReal.comp (cont.mul (Real.continuous_sin.comp angle))
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [show -j = k from rfl, rewrite_integrand]
  have cb' : Continuous (fun x => (b x : ℂ) * Complex.I) := cb.mul continuous_const
  rw [integral_add (ca.intervalIntegrable _ _)
    (cb'.intervalIntegrable _ _), integral_mul_const,
    integral_ofReal, integral_ofReal, za, zb, Complex.ofReal_zero,
    zero_mul, zero_add, smul_zero]

private theorem zero_of_vanish (cont : Continuous F) (odd : Function.Odd F)
    (per : Function.Periodic F (τ))
    (vanish : ∀ k : ℕ, ∫ x in (0:ℝ)..(τ), F x * Real.sin (k * x) = 0)
    (s : ℝ) : F s = 0 := by
  have vanish' (k : ℤ) : ∫ x in (0:ℝ)..(τ), F x * Real.sin (k * x) = 0 := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simp only [Int.cast_natCast, vanish]
    · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, mul_neg, integral_neg,
        vanish, neg_zero]
  have c : Continuous (per.lift : AddCircle (τ) → ℝ) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr cont
  let u : C(AddCircle (τ), ℂ) := ⟨_, Complex.continuous_ofReal.comp c⟩
  let : Fact (0 < τ) := ⟨Real.two_pi_pos⟩
  have hc : fourierCoeff u = fun _ => 0 :=
    funext (coeff_vanish (fun _ => rfl) cont odd per vanish')
  have sm : Summable (fourierCoeff u) := by rw [hc]; exact summable_zero
  have sum := has_pointwise_sum_fourier_series_of_summable sm s
  simp only [hc, zero_smul] at sum
  exact Complex.ofReal_eq_zero.mp (sum.unique hasSum_zero)

private theorem sine_pivot
    (per : Function.Periodic F (τ)) (even : Function.Even F) (smooth : ContDiff ℝ 6 F)
    (varies : ∃ s t, F s ≠ F t) :
    ∃ k : ℕ, 0 < k ∧ ∫ x in (0:ℝ)..(τ), deriv F x * Real.sin (k * x) ≠ 0 := by
  by_contra! bad
  obtain ⟨s, t, ne⟩ := varies
  have per' : Function.Periodic (deriv F) (τ) := by
    intro x
    rw [← deriv_comp_add_const, show (fun y => F (y + (τ))) = F from funext per]
  have odd : Function.Odd (deriv F) := by
    intro x
    rw [← neg_inj, ← deriv_comp_neg, show (fun y => F (-y)) = F from funext even, neg_neg]
  have c := smooth.continuous_deriv (by decide)
  apply ne
  exact is_const_of_deriv_eq_zero (smooth.differentiable (by decide))
    (zero_of_vanish c odd per' (by
      rintro (_|k)
      · simp
      · exact bad _ (Nat.succ_pos _))) s t

end

theorem transfer_pivot [IntegrationTheory]
    (m : ModelsSix f F) (per : Function.Periodic F (2 * Real.pi))
    (even : Function.Even F) (smooth : ContDiff ℝ 6 F) (varies : ∃ s t, F s ≠ F t)
    (lift : Lifts (fun s => difZ f s 1)) :
    ∃ k : ℕ, 0 < k ∧ Appreciable (integralZ (boxZ 0 (2 * K.pi))
      (fun s => difZ f s 1 * K.sin (k * s))) := by
  obtain ⟨k, hk, hw⟩ := sine_pivot per even smooth varies
  have ct : Continuous (fun t => deriv F t * Real.sin (k * t)) :=
    (smooth.continuous_deriv (by decide)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id'))
  refine ⟨k, hk, _, ?_, hw⟩
  exact shadow_box (lift.mul ((LiftsOn.const _).mul .id).sin) ct
    (fun h => (m.dif h).mul (((Shadows.natCast _).mul h).sin)) .zero shadows_two_pi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Plane
