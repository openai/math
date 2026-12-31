module

public import OAI.Analysis.AsymptoticField.Flow.FlowDerivativeBounds
public import OAI.Analysis.AsymptoticField.StandardScale.Param
public import OAI.Analysis.AsymptoticField.StandardScale.Elem
public import OAI.Analysis.AsymptoticField.Flow.Regularity
public import OAI.Analysis.AsymptoticField.Flow.Param
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Comparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# ODE stability from bounded linearization

Quantitative estimates in ordinary units. Exponential growth with limited
rate is allowed on intervals as long as log N. On shorter intervals
we also propagate jets; on limited sites we can construct the Av flow
even for fields only locally defined in that sense (using a clamp).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
open Function
open scoped Topology FastNormed FastCol FastAv

section Long
variable {a b L B : 𝓡} {y y' : 𝓡 → X}

/-! ## Grönwall estimates -/

theorem cmag_le_of_barrier {I : Set 𝓡} (hi : I.OrdConnected) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) (hy : NearlyInternalOn y I)
    (hd : ∀ t ∈ I, HasDerivWithinAt y (y' t) I t)
    {g : 𝓡 → 𝓡} (hg : NearlyInternalOn g I)
    (h : ∀ t ∈ I, ∃ d, HasDerivWithinAt g d I t ∧ cmag (y' t) ≤ d)
    (h0 : cmag (y a) ≤ g a) : cmag (y b) ≤ g b := by
  obtain ⟨l, he, hl⟩ := exists_cmag_dual (y b)
  have := av_finite X
  have hm := ((hy.clm l).sub hg).antitoneOn_of_deriv_nonpos hi (by
    intro t ht
    have hn := mem_interior_iff_mem_nhds.mp ht
    obtain ⟨d, hg', hd'⟩ := h t (interior_subset ht)
    exact ⟨_, (l.hasFDerivAt.comp_hasDerivAt t
        ((hd t (interior_subset ht)).hasDerivAt hn)).sub (hg'.hasDerivAt hn),
      sub_nonpos.mpr ((le_abs_self _).trans ((hl _).trans hd'))⟩)
  rw [← he, ← sub_nonpos]
  exact (hm ha hb hab).trans (sub_nonpos.mpr ((le_abs_self _).trans ((hl _).trans h0)))

private theorem gronwall_right (hab : a ≤ b) (hy : NearlyInternalOn y (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    {r f : 𝓡 → 𝓡} (hr : NearlyInternalOn r (Icc a b)) (hf : NearlyInternalOn f (Icc a b))
    (hr0 : ∀ t ∈ Icc a b, 0 ≤ r t) (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (he : ExpOK (intervalIntegral a b r))
    (h : ∀ t ∈ Icc a b, cmag (y' t) ≤ r t * cmag (y t) + f t) :
    cmag (y b) ≤ cexp (intervalIntegral a b r) * (cmag (y a) + intervalIntegral a b f) := by
  have hi := ordConnected_Icc (a := a) (b := b)
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  -- First a scalar envelope g(t)+∫ₐᵇf; then bound that by exponential comparison.
  let q t := r t * cmag (y t)
  let g t := cmag (y a) + intervalIntegral a t q
  have hq : NearlyInternalOn q (Icc a b) := hr.mul (ni_cmag.after hy)
  have hg : NearlyInternalOn g (Icc a b) :=
    (NearlyInternalOn.const _).add (hq.intervalIntegral_right hi ha)
  have dg t (ht : t ∈ Icc a b) : HasDerivWithinAt g (q t) (Icc a b) t :=
    (hasDerivWithinAt_intervalIntegral hi hq ha ht).const_add _
  have hw t (ht : t ∈ Icc a b) : cmag (y t) ≤ g t + intervalIntegral a b f :=
    (cmag_le_of_barrier hi ha ht ht.1 hy hd (hg.add (hf.intervalIntegral_right hi ha))
      (fun s hs => ⟨_, (dg s hs).add (hasDerivWithinAt_intervalIntegral hi hf ha hs), h s hs⟩)
      (by simp [g])).trans (add_le_add_right (hf.intervalIntegral_segment hf0 le_rfl ht.1 ht.2) _)
  refine (hw _ hb).trans ?_
  simpa [g] using (hg.add (NearlyInternalOn.const (intervalIntegral a b f))).exp_compare hab
    (hr.intervalIntegral_right hi ha)
    (fun _ ht => he.mono (sub_le_self _ (intervalIntegral_nonneg ht.1
      (hr.mono (hi.out ha ht)) (fun _ hu => hr0 _ (hi.out ha ht hu)))))
    (fun t ht => by
      have hn := Icc_mem_nhds ht.1 ht.2
      have ht' := Ioo_subset_Icc_self ht
      exact ⟨_, _, ((dg t ht').hasDerivAt hn).add_const _,
        (hasDerivWithinAt_intervalIntegral hi hr ha ht').hasDerivAt hn,
        mul_le_mul_of_nonneg_left (hw t ht') (hr0 t ht')⟩)

/-- Keeping track of the integrated cost, not just worst-case rate.
The exponential needs to be defined only at the total cost (hence also below it). -/
theorem gronwall_cmag_integral (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (y' t) (uIcc a b) t)
    {r f : 𝓡 → 𝓡} (hr : NearlyInternalOn r (uIcc a b)) (hf : NearlyInternalOn f (uIcc a b))
    (hr0 : ∀ t ∈ uIcc a b, 0 ≤ r t) (hf0 : ∀ t ∈ uIcc a b, 0 ≤ f t)
    (he : ExpOK |intervalIntegral a b r|)
    (h : ∀ t ∈ uIcc a b, cmag (y' t) ≤ r t * cmag (y t) + f t) :
    cmag (y b) ≤ cexp |intervalIntegral a b r| * (cmag (y a) + |intervalIntegral a b f|) := by
  let τ (t : 𝓡) := a + t*(b-a)
  have hm : MapsTo τ (Icc 0 1) (uIcc a b) := by
    rw [av_uIcc_image, uIcc_of_le zero_le_one]
    exact fun _ ht => ⟨_, ht, rfl⟩
  have nτ : NearlyInternalOn τ (Icc 0 1) := by unfold τ; fun_prop
  have hτ t : HasDerivAt τ (b-a) t := dc_affine ..
  have pay {g : 𝓡 → 𝓡} (ng : NearlyInternalOn g (uIcc a b)) (hg : ∀ t ∈ uIcc a b, 0 ≤ g t) :
      intervalIntegral 0 1 (fun t => |b-a| * g (τ t)) = |intervalIntegral a b g| := by
    have eq : (b-a) * intervalIntegral 0 1 (fun t => g (τ t)) = intervalIntegral a b g := by
      simpa using intervalIntegral_affine (c := a) (d := b-a) (a := 0) (b := 1) (f := g) (by simpa)
    have n : NearlyInternalOn (fun t => g (τ t)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact ng.comp nτ hm
    have pos := intervalIntegral_nonneg zero_le_one (ng.comp nτ hm) (fun t ht => hg _ (hm ht))
    change intervalIntegral 0 1 (fun t => |b-a| • g (τ t)) = _
    rw [intervalIntegral_smul n, ← eq, abs_mul]
    rw [abs_of_nonneg pos]; rfl
  have main := gronwall_right zero_le_one (hy.comp nτ hm)
    (y' := fun t => (b-a) • y' (τ t))
    (fun t ht => (hd _ (hm ht)).scomp _ (hτ t).hasDerivWithinAt hm)
    ((NearlyInternalOn.const |b-a|).mul (hr.comp nτ hm))
      ((NearlyInternalOn.const |b-a|).mul (hf.comp nτ hm))
    (fun t ht => mul_nonneg (abs_nonneg _) (hr0 _ (hm ht)))
    (fun t ht => mul_nonneg (abs_nonneg _) (hf0 _ (hm ht)))
    ((pay hr hr0).symm ▸ he)
    (fun t ht => by
      rw [cmag_smul, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h _ (hm ht)) (abs_nonneg _))
  rw [show τ 0 = a by simp [τ], show τ 1 = b by simp [τ]] at main
  rwa [pay hr hr0, pay hf hf0] at main

theorem gronwall_cmag (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (y' t) (uIcc a b) t)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (he : ExpOK (|b-a| * L))
    (h : ∀ t ∈ uIcc a b, cmag (y' t) ≤ L * cmag (y t) + B) :
    cmag (y b) ≤ cexp (|b-a| * L) * (cmag (y a) + |b-a| * B) := by
  simpa [abs_mul, abs_of_nonneg hL, abs_of_nonneg hB] using
    gronwall_cmag_integral hy hd (.const L) (.const B)
      (fun _ _ => hL) (fun _ _ => hB) (by simpa [abs_mul, abs_of_nonneg hL]) h

theorem gronwall_cmag_length (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (y' t) (uIcc a b) t)
    {r} (hr : |b-a| ≤ r)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (he : ExpOK (r * L))
    (h : ∀ t ∈ uIcc a b, cmag (y' t) ≤ L * cmag (y t) + B) :
    cmag (y b) ≤ cexp (r * L) * (cmag (y a) + r * B) := by
  have h1 := mul_le_mul_of_nonneg_right hr hL
  exact (gronwall_cmag hy hd hL hB (he.mono h1) h).trans
    (mul_le_mul (cexp_le_cexp he h1) (add_le_add_right (mul_le_mul_of_nonneg_right hr hB) _)
      (add_nonneg (cmag_nonneg _) (mul_nonneg (abs_nonneg _) hB)) (cexp_nonneg _))

/-! ## Logarithmic-time stability -/

theorem exp_ok_length {r} (hr : r ≼ₐ clogN) (hL : Limited L) : ExpOK (|r| * L) :=
  exp_ok_of_arch (by
    have hr' : VScale.arch.le |r| clogN := VScale.abs_left.mpr hr
    simpa only [mul_one] using hr'.mul (limited_real.mp hL))

theorem linStable_log (A : 𝓡 → X →L[𝓡] X)
    (hlen : b-a ≼ₐ clogN)
    (hi : NearlyInternalOn (fun p : 𝓡 × X => A p.1 p.2) (uIcc a b ×ˢ univ))
    (ha : ∀ t ∈ uIcc a b, ∀ d, Limited d → Limited (A t d)) :
    ∃ M, LinStable (fun t d => A t d) a b M := by
  obtain ⟨C, hC, h⟩ := KSet.fixed_bound_linear kSet_uIcc hi ha
  refine ⟨‖cexp (|b-a| * fixed C)‖, norm_nonneg _, hi, fun t _ => ⟨A t, rfl⟩,
    fun s hs t ht z hz => ?_⟩
  have hsub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
  have hh := norm_mono (cmag_nonneg _) (gronwall_cmag_length hz.ni hz.deriv
    (abs_sub_le_of_uIcc_subset_uIcc hsub) (fixed_pos_iff.mpr hC).le le_rfl
    (exp_ok_length hlen (limited_fixed C)) (fun _ hu => by rw [add_zero]; exact h _ (hsub hu) _))
  rwa [mul_zero, add_zero, norm_mul, norm_cmag, norm_cmag] at hh

variable {v : 𝓡 → X → X} {x : X}

theorem ni_clin_av (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ))
    (hy : NearlyInternalOn y (uIcc a b)) :
    NearlyInternalOn (uncurry (clin v y)) (uIcc a b ×ˢ univ) := by
  have := av_finite X
  exact (RegOn.toNIDiff hv isOpen_univ).clin_ni hy

theorem CTraj.stable_log (hy : CTraj v y (uIcc a b)) (hi : y a = x)
    (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ))
    (hd : ∀ t ∈ uIcc a b, ∀ d, Limited d → Limited (fderiv 𝓡 (v t) (y t) d))
    (hlen : b-a ≼ₐ clogN) :
    StableFlow v a b x :=
  ⟨y, hy, hi, linStable_log (fun t => fderiv 𝓡 (v t) (y t)) hlen (ni_clin_av hv hy.ni) hd⟩

/-- Smooth complete two-way flow on a domain. -/
structure CFlowOn (v : 𝓡 → X → X) (I : Set 𝓡) (U : Set X) : Prop where
  ord : I.OrdConnected
  good : ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → ∀ ⦃x⦄, x ∈ U → GoodFlow v a b x
  maps : ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → MapsTo (cflow v a b) U U
  reg : RegularOn (fun q => cflow v q.1 q.2.1 q.2.2) (I ×ˢ I ×ˢ U)

namespace CFlowOn
variable {I : Set 𝓡} {U : Set X} {s t : 𝓡}

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
theorem traj (h : CFlowOn v I U) (ha : a ∈ I) (hx : x ∈ U) :
    CTraj v (fun s => cflow v a s x) I := by
  have hr := h.reg.comp (S := I) (f := fun s => (a, s, x)) (by fun_prop) fun _ hs => ⟨ha, hs, hx⟩
  by_cases he : ∃ t ∈ I, a ≠ t
  · refine ⟨hr.ni, fun s hs => ?_⟩
    obtain ⟨t, ht, hne, hst⟩ : ∃ t ∈ I, a ≠ t ∧ s ∈ uIcc a t := by
      rcases eq_or_ne a s with rfl | hn
      · obtain ⟨_, ht, hn⟩ := he
        exact ⟨_, ht, hn, left_mem_uIcc⟩
      · exact ⟨s, hs, hn, right_mem_uIcc⟩
    have hd := (hr.diff s hs).hasDerivWithinAt
    rw [← (col_uniqueDiffOn_uIcc hne s hst).eq_deriv _
      (hd.mono (h.ord.uIcc_subset ha ht)) ((h.good ha ht hx).traj.deriv s hst)]
    exact hd
  · refine (h.good ha ha hx).traj.mono fun s hs => ?_
    have : a = s := by_contra fun hn => he ⟨s, hs, hn⟩
    exact this ▸ left_mem_uIcc

theorem comp (h : CFlowOn v I U) (ha : a ∈ I) (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    cflow v s t (cflow v a s x) = cflow v a t x :=
  ((h.good hs ht (h.maps ha hs hx)).eq ((h.traj ha hx).mono (h.ord.uIcc_subset hs ht))
    rfl right_mem_uIcc).symm

end CFlowOn

/-- Complete flow on an interval of at most logarithmic length. -/
theorem cflowOn_log
    {I : Set 𝓡} (hi : I.OrdConnected)
    (hlen : ∀ a ∈ I, ∀ b ∈ I, b-a ≼ₐ clogN)
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (hd : ∀ t ∈ I, ∀ z d, Limited d → Limited (fderiv 𝓡 (v t) z d))
    (hg : ∃ L B : 𝓡, Limited L ∧ 0 ≤ L ∧ 0 ≤ B ∧
      ∀ t ∈ I, ∀ z, cmag (v t z) ≤ L * cmag z + B) :
    CFlowOn v I univ := by
  have := av_finite X
  obtain ⟨L, B, hl, hL, hB, h⟩ := hg
  have hs a (ha : a ∈ I) b (hb : b ∈ I) (x) : StableFlow v a b x := by
    have sub := hi.uIcc_subset ha hb
    have hr := hv.mono (prod_mono sub Subset.rfl)
    have len := hlen a ha b hb
    -- Continuation, with the Grönwall bound on partial trajectories.
    have he : ∃ y, CTraj v y (uIcc a b) ∧ y a = x := by
      refine NearlyInternalOn.exists_traj_of_bound hr.ni
        (B := ‖cexp (|b-a| * L) * (cmag x + |b-a| * B)‖)
        (fun t ht y hy hi => ?_)
      rw [← hi, ← norm_cmag (y t)]
      have hs := uIcc_subset_uIcc_left ht
      exact norm_mono (cmag_nonneg _) (gronwall_cmag_length hy.ni hy.deriv
        (abs_sub_le_of_uIcc_subset_uIcc hs) hL hB (exp_ok_length len hl)
        fun _ hu => h _ (sub (hs hu)) _)
    obtain ⟨_, hy, hx⟩ := he
    exact CTraj.stable_log hy hx hr (fun _ ht => hd _ (sub ht) _) len
  exact ⟨hi, fun a ha b hb x _ => (hs a ha b hb x).good
    (hv.mono (prod_mono (hi.uIcc_subset ha hb) Subset.rfl)),
    fun _ _ _ _ _ _ => trivial, RegOn.cflow_of_stable hv hi hs⟩

/-! ## Limited intervals: also propagate jets at ordinary or log scales -/

variable {w : VScale} {R : 𝓡}

/-- A linearized system preserves Arch or poly-log bounds under bounded forcing.
No NI assumption on the forcing itself. -/
theorem gronwall_vscale
    (hlen : Limited (b-a))
    (hy : NearlyInternalOn y (uIcc a b)) (hy' : NearlyInternalOn y' (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (y' t) (uIcc a b) t)
    (hL : Limited L) (hL' : 0 ≤ L)
    (h0 : w.le (cmag (y a)) R)
    (h : ∀ t ∈ uIcc a b, ∃ z ∈ w.ball R, cmag (y' t - z) ≤ L * cmag (y t)) :
    ∀ t ∈ uIcc a b, w.le (cmag (y t)) R := by
  -- Report a single price for all times by taking the worst deficit.
  obtain ⟨s, hs, hmax⟩ := kSet_uIcc.exists_isMaxOn ⟨a, left_mem_uIcc⟩
    ((ni_cmag.after hy').sub ((NearlyInternalOn.const L).mul (ni_cmag.after hy)))
  obtain ⟨z, hz, hz'⟩ := h s hs
  have hb t (ht : t ∈ uIcc a b) : cmag (y' t) ≤ L * cmag (y t) + cmag z := by
    rw [add_comm, ← sub_le_iff_le_add]
    refine (hmax ht).trans (sub_le_iff_le_add.mpr ?_)
    rw [add_comm, ← sub_add_cancel (y' s) z]
    exact (cmag_add_le ..).trans (add_le_add_left hz' _)
  intro t ht
  have he := hlen.abs.mul hL
  have hs := uIcc_subset_uIcc_left ht
  have hg := gronwall_cmag_length (hy.mono hs) (fun _ hu => (hd _ (hs hu)).mono hs)
    (abs_sub_le_of_uIcc_subset_uIcc hs) hL' (cmag_nonneg z) he.exp_ok
    (fun _ hu => hb _ (hs hu))
  have mul {c d} (hc : Limited c) (hd : w.le d R) : w.le (c*d) R := by
    simpa only [one_mul] using (w.of_arch (limited_real.mp hc)).mul hd
  exact (w.of_le (cmag_nonneg _) hg).trans (mul he.cexp (h0.add (mul hlen.abs hz)))

/-- Higher-jet propagation for a parameterized family.
Only along the trajectory do we need bounds. -/
theorem traj_vjet {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀]
    {S D : Set P} {p : P} {y : 𝓡 → P → X} {v : 𝓡 → P → X → X}
    (hs : IsOpen S) (hp : p ∈ S)
    (hlen : Limited (b-a))
    (hy : RegularOn (uncurry y) (uIcc a b ×ˢ S))
    (hd : ∀ q ∈ S, ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun s => y s q) (v t q (y t q)) (uIcc a b) t)
    (hi : PositiveOrderJetBound D (y a) p (w.ball R))
    (hd0 : 0 ∈ D)
    (hv : ∀ t ∈ uIcc a b, PositiveOrderJetBound (D ×ˢ w.ball R) (uncurry (v t)) (p, y t p) (w.ball R))
    (hr : RegularOn (fun q => v q.1 p q.2) (uIcc a b ×ˢ univ))
    (hb : ∀ t ∈ uIcc a b, ∀ d, Limited d → Limited (fderiv 𝓡 (v t p) (y t p) d)) :
    ∀ t ∈ uIcc a b, PositiveOrderJetBound D (y t) p (w.ball R) := by
  refine traj_jetNorm hs hp hy hd (fun t ht => (hv t ht).reg) hi hd0
    (A := w.ball R) (w.czero _) w.add_ball ?_ ?_ ?_
  · intro t ht d h
    exact (hv t ht).maps [(d, 0)] (List.forall_mem_singleton.mpr ⟨h, w.czero _⟩) (by simp)
  · exact fun t ht ds hs hn => (hv t ht).maps ds hs (by rintro rfl; cases hn)
  · obtain ⟨L, hL, hb⟩ := KSet.fixed_bound_linear kSet_uIcc
      (L := fun t => fderiv 𝓡 (v t p) (y t p))
      (ni_clin_av (v := fun t => v t p) hr
        (hy.ni.comp (f := fun t => (t, p)) (by fun_prop) fun _ ht => ⟨ht, hp⟩)) hb
    exact fun _ _ hz hz' hd hi h =>
      gronwall_vscale hlen hz hz' hd (limited_fixed L) (fixed_pos_iff.mpr hL).le hi
        (fun t ht => ⟨_, h t ht, by rw [sub_sub_cancel]; exact hb t ht _⟩)

theorem CFlowOn.spatial_vjet {I : Set 𝓡}
    (hf : CFlowOn v I univ) (ha : a ∈ I) (hb : b ∈ I)
    (hlen : Limited (b-a))
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (hd : ∀ t ∈ uIcc a b, ∀ d, Limited d → Limited (fderiv 𝓡 (v t) (cflow v a t x) d))
    (hj : ∀ t ∈ uIcc a b, PositiveOrderJetBound (w.ball R) (v t) (cflow v a t x) (w.ball R)) :
    PositiveOrderJetBound (w.ball R) (cflow v a b) x (w.ball R) := by
  have hs := hf.ord.uIcc_subset ha hb
  have hg y := (hf.good ha hb (mem_univ y)).traj
  refine traj_vjet (y := cflow v a) (v := fun t _ => v t)
    isOpen_univ trivial hlen
    (hf.reg.comp (f := fun p => (a, p)) (by fun_prop) (fun _ hp => ⟨ha, hs hp.1, hp.2⟩))
    (fun y _ => (hg y).deriv) ?_ (w.czero _) ?_
    (hv.mono (prod_mono hs Subset.rfl)) hd b right_mem_uIcc
  · rw [show cflow v a a = fun q => q by funext; exact cflow_self]
    exact .id (w.czero _) Subset.rfl
  · exact fun t ht => (hj t ht).comp (f := Prod.snd)
      (positiveOrderJetBound_snd (w.czero _) fun _ h => h.2) w.add_ball

omit [FiniteDimensional ℝ X₀] in
theorem CFlowOn.limited_displacement {I : Set 𝓡} {U : Set X}
    (hf : CFlowOn v I U) (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ U)
    (hlen : Limited (b-a))
    (hv : ∀ t ∈ uIcc a b, Limited (v t (cflow v a t x))) :
    Limited (cflow v a b x - x) := by
  have hg := (hf.good ha hb hx).traj
  obtain ⟨t, ht, h⟩ := NearlyInternalOn.exists_cmag_sub_le hg.ni hg.deriv
  rw [cflow_self, ← cmag_smul] at h
  exact (hlen.smul (hv t ht)).mono h

/-- Standard bounds on joint jets at the endpoint of a short trajectory. -/
theorem CFlowOn.joint_jetNorm {I : Set 𝓡}
    (hf : CFlowOn v I univ) (hi : IsOpen I) (ha : a ∈ I) (hb : b ∈ I)
    (hlen : Limited (b-a))
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (hav : ∀ t ∈ uIcc a b, AvRegAt (uncurry v) (t, cflow v a t x)) :
    PositiveOrderJetBound {d | Limited d} (fun p => cflow v p.1 p.2.1 p.2.2)
      (a, b, x) {d | Limited d} := by
  -- Put both endpoints among the parameters; reparameterize to fixed times 0 and 1.
  let S : Set (𝓡 × 𝓡 × X) := I ×ˢ I ×ˢ univ
  let p := (a, b, x)
  let l (q : 𝓡 × 𝓡 × X) := q.2.1-q.1
  let τ t q := q.1 + t * l q
  let y t q := cflow v q.1 (τ t q) q.2.2
  let F t q z := l q • v (τ t q) z
  let T : Set 𝓡 := uIcc 0 1
  have hs : IsOpen S := hi.prod (hi.prod isOpen_univ)
  have hp : p ∈ S := ⟨ha, hb, trivial⟩
  have hτ {t} (ht : t ∈ T) q : τ t q ∈ uIcc q.1 q.2.1 := by
    rw [av_uIcc_image]
    exact ⟨t, ht, rfl⟩
  have htI {q} (hq : q ∈ S) : MapsTo (fun t => τ t q) T I :=
    fun _ ht => hf.ord.uIcc_subset hq.1 hq.2.1 (hτ ht q)
  have hy : RegularOn (uncurry y) (T ×ˢ S) :=
    hf.reg.comp (S := T ×ˢ S) (f := fun r => (r.2.1, τ r.1 r.2, r.2.2.2)) (by unfold τ l; fun_prop)
      (fun _ hr => ⟨hr.2.1, htI hr.2 hr.1, trivial⟩)
  have hd q (hq : q ∈ S) t (ht : t ∈ T) :
      HasDerivWithinAt (fun s => y s q) (F t q (y t q)) T t := by
    have ht' : HasDerivAt (fun s => τ s q) (l q) t := dc_affine ..
    exact ((hf.traj hq.1 hq.2.2).deriv _ (htI hq ht)).scomp (h := fun s => τ s q) t
      ht'.hasDerivWithinAt (htI hq)
  have haF t (ht : t ∈ T) : AvRegAt (uncurry (F t)) (p, y t p) := by
    have h1 : AvMapAt Prod.fst (p, y t p) := .fst .id
    have h2 := (h1.snd.fst.sub h1.fst).av hlen
    have h3 := h1.fst.add (AvRegAt.mul (.const (limited_zero.uIcc limited_one ht)) h2).map
    exact h2.smul ((h3.prod (.snd .id)).thenAv (hav _ (hτ ht p)))
  have hF : RegularOn (fun r => F r.1 p r.2) (T ×ˢ univ) :=
    (.smul (.const _) (hv.comp (S := T ×ˢ univ) (f := fun r => (τ r.1 p, r.2))
      (by unfold τ; fun_prop) fun _ hr => ⟨htI hp hr.1, trivial⟩))
  have e0 : y 0 = fun q => q.2.2 := by ext; simp [y, τ]
  have e1 : y 1 = fun q => cflow v q.1 q.2.1 q.2.2 := by ext; simp [y, τ, l]
  rw [← e1]
  refine traj_vjet (w := .arch) (R := 1) hs hp (limited_one.sub limited_zero) hy hd
    ?_ limited_zero ?_ hF ?_ 1 right_mem_uIcc
  · rw [e0]
    exact AvMapAt.id.snd.snd.jetNorm
  · intro t ht
    exact ((haF t ht).vjet.mono_set (fun _ hr => limited_prod.mpr hr)).map
  · intro t ht d hd
    have h1 : AvMapAt (fun z => (p, z)) (y t p) := .prod (.const _) .id
    exact (h1.thenAv (haF t ht)).map.fderiv hd

end Long

/-!
## Short-time trajectories at ordinary scale

For an AvReg velocity field we need only one limited trajectory on an
interval with limited endpoints: then flow is good there, and regular on a
standard neighborhood. In particular linear growth on limited points gives
a complete smooth flow there.

Proof: cut off to a smooth bounded vector field agreeing on an arbitrary
fixed ball. This gives an AvReg complete flow, with global regularity
from logarithmic-time stability. Identify trajectories inside the ball by
a first-exit argument.
-/

variable (X) in
/-- A finite norming family, up to factor 2. -/
private theorem cmag_finite_dual :
    ∃ (D : Finset X) (L : X → X →L[𝓡] 𝓡), (∀ i x, |L i x| ≤ cmag x) ∧
      (∀ x, ∃ i ∈ D, cmag x ≤ L i x + L i x) := by
  choose L hL hb using fun x : X => exists_cmag_dual x
  -- By compactness, finitely many test points suffice on the unit ball at accuracy 1/2.
  have h : ∀ᶠ D : Finset X in atTop, ∀ y : X, cmag y ≤ 1 → ∃ i ∈ D, cmag y ≤ 1/2 + L i y := by
    refine (aCompact_cmag limited_one).uniform fun x _ => ?_
    have he : ∀ᶠ y in aNhd x, cmag (y - x) < (1/2)/2 := by
      simpa only [fixed_div, fixed_one, fixed_ofNat] using! cmag_mem_aNhd x
        (r := (1/2)/2) (by positivity)
    filter_upwards [(eventually_finset_mem_atTop x).prod_mk he]
    rintro ⟨D, y⟩ ⟨hx, hy : cmag (y - x) < _⟩
    refine ⟨x, hx, ?_⟩
    have h₁ := cmag_add_le (y - x) x
    rw [sub_add_cancel] at h₁
    have h₂ := hb x (y - x)
    rw [(L x).map_sub, hL, abs_sub_comm] at h₂
    have h₃ := sub_le_iff_le_add.mp ((le_abs_self _).trans h₂)
    rw [← add_halves ((1 : 𝓡)/2), add_assoc]
    exact h₁.trans (add_le_add hy.le (h₃.trans (add_le_add_left hy.le _)))
  obtain ⟨D, hD⟩ := h.exists
  refine ⟨D, L, hb, fun x => ?_⟩
  obtain ⟨u, hu, e⟩ := cmag_scale_unit x
  obtain ⟨i, hi, h⟩ := hD u hu
  have h₁ := mul_le_mul_of_nonneg_left h (cmag_nonneg x)
  rw [mul_add, mul_one_div, ← smul_eq_mul _ (L i u), ← (L i).map_smul, e] at h₁
  have h₂ := congrArg cmag e
  rw [cmag_smul, abs_of_nonneg (cmag_nonneg _)] at h₂
  rw [h₂] at h₁
  have hz : cmag x / 2 ≤ L i x := le_of_add_le_add_left (by rw [add_halves]; exact h₁)
  exact ⟨i, hi, by simpa only [add_halves] using add_le_add hz hz⟩

variable (X) in
/-- A globally regular substitution reducing to limited points. -/
theorem av_clamp {R : 𝓡} (hr : Limited R) :
    ∃ k : X → X, Regular k ∧ (∀ x, AvRegAt k x) ∧
      (∀ x, cmag (k x) ≤ cmag x) ∧ (∀ x, cmag x ≤ R → k x = x) := by
  classical
  have := av_finite X
  obtain ⟨D, L, hD, h⟩ := cmag_finite_dual X
  let f i x := cstep (1 + R - L i x)
  let g x := ∏ i ∈ D, f i x
  have hav (s : Finset X) : Regular (fun x => ∏ i ∈ s, f i x) ∧ AvReg (fun x => ∏ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact ⟨RegularOn.const _, AvReg.const limited_one⟩
    | @insert i s he ih =>
      simp only [Finset.prod_insert he]
      refine ⟨RegularOn.mul
        (((RegularOn.const _).sub (RegularOn.id.clm (L i))).cstep) ih.1, AvReg.mul ?_ ih.2⟩
      have hl x (hx : Limited x) : Limited (L i x) := hx.mono (by rw [cmag_real]; exact hD i x)
      exact fun _ hx =>
        ((AvRegAt.const (limited_one.add hr)).sub ((AvRegAt.id hx).clm (L i) hl)).cstep
  have hz x (hx : ¬ Limited x) : g x = 0 := by
    obtain ⟨i, hL, he⟩ := h x
    refine Finset.prod_eq_zero hL (cstep_zero_of_nonpos (sub_nonpos.mpr ?_))
    by_contra! hj
    have hu := limited_one.add hr
    apply hx
    apply (hu.add hu).mono
    rw [cmag_real]
    exact (he.trans (add_le_add hj.le hj.le)).trans (le_abs_self _)
  refine ⟨fun x => g x • x, RegularOn.smul (hav D).1 .id, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : Limited x
    · exact ((hav D).2 hx).smul (.id hx)
    refine (AvRegAt.const limited_zero).congr ?_
    filter_upwards [limited_sub_eventually x] with y hy
    rw [hz y (fun hl => hx (by simpa using hl.sub hy)), zero_smul]
  · rw [cmag_smul, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => cstep_nonneg _))]
    exact mul_le_of_le_one_left (cmag_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => cstep_nonneg _) (fun _ _ => cstep_le_one _))
  · have : g x = 1 := Finset.prod_eq_one fun L _ =>
      cstep_one_of_one_le (le_sub_iff_add_le.mpr
        (add_le_add_right ((le_abs_self _).trans ((hD L x).trans hx)) _))
    simp only [this, one_smul]

variable {v w : 𝓡 → X → X} {a b R : 𝓡} {x : X}

omit [FiniteDimensional ℝ X₀] in
theorem GoodFlow.transfer_ball (hw : GoodFlow w a b x)
    (he : ∀ t ∈ uIcc a b, ∀ z, cmag z ≤ R → v t z = w t z)
    (hb : ∀ t ∈ uIcc a b, cmag (cflow w a t x) < R) :
    GoodFlow v a b x ∧ cflow v a b x = cflow w a b x := by
  have hy := hw.traj.congr_field (w := v) fun t ht => he t ht _ (hb t ht).le
  suffices h : GoodFlow v a b x from ⟨h, (h.eq hy cflow_self right_mem_uIcc).symm⟩
  refine GoodFlow.of_traj hy cflow_self fun t ht z hz hi => ?_
  have uniq s (hs : s ∈ uIcc a t) (hm : ∀ u ∈ uIcc a s, cmag (z u) ≤ R) :
      z s = cflow w a s x := by
    have hs' := uIcc_subset_uIcc_left ht hs
    exact hw.unique s hs' z ((hz.mono (uIcc_subset_uIcc_left hs)).congr_field
      (fun _ hu => (he _ (uIcc_subset_uIcc_left hs' hu) _ (hm _ hu)).symm)) hi
  refine uniq t right_mem_uIcc fun u hu => le_of_not_gt fun h => ?_
  have ha : cmag (z a) ≤ R := by simpa [hi] using (hb a left_mem_uIcc).le
  obtain ⟨s, hs, e, hm⟩ := (ni_cmag.after (hz.ni.mono (uIcc_subset_uIcc_left hu))).hit ha h.le
  have hs' := uIcc_subset_uIcc_left hu hs
  rw [uniq _ hs' hm] at e
  exact (hb s (uIcc_subset_uIcc_left ht hs')).ne e

def jointFlow (v : 𝓡 → X → X) (p : 𝓡 × 𝓡 × X) := cflow v p.1 p.2.1 p.2.2

theorem ordConnected_limited : OrdConnected {t : 𝓡 | Limited t} :=
  ⟨fun _ ha _ hb _ ht => Limited.uIcc ha hb (Icc_subset_uIcc ht)⟩

omit [FiniteDimensional ℝ X₀] in
theorem Limited.cmag_lt_clogN (hx : Limited x) : cmag x < clogN := by
  obtain ⟨r, h⟩ := limited_iff.mp hx
  exact h.trans_lt (fixed_lt_clogN _)

local notation "T" => Set.ofPred (fun t : 𝓡 => Limited t)

/-- Complete flow and ordinary-scale regularity
for a field bounded with all derivatives in ordinary scale. -/
theorem cflow_global_av {I : Set 𝓡}
    (hi : I.OrdConnected) (hs : T ⊆ I)
    (hlen : ∀ a ∈ I, ∀ b ∈ I, b-a ≼ₐ clogN)
    (hv : RegularOn (uncurry v) (I ×ˢ univ))
    (ha : ∀ t ∈ I, ∀ z, AvRegAt (uncurry v) (t, z)) :
    CFlowOn v I univ ∧ AvReg (jointFlow v) := by
  have h : CFlowOn v I univ := by
    refine cflowOn_log hi hlen hv ?_
      ⟨0, clogN, limited_zero, le_rfl, clogN_pos.le, ?_⟩
    · intro t ht z d hd
      have hp : AvMapAt (fun x => (t, x)) z := .prod (.const _) .id
      exact (hp.thenAv (ha t ht z)).map.fderiv hd
    · intro t ht z
      simpa using (ha t ht z).limited.cmag_lt_clogN.le
  have hf : CFlowOn v T univ :=
    ⟨ordConnected_limited, fun _ hx _ hy => h.good (hs hx) (hs hy),
      fun _ hx _ hy => h.maps (hs hx) (hs hy), h.reg.mono (prod_mono hs (prod_mono hs Subset.rfl))⟩
  refine ⟨h, fun _ hp => ⟨_, hp.eventually, hf.reg.mono (fun _ (hq : Limited _) =>
    ⟨hq.fst, hq.snd.fst, trivial⟩), ?_⟩⟩
  rintro ⟨a, b, x⟩ (hq : Limited _)
  have ha' : Limited a := hq.fst
  have hb : Limited b := hq.snd.fst
  have hx : Limited x := hq.snd.snd
  have hj t (ht : t ∈ uIcc a b) := ha t (hs (ha'.uIcc hb ht)) (cflow v a t x)
  have hd := hf.limited_displacement ha' hb (mem_univ x) (hb.sub ha') (fun t ht => (hj t ht).limited)
  exact CJetMap.vjet (hf.joint_jetNorm aopen_limited.isOpen ha' hb (hb.sub ha')
    (hv.mono (prod_mono hs Subset.rfl)) hj) (by simpa [jointFlow] using! hd.add hx)

private theorem cutoff_flow (hv : AvReg (uncurry v)) (hr : Limited R) :
    ∃ k : X → X, (∀ x, Limited (k x)) ∧
      (∀ x, cmag (k x) ≤ cmag x) ∧ (∀ x, cmag x ≤ R → k x = x) ∧
      CFlowOn (fun t x => v t (k x)) T univ ∧ AvReg (jointFlow (fun t x => v t (k x))) := by
  obtain ⟨k, hk, ha, hm, he⟩ := av_clamp X hr
  refine ⟨k, fun x => (ha x).limited, hm, he,
    cflow_global_av ordConnected_limited Subset.rfl ?_ ?_ ?_⟩
  · exact fun _ hx _ hy => VScale.le.trans (v := .arch) (limited_real.mp (Limited.sub hy hx))
      (VScale.arch.of_le zero_le_one one_lt_clogN.le)
  · exact hv.regOn.comp (S := T ×ˢ univ) (f := fun p => (p.1, k p.2))
      (.prod (by fun_prop) (hk.comp (by fun_prop) fun _ _ => trivial))
      (fun _ hp => Limited.prod hp.1 (ha _).limited)
  · intro t ht z
    have hid : AvMapAt (fun p => p) (t, z) := .id
    exact ((hid.fst.av ht).prod (hid.snd.thenAv (ha z))).thenAv (hv (ht.prod (ha z).limited))

private theorem av_stay {z : 𝓡 × 𝓡 × X}
    (ha : AvReg (jointFlow w)) (hz : Limited z)
    (hb : ∀ t ∈ uIcc z.1 z.2.1, cmag (cflow w z.1 t z.2.2) ≤ R) :
    ∀ᶠ q in aNhd z, ∀ t ∈ uIcc q.1 q.2.1, cmag (cflow w q.1 t q.2.2) < R + 1 := by
  let τ (q : 𝓡 × 𝓡 × X) (s : 𝓡) := q.1 + s * (q.2.1 - q.1)
  let f (r : (𝓡 × 𝓡 × X) × 𝓡) := jointFlow w (r.1.1, τ r.1 r.2, r.1.2.2)
  have hf : AvReg f := by unfold f τ; fun_prop
  have h : ∀ᶠ q in aNhd z, ∀ s ∈ uIcc (0 : 𝓡) 1, cmag (f (q, s)) < R + 1 := by
    refine (aCompact_uIcc limited_zero limited_one).uniform_aNhd fun s hs => ?_
    have hm : cmag (f (z, s)) ≤ R := hb _ (by rw [av_uIcc_image]; exact ⟨_, hs, rfl⟩)
    have ha := hf (hz.prod (limited_zero.uIcc limited_one hs))
    filter_upwards [ha.tendsto (cmag_mem_aNhd _ zero_lt_one)] with r hr
    change cmag (f r - f (z, s)) < fixed 1 at hr
    rw [fixed_one] at hr
    change cmag (f r) < R + 1
    rw [← sub_add_cancel (f r) (f (z, s)), add_comm R]
    exact (cmag_add_le ..).trans_lt (add_lt_add_of_lt_of_le hr hm)
  filter_upwards [h] with q hq
  rw [av_uIcc_image]
  rintro _ ⟨s, hs, rfl⟩
  exact hq s hs

def HasLimitedTraj (v : 𝓡 → X → X) (a b : 𝓡) (x : X) : Prop :=
  ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ ∀ t ∈ uIcc a b, Limited (y t)

/-- Even for fields controlled just on limited points, a single limited trajectory suffices. -/
theorem HasLimitedTraj.av (h : HasLimitedTraj v a b x)
    (hv : AvReg (uncurry v)) (ha : Limited a) (hb : Limited b) :
    GoodFlow v a b x ∧ AvRegAt (jointFlow v) (a, b, x) := by
  obtain ⟨y, hy, rfl, hl⟩ := h
  obtain ⟨C, _, hc⟩ := KSet.fixed_bound kSet_uIcc hy.ni hl
  obtain ⟨k, _, _, he, hk, hav⟩ := cutoff_flow hv ((limited_fixed C).add limited_one)
  let w t z := v t (k z)
  have hw : CTraj w y (uIcc a b) :=
    hy.congr_field fun t ht =>
      congrArg (v t) (he _ ((hc t ht).trans (le_add_of_nonneg_right zero_le_one)))
  have hz := ha.prod (hb.prod (hl _ left_mem_uIcc))
  -- On a standard neighborhood of the trajectory input triple, we don't see the cutoff.
  have hh : ∀ᶠ q in aNhd (a, b, y a),
      GoodFlow v q.1 q.2.1 q.2.2 ∧ jointFlow v q = jointFlow w q := by
    have eq := (hk.good ha hb (mem_univ (y a))).eq hw rfl
    have hs := av_stay hav hz
      (R := fixed C) fun t ht => (congrArg cmag (eq ht)).symm.le.trans (hc t ht)
    filter_upwards [hs, hz.eventually] with q hstay hq
    exact GoodFlow.transfer_ball (hk.good hq.fst hq.snd.fst (mem_univ _))
      (fun t _ z hz => congrArg (v t) (he _ hz).symm) hstay
  exact ⟨(of_aNhd hh).1, (hav hz).congr (hh.mono fun _ => And.right)⟩

theorem limited_traj_of_growth (hv : AvReg (uncurry v)) (ha : Limited a) (hb : Limited b)
    (hx : Limited x) {L : 𝓡} (hl : Limited L) (hl' : 0 ≤ L)
    (h : ∀ t ∈ uIcc a b, ∀ z, Limited z → cmag (v t z) ≤ L * cmag z + L) :
    HasLimitedTraj v a b x := by
  let r := |b-a|
  let R := cexp (r * L) * (cmag x + r * L)
  have hr : Limited r := (hb.sub ha).abs
  have hR := (hr.mul hl).cexp.mul ((limited_cmag.mpr hx).add (hr.mul hl))
  obtain ⟨k, hlk, hm, he, hk, _⟩ := cutoff_flow hv hR
  obtain ⟨y, hy, hi⟩ := (hk.good ha hb (mem_univ x)).exists_traj
  have hh t (ht : t ∈ uIcc a b) : cmag (y t) ≤ R := by
    have hs := uIcc_subset_uIcc_left ht
    unfold R
    rw [← hi]
    exact gronwall_cmag_length (hy.mono hs).ni (hy.mono hs).deriv
      (abs_sub_le_of_uIcc_subset_uIcc hs) hl' hl' (hr.mul hl).exp_ok fun _ hu =>
      (h _ (hs hu) _ (hlk _)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hm _) hl') _)
  refine ⟨y, hy.congr_field (fun t ht => congrArg (v t) (he _ (hh t ht)).symm), hi, ?_⟩
  exact fun t ht => hR.mono (by rw [cmag_real]; exact (hh t ht).trans (le_abs_self _))

/-- At most linear growth on limited points over limited times. -/
def GrowsAv (v : 𝓡 → X → X) : Prop :=
  ∀ a b, Limited a → Limited b → ∃ L : 𝓡, Limited L ∧ 0 ≤ L ∧
    ∀ t ∈ uIcc a b, ∀ z, Limited z → cmag (v t z) ≤ L * cmag z + L

theorem GrowsAv.traj (h : GrowsAv v) (hv : AvReg (uncurry v))
    (ha : Limited a) (hb : Limited b) (hx : Limited x) :
    HasLimitedTraj v a b x :=
  let ⟨_, hl, hl', hb'⟩ := h a b ha hb
  limited_traj_of_growth hv ha hb hx hl hl' hb'

theorem short_flow (hv : AvReg (uncurry v))
    (h : ∀ a b x, Limited a → Limited b → Limited x → HasLimitedTraj v a b x) :
    CFlowOn v T {x | Limited x} ∧ AvReg (jointFlow v) := by
  have hav : AvReg (jointFlow v) :=
    fun _ hp => ((h _ _ _ hp.fst hp.snd.fst hp.snd.snd).av hv hp.fst hp.snd.fst).2
  refine ⟨⟨ordConnected_limited,
    fun _ ha _ hb _ hx => ((h _ _ _ ha hb hx).av hv ha hb).1, ?_, ?_⟩, hav⟩
  · intro a ha b hb x hx
    change Limited (jointFlow v (a, b, x))
    apply hav.limited
    exact Limited.prod ha (Limited.prod hb hx)
  · change RegularOn (jointFlow v) _
    apply hav.regOn.mono
    intro p hp
    change Limited p
    exact limited_prod.mpr ⟨hp.1, limited_prod.mpr hp.2⟩

theorem short_growth (hv : AvReg (uncurry v)) (h : GrowsAv v) :
    CFlowOn v T {x | Limited x} ∧ AvReg (jointFlow v) :=
  short_flow hv (fun _ _ _ => h.traj hv)

variable {P P₀ : Type} [NormedAddCommGroup P] [NormedSpace 𝓡 P]
  [Model P (fun _ => P₀)] [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [ModelNorm P (fun _ => P₀)] [FiniteDimensional ℝ P₀]
variable {f : P → 𝓡 → X → X}

theorem short_flow_param
    (hf : AvReg (fun q : P × 𝓡 × X => f q.1 q.2.1 q.2.2))
    (h : ∀ p, Limited p → ∀ a b x, Limited a → Limited b → Limited x →
      HasLimitedTraj (f p) a b x) :
    (∀ p, Limited p → CFlowOn (f p) T {x | Limited x}) ∧
      AvReg (fun q : P × (𝓡 × 𝓡 × X) => jointFlow (f q.1) q.2) := by
  have h1 p (hp : Limited p) :=
    (short_flow (v := f p) (((AvReg.const hp).prod .id).thenAv hf) (h p hp)).1
  -- For joint regularity, adjoin the parameter as a (stationary) coordinate.
  let v t (z : P × X) := ((0 : P), f z.1 t z.2)
  have hv : AvReg (uncurry v) := by
    have i : AvReg (fun q : 𝓡 × P × X => (q.2.1, q.1, q.2.2)) := by fun_prop
    exact (AvReg.const limited_zero).prod (i.thenAv hf)
  have lift (p : P) (hp : Limited p) (a b : 𝓡) (x : X)
    (ha : Limited a) (hb : Limited b) (hx : Limited x) :
      HasLimitedTraj v a b (p, x) ∧ (cflow v a b (p, x)).2 = cflow (f p) a b x := by
    obtain ⟨y, hy, rfl, hl⟩ := h p hp a b x ha hb hx
    have ht : CTraj v (fun t => (p, y t)) (uIcc a b) :=
      ⟨(NearlyInternalOn.const p).prod hy.ni, fun t ht =>
        (hasDerivAt_const t p).hasDerivWithinAt.prodMk (hy.deriv t ht)⟩
    have hm : HasLimitedTraj v a b (p, y a) :=
      ⟨_, ht, rfl, fun t ht => hp.prod (hl t ht)⟩
    refine ⟨hm, ?_⟩
    exact (congrArg Prod.snd ((hm.av hv ha hb).1.eq ht rfl right_mem_uIcc)).symm.trans
      (((h1 p hp).good ha hb hx).eq hy rfl right_mem_uIcc)
  have hk := (short_flow hv (fun a b z ha hb hz =>
    (lift _ hz.fst a b _ ha hb hz.snd).1)).2
  have i : AvReg (fun q : P × 𝓡 × 𝓡 × X => (q.2.1, q.2.2.1, q.1, q.2.2.2)) := by fun_prop
  refine ⟨h1, fun z hz => ((i.thenAv hk).snd hz).congr ?_⟩
  exact hz.eventually.mono fun q hq =>
    (lift _ hq.fst _ _ _ hq.snd.fst hq.snd.snd.fst hq.snd.snd.snd).2.symm

theorem short_growth_param
    (hf : AvReg (fun q : P × 𝓡 × X => f q.1 q.2.1 q.2.2))
    (h : ∀ p, Limited p → GrowsAv (f p)) :
    (∀ p, Limited p → CFlowOn (f p) T {x | Limited x}) ∧
      AvReg (fun q : P × (𝓡 × 𝓡 × X) => jointFlow (f q.1) q.2) :=
  short_flow_param hf fun p hp _ _ _ =>
    (h p hp).traj (((AvReg.const hp).prod .id).thenAv hf)

end StandardScale

end

end OAI.Analysis.AsymptoticField
