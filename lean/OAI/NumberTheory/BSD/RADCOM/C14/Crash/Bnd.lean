module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Defs
import OAI.NumberTheory.ShaFiniteness.Flags.Push
import OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep
import OAI.NumberTheory.ShaFiniteness.Edge.Tiny

/-!
# Push, add and interpolate thermal bounds

We use the exponential-bound formalism of `OAI.NumberTheory.ShaFiniteness.Edge`;
some proofs here are variants of its `Stars` and `Tiny`.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory ProbabilityTheory Real Filter Topology
open scoped unitInterval

namespace OAI.NumberTheory.ShaFiniteness.Edge.Bnd

/- Gaussian bound for small weights. This part adapts
`OAI.NumberTheory.ShaFiniteness.Edge.Tiny` to allow independent cost coefficient. -/
private lemma tiny {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : 0 ∈ _root_.interior (integrableExpSet id μ)) (hz : ∫ x, x ∂μ = 0)
    {c : ℝ} (hc : ∫ x, x^2 ∂μ < 2*c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Moment μ t (c * t^2) := by
  let f := mgf id μ - fun t => c * t^2
  have hd (n : ℕ) : iteratedDeriv n f 0 =
      (∫ x, x^n ∂μ) - c * ((2:ℕ).descFactorial n * (0:ℝ)^(2-n)) := by
    rw [iteratedDeriv_sub (analyticAt_mgf h).contDiffAt (by fun_prop),
      iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow, iteratedDeriv_mgf_zero h]
    rfl
  have hl : IsLocalMax f 0 := by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ, hd]
      norm_num [Nat.descFactorial]
      linarith
    · rw [← iteratedDeriv_one, hd]
      simp [hz]
    · exact (analyticAt_mgf h).continuousAt.sub (by fun_prop)
  filter_upwards [hl, mem_interior_iff_mem_nhds.mp h] with t ht hi
  refine ⟨hi, le_trans ?_ (add_one_le_exp _)⟩
  simp only [f, Pi.sub_apply, mgf_zero] at ht
  change mgf id μ t ≤ _
  linarith


public section

variable {r d : ℝ}

section

variable {X : Type*} [WBT X] [LawTheory X] {x y : X}

/-- Some exponential moment for bounded flags. -/
lemma exists_capped (hn : rate X = 1) (hr : 0 < r) (hx : Capped x) (hy : Capped y) :
    ∃ d, Bnd x y r d := by
  obtain ⟨a,_,hx,_⟩ := hx
  obtain ⟨_,b,_,hy⟩ := hy
  refine ⟨b-a, of_le hn hr (hy.trans ?_)⟩
  simpa [shift_anchor] using shift_mono (b-a) hx

lemma mono_right (h : Bnd x y r d) {z} (hle : z ≤ y) : Bnd x z r d := by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, call_left, call_left]
  exact mul_le_mul_of_nonneg_left (gap_mono_left (shift_mono _ hle) _) (exp_pos _).le

lemma chord (h : Bnd x y r d) {x' y'} (k : Bnd x' y' r d) (t : I) :
    Bnd (chord x x' t) (chord y y' t) r d := by
  have hm := (h.bill.scale (sub_nonneg.mpr t.2.2)).add (k.bill.scale t.2.1)
  rw [show (1 - (t:ℝ)) * r + t * r = r by ring] at hm
  refine (bill_iff h.pos).mpr (hm.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, tent]
  have hs := call_chord_le x x' y y' t (r*u+d) (r*u+d)
  rw [show (1 - (t:ℝ)) * (r*u+d) + t * (r*u+d) = r*u+d by ring] at hs
  refine (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq ?_
  ring

end

variable {X Y : Type*} [Flags X] [Flags Y] [LawTheory X]

lemma push [LawTheory Y] {x y : X} (h : Bnd x y r d)
    {f : Obj X → Obj Y} (hf : Push 1 f) :
    Bnd (push f x : Y) (push f y) r d := by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa using (hf.call_push_le (Y := Y) x y (r*u+d))

lemma eventually_of_capped {x y : X} (hx : Capped x) (hy : Capped y)
    (hn : rate X = 1) (hl : len x = len y) (hr : 0 < r)
    (hd : dist x y ^ 2 < 2 * (r * d)) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w → Bnd (dil w x) (dil w y) r (d * w^2) := by
  obtain ⟨_,h⟩ := exists_capped hn hr hx hy
  obtain ⟨_,k⟩ := exists_capped hn hr hy hx
  have : (displ x y).real Set.univ = 1 := (displ_mass x y).trans hn
  have : IsProbabilityMeasure (displ x y) := ⟨by simpa using congrArg ENNReal.ofReal this⟩
  have hz : ∫ t, t ∂displ x y = 0 := by rw [displ_mean, hl, sub_self]
  rw [← displ_second (bt_tight _) (bt_tight _)] at hd
  have ht : Tendsto (r⁻¹ * ·) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.const_mul r⁻¹
  filter_upwards [ht.eventually (tiny (h.interior k) hz hd)] with w hw hw'
  refine ⟨hr, moment_dil hw' ?_⟩
  rwa [show d * w^2 / r = (r*d) * (r⁻¹*w)^2 by field_simp]

variable {L M : Type*} [RankLat L] [RankLat M] {x y : F L}

lemma pushF (h : Bnd x y r d) {f : L → M} (hf : Push 1 f) :
    Bnd (pushF f x) (pushF f y) r d :=
  h.push (Y := F M) hf

lemma indep_add {S : BlockSystem L} {A D : Set ℕ} {x' y' : F L} {d' : ℝ}
    (h : Bnd x y r d) (k : Bnd x' y' r d') (hd : Disjoint A D)
    (hx : S.On A x) (hy : S.On A y) (hx' : S.On D x') (hy' : S.On D y') :
    Bnd (cadd x x') (cadd y y') r (d+d') := by
  refine ⟨h.pos, ?_⟩
  rw [S.displ_add hd hx hx' hy hy', add_div]
  exact h.moment.conv k.moment

end
end OAI.NumberTheory.ShaFiniteness.Edge.Bnd

/-! ## Action APIs -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash

variable {L : Type*} [RankLat L] (e f : RIso L L) (x y : F L)

lemma run_isometry : Isometry (run e) :=
  RIso.isometry_push (X := F L) (Y := F L) e

@[simp] lemma run_zero : run e 0 = 0 :=
  e.toPush.push_zero (X := F L) (Y := F L)

@[simp] lemma dist_run : dist (run e x) (run e y) = dist x y := (run_isometry e).dist_eq ..

@[simp] lemma size_run : size (run e x) = size x := by simpa [size] using dist_run e x 0

@[simp] lemma len_run : len (run e x) = len x :=
  (e.embed.toGrade.len_push (Y := F L) x).trans (one_mul _)

@[simp] lemma pair_run : pair (run e x) (run e y) = pair x y :=
  (e.embed.pair_push (Y := F L) x y).trans (one_mul _)

lemma run_chord (t : I) : run e (chord x y t) = chord (run e x) (run e y) t :=
  e.embed.push_chord (Y := F L) x y t

lemma run_cadd : run e (cadd x y) = cadd (run e x) (run e y) :=
  e.embed.push_cadd (Y := F L) x y

lemma run_dil (t : ℝ) : run e (dil t x) = dil t (run e x) :=
  e.toPush.push_dil (Y := F L) t x

lemma run_mono : Monotone (run e) := e.toPush.push_mono (X := F L) (Y := F L)

lemma run_anchor (t : ℝ) : run e (anchor t) = anchor t :=
  e.toPush.push_anchor (X := F L) (Y := F L) t

@[simp] lemma run_one : run 1 x = x := push_id x

lemma run_mul : run (e*f) x = run e (run f x) :=
  f.toPush.push_comp (Y := F L) (Z := F L) e.toPush x

@[simp] lemma run_inv_cancel : run e (run e⁻¹ x) = x := by simp [← run_mul]

@[simp] lemma inv_run_cancel : run e⁻¹ (run e x) = x := by simp [← run_mul]

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Capped.run {x} (h : Capped x) : Capped (run e x) := by
  obtain ⟨a,b,h,k⟩ := h
  exact ⟨a,b,(run_anchor e a).symm.trans_le (run_mono e h),
    (run_mono e k).trans_eq (run_anchor e b)⟩

lemma _root_.OAI.NumberTheory.ShaFiniteness.Edge.Bnd.run {x y r d} (h : Edge.Bnd x y r d) :
    Edge.Bnd (run e x) (run e y) r d := h.pushF e.toPush

end OAI.NumberTheory.BSD.RADCOM.C14.Crash
