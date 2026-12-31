module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
import OAI.Analysis.AsymptoticField.Magnitude
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-!
# Building stages by raw Lipschitz/linearity-defect estimates

* `Arrow.byDiff_reg`: Lipschitz and chord-linearity defect criterion in Col.
* `Arrow.rising`: stage induced by a sequence of maps.
* `ChordOK`: same estimates, in terms of raw maps.
* `SlopeOK`: if a linear approximation is supplied. Derivative formula too.

Why the chord variant? We can build estimates on *functions* by softer means
than computing derivatives: along chords in parameter space, the nonlinear
defect may obey e.g. the same PDE estimates as a second variation, avoiding
differentiation in the functional-analytic sense or completeness
of the raw target. Descending to Col (complete) we can conveniently
construct the derivative itself from this defect estimate. This yields the
`Reg` certificate without any explicit microscopic derivative representative.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages.Arrow

open Analysis.AsymptoticField Set Filter
open scoped Topology FastCol

variable [Scale]

/-- Using the Fréchet derivative as velocity. -/
def byDiff (A B : VS) (Ok : A.X → Prop) (f : A.X → B.X) : A ⇝ B where
  Ok := Ok
  out := f
  push := fun x => fderiv 𝓡 f x

open Classical in
/-- Pointwise quotient (when well-defined; see Rep criteria below). -/
def raise (A B : VS) (f : ∀ i, A.raw i → B.raw i) (x : A.X) : B.X :=
  if h : ∃ y, Represents (fun i => f i (reprSeq x i)) y then h.choose else 0

/-- Stage induced by a sequence of maps. -/
def rising (A B : VS) (Ok : A.X → Prop) (f : ∀ i, A.raw i → B.raw i) : A ⇝ B :=
  byDiff A B Ok (raise A B f)

section

variable (A B : VS)
variable [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
variable [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
variable (Ok : A.X → Prop) (f : ∀ i, A.raw i → B.raw i)

/-- Raw chord criterion. Conclusions `rep` and `reg`. -/
structure ChordOK (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  safe {x y} : Ok x → ‖y - x‖ ≤ (Real.exp a)⁻¹ → Ok y
  poly {x X} : Ok x → Represents X x → PolyGrowth (fun i => f i (X i))
  chord {x y X Y} : Ok x → ‖y - x‖ ≤ (Real.exp a)⁻¹ → Represents X x → Represents Y y →
    Ev i, ‖f i (Y i) - f i (X i)‖ ≤ scalePower a i * ‖Y i - X i‖ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖f i (X i + t • (Y i - X i)) - f i (X i) - t • (f i (Y i) - f i (X i))‖ ≤
          scalePower a i ^ 2 * t * ‖Y i - X i‖ ^ 2

/-- Raw Taylor criterion. Conclusions `rep`, `represents_push` and `reg`. -/
structure SlopeOK (d : ∀ i, A.raw i → A.raw i → B.raw i) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  safe {x y} : Ok x → ‖y - x‖ ≤ (Real.exp a)⁻¹ → Ok y
  poly {x X} : Ok x → Represents X x → PolyGrowth (fun i => f i (X i))
  slope {x X} : Ok x → Represents X x → ∀ ε, 0 < ε →
    Ev i, ∃ D : A.raw i →L[ℝ] B.raw i, d i (X i) = D ∧ ‖D‖ ≤ scalePower (a + ε) i
  taylor {x y X Y} : Ok x → ‖y - x‖ ≤ (Real.exp a)⁻¹ → Represents X x → Represents Y y →
    (fun i => f i (Y i) - f i (X i) - d i (X i) (Y i - X i)) ≼
      scalePower a ^ 2 * mag (Y - X) ^ 2

end

-- Recover synthesis through `VS.prod` for raw norm instances.
namespace RawVS

variable {A B : VS}
variable [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
variable [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
variable [ModelNorm A.X A.raw] [ModelNorm B.X B.raw]

scoped instance (i : ℕ) : SeminormedAddCommGroup ((A ×ₚ B).raw i) :=
  inferInstanceAs (SeminormedAddCommGroup <| A.raw i × B.raw i)

scoped instance (i : ℕ) : NormedSpace ℝ ((A ×ₚ B).raw i) :=
  inferInstanceAs (NormedSpace ℝ <| A.raw i × B.raw i)

scoped instance : ModelNorm (A ×ₚ B).X (A ×ₚ B).raw :=
  inferInstanceAs (ModelNorm (A.X × B.X) (fun i => A.raw i × B.raw i))

end RawVS

variable {A B : VS}

private def Quality (f : A.X → B.X) (x : A.X) (L : ℝ) (F : A.X →L[𝓡] B.X) : Prop :=
  ‖F‖ ≤ L ∧ ∀ y, ‖y - x‖ ≤ L⁻¹ → ‖f y - f x - F (y - x)‖ ≤ L ^ 2 * ‖y - x‖ ^ 2

private theorem Quality.fderiv {f : A.X → B.X} {x : A.X} {L : ℝ} (hL : 0 < L)
    {F} (h : Quality f x L F) : fderiv 𝓡 f x = F :=
  (hasFDerivAt_of_taylor hL h.2).fderiv

private theorem reg_quality {f : A.X → B.X} {Ok} {L : ℝ} (one : 1 ≤ L)
    (safe : ∀ {x y}, Ok x → ‖y - x‖ ≤ L⁻¹ → Ok y)
    (ni : NearlyInternalOn f {x | Ok x}) (h : ∀ x, Ok x → ∃ F, Quality f x L F) :
    (byDiff A B Ok f).Reg L where
  one := one
  safe := safe
  ni := ni
  slope hx := by
    obtain ⟨F, h⟩ := h _ hx
    rw [← h.fderiv (by positivity)] at h
    exact ⟨_, rfl, h.1⟩
  taylor hx hy := by
    obtain ⟨F, h⟩ := h _ hx
    rw [← h.fderiv (by positivity)] at h
    exact h.2 _ hy

theorem represents_raise [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
    [ModelNorm B.X B.raw] {f : ∀ i, A.raw i → B.raw i} {x : A.X}
    (h : PolyGrowth (fun i => f i (reprSeq x i))) :
    Represents (fun i => f i (reprSeq x i)) (raise A B f x) := by
  have h' := (poly_iff_represents (X := B.X)).mp h
  rw [raise, dite_eq_left h']
  exact h'.choose_spec

namespace SlopeOK

variable [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
variable [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
variable [ModelNorm A.X A.raw] [ModelNorm B.X B.raw]
variable {Ok : A.X → Prop} {f : ∀ i, A.raw i → B.raw i} {a : ℝ} {x : A.X} {X : ∀ i, A.raw i}
variable {d : ∀ i, A.raw i → A.raw i → B.raw i}

-- Tangent from raw slope: extract a CLM sequence at X, then descend.
private theorem tangent (h : SlopeOK A B Ok f d a) (ho : Ok x) (hx : Represents X x) :
    Represents (fun i => f i (X i)) (raise A B f x) ∧
    ∃ F, Quality (raise A B f) x (Real.exp a) F ∧ RepOn (fun i => d i (X i)) F univ := by
  classical
  let D i : A.raw i →L[ℝ] B.raw i :=
    if H : ∃ E : A.raw i →L[ℝ] B.raw i, d i (X i) = E then H.choose else 0
  have aux i E (g : d i (X i) = ⇑(E : A.raw i →L[ℝ] B.raw i)) : D i = E := by
    dsimp only [D]
    split
    · rename_i H
      exact DFunLike.coe_injective (H.choose_spec.symm.trans g)
    · exact False.elim (by rename_i H; exact H ⟨_, g⟩)
  have hD : D ≼ scalePower a := by
    intro ε he
    filter_upwards [h.slope ho hx ε he] with i hi
    obtain ⟨E, g, hn⟩ := hi
    rw [aux _ _ g, abs_scalePower, mul_comm, ← scalePower_add_apply]
    exact hn
  obtain ⟨F, hF⟩ := exists_CLM_repOn (X := A.X) (Y := B.X) (L := D) ⟨_, hD⟩
  have hd : RepOn (fun i => d i (X i)) F univ := by
    intro v V _ hv
    apply (hF trivial hv).congr
    filter_upwards [h.slope ho hx 1 one_pos] with i hi
    obtain ⟨E, g, _⟩ := hi
    rw [aux _ _ g, g]
  -- Crucially this works with ANY X, not just reprSeq x: the Taylor bound
  -- pins the value z at x (and then pins F uniquely as derivative).
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := B.X)).mp (h.poly ho hx)
  have tay y (hy : ‖y - x‖ ≤ (Real.exp a)⁻¹) :
      ‖raise A B f y - z - F (y - x)‖ ≤ Real.exp a ^ 2 * ‖y - x‖ ^ 2 := by
    have hr := represents_reprSeq y
    have hg := ((represents_raise (h.poly (h.safe ho hy) hr)).sub hz).sub (hd trivial (hr.sub hx))
    have hc := ((represents_cpowN a).pow 2).mul ((hr.sub hx).cmag.pow 2)
    refine dc_le_by_exp (by positivity) fun r he => hg.norm_le_exp_iff.mpr ?_
    exact (h.taylor ho hy hx hr).trans (hc.norm_le_exp_iff.mp (by simpa using he))
  obtain rfl : raise A B f x = z := by
    apply sub_eq_zero.mp
    simpa using tay x (by rw [sub_self, norm_zero]; positivity)
  exact ⟨hz, F, ⟨(norm_CLM_repOn hF).mpr hD, tay⟩, hd⟩

theorem rep (h : SlopeOK A B Ok f d a) (ho : Ok x) (hx : Represents X x) :
    Represents (fun i => f i (X i)) ((rising A B Ok f).out x) :=
  (h.tangent ho hx).1

theorem represents_push (h : SlopeOK A B Ok f d a) (ho : Ok x) (hx : Represents X x)
    {v : A.X} {V} (hv : Represents V v) :
    Represents (fun i => d i (X i) (V i)) ((rising A B Ok f).push x v) := by
  obtain ⟨F, hF, hr⟩ := (h.tangent ho hx).2
  rw [← hF.fderiv (Real.exp_pos _)] at hr
  exact hr trivial hv

theorem reg (h : SlopeOK A B Ok f d a) : (rising A B Ok f).Reg (Real.exp a) := by
  refine reg_quality (Real.one_le_exp h.nonneg) h.safe ⟨f, fun _ _ => h.rep⟩ (fun x hx => ?_)
  obtain ⟨F, hF, _⟩ := (h.tangent hx (represents_reprSeq x)).2
  exact ⟨F, hF⟩

end SlopeOK

private theorem linear_of_affine {D : A.X → B.X} (zero : D 0 = 0)
    (affine : ∀ u v, ∀ c ∈ Icc (0 : 𝓡) 1, D (u + c • (v - u)) = c • (D v - D u) + D u) :
    IsLinearMap 𝓡 D := by
  let d := AddMonoidHom.ofMapMidpoint 𝓡 𝓡 D zero fun u v => by
    simp only [midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, invOf_eq_inv]
    rw [add_comm _ u]
    exact affine u v _ ⟨by positivity, inv_le_one_of_one_le₀ one_le_two⟩
  refine ⟨d.map_add, fun c v => ?_⟩
  have scale w t (ht : t ∈ Icc (0 : 𝓡) 1) :
    D (t • w) = t • D w := by simpa [zero] using affine 0 w t ht
  have up t (ht : (0 : 𝓡) ≤ t) : d (t • v) = t • d v := by
    rcases le_total t 1 with le | ge
    · exact scale v t ⟨ht, le⟩
    have tn := (one_pos.trans_le ge).ne'
    have h := scale (t • v) t⁻¹ ⟨inv_nonneg.mpr ht, inv_le_one_of_one_le₀ ge⟩
    rw [inv_smul_smul₀ tn] at h
    rw [AddMonoidHom.coe_ofMapMidpoint, h, smul_inv_smul₀ tn]
  rcases le_total 0 c with h | h
  · exact up c h
  · simpa only [neg_smul, map_neg, neg_inj] using! up (-c) (neg_nonneg.mpr h)

/-- Chord criterion for differentiability with quadratic remainder. -/
theorem byDiff_reg {Ok : A.X → Prop} {f : A.X → B.X} {L : ℝ} (one : 1 ≤ L)
    (safe : ∀ {x y}, Ok x → ‖y - x‖ ≤ L⁻¹ → Ok y)
    (ni : NearlyInternalOn f {x | Ok x})
    (lip : ∀ {x y}, Ok x → ‖y - x‖ ≤ L⁻¹ → ‖f y - f x‖ ≤ L * ‖y - x‖)
    (chord : ∀ {x y}, Ok x → ‖y - x‖ ≤ L⁻¹ → ∀ t ∈ Icc (0 : 𝓡) 1,
      ‖f (x + t • (y - x)) - f x - t • (f y - f x)‖ ≤ L ^ 2 * ‖t‖ * ‖y - x‖ ^ 2) :
    (byDiff A B Ok f).Reg L := by
  refine reg_quality one safe ni (fun x hx => ?_)
  let q v t := (t : 𝓡)⁻¹ • (f (x + t • v) - f x)
  have idq v t (ht : 0 < t) : t • q v t = f (x + t • v) - f x := smul_inv_smul₀ ht.ne' _
  let l := 𝓝[>] (0 : 𝓡)
  have : l.NeBot := inferInstance
  have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have lim : Tendsto (fun t => t) l (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have near v : ∀ᶠ t in l, ‖x + t • v - x‖ ≤ L⁻¹ := by
    simp only [add_sub_cancel_left]
    exact (lim.smul_const v).norm.eventually (ge_mem_nhds (by rw [zero_smul, norm_zero]; positivity))
  -- On each ray: the chord estimate becomes the Cauchy estimate for secants
  -- (that factor ‖s/t‖ is crucial).
  have cq v s t (hs : 0 < s) (hst : s ≤ t) (hy : ‖x + t • v - x‖ ≤ L⁻¹) :
      dist (q v s) (q v t) ≤ L ^ 2 * ‖t‖ * ‖v‖ ^ 2 := by
    have ht := hs.trans_le hst
    have k := chord hx hy (s / t) ⟨div_nonneg hs.le ht.le, (div_le_one ht).mpr hst⟩
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne', ← idq _ _ hs,
      ← idq _ _ ht, smul_smul (s / t), div_mul_cancel₀ _ ht.ne', ← smul_sub, norm_smul, norm_smul,
      norm_div] at k
    rw [dist_eq_norm]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hs.ne')
    refine k.trans_eq ?_
    rw [mul_pow, pow_two ‖t‖, ← mul_assoc, ← mul_assoc, mul_assoc (L ^ 2),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht.ne')]
    ring
  have hlim v : ∃ z, Tendsto (q v) l (𝓝 z) := by
    apply CompleteSpace.complete
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have ev : ∀ᶠ t in l, L ^ 2 * ‖t‖ * ‖v‖ ^ 2 < ε :=
      ((lim.norm.const_mul (L ^ 2)).mul_const _).eventually (gt_mem_nhds (by simpa))
    refine ⟨_, image_mem_map (((pos.and (near v)).and ev)), ?_⟩
    rintro _ ⟨s, ⟨⟨hs, h1⟩, h2⟩, rfl⟩ _ ⟨t, ⟨⟨ht, h3⟩, h4⟩, rfl⟩
    rcases le_total s t with h | h
    · exact (cq _ _ _ hs h h3).trans_lt h4
    · rw [dist_comm]
      exact (cq _ _ _ ht h h1).trans_lt h2
  choose D hD using hlim
  have bd v : ‖D v‖ ≤ L * ‖v‖ := by
    apply le_of_tendsto (hD v).norm
    filter_upwards [pos, near v] with t ht hy
    have h := lip hx hy
    rw [← idq _ _ ht, norm_smul, add_sub_cancel_left, norm_smul t v, mul_left_comm L] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr ht.ne')
  -- The chord estimate, applied on a shrinking chord, says D is affine.
  have affine u v (c : 𝓡) (hc : c ∈ Icc (0 : 𝓡) 1) :
      D (u + c • (v - u)) = c • (D v - D u) + D u := by
    let m := u + c • (v - u)
    have est : ‖D m - D u - c • (D v - D u)‖ ≤
        L ^ 2 * ‖c‖ * ‖(0 : 𝓡)‖ * ‖v - u‖ ^ 2 := by
      refine le_of_tendsto_of_tendsto
        (((hD m).sub (hD u)).sub (((hD v).sub (hD u)).const_smul c)).norm
        ((lim.norm.const_mul _).mul_const _) ?_
      filter_upwards [pos, near u, near (v - u)] with t ht hy hy'
      have e : x + t • v - (x + t • u) = t • (v - u) := by rw [smul_sub, add_sub_add_left_eq_sub]
      rw [add_sub_cancel_left, ← e] at hy'
      have k := chord (safe hx hy) hy' c hc
      have e' : x + t • u + c • (t • (v - u)) = x + t • m := by
        rw [smul_comm, add_assoc, ← smul_add]
      rw [e, e', norm_smul t] at k
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht.ne')
      rw [← norm_smul, smul_sub, smul_sub, smul_comm t c, smul_sub t, idq _ _ ht, idq _ _ ht,
        idq _ _ ht, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact k.trans_eq (by ring)
    rw [norm_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero, sub_eq_iff_eq_add] at est
    exact est
  let d := (linear_of_affine (by simpa using bd 0) affine).mk' D
  -- Package and read off the Taylor estimate: Cauchy estimate with t=1, s→0.
  refine ⟨d.mkContinuous L bd, LinearMap.mkContinuous_norm_le _ (by positivity) _, fun y hy => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  apply le_of_tendsto ((hD (y - x)).dist tendsto_const_nhds)
  filter_upwards [pos, lim.eventually (ge_mem_nhds one_pos)] with s hs h
  have e : q (y - x) 1 = f y - f x := by simp [q]
  simpa only [e, norm_one, mul_one] using cq (y - x) s 1 hs h (by simpa)

namespace ChordOK

variable [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
variable [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
variable [ModelNorm A.X A.raw] [ModelNorm B.X B.raw]
variable {Ok : A.X → Prop} {f : ∀ i, A.raw i → B.raw i} {a : ℝ} {x : A.X} {X : ∀ i, A.raw i}

theorem rep (h : ChordOK A B Ok f a) (ho : Ok x) (hx : Represents X x) :
    Represents (fun i => f i (X i)) ((rising A B Ok f).out x) := by
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := B.X)).mp (h.poly ho hx)
  have hc := represents_reprSeq x
  have est := ((represents_raise (h.poly ho hc)).sub hz).norm_le_of_ev
    ((represents_cpowN a).mul (hc.sub hx).cmag)
    ((h.chord ho (by rw [sub_self, norm_zero]; positivity) hx hc).mono fun _ => And.left)
  simp [sub_eq_zero] at est
  subst z
  exact hz

theorem reg (h : ChordOK A B Ok f a) : (rising A B Ok f).Reg (Real.exp a) := by
  refine byDiff_reg (Real.one_le_exp h.nonneg) h.safe ⟨f, fun _ _ => h.rep⟩ ?_ ?_
  · intro x y ho hy
    obtain ⟨_, hx⟩ := exists_represents x
    obtain ⟨_, hr⟩ := exists_represents y
    simpa using! ((h.rep (h.safe ho hy) hr).sub (h.rep ho hx)).norm_le_of_ev
      ((represents_cpowN a).mul (hr.sub hx).cmag) ((h.chord ho hy hx hr).mono fun _ => And.left)
  · intro x y ho hy t ht
    have hw : Ok (x + t • (y - x)) := by
      apply h.safe ho
      rw [add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_mono ht.1 ht.2).trans_eq norm_one)).trans hy
    obtain ⟨_, hx⟩ := exists_represents x
    obtain ⟨_, hr⟩ := exists_represents y
    let T i := min 1 (max 0 (reprSeq t i))
    have rt : Represents T t := by
      simpa only [max_eq_right ht.1, min_eq_right ht.2] using!
        Represents.one.min (Represents.zero.max (represents_reprSeq t))
    have g := h.rep hw (hx.add (rt.smul (hr.sub hx)))
    simpa using! ((g.sub (h.rep ho hx)).sub
      (rt.smul ((h.rep (h.safe ho hy) hr).sub (h.rep ho hx)))).norm_le_of_ev
      ((((represents_cpowN a).pow 2).mul rt).mul ((hr.sub hx).cmag.pow 2))
      ((h.chord ho hy hx hr).mono fun _ e => e.2 _
        ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩)

end ChordOK

end StableCascade.RegularStages.Arrow

end

end OAI.MathematicalPhysics.NavierStokes
