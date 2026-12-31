module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Integral

/-!
# Beat calculus

`Soft` and `Beat` are modules over the ring of soft scalars; both
closed under primitive from the loop's left endpoint. A beat's
primitive is itself a beat **and** gains the loop width analytically. This last
estimate takes advantage of the existence of soft scalar steps at
that width. Like the algebraic statements it needs no particular
amplitude estimate: given *any* uniform bound on amplitude, multiply
that bound by width.

Spatial differentiation of a regular family of beats. And a useful
way to get beats: check the whole tower of primitives. See also Leakage
for spatial projection by moving kernels, and Polar and Calendar
for beats obtained by rescaling pulse shapes.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

namespace Loop

lemma within (l : Loop) : l.span ⊆ l.U := l.ord.out l.left l.right

lemma closed (l : Loop) : uIcc l.a l.b ⊆ l.U := l.ord.uIcc_subset l.left l.right

lemma to_mem (l : Loop) {t} (ht : t ∈ l.span) : uIcc l.a t ⊆ l.span := by
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc_right ht.2

variable {l : Loop} {t : 𝓡}
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y] [NormedSpace 𝓡 Z]
  {f g : 𝓡 → X} {φ : 𝓡 → 𝓡}

lemma prim_reg [ModelVectorSpace X X₀] (h : RegularOn f l.U) :
    RegularOn (fun t => intervalIntegral l.a t f) l.U :=
  h.intervalIntegral_right l.openU l.ord l.left

lemma Soft.ni (h : l.Soft f) : NearlyInternalOn f (uIcc l.a l.b) := h.reg.ni.mono l.closed
lemma Beat.ni (h : l.Beat f) : NearlyInternalOn f (uIcc l.a l.b) := h.reg.ni.mono l.closed

namespace Soft

lemma const (x : X) : l.Soft (fun _ => x) :=
  ⟨.const _, _, fun _ _ => JetBound.const _⟩

lemma congr (h : l.Soft f) (e : EqOn g f l.U) : l.Soft g := by
  obtain ⟨A, j⟩ := h.jet
  exact ⟨h.reg.congr e, A, fun _ ht => (j _ ht).congr
    (e.eventuallyEq_of_mem (l.openU.mem_nhds (l.within ht)))⟩

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] in
lemma map (h : l.Soft f) {L : X →L[𝓡] Y} (hL : NearlyInternal L) :
    l.Soft (fun t => L (f t)) := by
  obtain ⟨_, j⟩ := h.jet
  have r := regular_dcLinear L hL
  exact ⟨r.after h.reg, _, fun t ht => (j _ ht).clm_regular L r⟩

lemma linear [FiniteDimensional 𝓡 X] (h : l.Soft f) (L : X →ₗ[𝓡] Y) :
    l.Soft (fun t => L (f t)) :=
  h.map (NearlyInternalOn.id.clm L.toContinuousLinearMap)

lemma add (h : l.Soft f) (k : l.Soft g) : l.Soft (fun t => f t + g t) := by
  obtain ⟨_, j⟩ := h.jet
  obtain ⟨_, i⟩ := k.jet
  exact ⟨h.reg.add k.reg, _, fun _ ht => (j _ ht).add (i _ ht)⟩

lemma smul (h : l.Soft f) (k : l.Soft φ) : l.Soft (fun t => φ t • f t) := by
  obtain ⟨_, j⟩ := h.jet
  obtain ⟨_, i⟩ := k.jet
  exact ⟨k.reg.smul h.reg, _, fun _ ht => (i _ ht).smul (j _ ht)⟩

lemma neg (h : l.Soft f) : l.Soft (fun t => -f t) := by simpa using h.smul (Soft.const (-1))
lemma sub (h : l.Soft f) (k : l.Soft g) : l.Soft (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma bilinear [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
    (h : l.Soft f) {g : 𝓡 → Y} (k : l.Soft g) (L : X →ₗ[𝓡] Y →ₗ[𝓡] Z) :
    l.Soft (fun t => L (f t) (g t)) := by
  let T := L.toContinuousBilinearMap
  obtain ⟨_, j⟩ := h.jet
  obtain ⟨_, i⟩ := k.jet
  exact ⟨h.reg.bilinear k.reg T, _, fun _ ht => (j _ ht).bilinear (i _ ht) T⟩

lemma primitive (h : l.Soft f) : l.Soft (fun t => intervalIntegral l.a t f) := by
  obtain ⟨A, j⟩ := h.jet
  have r := prim_reg h.reg
  refine ⟨r, max ‖l.b - l.a‖ l.width * A, fun t ht => ?_⟩
  have m := l.openU.mem_nhds (l.within ht)
  refine .of_deriv (r.regAt m) (j t ht)
    (Eventually.mono m fun _ hs =>
      (hasDerivWithinAt_intervalIntegral l.ord h.reg.ni l.left hs).hasDerivAt
        (l.openU.mem_nhds hs)) ?_ ?_
  · refine (norm_intervalIntegral_le (h.reg.ni.mono ((l.to_mem ht).trans l.within))
      (fun _ hx => (j _ (l.to_mem ht hx)).norm)).trans ?_
    exact mul_le_mul_of_nonneg_right ((norm_mono (sub_nonneg.mpr ht.1)
      (sub_le_sub_right ht.2 _)).trans (le_max_left ..)) (j _ ht).nonneg
  · exact fun _ hv => mul_le_mul_of_nonneg_right (le_max_of_le_right hv) (j t ht).nonneg

end Soft

lemma Beat.mean (h : l.Beat f) : intervalIntegral l.a l.b f =
    0 := by simpa using h.blind (Soft.const 1)

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

namespace Beat

lemma zero : l.Beat (fun _ => (0 : X)) where
  reg := .const _
  blind _ := by simp

omit [ModelVectorSpace X X₀] in
lemma of_eq (h : l.Beat f) (rg : RegularOn g l.U) (e : EqOn g f l.span) : l.Beat g where
  reg := rg
  blind hu := by
    refine (intervalIntegral_congr ?_).trans (h.blind hu)
    rw [uIcc_of_le l.order]
    exact fun _ ht => congrArg (_ • ·) (e ht)

omit [ModelVectorSpace X X₀] in
lemma congr (h : l.Beat f) (e : EqOn g f l.U) : l.Beat g :=
  h.of_eq (h.reg.congr e) (e.mono l.within)

lemma map (h : l.Beat f) {L : X →L[𝓡] Y} (hL : NearlyInternal L) :
    l.Beat (fun t => L (f t)) where
  reg := (regular_dcLinear L hL).after h.reg
  blind hu := by
    simp_rw [← map_smul]
    exact (intervalIntegral_map (hu.ni.smul h.ni) hL).trans
      ((congrArg L (h.blind hu)).trans (map_zero _))

lemma linear [FiniteDimensional 𝓡 X] (h : l.Beat f) (L : X →ₗ[𝓡] Y) :
    l.Beat (fun t => L (f t)) :=
  h.map (NearlyInternalOn.id.clm L.toContinuousLinearMap)

lemma add (h : l.Beat f) (k : l.Beat g) : l.Beat (fun t => f t + g t) where
  reg := h.reg.add k.reg
  blind hu := by
    simp_rw [smul_add]
    rw [intervalIntegral_add (hu.ni.smul h.ni) (hu.ni.smul k.ni), h.blind hu, k.blind hu, zero_add]

lemma smul (h : l.Beat f) (k : l.Soft φ) : l.Beat (fun t => φ t • f t) where
  reg := k.reg.smul h.reg
  blind hu := by simpa only [smul_eq_mul, mul_smul] using h.blind (k.smul hu)

lemma sum {ι : Type*} (s : Finset ι) {f : ι → 𝓡 → X} (h : ∀ i ∈ s, l.Beat (f i)) :
    l.Beat (fun t => ∑ i ∈ s, f i t) := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f l.Beat (fun _ _ => add) zero h

lemma neg (h : l.Beat f) : l.Beat (fun t => -f t) := by simpa using h.smul (Soft.const (-1))
lemma sub (h : l.Beat f) (k : l.Beat g) : l.Beat (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma smul' (h : l.Beat φ) (k : l.Soft f) : l.Beat (fun t => φ t • f t) where
  reg := h.reg.smul k.reg
  blind {g} u := by
    obtain ⟨L, hl, -, e⟩ := ModelVectorSpace.dc_norming
      (intervalIntegral l.a l.b (fun t => g t • φ t • f t))
    rw [← norm_eq_zero, ← e, ← intervalIntegral_map (u.ni.smul (h.ni.smul k.ni)) hl]
    simpa only [map_smul, smul_eq_mul, mul_comm, norm_eq_zero] using
      (h.smul (k.map hl)).blind u

lemma vary [FiniteDimensional 𝓡 X] (h : l.Beat f) (L : 𝓡 → X →ₗ[𝓡] Y)
    (hl : ∀ x, l.Soft (fun t => L t x)) : l.Beat (fun t => L t (f t)) := by
  let b := Module.finBasis 𝓡 X
  have n i : l.Beat (fun t => b.repr (f t) i • L t (b i)) :=
    (h.linear (b.coord i)).smul' (hl _)
  refine (sum Finset.univ (fun i _ => n i)).congr ?_
  intro t _
  simp_rw [← map_smul, ← map_sum, b.sum_repr]

lemma bilinear [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
    (h : l.Beat f) {g : 𝓡 → Y} (k : l.Soft g) (L : X →ₗ[𝓡] Y →ₗ[𝓡] Z) :
    l.Beat (fun t => L (f t) (g t)) :=
  h.vary (fun t => L.flip (g t)) (fun x => k.linear (L x))

lemma primitive (h : l.Beat f) : l.Beat (fun t => intervalIntegral l.a t f) where
  reg := prim_reg h.reg
  blind k := by
    have e := intervalIntegral_parts k.primitive.ni k.ni ((prim_reg h.reg).ni.mono l.closed) h.ni
      (fun _ => hasDerivWithinAt_intervalIntegral ordConnected_uIcc k.ni left_mem_uIcc)
      (fun _ => hasDerivWithinAt_intervalIntegral ordConnected_uIcc h.ni left_mem_uIcc)
    rw [h.blind k.primitive, h.mean] at e
    simpa using e.symm

/-! ### Gain

Smooth the truncation boundary without disturbing anything farther
than distance `width`. -/

lemma norm_primitive (h : l.Beat f) {A : ℝ} (ha : ∀ t ∈ l.span, ‖f t‖ ≤ A)
    (ht : t ∈ l.span) : ‖intervalIntegral l.a t f‖ ≤ l.width * A := by
  have n := (norm_nonneg _).trans (ha _ ht)
  set d := cpowN (Real.log l.width)
  have p : 0 < d := cpowN_pos _
  have w : ‖d‖ = l.width := norm_cpowN_log l.pos
  let g := cramp (t - d) d
  have j s : JetBound l.step g s 1 := cramp.jetNorm w.ge
  have b := h.smul (show l.Soft g from ⟨(cramp.reg _ _).mono (subset_univ _), 1, fun s _ => j s⟩)

  have left := l.ord.uIcc_subset l.left (l.within ht)
  have right := l.ord.uIcc_subset (l.within ht) l.right
  have e : intervalIntegral l.a t f = intervalIntegral l.a t (fun s => g s • f s) := by
    apply add_right_cancel (b := intervalIntegral t l.b (fun s => g s • f s))
    rw [intervalIntegral_add_adjacent (b.reg.ni.mono left)
      (b.reg.ni.mono right), b.mean, intervalIntegral_congr (g := f)
      (a := t) (b := l.b), intervalIntegral_add_adjacent
        (h.reg.ni.mono left) (h.reg.ni.mono right), h.mean]
    rw [uIcc_of_le ht.2]
    intro s hs
    simp only [show g s = 1 from cramp.right p (by simpa using hs.1), one_smul]

  rw [e]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  refine norm_intervalIntegral_le_of_center (b.reg.ni.mono left) t (fun s hs => ?_)
  rcases le_total s (t - d) with hs'|hs'
  · rw [show g s = 0 from cramp.left p hs', zero_smul, norm_zero, mul_zero]
    exact mul_nonneg l.pos.le n
  have r := ha s (l.to_mem ht hs)
  rw [uIcc_of_le ht.1] at hs
  rw [norm_sub_rev, norm_smul, ← w]
  exact mul_le_mul (norm_mono (sub_nonneg.mpr hs.2) (by linarith))
    ((mul_le_of_le_one_left (norm_nonneg _) (j s).norm).trans r) (by positivity) (norm_nonneg _)

/-! ### Spatial derivatives

Time first, space second.
-/

variable {F : 𝓡 × Y → X} {S : Set Y} [FiniteDimensional 𝓡 Y]

lemma cds_slice (r : RegularOn F (l.U ×ˢ S)) (o : IsOpen S)
    (h : ∀ y ∈ S, l.Beat (fun t => F (t, y))) {y} (hy : y ∈ S) (ds : List Y) :
    l.Beat (fun t => cds univ ds (fun z => F (t, z)) y) := by
  have m := o.mem_nhds hy
  refine ⟨(r.sliceCds_right_open (l.openU.prod o) ds).comp (RegularOn.id.prod (.const y))
    (fun _ ht => ⟨ht, hy⟩), ?_⟩
  intro g k
  let f (z : Y) (t : 𝓡) := g t • F (t, z)
  have a : RegularOn (fun p => f p.1 p.2) (S ×ˢ uIcc l.a l.b) :=
    (k.reg.comp RegularOn.id.snd (fun _ hp => l.closed hp.2)).smul
      (r.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hp => ⟨l.closed hp.2, hp.1⟩))
  have e : (fun z => intervalIntegral l.a l.b (f z)) =ᶠ[𝓝 y] fun _ => 0 :=
    Eventually.mono m (fun z hz => (h z hz).blind k)

  calc
    _ = intervalIntegral l.a l.b (fun t => cds univ ds (fun z => f z t) y) := by
      refine intervalIntegral_congr (fun t ht => ?_)
      have p := l.closed ht
      have c : RegularOn (fun z => F (t, z)) S :=
        r.comp ((RegularOn.const t).prod RegularOn.id) (fun _ hz => ⟨p, hz⟩)
      exact ((c.regAt m).cdr.cds_const_smul _ ds).symm
    _ = 0 := (a.cds_intervalIntegral_const_open o hy ds).symm.trans (cds_zero_near e ds)

end Beat

/-! ### A tower criterion -/

/-- A tower of closed primitives bounded geometrically with ratio
finer than the loop width implies invisibility on the loop. -/
theorem Beat.of_tower {f : ℕ → 𝓡 → X}
    (h : ∀ n, RegularOn (f n) l.U)
    (df : ∀ n t, t ∈ l.span → HasDerivAt (f (n + 1)) (f n t) t)
    (left : ∀ n, f (n + 1) l.a = 0) (right : ∀ n, f (n + 1) l.b = 0)
    {r : ℝ} (bound : ∀ n t, t ∈ l.span → ‖f (n + 1) t‖ ≤ r ^ n)
    (rate : r < l.width) : l.Beat (f 0) := by
  refine ⟨h 0, ?_⟩
  intro g k
  obtain ⟨A, j⟩ := k.jet
  let d := cpowN (Real.log l.width)
  have w : ‖d‖ = l.width := norm_cpowN_log l.pos
  let u n := cds univ (List.replicate n d) g
  have step n : u (n + 1) = dirDerivWithin univ d (u n) := by
    unfold u
    rw [List.replicate_succ, cds_cons]
  have reg n : RegularOn (u n) l.U := k.reg.cds_univ l.openU _
  let pair n := intervalIntegral l.a l.b (fun t => u n t • f n t)

  have i n := (reg n).ni.mono l.closed
  have p n := (h n).ni.mono l.closed
  have eq n : ‖pair n‖ = l.width ^ n * ‖pair 0‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : d • pair n = -pair (n + 1) := by
        have dg t (ht : t ∈ uIcc l.a l.b) :
            HasDerivWithinAt (fun s => d * u n s) (u (n + 1) t) (uIcc l.a l.b) t := by
          rw [step, dirDerivWithin_as_smul_deriv]
          have z := (reg n).regAt (l.openU.mem_nhds (l.closed ht))
          exact (z.diff.hasDerivAt.const_mul d).hasDerivWithinAt
        unfold pair
        rw [← intervalIntegral_smul ((i n).smul (p n))]
        simp_rw [← mul_smul]
        rw [intervalIntegral_parts ((NearlyInternalOn.const d).mul (i n))
          (i (n + 1)) (p (n + 1)) (p n) dg ?_,
          right, left, smul_zero, smul_zero, sub_zero, zero_sub]
        exact fun _ ht => (df _ _ ((uIcc_of_le l.order).subset ht)).hasDerivWithinAt
      rw [← norm_neg, ← e, norm_smul, ih, w, pow_succ', mul_assoc]

  change pair 0 = 0
  rw [← norm_le_zero_iff, ← mul_le_mul_iff_right₀ l.pos, mul_zero]
  have n : 0 ≤ r := by
    simpa using (norm_nonneg _).trans (bound 1 l.a ⟨le_rfl, l.order⟩)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg n l.pos.le) ((div_lt_one l.pos).mpr rate)).const_mul (‖l.b - l.a‖ * A)
  rw [mul_zero] at lim
  refine ge_of_tendsto lim (Eventually.of_forall fun n => ?_)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos l.pos _),
    mul_comm, ← mul_assoc, ← pow_succ, ← eq, mul_assoc]
  refine norm_intervalIntegral_le ((i (n + 1)).smul (p (n + 1))) ?_
  rw [uIcc_of_le l.order]
  intro t ht
  rw [norm_smul]
  exact mul_le_mul ((j t ht).bound _ (fun _ hv => (List.mem_replicate.mp hv).2.symm ▸ w.le))
    (bound n t ht) (norm_nonneg _) (j t ht).nonneg

end Loop
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
