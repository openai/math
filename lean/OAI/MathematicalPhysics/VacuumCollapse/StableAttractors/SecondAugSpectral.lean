module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm.WaveSpectralFredholmDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SpectralMemo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.NearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Join -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralRealExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Augmented return operator: spectral theory [V F5]

The monodromy acts on ambient data (including exterior junk:
it projects at the input). See `Second.Aug.State`.

* `mono_quasi`, both ordinary and along `Near`
* level compatibility: `lower_mono`, `lower_outerProj`, `jump_has`
* `stable_iff`: the snapshot condition iff exponential stability
* `controlled_iff`: the snapshot condition iff solvability of any
  seam jump by a combination of initial data and profile
* `Controlled.grid`: can then set up a square bordered system
  with trivial kernel (feedback in `design`)
* `Grid.Works.border`: thus an isomorphism, even at higher levels
* `grid_cycle` and other results on periodic solutions
* `Near.stable`, `Near.works`: openness of stability, persistence
  of the grid

The `jump_has`, `Grid.Works.border`, `Near.works` results are
imported from `NearAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Reality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Check equality of complex operators by testing on the real space. -/
theorem clm_ext (R : Reality E) {f g : E →L[ℂ] F}
    (h : ∀ x : R.real, f x = g x) : f = g := /-impl-/ by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← R.re_add_I_im x, map_add, map_smul, map_add g, map_smul g, h, h]

theorem map_re (R : Reality E) (S : Reality F) (A : E →L[ℂ] F)
    (h : ∀ x, A (R.conj x) = S.conj (A x)) (x : E) :
    A (R.reEnd x) = S.reEnd (A x) := /-impl-/ by
  change A (R.re x) = (S.re (A x)).val
  rw [Reality.coe_re, Reality.coe_re, A.map_smul_of_tower, map_add, h]

end Reality
end

namespace Aug

open Set Filter
open Source (Config controlProfiles)
open scoped SpectralMemo
open Aug renaming work_working → wk, five_work → five -- internal

variable {c : Config} {p : Play c} {k j n : ℕ}

/-- Inclusion to a lower level. -/
abbrev lower (c : Config) (h : j ≤ k) : Space c k →L[ℂ] Space c j :=
  (level c).incl (Nat.cast_le.mpr h)

/-- Real linearized return operator. -/
def Play.monoR (p : Play c) (k : ℕ) : RealSpace c k →L[ℝ] RealSpace c k :=
  let R := (level c).reality k
  R.re.comp (((p.mono k).restrictScalars ℝ).comp R.real.subtypeL)

/-! ## Level comparison -/

theorem lower_dense (c : Config) (h : j ≤ k) : DenseRange (lower c h) := /-impl-/ by
  apply ((level c).dense_fast j).mono
  exact fun _ hx => ⟨⟨_, hx k⟩, rfl⟩

variable [c.Ready]

namespace Play.Host

variable (hp : p.Host) (hk : Working c k)
include hp hk

theorem monoR_coe (x : RealSpace c k) : (p.monoR k x).val = p.mono k x.val := /-impl-/ by
  let R := (level c).reality k
  have hr : p.mono k x.val ∈ R.real :=
    R.mem_real.mpr ((hp.mono_conj hk x.val).symm.trans
      (congrArg (p.mono k) (R.mem_real.mp x.property)))
  exact congrArg Subtype.val (R.re_coe ⟨_, hr⟩)

theorem monoR_raw (x : RealSpace c k) : (p.monoR k x).raw = p.mon x.raw := /-impl-/
  (congrArg HScale.Space.val (hp.monoR_coe hk x)).trans (hp.mono_val hk _)

theorem lower_mono (hj : Working c j) (h : j ≤ k) :
    (lower c h).comp (p.mono k) = (p.mono j).comp (lower c h) := /-impl-/
  ContinuousLinearMap.ext fun x =>
    HScale.Space.ext ((hp.mono_val hk x).trans (hp.mono_val hj (lower c h x)).symm)

theorem mono_pow_val (n : ℕ) (x : Space c k) :
    ((p.mono k ^ n) x).val = p.mon^[n] x.val := /-impl-/ by
  have h : Function.Semiconj HScale.Space.val (p.mono k) p.mon := hp.mono_val hk
  rw [FunLike.coe_pow_eq_iterate, h.iterate_right]

end Play.Host

/-! ## Quasicompactness -/

namespace Near

variable {q : ℋ (Play c)} (h : Near p q) (hp : p.Host)
include h hp

/-- Quasi-compactness at radius one, with the power estimate
and strong-star convergence along `Near`. -/
theorem mono_quasi (hk : Working c k) :
    QuasiCompactAt (fun i => (@q i).mono k) curU (p.mono k) 1 := /-impl-/ by
  obtain ⟨n, ⟨R, hpos, hR⟩, hn⟩ := ((h.high_pass hp hk (by norm_num : (0 : ℝ) < 1/2)).and
    (eventually_gt_atTop 0)).exists
  have h₁ : (k : ℝ) < k+1 := lt_add_one _
  let S := level c
  let K := (S.incl h₁.le).comp (S.op_cut_up hpos h₁.le).clm
  have hK : IsCompactOperator K := ((level_proper c).compact_incl h₁).comp_clm _
  refine QuasiCompactAt.of_high (h.mono_star hp hk) zero_lt_one hn hK (c := 1/2) (by norm_num) ?_
  evt [h.host hp, hR] with hq hR
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [mul_apply_eq_comp, sub_apply, HScale.Space.norm_def, hq.mono_pow_val hk]
  exact hR.norm_le x.property

end Near

namespace Play.Host

variable (hp : p.Host) (hk : Working c k)
include hp hk

theorem mono_quasi : QuasiCompact (p.mono k) 1 := /-impl-/ ((Near.refl hp).mono_quasi hp hk).base

/-- In particular the periodic jump has index zero (over the reals too). -/
theorem monoR_fredholm : Fredholm (1 - p.monoR k) 0 := /-impl-/ by
  let R := (level c).reality k
  refine R.fredholm_real R (1 - p.mono k)
    (fun x => congrArg (x.val - ·) (hp.monoR_coe hk x)) ?_
  simpa only [one_smul] using (hp.mono_quasi hk).fredholm (z := 1) (norm_one.ge)

theorem lower_outerProj (hj : Working c j) (h : j ≤ k) :
    (lower c h).comp (outerProj (p.mono k) 1) = (outerProj (p.mono j) 1).comp (lower c h) := /-impl-/
  (hp.mono_quasi hk).left.intertwine (hp.mono_quasi hj).left _ (hp.lower_mono hk hj h)

/-- Non-decaying modes have top working regularity. -/
theorem outer_has {x : Space c k} (hx : x ∈ (outerProj (p.mono k) 1).range) :
    x.val.Has (workHi c) := /-impl-/ by
  have hh : Working c (workHi c) := workHi_working
  rw [← (hp.mono_quasi hh).intertwine_range (hp.mono_quasi hk) _ (hp.lower_mono hh hk hk.2)
    (lower_dense _ _)] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.property

-- begin internal

omit hk [c.Ready] in
private theorem projL (v : State c) : p.project p.L v = p.project 0 v := by
  simpa only [Int.cast_one, one_mul, zero_add] using hp.stage.project_shift v 1 0

-- end internal

/-- Outer modes are projected even though we work ambiently. -/
theorem outer_project {x : Space c k} (hx : x ∈ (outerProj (p.mono k) 1).range) :
    p.project 0 x.val = x.val := /-impl-/ by
  rw [← (hp.mono_quasi hk).left.mul_outerInv] at hx
  obtain ⟨y, rfl⟩ := hx
  let z := outerInv (p.mono k) 1 y
  change p.project 0 (p.mono k z).val = (p.mono k z).val
  rw [hp.mono_val hk, ← hp.projL]
  exact hp.project_prop hk .step hp.stage.pos.le .zero z.property

/-! ## Stability criterion -/

-- begin internal

private theorem stable_lower (hj : Working c j) (h : j ≤ k) :
    IsStable (p.mono k) ↔ IsStable (p.mono j) := by
  rw [(hp.mono_quasi hk).isStable_iff, (hp.mono_quasi hj).isStable_iff]
  have hi : Function.Injective (lower c h) := (level c).incl_injective _
  rw [← ContinuousLinearMap.cancel_left' hi, hp.lower_outerProj hk hj h,
    ContinuousLinearMap.comp_zero]
  constructor
  · intro he
    apply DFunLike.coe_injective
    exact (lower_dense c h).equalizer (outerProj _ _).continuous continuous_const
      (congrArg DFunLike.coe he)
  · intro he; rw [he]; rfl

omit hk in
private theorem stable_work : p.Stable ↔ IsStable (p.mono (work c)) := by
  rw [hp.stable_iff_no_eigen]
  exact ⟨(hp.mono_quasi wk).isStable_of_no_eigen, fun h _ hz _ => h.no_eigen hz⟩

-- end internal

/-- Snapshot criterion agrees with exponential decay at any working level. -/
theorem stable_iff : p.Stable ↔ IsStable (p.mono k) := /-impl-/ by
  rw [hp.stable_work]
  rcases le_total k (work c) with h | h
  · exact hp.stable_lower wk hk h
  · exact (hp.stable_lower hk wk h).symm

end Play.Host

/-! ## Control criterion -/

-- begin internal

section
omit [c.Ready]

private theorem State.Real.add' {v w : State c} (hv : v.Real) (hw : w.Real) : (v+w).Real :=
  ((level c).bar_add _ _).trans (congrArg₂ (· + ·) hv hw)

private theorem State.Real.zero' : (0 : State c).Real := (level c).bar_zero

private theorem snap_sub (a b : Snap c ℝ) : (a-b).ofReal = a.ofReal - b.ofReal := by
  ext <;> exact Complex.ofReal_sub ..

end

namespace Play.Host

private def Control (p : Play c) (k : ℕ) :=
  ∀ v : State c, v.Has k → v.Real →
    ∃ (φ : Source.Profile) (w : State c), Source.Valid φ ∧ w.Has k ∧ w.Real ∧
      w - p.stepR (.ofProfile φ) w = v

-- Forward, solving for the jump represented by v: v may not be projected!
-- The snapshot condition sees only its projection. But if the return is r,
-- one can start with v+r and the solution is still the same on the domain,
-- thus the same ambient return r.

private theorem controlled_work (hp : p.Host) : p.Controlled ↔ Control p (work c) := by
  constructor
  · intro hc v hv hr
    have hd := State.decode_real five hv hr
    obtain ⟨φ, hφ, x, hlin, h₀, hjump⟩ := hc v.decode.re (show Snap.HasC _ _ _ from by
      rw [hd]
      exact Snap.hasC_iff.mpr ⟨_, hv, .refl ..⟩)
    have hh := hp.stage.holds_encode five h₀
    have hL := hp.stage.holds_back (hp.holds wk .step hp.stage.pos (.ofProfile hφ)
      hh.has hlin hh.agree (right_mem_Icc.mpr hp.stage.pos.le))
    have he := Snap.agree_real.mpr hjump
    rw [snap_sub, hd] at he
    have he' := he.add hL.agree
    rw [sub_add_cancel, ← State.decode_add five hv hL.has] at he'
    refine ⟨φ, _, hφ, hv.add hL.has, hr.add' (hL.real hp.stage five), sub_eq_iff_eq_add.mpr ?_⟩
    have hL' := hp.stage.holds_back (hp.holds wk .step hp.stage.pos (.ofProfile hφ)
      (hv.add hL.has) hlin he' (right_mem_Icc.mpr hp.stage.pos.le))
    exact congrArg (v + ·) (hL.unique hp.stage five hL')
  · intro hc b hb
    have hh := hp.stage.holds_encode five hb
    obtain ⟨φ, w, hφ, hw, hr, he⟩ := hc _ hh.has (hh.real hp.stage five)
    obtain ⟨hlin, h₀, -⟩ := hp.responseR wk .step hp.stage.pos (.ofProfile hφ) hw hr
    have hL := hp.stage.holds_back (hp.holds wk .step hp.stage.pos (.ofProfile hφ)
      hw hlin h₀ (right_mem_Icc.mpr hp.stage.pos.le))
    refine ⟨φ, hφ, _, hlin, Snap.hasC_iff.mpr ⟨_, hw, h₀⟩, Snap.agree_real.mp ?_⟩
    rw [snap_sub]
    refine (h₀.sub hL.agree).trans ?_
    rw [← State.decode_sub five hw hL.has]
    exact he.symm ▸ hh.agree.symm

end Play.Host

-- end internal

/-- Real inclusion to lower level. -/
def lowerR (c : Config) (h : j ≤ k) : RealSpace c k →L[ℝ] RealSpace c j :=
  ((level c).reality k).restrict ((level c).reality j) (lower c h)
    (fun _ => HScale.Space.ext rfl)

section
omit [c.Ready]

theorem RealSpace.ext {x y : RealSpace c k} (e : x.raw = y.raw) : x = y := /-impl-/
  Subtype.ext (HScale.Space.ext e)

theorem RealSpace.has (x : RealSpace c k) : x.raw.Has k := /-impl-/ x.val.property

theorem RealSpace.bundle (x : RealSpace c k) : x.raw.realBundle k = x := /-impl-/
  RealSpace.ext (State.raw_realBundle x.has x.real)

theorem lowerR_raw (h : j ≤ k) (x : RealSpace c k) :
    (lowerR c h x).raw = x.raw := /-impl-/ rfl

theorem lowerR_dense (c : Config) (h : j ≤ k) : DenseRange (lowerR c h) := /-impl-/ by
  let R := (level c).reality j
  have hs : Function.Surjective R.re := fun x => ⟨_, R.re_coe x⟩
  refine (hs.denseRange.comp (lower_dense c h) R.re.continuous).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨((level c).reality k).re x, RealSpace.ext rfl⟩

-- begin internal

private theorem real_lift {v : State c} (hv : v.Has k) (hr : v.Real) :
    ∃ x : RealSpace c k, x.raw = v :=
  ⟨_, State.raw_realBundle hv hr⟩

-- end internal

end

namespace Play.Host

variable (hp : p.Host) (hk : Working c k)
include hp hk

/-- Assemble all control columns; also record agreement with the raw jump. -/
theorem exists_input :
    ∃ B : controlProfiles →ₗ[ℝ] RealSpace c k,
      (∀ φ, (B φ).raw = p.stepR (.ofProfile φ.val) 0) ∧
      (∀ φ x, ((1 - p.monoR k) x - B φ).raw = x.raw - p.stepR (.ofProfile φ.val) x.raw) := /-impl-/ by
  let u : controlProfiles →ₗ[ℝ] Feed ℝ := LinearMap.prod 0 (controlProfiles.subtype.prod 0)
  have hu (φ) : p.Admits k (u φ) := .ofProfile φ.property
  have hz := (level c).has_zero (k : ℝ)
  choose b h using fun φ =>
    real_lift (hp.stepR_has hk (hu φ) hz) (hp.stepR_real hk (hu φ) hz State.Real.zero')
  refine ⟨⟨⟨b, ?_⟩, ?_⟩, h, ?_⟩
  · intro φ ψ
    apply RealSpace.ext
    change (b _).raw = (b φ).raw + (b ψ).raw
    rw [h, h, h, map_add, ← hp.stepR_add hk (hu φ) hz (hu ψ) hz, zero_add]
  · intro a φ
    apply RealSpace.ext
    change (b _).raw = a • (b φ).raw
    rw [h, h, map_smul, ← hp.stepR_smul hk (hu φ) hz, smul_zero]
  · intro φ x
    change x.raw - (p.monoR k x).raw - (b φ).raw = x.raw - p.stepR (u φ) x.raw
    rw [hp.monoR_raw hk, h, hp.stepR_split hk (hu φ) x.has, sub_sub, add_comm]

-- begin internal
-- Feedback: dense jumps already allow a finite-dimensional correction
-- (M reads the state, K controls the profile) making the jump bijective.

omit hp hk in
private theorem design {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [AddCommGroup F] [Module ℝ F] {A : E →L[ℝ] E} (hA : Fredholm A 0) (B : F →ₗ[ℝ] E)
    (hd : Dense {y | ∃ x z, A x - B z = y}) :
    ∃ (n : ℕ) (K : X n →ₗ[ℝ] F) (M : E →L[ℝ] X n),
      Function.Bijective (A.toLinearMap - B.comp (K.comp M.toLinearMap)) := by
  obtain ⟨n, z, q, hb⟩ := hA.correct B id (by
    refine hd.mono ?_
    rintro _ ⟨x, z, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)))
    (fun _ _ => SeparatingDual.eq_zero_of_forall_dual_eq_zero)
  let K := Fintype.linearCombination ℝ z
  let M := ContinuousLinearMap.pi q
  refine ⟨n, K, M, ?_⟩
  specialize hb (-1) (by simp)
  change Function.Bijective (fun x => A x - B (K (M x)))
  simp only [K, Fintype.linearCombination_apply, map_sum, map_smul]
  simp only [neg_one_smul, ← sub_eq_add_neg] at hb
  exact hb

-- Descend by density. Lift by jump_has since profile controls are high.

private theorem control_lower (hj : Working c j) (h : j ≤ k) :
    Control p k ↔ Control p j := by
  constructor
  · intro hc v hv hr
    obtain ⟨x, rfl⟩ := real_lift hv hr
    obtain ⟨B, -, hB⟩ := hp.exists_input hj
    obtain ⟨_, K, M, hb⟩ := design (hp.monoR_fredholm hj) B ((lowerR_dense c h).mono (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨φ, w, hφ, hw, hr, he⟩ := hc _ y.has y.real
      obtain ⟨z, rfl⟩ := real_lift (hw.lower (Nat.cast_le.mpr h)) hr
      exact ⟨z, ⟨φ, hφ⟩, RealSpace.ext ((hB _ z).trans he)⟩))
    obtain ⟨y, rfl⟩ := hb.2 x
    exact ⟨_, _, (K (M y)).property, y.has, y.real, (hB _ y).symm⟩
  · intro hc v hv hr
    obtain ⟨φ, w, hφ, hw, hr', he⟩ := hc v (hv.lower (Nat.cast_le.mpr h)) hr
    refine ⟨φ, w, hφ, hp.jump_has hj hw hk ?_, hr', he⟩
    rw [hp.stepR_split hj (.ofProfile hφ) hw, add_comm, ← sub_sub] at he
    rw [sub_eq_iff_eq_add.mp he]
    exact hv.add (hp.stepR_has hk (.ofProfile hφ) ((level c).has_zero _))

-- end internal

/-- Snapshot control criterion iff solvability of any real
ambient jump, at any working level. -/
theorem controlled_iff :
    p.Controlled ↔ ∀ v : State c, v.Has k → v.Real →
      ∃ (φ : Source.Profile) (w : State c), Source.Valid φ ∧ w.Has k ∧ w.Real ∧
        w - p.stepR (.ofProfile φ) w = v := /-impl-/ by
  change _ ↔ Control p k
  rw [hp.controlled_work]
  rcases le_total k (work c) with h | h
  · exact hp.control_lower wk hk h
  · exact (hp.control_lower hk wk h).symm

end Play.Host

/-! ## From control to a working grid -/

namespace Play

/-- Design a grid on a quotient of the seam data:
* observation factors through quotient,
* bordered jump problem has trivial kernel there.

Used with the unstable projection to pass to restricted domains. -/
theorem Controlled.sensor (hc : p.Controlled) (hp : p.Host)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (π : RealSpace c (work c) →L[ℝ] U) (D : U →L[ℝ] U)
    (hπ : Function.Surjective π)
    (hi : ∀ x, π (p.monoR (work c) x) = D (π x))
    (hf : Fredholm (1 - D) 0) :
    ∃ (n : ℕ) (g : Grid c n),
      (∀ z, Source.Valid (g.knob z)) ∧
      (∀ x x' z, π x = π x' → g.observe (x, z) = g.observe (x', z)) ∧
      ∀ x z, g.observe (x, z) = 0 → ∃ y : RealSpace c (work c),
        y.raw = p.stepR (g.control z) x.raw ∧ (π y = π x → π x = 0 ∧ z = 0) := /-impl-/ by
  obtain ⟨B, -, hB⟩ := hp.exists_input wk
  let b := π.toLinearMap.comp B
  have jump x φ : (1 - D) (π x) - b φ = π ((1 - p.monoR (work c)) x - B φ) := by
    change π x - D (π x) - π (B φ) = π (x - p.monoR (work c) x - B φ)
    rw [map_sub, map_sub, hi]
  obtain ⟨n, K, M, hb⟩ := Host.design hf b (dense_univ.mono fun u _ => by
    obtain ⟨y, rfl⟩ := hπ u
    obtain ⟨φ, w, hφ, hw, hr, he⟩ := hp.controlled_work.mp hc _ y.has y.real
    obtain ⟨x, rfl⟩ := real_lift hw hr
    exact ⟨π x, ⟨φ, hφ⟩, (jump x _).trans (congrArg _ (RealSpace.ext ((hB _ x).trans he)))⟩)
  let g : Grid c n := ⟨controlProfiles.subtype.comp K, (M.comp π).coprod (-1)⟩
  refine ⟨n, g, fun z => (K z).property, fun _ _ z => congrArg (fun u => M u + -z), ?_⟩
  intro x z ho
  let w := (1 - p.monoR (work c)) x - B (K z)
  refine ⟨x - w, ?_, fun he => ?_⟩
  · change x.raw - w.raw = _
    rw [show w.raw = _ from hB _ x, sub_sub_cancel]
    rfl
  have hm : M (π x) = z := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact ho)
  rw [map_sub, sub_eq_self] at he
  have hz : π x = 0 := by
    apply hb.1
    rw [map_zero]
    change (1 - D) (π x) - b (K (M (π x))) = 0
    rw [hm, jump]
    exact he
  exact ⟨hz, by rw [← hm, hz, map_zero]⟩

/-- A finite-dimensional set of profile knobs plus observations is enough. -/
theorem Controlled.grid (hc : p.Controlled) (hp : p.Host) :
    ∃ (m : ℕ) (g : Grid c m), g.Works p := /-impl-/ by
  obtain ⟨m, g, hv', _, hi⟩ := hc.sensor hp (.id ..) _ (fun x => ⟨x, rfl⟩)
    (fun _ => rfl) (hp.monoR_fredholm wk)
  refine ⟨m, g, hv', fun z v hv hr he ho => ?_⟩
  obtain ⟨x, rfl⟩ := real_lift hv hr
  rw [Grid.read, x.bundle] at ho
  obtain ⟨y, hy, e⟩ := hi x z ho
  obtain ⟨hx, hz⟩ := e (RealSpace.ext (hy.trans he))
  exact ⟨congrArg RealSpace.raw hx, hz⟩

theorem Stable.grid (hs : p.Stable) (hp : p.Host) : (Grid.empty c).Works p := /-impl-/ by
  refine ⟨fun _ => Source.Valid.zero, ?_⟩
  intro z v hv _ he _
  let x : Space c (work c) := ⟨v, hv⟩
  have hx := ((hp.stable_iff wk).mp hs).fixed_eq_zero
    (HScale.Space.ext ((hp.mono_val wk x).trans he))
  exact ⟨congrArg HScale.Space.val hx, Subsingleton.elim ..⟩

end Play

/-! ## Solving with a grid -/

/-- Invertibility of bordered seam jump. -/
theorem Grid.Works.solve {g : Grid c n} (hg : g.Works p) (hp : p.Host)
    (hk : Working c k) (hk₀ : work c ≤ k)
    {b : State c} (hb : b.Has k) (hb' : b.Real) (y : X n) :
    ∃ (z : X n) (v : State c), v.Has k ∧ v.Real ∧
      v - p.stepR (g.control z) v = b ∧ g.read v z = y := /-impl-/ by
  obtain ⟨B, hB⟩ := hg.border hp hk hk₀
  obtain ⟨x, rfl⟩ := real_lift hb hb'
  obtain ⟨a, ha⟩ := B.surjective (x, y)
  specialize hB a
  rw [ha] at hB
  exact ⟨a.2, _, a.1.has, a.1.real, hB.1.symm, hB.2.symm⟩

theorem Grid.Works.controlled {g : Grid c n} (hg : g.Works p) (hp : p.Host) :
    p.Controlled := /-impl-/ by
  refine (hp.controlled_iff wk).mpr fun v hv hr => ?_
  obtain ⟨z, w, hw, hr', he, -⟩ := hg.solve hp wk le_rfl hv hr 0
  exact ⟨_, w, hg.valid z, hw, hr', he⟩

namespace Play

namespace Host
variable (hp : p.Host)
include hp

theorem controlled_iff_exists_grid : p.Controlled ↔ ∃ (n : ℕ) (g : Grid c n), g.Works p := /-impl-/
  ⟨fun hc => hc.grid hp, by rintro ⟨_, _, hg⟩; exact hg.controlled hp⟩

end Host

theorem Stable.controlled (hs : p.Stable) (hp : p.Host) : p.Controlled := /-impl-/
  (hs.grid hp).controlled hp

/-! ## Linear periodic solutions -/

variable {u : Feed ℝ} {x y : Run c ℝ}

theorem LinOrbit.snap_periodic' (hx : p.LinOrbit u x) (hp : p.Host) :
    Function.Periodic (p.linSnap u x) p.L := /-impl-/ by
  intro t
  have he := hp.linSnap_shift 1 u x t
  have hs : x.shift p.L = x := Prod.ext (funext hx.g) (funext hx.slots)
  rw [Int.cast_one, one_mul, hs] at he
  exact he.symm

/-- Stationary solution seam is a fixed point. -/
theorem LinOrbit.step (hx : p.LinOrbit u x) (hp : p.Host) (hu : p.Admits (work c) u) :
    p.stepR u (p.linState u x 0) = p.linState u x 0 := /-impl-/ by
  have hh := hp.stage.holds_encode five hx.data
  have hL := hp.stage.holds_back (hp.holds wk .step hp.stage.pos hu hh.has
    (hx.lin.mono (subset_univ _)) hh.agree (right_mem_Icc.mpr hp.stage.pos.le))
  have hper := hx.snap_periodic' hp 0
  rw [zero_add] at hper
  rw [hper] at hL
  exact hL.unique hp.stage five hh

/-- Linear periodic solutions have high data if the forcing does. -/
theorem LinOrbit.data_high (hx : p.LinOrbit u x) (hp : p.Host)
    (hk : Working c k) (h : p.Admits (max (work c) k) u) (t : ℝ) :
    (p.linSnap u x t).Has (p.slice t) k := /-impl-/ by
  have hu := h.lower (le_max_left _ _)
  have hh := hp.stage.holds_encode five hx.data
  have hv : (p.linState u x 0).Has k := by
    refine hp.jump_has wk hh.has hk ?_
    have he := (hp.stepR_split wk hu hh.has).symm.trans (hx.step hp hu)
    rw [← eq_sub_iff_add_eq] at he
    change p.stepR u 0 = p.linState u x 0 - p.mon (p.linState u x 0) at he
    rw [← he]
    exact hp.stepR_has hk (h.lower (le_max_right _ _)) ((level c).has_zero _)
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp.stage.pos t 0
  rw [zero_add] at hm
  have h' := (hp.holds hk .step hp.stage.pos (h.lower (le_max_right _ _)) hv
    (hx.lin.mono (subset_univ _)) hh.agree (Ico_subset_Icc_self hm)).hasC
  have ha := (hx.snap_periodic' hp).zsmul m t
  rw [ha, hp.stage.echo.zsmul m t] at h'
  exact h'

/-- Periodic solution for modified feed by adding a knob control. -/
theorem grid_cycle {g : Grid c n} (hg : g.Works p) (hp : p.Host)
    (hu : p.Admits (work c) u) (hf : Cyl.Periodic u.force p.L) :
    ∃ z x, p.LinOrbit (u + g.control z) x ∧
      g.read (p.linState (u + g.control z) x 0) z = 0 ∧ p.Reg univ (4*c.W) x := /-impl-/ by
  have hz := (level c).has_zero (work c)
  obtain ⟨z, v, hv, hr, he, hread⟩ := hg.solve hp wk le_rfl (hp.stepR_has wk hu hz)
    (hp.stepR_real wk hu hz State.Real.zero') 0
  have hc : p.Admits (work c) (g.control z) := .ofProfile (hg.valid _)
  have hf' : Cyl.Periodic (u + g.control z).force p.L := by
    change Cyl.Periodic (u.force + 0) _
    rw [add_zero]
    exact hf
  have he' := hp.stepR_add wk hu hz hc hv
  rw [zero_add, ← sub_eq_iff_eq_add.mp he] at he'
  obtain ⟨x, hl, hh, h₁, h₂, hreg⟩ := hp.cycle_high wk (hu.add hc) hf' hv hr he'
  refine ⟨z, x, ⟨hl, hh.hasC, h₁, h₂⟩, ?_, hreg⟩
  rw [linState, hh.encode_eq hp.stage five]
  exact hread

theorem Controlled.linOrbit (hc : p.Controlled) (hp : p.Host)
    (hu : p.Admits (work c) u) (hf : Cyl.Periodic u.force p.L) :
    ∃ (φ : Source.Profile) (x : Run c ℝ),
      Source.Valid φ ∧ p.LinOrbit (u + .ofProfile φ) x := /-impl-/ by
  obtain ⟨_, _, hg⟩ := hc.grid hp
  obtain ⟨z, x, hx, -⟩ := grid_cycle hg hp hu hf
  exact ⟨_, x, hg.valid z, hx⟩

theorem Stable.linOrbit (hs : p.Stable) (hp : p.Host)
    (hu : p.Admits (work c) u) (hf : Cyl.Periodic u.force p.L) :
    ∃ x, p.LinOrbit u x := /-impl-/ by
  obtain ⟨z, x, hx, -⟩ := grid_cycle (hs.grid hp) hp hu hf
  change p.LinOrbit (u + 0) x at hx
  rw [add_zero] at hx
  exact ⟨_, hx⟩

-- begin internal

private theorem stable_state_inj (hs : p.Stable) (hp : p.Host)
    (hu : p.Admits (work c) u) {v w : State c} (hv : v.Has (work c)) (hw : w.Has (work c))
    (he : p.stepR u v = v) (he' : p.stepR u w = w) : v = w := by
  let x : Space c (work c) := ⟨v, hv⟩
  let y : Space c (work c) := ⟨w, hw⟩
  suffices x - y = 0 from congrArg HScale.Space.val (sub_eq_zero.mp this)
  apply ((hp.stable_iff wk).mp hs).fixed_eq_zero
  apply HScale.Space.ext
  rw [map_sub, HScale.Space.val_sub, HScale.Space.val_sub, hp.mono_val wk, hp.mono_val wk]
  rw [hp.stepR_split wk hu hv] at he
  rw [hp.stepR_split wk hu hw] at he'
  exact (add_sub_add_left_eq_sub _ _ _).symm.trans (congrArg₂ (· - ·) he he')

-- end internal

omit [c.Ready] in
theorem Host.to_lab (hp : p.Host) {y : X 4} (hy : y ∈ p.domain) :
    ∃ m : ℤ, y + m • (X.cons p.L 0 : X 4) ∈ p.lab p.block := /-impl-/ by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp.stage.pos (y 0) 0
  have he : m • (X.cons p.L 0 : X 4) = X.cons (m*p.L) 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [X.cons]
  rw [zero_add, zsmul_eq_mul] at hm
  refine ⟨m, ?_⟩
  rw [he, Charts.lab, hp.solves.charts.domain_shift hp.stage]
  exact ⟨hy, Ico_subset_Icc_self hm⟩

theorem Stable.unique (hs : p.Stable) (hp : p.Host)
    (hu : p.Admits (work c) u) (hx : p.LinOrbit u x) (hy : p.LinOrbit u y) :
    p.Same univ x y := /-impl-/ by
  have hh := hp.stage.holds_encode five hx.data
  have hh' := hp.stage.holds_encode five hy.data
  have he := stable_state_inj hs hp hu hh.has hh'.has (hx.step hp hu) (hy.step hp hu)
  have hb := hp.unique hp.stage.pos .step hu.profile (hx.lin.mono (subset_univ _))
    (hy.lin.mono (subset_univ _)) (Snap.agree_real.mp ((hh.agree_iff hp.stage five hh').mpr he))
  constructor
  · intro t _
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp.stage.pos t 0
    rw [zero_add] at hm
    rw [← hx.slots.zsmul m t, ← hy.slots.zsmul m t]
    exact hb.slots (Ico_subset_Icc_self hm)
  · intro z hz
    obtain ⟨m, hm⟩ := hp.to_lab ((Charts.lab _).mp hz).1
    rw [← Function.Periodic.zsmul hx.g m z, ← Function.Periodic.zsmul hy.g m z]
    exact hb.g hm

end Play

/-! ## Persistence -/

namespace Near

variable {q : ℋ (Play c)} (h : Near p q) (hp : p.Host)
include h hp

theorem stable (hs : p.Stable) : Ev q.Stable := /-impl-/ by
  evt [h.host hp, (h.mono_quasi hp wk).eventually_isStable ((hp.stable_iff wk).mp hs)] with hq ha
  exact (hq.stable_iff wk).mpr ha

theorem controlled (hc : p.Controlled) : Ev q.Controlled := /-impl-/ by
  obtain ⟨_, _, hg⟩ := hc.grid hp
  evt [h.host hp, h.works hp hg] with hq hg
  exact hg.controlled hq

end Near

end Aug

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
