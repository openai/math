module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SyntheticAxisAndKernel
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# Bounded discs and arc displacements

The primitive ingredients `s.c`, `b.ψ` in the memory formulas are
analytic in the sense of uniform discs. We give the resulting disc
and NI calculus including for normalized displacements `adh`. These
displacements are slope functions, with the value at zero filled in by
differentiation. For joint control including the scale variable, write
the slope as `ci` of directional derivatives. Bound those derivatives
by a second disc variable (`BDisc.param_dcoeff`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Memory

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem disc_smul {a : 𝓡 → 𝓡} {x : 𝓡 → X}
    (ha : BDisc a 1) (hx : BDisc x 1) : BDisc (fun z => a z • x z) 1 :=
  (ha.smul hx).weaken (one_mul _).le

theorem disc_mul {a b : 𝓡 → 𝓡}
    (ha : BDisc a 1) (hb : BDisc b 1) : BDisc (fun z => a z * b z) 1 :=
  disc_smul ha hb

/-- Bounded analytic variation about an unrestricted center. -/
def Varies (x : 𝓡 → X) (r : ℝ) : Prop :=
  BDisc (fun z => x z - x 0) r

namespace Varies
variable {x y : 𝓡 → X} {r : ℝ}

theorem const (x : X) (hr : 0 ≤ r) : Varies (fun _ => x) r :=
  BDisc.const' (by simpa)

theorem prod {f : 𝓡 → Y} (h : Varies x r) (hf : Varies f r) :
    Varies (fun z => (x z, f z)) r :=
  BDisc.prod h hf

theorem smul (h : Varies x r) (a : 𝓡) :
    Varies (fun z => a • x z) (‖a‖ * r) := by
  simpa only [Varies, smul_sub] using BDisc.const_smul h a

variable [IsUltrametricDist X]

theorem of_disc (h : BDisc x r) : Varies x r :=
  h.sub_same (BDisc.const' h.norm_zero_le)

theorem add (h : Varies x r) (hy : Varies y r) : Varies (fun z => x z + y z) r := by
  exact (BDisc.add_same h hy).congr (fun _ _ => (add_sub_add_comm ..).symm)

theorem line (x d : X) (hd : ‖d‖ ≤ r) :
    Varies (fun z => x + z • d) r :=
  (const _ ((norm_nonneg _).trans hd)).add (of_disc (by
    simpa only [one_mul] using BDisc.id.smul (BDisc.const' hd) (K := 𝓡)))

end Varies

variable [IsUltrametricDist X] [CompleteSpace X]
variable [IsUltrametricDist Y] [CompleteSpace Y]

theorem disc_varies {g : X → Y} {S} {r A : ℝ}
    (hg : DiscMap 𝓡 S {v | ‖v‖ ≤ r} g A)
    (hS : DiscRegion 𝓡 S {v | ‖v‖ ≤ r})
    {x : 𝓡 → X} (h : Varies x r) (hx : x 0 ∈ S) :
    BDisc (fun z => g (x z)) A := by
  simpa only [add_sub_cancel] using hg.bdisc_apply hS h (x := x 0)
    (by simpa only [sub_self, add_zero])

theorem disc_unit {g : X → Y}
    (hg : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} g 1)
    {x : 𝓡 → X} (h : Varies x 1) :
    BDisc (fun z => g (x z)) 1 :=
  disc_varies hg (DiscRegion.univ_norm one_pos) h trivial

end

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A primary map, with time parameter. -/
structure Arclaw (f : 𝓡 → X → Y) (w : ℝ) : Prop where
  pos : 0 < w
  ni : NearlyInternal (Function.uncurry f)
  disc : DiscMap 𝓡 univ {v | ‖v.1‖ ≤ w ∧ ‖v.2‖ ≤ 1} (Function.uncurry f) 1

namespace Arclaw
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]
variable {f : 𝓡 → X → Y} {w : ℝ}

theorem reg (hf : Arclaw f w) : Regular (Function.uncurry f) := by
  refine hf.disc.regOn ?_ hf.ni
  rw [← univ_prod_univ]
  exact (DiscRegion.univ_norm hf.pos).prod (DiscRegion.univ_norm one_pos)

theorem regular_slice (hf : Arclaw f w) (p) : Regular (f p) :=
  hf.reg.after ((RegularOn.const _).prod RegularOn.id)

theorem ni_deriv (hf : Arclaw f w) :
    NearlyInternal (fun p : 𝓡 × X × X => dirDerivWithin univ p.2.2 (f p.1) p.2.1) := by
  have hd := (hf.reg.tangent uniqueDiffOn_univ).ni
  rw [univ_prod_univ] at hd
  exact (hd.after ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod
    ((NearlyInternalOn.const 0).prod NearlyInternalOn.id.snd.snd))).congr fun _ _ =>
      hf.reg.atPoint.dirDerivWithin_right _

private theorem ni_slice (hf : Arclaw f w) (p x d) (r : 𝓡) :
    NearlyInternalOn (fun t : 𝓡 => dirDerivWithin univ d (f p) (x + t • (r • d))) (uIcc 0 1) :=
  hf.ni_deriv.after ((NearlyInternalOn.const _).prod
    (((NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (NearlyInternalOn.const _))).prod
      (NearlyInternalOn.const _)))

theorem adh_eq (hf : Arclaw f w) (p x d r) :
    adh (f p) x d r = intervalIntegral 0 1
      (fun t => dirDerivWithin univ d (f p) (x + t • (r • d))) := by
  by_cases h : r = 0
  · subst r
    simp [adh, intervalIntegral_const, dirDerivWithin_univ]
  rw [adh, ite_eq_right h, inv_smul_eq_iff₀ h, ← intervalIntegral_smul (hf.ni_slice ..)]
  simp_rw [← dirDerivWithin_smul_dir]
  exact (intervalIntegral_dirDerivWithin_segment (hf.regular_slice p).ni
    (hf.regular_slice p).diff (mapsTo_univ _ _)).symm

theorem ni_adh (hf : Arclaw f w) :
    NearlyInternal (fun p : 𝓡 × X × X × 𝓡 => adh (f p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [hf.adh_eq]
  refine NearlyInternalOn.ci (hf.ni_deriv.after
    (NearlyInternalOn.prod ?_ (NearlyInternalOn.prod ?_ ?_))) (.const _) (.const _)
  all_goals fun_prop

variable {p : 𝓡 → 𝓡} {x d : 𝓡 → X}

omit [FiniteDimensional 𝓡 X] in
theorem plot (hf : Arclaw f w) (hp : Varies p w) (hx : Varies x 1) :
    BDisc (fun z => f (p z) (x z)) 1 := by
  have : CompleteSpace X := ModelVectorSpace.complete
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine BDisc.diag (g := fun z t => f (p z) (x t)) ?_ ?_
  · exact fun t _ => disc_varies (g := fun q => f q (x t))
      (fun {q} _ {v} hv => (hf.disc (x := (q, x t)) (v := (v, 0)) trivial
        ⟨hv, (by simp : ‖(0 : X)‖ ≤ 1)⟩).congr fun _ _ => by simp)
      (DiscRegion.univ_norm hf.pos) hp trivial
  · exact fun z _ => disc_unit
      (fun {y} _ {v} hv => (hf.disc (x := (p z, y)) (v := (0, v)) trivial
        ⟨(by simpa using hf.pos.le : ‖(0 : 𝓡)‖ ≤ w), hv⟩).congr fun _ _ => by simp)
      hx

theorem plot_deriv (hf : Arclaw f w) (hp : Varies p w) (hx : Varies x 1)
    (hd : BDisc d 1) :
    BDisc (fun z => dirDerivWithin univ (d z) (f (p z)) (x z)) 1 := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine (BDisc.param_dcoeff (p := fun z t => f (p z) (x z + t • d z)) ?_ ?_ 1).congr ?_
  · exact fun _ ht => hf.plot hp (hx.add (.of_disc
      (disc_smul (BDisc.const' ht.le) hd)))
  · exact fun _ hz => hf.plot (.const _ hf.pos.le) (.line _ _ (hd.norm_le hz))
  · intro z _
    rw [dcoeff_one, dirDerivWithin_univ]
    exact HasDerivAt.deriv ((hf.regular_slice _).atPoint.diff.hasFDerivAt.hasLineDerivAt _)

theorem plot_adh (hf : Arclaw f w) (hp : Varies p w) (hx : Varies x 1)
    (hd : BDisc d 1) {r : 𝓡 → 𝓡} (hr : BDisc r 1) :
    BDisc (fun z => adh (f (p z)) (x z) (d z) (r z)) 1 := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  simp_rw [hf.adh_eq]
  refine (BDisc.ci (A := 1) ?_ ?_).weaken (by simp)
  · intro t ht
    exact hf.plot_deriv hp (hx.add (.of_disc
      (disc_smul (.const' (col_unit_le' ht)) (disc_smul hr hd)))) hd
  · exact fun _ _ => hf.ni_slice ..

end Arclaw
end

theorem b_arc {M : Memory} (hM : M.Good) (room) :
    Arclaw (M.b.ψ room) M.b.width :=
  ⟨hM.backdrop.pos, hM.backdrop.ni _, hM.backdrop.disc _⟩

theorem c_arc (s : Single) : Arclaw (fun _ => s.c) 1 where
  pos := one_pos
  ni := s.regular_c.ni.after NearlyInternalOn.id.snd
  disc _ _ _ hv := DiscMap.of_cjet (DiscRegion.univ_norm one_pos)
    s.regular_c (fun _ _ => s.jet_c _) trivial hv.2

theorem adh_periodic {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {g : X → Y} {v} (hp : Function.Periodic g v) (x d r) :
    adh g (x + v) d r = adh g x d r := by
  unfold adh
  rw [← fderiv_comp_add_right, show (fun p => g (p + v)) = g from funext hp,
    add_right_comm x v, hp, hp]

/-!
## Outer formulas on memory coordinates

Here treat memory coordinates as independent variables of the normalized
frame and kernel formulas. They range over unit balls. The terminal absolute
angle is unrestricted, with periodicity in that variable.
-/

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

theorem disc_mk3 {x : 𝓡 → AsymptoticVector2} {z : 𝓡 → 𝓡}
    (hx : BDisc x 1) (hz : BDisc z 1) :
    BDisc (fun t => mk3 (x t) (z t)) 1 :=
  (hx.prod hz).contract pair3.toLinearMap fun p => (norm_pair3 p).le

theorem varies_mk3 {x : 𝓡 → AsymptoticVector2} {z : 𝓡 → 𝓡}
    (hx : Varies x 1) (hz : Varies z 1) :
    Varies (fun t => mk3 (x t) (z t)) 1 :=
  (disc_mk3 hx hz).congr fun _ _ => mk3_sub ..

theorem disc_matmul {A B : 𝓡 → AsymptoticMatrix3} (ha : BDisc A 1) (hb : BDisc B 1) :
    BDisc (fun z => A z * B z) 1 :=
  (ha.disc.matMul hb.disc).bdisc fun _ hz =>
    (norm_matMul_le_of_le (ha.norm_le hz) (hb.norm_le hz)).trans_eq (one_mul _)

theorem disc_adj {A : 𝓡 → AsymptoticMatrix3} (ha : BDisc A 1) : BDisc (fun z => (A z).adjugate) 1 :=
  ha.disc.adjugate.bdisc fun _ hz =>
    (norm_adjugate_le _).trans (pow_le_one₀ (norm_nonneg _) (ha.norm_le hz))

private theorem shear_det (d) : (shear d).det = 1 := by
  simp [Matrix.det_fin_three, shear]

private theorem shear_ni {d : I → AsymptoticVector2} (hd : NearlyInternalOn d S) :
    NearlyInternalOn (fun i => shear (d i)) S := by
  refine NearlyInternalOn.of_entry fun a b => ?_
  simp only [shear, Matrix.add_apply, Matrix.of_apply]
  by_cases e : b = 2
  · simp only [ite_eq_left e]
    exact (NearlyInternalOn.const _).add ((NearlyInternalOn.mk3 hd (.const _)).apply _)
  · simp only [ite_eq_right e]
    exact NearlyInternalOn.const _

private theorem shear_disc {d : 𝓡 → AsymptoticVector2} (hd : BDisc d 1) :
    BDisc (fun t => shear (d t)) 1 := by
  have h := disc_mk3 hd (BDisc.const' (by simp : ‖(0 : 𝓡)‖ ≤ 1))
  refine BDisc.of_entry zero_le_one fun a b => ?_
  simp only [shear, Matrix.add_apply, Matrix.of_apply]
  have h₁ : ‖(1 : AsymptoticMatrix3) a b‖ ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  by_cases e : b = 2
  · simp only [ite_eq_left e]
    exact (BDisc.const' h₁).add_same (h.apply _)
  · simp only [ite_eq_right e, add_zero]
    exact BDisc.const' h₁

variable {M : Memory}

theorem axes_det (hM : M.Good) (room t y d z) :
    (M.axes room t y d z).det = 1 := by
  have mem : mk3 (M.P.sat y) z ∈ strip 1 :=
    ⟨hM.profile.sat_mem y 0, hM.profile.sat_mem y 1⟩
  rw [axes, Matrix.det_mul, shear_det, hM.backdrop.det room t mem, mul_one]

theorem axes_ni (hM : M.Good) (room)
    {t z : I → 𝓡} {y d : I → AsymptoticVector2}
    (ht : NearlyInternalOn t S) (hy : NearlyInternalOn y S)
      (hd : NearlyInternalOn d S) (hz : NearlyInternalOn z S) :
    NearlyInternalOn (fun i => M.axes room (t i) (y i) (d i) (z i)) S := by
  refine NearlyInternalOn.matMul (NearlyInternalOn.of_entry fun a b => ?_) (shear_ni hd)
  simp only [jacobianWithin_apply]
  exact ((b_arc hM room).ni_deriv.after
    (ht.prod ((NearlyInternalOn.mk3 (hM.profile.sat_ni.after hy) hz).prod (.const _)))).apply _

theorem axes_disc (hM : M.Good) (room)
    {t z : 𝓡 → 𝓡} {y d : 𝓡 → AsymptoticVector2}
    (ht : Varies t M.b.width) (hy : Varies y 1) (hd : BDisc d 1) (hz : Varies z 1) :
    BDisc (fun i => M.axes room (t i) (y i) (d i) (z i)) 1 := by
  refine disc_matmul (BDisc.of_entry zero_le_one fun a b => ?_) (shear_disc hd)
  simp only [jacobianWithin_apply]
  exact ((b_arc hM room).plot_deriv ht
    (varies_mk3 (.of_disc (disc_unit hM.profile.sat_disc hy)) hz)
    (.const' (norm_asymptoticUnitVec _).le)).apply _

theorem axes_periodic (hM : M.Good) (room t y d) {v} (hv : v ∈ cInt) :
    Function.Periodic (M.axes room t y d) v := by
  intro z
  rw [axes, axes, mk3_add_height]
  have he : Function.Periodic (M.b.ψ room t) (mk3 0 v) := hM.backdrop.periodic _ _ _ hv
  exact congrArg (· * shear d)
    (Matrix.ext fun _ j => congrFun (periodic_dirDerivWithin he (asymptoticUnitVec j) _) _)

theorem axes_bound (hM : M.Good) (room t y) {d : AsymptoticVector2} (hd : ‖d‖ ≤ 1) (z) :
    ‖M.axes room t y d z‖ ≤ 1 :=
  (axes_disc hM room (.const t hM.backdrop.pos.le) (.const y zero_le_one)
    (.const' hd) (.const z zero_le_one)).norm_zero_le

theorem iso {A : AsymptoticMatrix3} (det : A.det = 1) (ha : ‖A‖ ≤ 1) (x : AsymptoticVector3) :
    ‖A *ᵥ x‖ = ‖x‖ := by
  refine le_antisymm ((norm_mulVec_le_of_le ha le_rfl).trans_eq (one_mul _)) ?_
  simpa only [one_pow, one_mul] using norm_le_mulVec (by rw [det, norm_one]) ha x

theorem axes_iso (hM : M.Good) (room t y) {d : AsymptoticVector2} (hd : ‖d‖ ≤ 1) (z x) :
    ‖M.axes room t y d z *ᵥ x‖ = ‖x‖ :=
  iso (axes_det hM ..) (axes_bound hM _ _ _ hd _) _

/-- Kernel with independent mark, displacement, radius and angle. -/
def outer (M : Memory) (bro obs src : Bool) (r d : 𝓡)
    (time : 𝓡) (y h : AsymptoticVector2) (τ : 𝓡)
    (m Δ : AsymptoticVector2) (ρ z : 𝓡) : AsymptoticMatrix3 :=
  let x := mk3 m z
  M.P.weight bro ((y + r • h, h),
    adh (M.b.ψ src time) x (mk3 Δ τ) ρ +
      if bro then d • (M.b.ψ src time x - M.b.ψ obs time x) else 0)

theorem kernel_eq (M : Memory) (μ v bro obs src j φ y h τ) :
    M.kernel μ v bro obs src j φ y h τ =
      M.outer bro obs src j.r j.d v.time y h τ
        (M.mark μ v y) (M.delta μ v j φ h τ) (j.rho M.s v.depth) (v.angle v.depth) := rfl

theorem outer_ni (hM : M.Good) (bro obs src)
    {r d t τ ρ z : I → 𝓡} {y h m Δ : I → AsymptoticVector2}
    (hr : NearlyInternalOn r S) (hd : NearlyInternalOn d S) (ht : NearlyInternalOn t S)
    (hy : NearlyInternalOn y S) (hh : NearlyInternalOn h S) (hτ : NearlyInternalOn τ S)
    (hm : NearlyInternalOn m S) (hΔ : NearlyInternalOn Δ S)
      (hρ : NearlyInternalOn ρ S) (hz : NearlyInternalOn z S) :
    NearlyInternalOn (fun i => M.outer bro obs src (r i) (d i) (t i) (y i) (h i) (τ i)
      (m i) (Δ i) (ρ i) (z i)) S := by
  refine (hM.profile.weight_ni bro).after
    (((hy.add (hr.smul hh)).prod hh).prod ?_)
  have hx := NearlyInternalOn.mk3 hm hz
  refine ((b_arc hM src).ni_adh.after (ht.prod
    (hx.prod ((NearlyInternalOn.mk3 hΔ hτ).prod hρ)))).add ?_
  cases bro
  · exact .const _
  · exact hd.smul (((b_arc hM src).ni.after (ht.prod hx)).sub
      ((b_arc hM obs).ni.after (ht.prod hx)))

theorem outer_disc (hM : M.Good) (bro obs src)
    {r d : 𝓡} {t τ ρ z : 𝓡 → 𝓡} {y h m Δ : 𝓡 → AsymptoticVector2}
    (hr : ‖r‖ ≤ 1) (hd : ‖d‖ ≤ 1) (ht : Varies t M.b.width)
    (hy : Varies y 1) (hh : Varies h 1) (hτ : BDisc τ 1)
    (hm : BDisc m 1) (hΔ : BDisc Δ 1) (hρ : BDisc ρ 1) (hz : Varies z 1) :
    BDisc (fun i => M.outer bro obs src r d (t i) (y i) (h i) (τ i)
      (m i) (Δ i) (ρ i) (z i)) 1 := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  have rh : Varies (fun i => r • h i) 1 :=
    BDisc.weaken (hh.smul r) (by simpa)
  have hx := varies_mk3 (.of_disc hm) hz
  refine disc_unit (hM.profile.weight_disc bro)
    (((hy.add rh).prod hh).prod (.of_disc
      (((b_arc hM src).plot_adh ht hx (disc_mk3 hΔ hτ) hρ).add_same ?_)))
  cases bro
  · exact BDisc.const' (by simp)
  · exact disc_smul (.const' hd)
      (((b_arc hM src).plot ht hx).sub_same ((b_arc hM obs).plot ht hx))

theorem outer_periodic (hM : M.Good) (bro obs src r d t y h τ m Δ ρ)
    {v} (hv : v ∈ cInt) :
    Function.Periodic (M.outer bro obs src r d t y h τ m Δ ρ) v := by
  have per room : Function.Periodic (M.b.ψ room t) (mk3 0 v) :=
    hM.backdrop.periodic _ _ _ hv
  intro z
  simp only [outer, mk3_add_height, adh_periodic (per src), per src (mk3 m z), per obs (mk3 m z)]

theorem kernel_out (hM : M.Good) (μ v bro obs src j φ y)
    {h : AsymptoticVector2} (hh : ¬ ‖h‖ ≤ 1) (τ) :
    M.kernel μ v bro obs src j φ y h τ = 0 := by
  by_contra e
  have hx := hM.profile.h_support e
  apply hh
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  exact (norm_le_of_abs_le (hx i)).trans hM.profile.box_norm.le

end VorticityPreparation.LaunchDepth.Memory

end

end OAI.MathematicalPhysics.NavierStokes
