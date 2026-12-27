module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Fan.Halo
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FlowImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open BSDSpec.P8.VII BSD.Common Set Filter
open scoped BSD.Common.Analytic Topology

open scoped Real unitInterval
open Module Polynomial

open Arch

private theorem velocity_exp {G : GS ℂ} [G.IsSmooth]
    {a : ℝ → G.Lie} {v : G.Lie} {t : ℝ} (ha : HasDerivAt a v t) :
    G.HasVelocityAt (fun x => G.exp (a x)) v t := by
  let l u := a (u+t) - a t
  have dl : HasDerivAt l v 0 := (HasDerivAt.comp_add_const _ _ (by simpa using ha)).sub_const _
  have z : l 0 = 0 := by simp [l]
  unfold GS.HasVelocityAt
  simp_rw [← map_sub]
  change G.HasVelocity (fun x => G.exp (l x)) v
  obtain ⟨c, h⟩ := G.space.exists_affChart_contains (0 : G.pt (.id ℂ))
  rw [c.hasVelocity_iff h]
  refine ⟨by simp [z], (G.continuous_exp.continuousAt.comp dl.continuousAt).eventually
    (c.eventually_contains (by simpa [z] using h)), fun s => ?_⟩
  exact ((c.hasFDeriv_coord_exp h s).restrictScalars ℝ).comp_hasDerivAt_of_eq _ dl z.symm

private theorem velocity_jet {G : GS ℂ} (p : G.pt (curvesConst ℂ)) :
    G.HasVelocity
      (fun t => G.map (g := .id ℂ) (curvesEval ℂ t) rfl p -
        G.map (g := .id ℂ) (curvesEval ℂ 0) rfl p)
      (G.toLie (G.map _ (curvesJet_const ℂ) p)) := by
  let x := G.map (curvesEval ℂ 0) (g := .id ℂ) rfl p
  refine ⟨p - G.map (g := curvesConst ℂ) (curvesConst ℂ) rfl x, .of_forall fun t => ?_, ?_⟩
  · rw [map_sub, GS.map_map]
    exact congrArg (_ - ·) (G.map_id x)
  rw [map_sub]
  let z := G.map _ (curvesJet_const ℂ) p
  have ex : G.map (DualNum.proj ℂ) (g := .id ℂ) rfl z = x := G.map_map ..
  change _ = z - G.map _ _ (G.map (DualNum.proj ℂ) _ z)
  rw [ex, G.map_map_eq (curvesJet_const ℂ)]

local notation "fQ" => algebraMap ℚ ℂ
local notation "Gℂ" => J.toGS.bc fQ
local notation "jQ" => RingHom.comp (algebraMap ℂ (DualNumber ℂ)) fQ

private theorem yprime {p : ℝ → Cpt ℂ} {t} {z : ℂ}
    (ne : (p t).y ≠ 0)
    (dy : DifferentiableAt ℝ (fun s => (p s).y) t)
    (dx : HasDerivAt (fun s => (p s).x) (z * (2 * (p t).y)) t) :
    HasDerivAt (fun s => (p s).y) (z * (derivative (quintic ℂ)).eval (p t).x) t := by
  have d₁ := dy.hasDerivAt.fun_pow 2
  have d₂ := ((quintic ℂ).hasDerivAt _).scomp t dx
  simp only [Cpt.eqn] at d₁
  have k := d₁.unique d₂
  norm_num [smul_eq_mul] at k
  convert dy.hasDerivAt using 1
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) ne)
  rw [k]
  ring

private theorem coordinates :
    ∃ b : Basis (Fin 2) ℚ J.Lie, J.IsNeronBasis b ∧
      ∀ (p : ℝ → Cpt ℂ) (t) (z), (p t).y ≠ 0 →
        DifferentiableAt ℝ (fun s => (p s).y) t →
        HasDerivAt (fun s => (p s).x) (z * (2 * (p t).y)) t →
        (Gℂ).HasVelocityAt (AJ ∘ p)
          (z • (J.lieBasisOver ℂ b 0) + ((p t).x * z) • (J.lieBasisOver ℂ b 1)) t := by
  obtain ⟨b, hb, h⟩ := Wind.coordinates
  refine ⟨b, hb, fun p t z ne dy dx => ?_⟩
  have sy := yprime ne dy dx
  rw [← zero_add t] at dx sy
  have xf := dx.comp_add_const
  have yf := sy.comp_add_const
  let P : Cpt (curves ℂ) :=
    ⟨⟨_, xf.differentiableAt⟩, ⟨_, yf.differentiableAt⟩, by
      ext v
      simpa [quintic] using (p (v+t)).eqn⟩
  let a : (Gℂ).pt (curvesConst ℂ) := J.α.app _ P
  let Z := P.map (curvesJet ℂ)
  have eva v : (Gℂ).map (curvesEval ℂ v) (g := .id ℂ) rfl a = AJ (p (v+t)) :=
    (J.α.naturality (curvesEval ℂ v) (g := fQ) rfl P).symm
  have jet : (Gℂ).map _ (curvesJet_const ℂ) a = J.α.app jQ Z :=
    (J.α.naturality (curvesJet ℂ) (g := jQ) (Subsingleton.elim _ _) P).symm
  specialize h fQ Z z xf.deriv yf.deriv
  have d := velocity_jet a
  simp only [eva, zero_add, jet, h] at d
  rw [show Z.x.fst = (p (0+t)).x from rfl, zero_add, smul_add, smul_smul,
    mul_comm z] at d
  rw [J.lieBasisOver_apply, J.lieBasisOver_apply]
  exact d

namespace Fan

/-- A path over the segment with a continuous speed in the first Lie coordinate. -/
structure Run (s : Fan) (i : Ray) where
  p : ℝ → Cpt ℂ
  x (t) : (p t).x = s.arm i (Real.sin t ^ 2)
  z : ℝ → ℂ
  hz : Continuous z
  dy : Differentiable ℝ (fun t => (p t).y)
  dx (t) : HasDerivAt (fun t => (p t).x) (z t * (2 * (p t).y)) t

def Run.rate {s i} (r : Run s i) (j : Fin 2) : ℝ → ℂ :=
  if j = 0 then r.z else fun t => (r.p t).x * r.z t

/-- Real period from segment integrals. -/
theorem period {s : Fan} (h : s.Good) (r : ∀ i, Run s (i, false)) :
    J.period = |(Matrix.of fun j i =>
      4 * (∫ t in 0..π/2, (r i).rate j t).re).det| := by
  obtain ⟨b, bn, v⟩ := coordinates
  let B := J.lieBasisOver ℂ b
  suffices runs : ∀ (i : Ray) (a : Run s i), ∃ e : Edge s i,
      ∀ j, B.repr (e.log 1) j = ∫ t in 0..π/2, a.rate j t by
    choose e eq using fun i => runs _ (r i)
    rw [halo h e b bn]
    simp_rw [show J.lieBasisOver ℂ b = B from rfl, eq]
  intro i a
  have cx : Continuous (fun t => (a.p t).x) :=
    continuous_iff_continuousAt.mpr fun t => (a.dx t).continuousAt
  have cp := embedXY.continuous_iff.mpr (cx.prodMk a.dy.continuous)

  let z' t := (a.p t).x * a.z t
  have cz' : Continuous z' := cx.mul a.hz
  let l (t : ℝ) := (∫ x in 0..t, a.z x) • B 0 + (∫ x in 0..t, z' x) • B 1
  have dl t : HasDerivAt l (a.z t • B 0 + z' t • B 1) t :=
    ((a.hz.integral_hasStrictDerivAt _ _).hasDerivAt.smul_const _).add
      ((cz'.integral_hasStrictDerivAt 0 t).hasDerivAt.smul_const (B 1))
  have cl : Continuous l := continuous_iff_continuousAt.mpr fun t => (dl t).continuousAt

  let g t := AJ (a.p t) - exp (l t)
  have cg : Continuous g :=
    (continuous_AJ.comp cp).sub (J.continuous_expOver.comp cl)
  have vg t (ht : t ∈ Ioo 0 (π/2)) : (Gℂ).HasVelocityAt g 0 t := by
    have ts : Real.sin t ^ 2 ∈ Ioo (0:ℝ) 1 := by
      obtain ⟨pos, lt⟩ := ht
      have ps := Real.sin_pos_of_pos_of_lt_pi pos (by linarith)
      have ls : Real.sin t < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin (by constructor <;> linarith) (by constructor <;> linarith) lt
      exact ⟨by positivity, pow_lt_one₀ ps.le ls (by decide)⟩
    specialize v _ _ _ (h.arm_nonzero ts (a.x t)) (a.dy _) (a.dx t)
    rw [← sub_self (a.z t • B 0 + z' t • B 1)]
    exact v.sub (velocity_exp (dl t))
  have pos : 0 < π/2 := by positivity
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr pos
  have const : EqOn g (fun _ => g u) (Icc 0 (π/2)) := by
    rw [← closure_Ioo pos.ne]
    apply EqOn.closure _ cg continuous_const
    intro t ht
    exact GS.HasVelocityAt.eq_of_zero isOpen_Ioo isPreconnected_Ioo vg ht hu

  let T (w : I) := Real.arcsin (Real.sqrt w)
  have tc : Continuous T := Real.continuous_arcsin.comp continuous_subtype_val.sqrt
  have t0 : T 0 = 0 := by simp [T]
  have t1 : T 1 = π/2 := by simp [T]
  have l0 : l (T 0) = 0 := by simp [l, t0]
  have ok w : T w ∈ Icc 0 (π/2) :=
    ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩
  refine ⟨⟨⟨_, cp.comp tc⟩, ?_, ⟨_, cl.comp tc⟩, l0, ?_⟩, ?_⟩
  · intro w
    change (a.p (T w)).x = _
    unfold T
    rw [a.x, Real.sin_arcsin (by linarith [Real.sqrt_nonneg w])
      (Real.sqrt_le_one.mpr w.prop.2), Real.sq_sqrt w.prop.1]
  · intro w
    have := (const (ok w)).trans (const (ok 0)).symm
    unfold g at this
    rw [l0, map_zero, sub_zero] at this
    exact (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp this)).symm
  intro j
  change B.repr (l (T 1)) j = _
  fin_cases j <;> simp [l, t1, Run.rate, z']

end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
