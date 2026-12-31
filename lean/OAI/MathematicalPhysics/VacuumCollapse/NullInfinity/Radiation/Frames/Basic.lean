module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Cylinder relabelings

We work throughout with the round coordinate `u = -v`.
For the transformation of fields we label maps **new to old**.
Basic calculations, not yet requiring the metric condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.News SmoothBranching.NP _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

lemma infinity : (∞ : ℕ∞ω) ≠ 0 := by decide

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma da_sp_comp {p : V 4} {f : V 3 → E} (h : DifferentiableAt ℝ f (sp p)) (i : Fin 3) :
    da i (f ∘ sp) p = da i (f ∘ sp) (tx 0 (sp p)) := by
  have h' : DifferentiableAt ℝ f (sp (tx 0 (sp p))) := by rwa [sp_tx]
  unfold da
  rw [fderiv_comp p h (differentiable_sp p), fderiv_comp _ h' (differentiable_sp _), sp_tx,
      show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  rfl

lemma da_pull {f : V 3 → E} {n : V 3} (hc : ContDiffAt ℝ ∞ f n) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => da i (f ∘ sp) (tx 0 y)) n := by
  have hc' : ContDiffAt ℝ ∞ f (sp (tx 0 n)) := by rwa [sp_tx]
  exact (cd_da (hc'.comp _ contDiff_sp.contDiffAt) (by simp) i).comp n
    (contDiffAt_const.tx contDiffAt_id)

end

structure Label where
  b : V 3 → ℝ
  c : V 3 → ℝ
  ψ : V 3 → V 3
  pos {n} : n ∈ sky → 0 < b n
  cd_b {n} : n ∈ sky → ContDiffAt ℝ ∞ b n
  cd_c {n} : n ∈ sky → ContDiffAt ℝ ∞ c n
  sky_ψ : SkyDiffeo ψ

namespace Label
variable (l : Label) {p : V 4} {n : V 3}

/-- Conformal factor. -/
def a (n : V 3) : ℝ := (l.b n)⁻¹

def u (p : V 4) : ℝ := l.b (sp p) * p 0 + l.c (sp p)

def map (p : V 4) : V 4 := tx (l.u p) (l.ψ (sp p))

/-- Transposed differential of the angular map, with zero radial entries. -/
def J (n : V 3) : Mat 3 3 :=
  Matrix.of fun i => da i (l.ψ ∘ sp) (tx 0 n)

@[simp] lemma map_t (p : V 4) : l.map p 0 = l.u p := rfl

@[simp] lemma map_sp (p : V 4) : sp (l.map p) = l.ψ (sp p) := sp_tx ..

lemma map_tx (t : ℝ) (n : V 3) :
    l.map (tx t n) = tx (l.b n * t + l.c n) (l.ψ n) := by
  simp only [map, u, sp_tx, tx_zero]

lemma mem (hp : p ∈ cyl) : l.map p ∈ cyl :=
  tx_mem_cyl.mpr (l.sky_ψ.1 hp)

lemma a_pos (hn : n ∈ sky) : 0 < l.a n := inv_pos.mpr (l.pos hn)

lemma cd_a (hn : n ∈ sky) : ContDiffAt ℝ ∞ l.a n :=
  (l.cd_b hn).inv (l.pos hn).ne'

lemma cd_ψ (hn : n ∈ sky) : ContDiffAt ℝ ∞ l.ψ n :=
  l.sky_ψ.2.1 n hn

lemma cd_u (hp : p ∈ cyl) : ContDiffAt ℝ ∞ l.u p := by
  have s : ContDiffAt ℝ ∞ sp p := contDiff_sp.contDiffAt
  have t : ContDiffAt ℝ ∞ (fun p : V 4 => p 0) p := (contDiff_apply ℝ ℝ 0).contDiffAt
  exact (((l.cd_b hp).comp _ s).mul t).add ((l.cd_c hp).comp _ s)

lemma cd (hp : p ∈ cyl) : ContDiffAt ℝ ∞ l.map p :=
  (l.cd_u hp).tx ((l.cd_ψ hp).comp p contDiff_sp.contDiffAt)

lemma df (hp : p ∈ cyl) : DifferentiableAt ℝ l.map p :=
  (l.cd hp).differentiableAt infinity

lemma cd_J (hn : n ∈ sky) : ContDiffAt ℝ ∞ l.J n :=
  contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp (da_pull (l.cd_ψ hn) i) j

lemma da_time (hp : p ∈ cyl) (i : Fin 3) : da i l.map p 0 = da i l.u p := by
  change _ = fderiv ℝ (fun p => l.map p 0) p _
  rw [fderiv_apply (l.df hp)]
  rfl

lemma da_spatial (hp : p ∈ cyl) (i : Fin 3) : sp (da i l.map p) = l.J (sp p) i := by
  change _ = da i (l.ψ ∘ sp) (tx 0 (sp p))
  rw [← da_sp_comp ((l.cd_ψ hp).differentiableAt infinity),
      show l.ψ ∘ sp = spCLM 3 ∘ l.map from funext fun p => (l.map_sp p).symm,
      da, da, fderiv_comp _ (spCLM 3).differentiableAt (l.df hp),
      ContinuousLinearMap.fderiv]
  rfl

lemma da_tan (hp : p ∈ cyl) (i : Fin 3) :
    sp (l.map p) ⬝ᵥ sp (da i l.map p) = 0 := by
  have e : EqOn ((rad ∘ sp) ∘ l.map) (fun _ => 1) cyl := fun _ h => l.mem h
  have m := l.mem hp
  have h := cyl_sp_ne m
  have hr := differentiableAt_rad h
  have hd := hr.comp _ (differentiable_sp _)
  have d := da_congr hp e.eventuallyEq_nhdsWithin (hd.comp p (l.df hp)) (differentiableAt_const _) i
  rwa [da, fderiv_comp _ hd (l.df hp), fderiv_comp _ hr (differentiable_sp _),
       ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderiv_rad h,
       dir_eq (mem_cyl.mp m), show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv,
       da, fderiv_fun_const] at d

lemma J_radial (hp : p ∈ cyl) :
    l.J (sp p) *ᵥ sp (l.map p) = 0 := by
  funext i
  change _ ⬝ᵥ _ = 0
  rw [dotProduct_comm, ← l.da_spatial hp, l.da_tan hp]

lemma Jt_radial (hn : n ∈ sky) : (l.J n)ᵀ *ᵥ n = 0 := by
  have e := da_tangent (l.ψ ∘ sp) ((tx_mem_cyl (t := 0)).mpr hn)
  funext i
  change _ ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  change ∑ j, n j * da j (l.ψ ∘ sp) (tx 0 n) i = 0
  have h := congrFun e i
  simp only [sp_tx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

lemma da_comp (hp : p ∈ cyl) (hf : DifferentiableAt ℝ f (l.map p)) (i : Fin 3) :
    da i (f ∘ l.map) p = da i l.u p • pd 0 f (l.map p) +
      ∑ j, l.J (sp p) i j • da j f (l.map p) := by
  rw [da, fderiv_comp p hf (l.df hp)]
  change fderiv ℝ f _ (da i l.map p) = _
  rw [fderiv_tangent f (l.da_tan hp i), l.da_time hp, l.da_spatial hp]

lemma pd0_comp (hp : p ∈ cyl) (hf : DifferentiableAt ℝ f (l.map p)) :
    pd 0 (f ∘ l.map) p = l.b (sp p) • pd 0 f (l.map p) := by
  obtain ⟨t, n, rfl⟩ : ∃ t n, tx t n = p := ⟨_, _, tx_sp p⟩
  have h := hasDerivAt_tx_left (hf.comp _ (l.df hp))
  simp only [Function.comp_apply, map_tx] at h
  rw [sp_tx, l.map_tx]
  rw [l.map_tx] at hf
  have d : HasDerivAt (fun t => l.b n * t + l.c n) (l.b n) t := by
    simpa using ((hasDerivAt_id' t).const_mul (l.b n)).add_const (l.c n)
  have h' := HasDerivAt.scomp (h := fun t => l.b n * t + l.c n) t (hasDerivAt_tx_left hf) d
  exact h.unique h'

end Label

lemma sky_inverse {ψ} (h : SkyDiffeo ψ) : ∃ χ, SkyDiffeo χ ∧
    LeftInvOn χ ψ sky ∧ LeftInvOn ψ χ sky := by
  obtain ⟨m, d, χ, m', d', h, k⟩ := h
  exact ⟨_, ⟨m', d', ψ, m, d, k, h⟩, h, k⟩

lemma sky_comp {ψ χ} (h : SkyDiffeo ψ) (k : SkyDiffeo χ) : SkyDiffeo (ψ ∘ χ) := by
  obtain ⟨m, d, ψ', m', d', h, h'⟩ := h
  obtain ⟨n, e, χ', n', e', k, k'⟩ := k
  refine ⟨m.comp n, fun _ ha => (d _ (n ha)).comp _ (e _ ha), χ' ∘ ψ', n'.comp m',
     fun _ ha => (e' _ (m' ha)).comp _ (d' _ ha), ?_, ?_⟩
  · exact fun _ ha => (congrArg χ' (h (n ha))).trans (k ha)
  · exact fun _ ha => (congrArg ψ (k' (m' ha))).trans (h' ha)

/-! ## The conformal condition -/

lemma q_transpose (p : V 4) : (q p)ᵀ = q p :=
  Matrix.ext fun _ _ => q_symm ..

lemma mul_q {p : V 4} {A : Mat 3 3} (h : A *ᵥ sp p = 0) : A * q p = A := by
  rw [q, mul_sub, Matrix.mul_vecMulVec, h, Matrix.zero_vecMulVec, sub_zero, mul_one]

namespace Label
variable {p : V 4} {l r : Label}

lemma J_inv (h : LeftInvOn r.map l.map cyl) (hp : p ∈ cyl) :
    l.J (sp p) * r.J (sp (l.map p)) = q p := by
  have hr := (r.cd_ψ (l.mem hp)).differentiableAt infinity
  have hs := differentiable_sp (l.map p)
  have hd := hr.comp _ hs
  have e : EqOn ((r.ψ ∘ sp) ∘ l.map) sp cyl := fun x hx =>
    (r.map_sp (l.map x)).symm.trans (congrArg sp (h hx))
  ext i j
  have v := da_congr hp e.eventuallyEq_nhdsWithin (hd.comp _ (l.df hp)) (differentiable_sp _) i
  rw [l.da_comp hp hd, pd_comp hr hs, pd0_sp, map_zero, smul_zero, zero_add] at v
  rw [q_symm, ← da_sp, ← v, Matrix.mul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [da_sp_comp hr]
    rfl

def Conformal (l : Label) : Prop :=
  ∀ {p}, p ∈ cyl → l.J (sp p) * (l.J (sp p))ᵀ = l.b (sp p) ^ 2 • q p

structure Admissible (l : Label) : Prop where
  bij : BijOn l.map cyl cyl
  left : l.Conformal
  right {p : V 4} : p ∈ cyl →
    (l.J (sp p))ᵀ * l.J (sp p) = l.b (sp p) ^ 2 • q (l.map p)

lemma admissible_of_inv (hl : l.Conformal) (hi : InvOn r.map l.map cyl cyl) :
    l.Admissible := by
  refine ⟨hi.bijOn (fun _ => l.mem) (fun _ => r.mem), hl, fun {p} hp => ?_⟩
  have hp' := l.mem hp
  have f := J_inv hi.2 hp'
  have g := r.J_radial hp'
  rw [hi.1 hp] at f g
  have t := congrArg Matrix.transpose (mul_q (l.J_radial hp))
  rw [Matrix.transpose_mul, q_transpose] at t
  rw [← t, ← f, mul_assoc _ (l.J (sp p)) (l.J (sp p))ᵀ, hl hp,
      Matrix.mul_smul, mul_q g, Matrix.smul_mul]

end Label

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
