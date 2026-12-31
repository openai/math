module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Induced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSky

/-!
# Pulling back the round marking

The transverse null slot is filled in by `NP.round_last`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable {X : Collar} {f : News}

lemma valid_face (h : X.Valid f) : OnFace X.g X.Ω where
  symm x hx := (h.sliced x (h.sub hx.1)).isSymm
  diff _ hx :=
    (h.cdΩ.contDiffAt (h.isOpen.mem_nhds (h.sub hx.1))).differentiableAt infinity
  zero x hx := h.zero x hx.1

namespace Label
variable {l : Label} {g : V 4 → Mat 4 4} {Ω w : V 4 → ℝ} {z v : V 4 → V 4}

lemma Admissible.parametrizes (hl : l.Admissible) (hz : Parametrizes z) :
    Parametrizes (z ∘ l.map) where
  cd p hp := (hz.cd _ (l.mem hp)).comp _ (l.cd hp)
  bij := hz.bij.comp hl.bij
  angle := by
    obtain ⟨ψ, h, e⟩ := hz.angle
    refine ⟨_, sky_comp h l.sky_ψ, fun p hp => ?_⟩
    rw [Function.comp_apply, e _ (l.mem hp), map_sp]; rfl
  decreasing p hp := by
    rw [l.pd0_comp hp ((hz.cd _ (l.mem hp)).differentiableAt infinity)]
    exact mul_neg_of_pos_of_neg (l.pos hp) (hz.decreasing _ (l.mem hp))

def weight (l : Label) (w : V 4 → ℝ) (p : V 4) :=
  l.a (sp p) * w (l.map p)

lemma Conformal.weak (hl : l.Conformal)
    {p} (hp : p ∈ cyl) (h : BasedAt g Ω z w (l.map p)) :
    WeakAt g Ω (z ∘ l.map) (l.weight w) p := by
  have dz := h.cd.differentiableAt infinity
  refine ⟨h.mem, h.cd.comp _ (l.cd hp), mul_pos (l.a_pos hp) h.positive, ?_, ?_⟩
  · intro i j
    have k : l.J (sp p) i ⬝ᵥ l.J (sp p) j = l.b (sp p) ^ 2 * q p i j :=
      Matrix.ext_iff.mpr (hl hp) i j
    rw [Function.comp_apply, da_comp' dz (l.df hp), da_comp' dz (l.df hp),
        weight, mul_pow, mul_assoc, h.metric (l.da_tan hp i) (l.da_tan hp j),
        l.da_spatial hp, l.da_spatial hp, k, a, inv_pow,
        inv_mul_cancel_left₀ (pow_ne_zero _ (l.pos hp).ne')]
  · intro x
    rw [Function.comp_apply, h.gradient, l.pd0_comp hp dz, bil_smul_left, weight,
        mul_comm (l.a _), mul_assoc, a, inv_mul_cancel_left₀ (l.pos hp).ne']

lemma dΩ_ne {p} (hs : (g (z p)).IsSymm) (h : RoundAt g Ω z w v p) :
    fderiv ℝ Ω (z p) ≠ 0 := by
  intro e
  have he := h.transverse
  rw [bil_comm hs, pow_two, mul_assoc, ← h.gradient, e, zero_apply, mul_zero] at he
  exact zero_ne_one he

lemma Conformal.round [G.GAPI] (hl : l.Conformal) (hx : X.Valid f)
    (hr : Round X.g X.Ω X.z w v) :
    ∃ v', Round X.g X.Ω (X.z ∘ l.map) (l.weight w) v' := by
  have hf := valid_face hx
  have wk {p} (hp : p ∈ cyl) :=
    hl.weak hp (based_of_round hf hx.parametrizes hr (l.mem hp))
  refine ⟨last X.g (X.z ∘ l.map) (l.weight w), fun p hp => ?_⟩
  have h := based hf hp (mem_of_superset self_mem_nhdsWithin (fun _ => wk))
  have r := hr _ (l.mem hp)
  have cw : ContDiffAt ℝ ∞ (l.weight w) p :=
    ((l.cd_a hp).comp p contDiff_sp.contDiffAt).mul (r.cdW.comp p (l.cd hp))
  refine round_last h.positive cw h.cd
    (hx.cdG.contDiffAt (hx.isOpen.mem_nhds (hx.sub h.mem.1)))
    (dΩ_ne (z := X.z) (p := l.map p) h.symm r) ?_ h.gradient
  refine ⟨hp, h.symm.smul _, ?_, ?_, ?_, da_tangent _ hp⟩
  · rw [smul_bil, h.ll, mul_zero]
  · intro i
    rw [smul_bil, h.le, mul_zero]
  · intro i j
    rw [smul_bil, h.cut]

end Label

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
