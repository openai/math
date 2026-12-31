module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.Defs

/-!
# Contact variations in slope coordinates

On the null shell (`b = 0`), a variation is in the contact plane if the
position variation pairs to zero with the ray velocity and the variation of
`b` vanishes. In these slice-normalized coordinates there are no longitudinal
degrees of freedom: these are precisely screen Jacobi data. We formulate
the comparison of Ih2, Ih3 in `Screen.Comparison`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Coord
open scoped Topology

namespace Slope

section

variable (g : V 4 → Mat 4 4) (t : ℝ) (z : Z)

/-- Insertion of spatial variation. -/
def horizontal : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (.inr ℝ _ _)

/-- Defining equations of the contact plane. -/
def normal : Z →L[ℝ] ℝ × ℝ :=
  let m : Z →ₗ[ℝ] ℝ :=
    { toFun := fun u => bil (g (pos t z)) (vec z) (horizontal u.1)
      map_add' := by
        intro u v
        simp only [Prod.fst_add, map_add, bil, Matrix.mulVec_add, dotProduct_add]
      map_smul' := by
        intro c u
        simp only [Prod.smul_fst, map_smul, bil, Matrix.mulVec_smul, dotProduct_smul,
          RingHom.id_apply] }
  m.toContinuousLinearMap.prod (fderiv ℝ (b g t) z)

lemma normal_apply (u : Z) : normal g t z u =
    (bil (g (pos t z)) (vec z) (tx 0 u.1), fderiv ℝ (b g t) z u) := rfl

/-- Contact plane. -/
def contact : Submodule ℝ Z := (normal g t z).ker

variable {g t z} {u : Z}

lemma mem_contact_iff_normal : u ∈ contact g t z ↔ normal g t z u = 0 := .rfl

lemma mem_contact :
    u ∈ contact g t z ↔ bil (g (pos t z)) (vec z) (tx 0 u.1) = 0 ∧
      fderiv ℝ (b g t) z u = 0 :=
  mem_contact_iff_normal.trans Prod.ext_iff

/-- Operator norm of the slope flow derivative restricted to the contact plane. -/
def contactNorm (g : V 4 → Mat 4 4) (t : ℝ) (z : Z) (t' : ℝ) : ℝ :=
  ‖(Dflow g t z t').comp (contact g t z).subtypeL‖

lemma norm_Dflow_le {s : ℝ} (hu : u ∈ contact g t z) :
    ‖Dflow g t z s u‖ ≤ contactNorm g t z s * ‖u‖ :=
  ((Dflow g t z s).comp (contact g t z).subtypeL).le_opNorm ⟨u, hu⟩

lemma contactNorm_nonneg {s : ℝ} : 0 ≤ contactNorm g t z s := by
  unfold contactNorm
  exact ContinuousLinearMap.opNorm_nonneg _

lemma contactNorm_le {s c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ contact g t z, ‖Dflow g t z s u‖ ≤ c * ‖u‖) :
    contactNorm g t z s ≤ c :=
  ((Dflow g t z s).comp (contact g t z).subtypeL).opNorm_le_bound hc (fun u => h u u.prop)

end

class ContactAPI : Prop where
  normal_surj {g t z} :
    IsMetricAt 1 g (pos t z) → b g t z = 0 → Function.Surjective (normal g t z)
  normal_window {g a L t z} :
    normal (window g a L) t z = (L ^ 2)⁻¹ • normal g (a + t) z
  tendsto_normal {ι : Type} {l : Filter ι} {f g t z} {ti : ι → ℝ} {zi : ι → Z} :
    TendsMetricAt 1 l f g (pos t z) →
    Tendsto ti l (𝓝 t) → Tendsto zi l (𝓝 z) →
    Tendsto (fun i => normal (f i) (ti i) (zi i)) l (𝓝 (normal g t z))
  normal_Dflow {g s z t} (h : Lives g s z t) (h0 : b g s z = 0) (u : Z) :
    normal g t (flow g s z t) (Dflow g s z t u) =
      (theta g s z t * ((normal g s z u).1 - aff g s z t * (normal g s z u).2 / 2),
       theta g s z t ^ 2 * (normal g s z u).2)
  exists_contact_tendsto {ι : Type} {l : Filter ι} {f g t z u}
      {ti : ι → ℝ} {zi : ι → Z} :
    TendsMetricAt 1 l f g (pos t z) → b g t z = 0 →
    Tendsto ti l (𝓝 t) → Tendsto zi l (𝓝 z) →
    u ∈ contact g t z →
    ∃ ui, (∀ i, ui i ∈ contact (f i) (ti i) (zi i)) ∧ Tendsto ui l (𝓝 u)

export ContactAPI (normal_surj normal_window tendsto_normal exists_contact_tendsto)
namespace Lives
export ContactAPI (normal_Dflow)
end Lives

variable [ContactAPI]
variable {g : V 4 → Mat 4 4} {s t t' : ℝ} {z : Z}

lemma finrank_contact (hg : IsMetricAt 1 g (pos t z)) (h0 : b g t z = 0) :
    Module.finrank ℝ (contact g t z) = 4 := by
  let N := (normal g t z).toLinearMap
  have h := N.finrank_range_add_finrank_ker
  have hs : Function.Surjective N := normal_surj hg h0
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h6 : Module.finrank ℝ Z = 6 := by simp [Z, V]
  rw [h2, h6] at h
  change Module.finrank ℝ N.ker = 4
  omega

lemma contact_window {a L : ℝ} (h : L ≠ 0) :
    contact (window g a L) t z = contact g (a + t) z := by
  ext u
  rw [mem_contact_iff_normal, mem_contact_iff_normal, normal_window,
    smul_apply, smul_eq_zero]
  exact or_iff_right (inv_ne_zero (pow_ne_zero _ h))

lemma contactNorm_window [API] {a L : ℝ} (h : L ≠ 0) :
    contactNorm (window g a L) s z t = contactNorm g (a + s) z (a + t) := by
  unfold contactNorm
  rw [Dflow_window h, contact_window h]

lemma contact_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → V 4 → Mat 4 4} {ti : ι → ℝ} {zi ui : ι → Z} {u : Z}
    (hg : TendsMetricAt 1 l f g (pos t z))
    (ht : Tendsto ti l (𝓝 t)) (hz : Tendsto zi l (𝓝 z))
    (hu : Tendsto ui l (𝓝 u)) (he : ∀ᶠ i in l, ui i ∈ contact (f i) (ti i) (zi i)) :
    u ∈ contact g t z := by
  rw [mem_contact_iff_normal]
  have hc : Continuous (fun p : (Z →L[ℝ] ℝ × ℝ) × Z => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (hc.tendsto _).comp ((tendsto_normal hg ht hz).prodMk_nhds hu)
  exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds he

namespace Lives

lemma Dflow_contact (h : Lives g s z t) (h0 : b g s z = 0) {u : Z}
    (hu : u ∈ contact g s z) :
    Dflow g s z t u ∈ contact g t (flow g s z t) := by
  rw [mem_contact_iff_normal] at *
  rw [h.normal_Dflow h0, hu]
  simp

lemma contactNorm_mul [API] (h : Lives g s z t) (h' : Lives g s z t')
    (h0 : b g s z = 0) :
    contactNorm g s z t' ≤ contactNorm g t (flow g s z t) t' * contactNorm g s z t := by
  refine contactNorm_le (mul_nonneg contactNorm_nonneg contactNorm_nonneg) fun u hu => ?_
  rw [← h.Dflow_flow h', mul_assoc]
  exact (norm_Dflow_le (h.Dflow_contact h0 hu)).trans
    (mul_le_mul_of_nonneg_left (norm_Dflow_le hu) contactNorm_nonneg)

end Lives

lemma one_le_contactNorm_self (hg : IsMetricAt 1 g (pos t z)) (h0 : b g t z = 0) :
    1 ≤ contactNorm g t z t := by
  have : Nontrivial (contact g t z) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℝ (contact g t z) by rw [finrank_contact hg h0]; decide)
  obtain ⟨u, hu⟩ := exists_ne (0 : contact g t z)
  have h := norm_Dflow_le (s := t) u.prop
  rw [Dflow_self] at h
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact h) (norm_pos_iff.mpr hu)

lemma Lives.contactNorm_pos [API] (h : Lives g s z t) (h0 : b g s z = 0) :
    0 < contactNorm g s z t := by
  have h1 := one_le_contactNorm_self (h.start.of_le (by decide)) h0
  have h2 := h.contactNorm_mul (Lives.refl h.start) h0
  exact pos_of_mul_pos_right ((zero_lt_one.trans_le h1).trans_le h2) contactNorm_nonneg

end Slope

namespace Screen
open Slope

/-- Screen/contact norm comparison (Ih2). This formulation allows both a
final fraction of a step and nonconverging data, by working along any
filter with a limit window profile. Require convergence to a regular
metric at the limiting event. -/
class Comparison : Prop where
  log_jacNorm {g : V 4 → Mat 4 4} {γ : ℝ → Tangent (flat 4)} {I : Set ℝ}
      {a : ℝ} (h : (Lor.ofSlice g).ScreenPath γ I)
      (hv : ∀ t ∈ I, 0 < (γ t).vec 0) (ha : a ∈ I)
      {ι : Type} {l : Filter ι} {b s L shift frac : ι → ℝ} {f : V 4 → Mat 4 4}
      {u : ℝ} {z : Z}
      -- Endpoints b in windows (length scale L), with local time frac
      (hb : ∀ᶠ i in l, b i ∈ I)
      (hp : ∀ᶠ i in l, 0 < L i)
      (he : ∀ᶠ i in l, (γ (b i)).base 0 = shift i + frac i)
      -- Convergence
      (ht : Tendsto frac l (𝓝 u))
      (hz : Tendsto (fun i => state (γ (b i)).base (γ (b i)).vec) l (𝓝 z))
      (hf : TendsMetricAt 1 l (fun i => window g (shift i) (L i)) f (pos u z))
      (hl : Lorentz (f (pos u z)))
      -- Final affine scale comparable to inverse coordinate-time velocity
      (hs : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, s i * (γ (b i)).vec 0 ∈ Icc c⁻¹ c) :
      ∃ C : ℝ, ∀ᶠ i in l,
        |Real.log ((Lor.ofSlice g).jacNorm γ a (b i) (s i)) -
          (Real.log (L i) +
            Real.log (contactNorm g ((γ a).base 0) (state (γ a).base (γ a).vec)
              ((γ (b i)).base 0)))| ≤ C

end Screen

namespace Lor.ScreenPath
export Screen.Comparison (log_jacNorm)
end Lor.ScreenPath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
