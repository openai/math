module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Bobbin
import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Thresh
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Edges via a projected rectangle

`Shadows.link` produces one edge good for anchoring in either direction,
with separate column deficit controlled even for fixed row.

On low side take pin × bead (`warp`) and project. Two lower bounds:
its projection pairs well with the column pin, and also with
the high rectangle bead × pin (`pair_bounds`). Both come by using
the reading inequalities on E. Threshold lemma `cut_edge` applies.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge Grid MeasureTheory

set_option autoImplicit false

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X Y : W}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {v : Measure Ω} {E : Set Ω} {J : Joint H L Ω}
  {i : B.Emb H} {j : B.Emb L}

/-- Project a weighted cut in low, obtain score in high
with *common* level sets. -/
def Shadows [H.Complete] (J : Joint H L Ω) (i : B.Emb H) (j : B.Emb L) (v : Measure Ω) : Prop :=
  ∀ {X} (d : Dye L X), d.Fine j →
    ∃ F : Score (H.pred X), F.InRange 0 1 ∧ F.mean = d.mass ∧
      (∀ t, ∃ z, F.ge t = i z ∧ F.pair (.ind (i z)) = d.read (j z)) ∧
      (∀ x, ∫ ω, d.wash J.swap x ω ∂v ≤ F.pair (.ind x))

/-- Low-side rectangle: pin by bead. -/
private def warp (u : Dye L X) (y : L.pred Y) :=
  ((u.port (.inl X Y)).mask (L.ten.lcyl X y))

private theorem warp_w (u : Dye L X) (y : L.pred Y) :
    (warp u y).w = L.ten.rect u.w y := by
  simp only [warp, Dye.mask, Dye.port, TensorPP.port_inl, TensorPP.rect]

private theorem warp_mass [L.Independent] (u : Dye L X) (y : L.pred Y) :
    (warp u y).mass = u.mass * rk y := by
  rw [Dye.mass, warp_w, L.rk_rect, Dye.mass, mul_assoc]
  rfl

omit [MeasurableSpace Ω] in
private theorem mixed (J : Joint H L Ω)
    (u : Dye L X) (w : Dye H Y) (x : H.pred X) (y : L.pred Y) (ω : Ω) :
    w.k * (warp u y).wash J.swap (H.ten.rect x w.w) ω =
      u.wash J.swap x ω * w.wash J y ω := by
  unfold Dye.wash ink
  unfold Joint.swap
  dsimp only
  rw [warp_w, WireSys.Emb.app_rect, WireSys.Emb.app_rect]
  rw [← TensorPP.rect_inf_inf, (J.world ω).rk_rect, inf_comm (J.right ω y)]
  rw [show (warp u y).k = u.k from rfl]
  ring

variable [H.Complete] [OpensMeasurableSpace Ω] [IsFiniteMeasure v]
variable {r s : ℝ} {a : Bobbin L H X} {b : Bobbin H L Y}

private theorem pair_bounds (ha : a.Sound J.swap j v E r) (hb : b.Sound J i v E s)
    {F : Score (H.pred (X ⊗ₒ Y))}
    (h : ∀ x, ∫ ω, (warp a.dye b.bead).wash J.swap x ω ∂v ≤ F.pair (.ind x)) :
    let w := H.ten.lcyl X b.dye.w
    a.dye.mass * (v.real E - s) ≤ b.dye.k * F.pair (.ind w) ∧
    v.real E - r - s ≤ b.dye.k * F.pair (.ind (w ⊓ H.ten.cyl Y a.bead)) := by
  let d := warp a.dye b.bead
  have bd (y) :
      ∫ ω in E, b.dye.k * d.wash J.swap y ω ∂v ≤ b.dye.k * F.pair (.ind y) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral (d.integrable ..)
      (.of_forall (d.wash_nonneg J.swap y))).trans (h y)) b.dye.nonneg
  dsimp only
  constructor
  · rw [← H.ten.top_rect]
    refine le_trans ?_ (bd _)
    simp only [d, mixed, Dye.wash_top, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb.reads a.dye.mass_nonneg
  rw [inf_comm]
  let z := H.ten.rect a.bead b.dye.w
  let f := a.dye.wash J.swap a.bead
  let g := b.dye.wash J b.bead
  have hf : Integrable f (v.restrict E) := a.dye.integrable ..
  have hg : Integrable g (v.restrict E) := b.dye.integrable ..
  calc
    _ ≤ ∫ ω in E, f ω + g ω - 1 ∂v := by
      have hfg : Integrable (fun ω => f ω + g ω) (v.restrict E) := hf.add hg
      rw [integral_sub hfg (integrable_const _), integral_add hf hg,
          setIntegral_const, smul_eq_mul, mul_one]
      dsimp only [f, g]
      linarith only [ha.reads, hb.reads]
    _ ≤ ∫ ω in E, b.dye.k * d.wash J.swap z ω ∂v := by
      apply integral_mono ((hf.add hg).sub (integrable_const _)) ((d.integrable ..).const_mul _)
      intro ω
      have h₁ : f ω ≤ 1 := (a.dye.wash_le ..).trans ha.small
      have h₂ : g ω ≤ 1 := (b.dye.wash_le ..).trans hb.small
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [show b.dye.k * d.wash J.swap z ω = f ω * g ω from mixed ..]
      linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    _ ≤ _ := bd z

theorem Shadows.link [H.Independent] [L.Independent]
    (sh : Shadows J i j v) (hr : 0 < r) (hs : 0 < s)
    (ha : a.Sound J.swap j v E (r/8)) (hb : b.Sound J i v E (s/8)) :
    ∃ z, Links i j (a.port (.inl X Y)) (b.port (.inr X Y)) z r s := by
  let A := a.port (.inl X Y)
  let D := b.port (.inr X Y)
  have hu := tensor_one ha.unit hb.unit
  have hA := ha.port i (.inl ..) hu
  have hD := hb.port j (.inr ..) hu
  have heq : A.bead = H.ten.cyl Y a.bead := TensorPP.port_inl ..
  have hrk : rk D.bead = rk b.bead :=
    rk_port_one (.inr X Y) (emb_one j hb.unit) (emb_one j hu) b.bead
  obtain ⟨F, hF, hm, hl, hx⟩ := sh (warp a.dye b.bead)
    (A.dye.mask_fine hA.fine D.bead)
  rw [warp_mass, ← hrk] at hm
  have hf t : D.dye.read (F.ge t) ≤ rk (F.ge t) := by
    obtain ⟨z, hz, -⟩ := hl t
    rw [hz, i.rk_app]
    exact hD.fine z
  have hcap : D.dye.read A.bead ≤ rk A.bead := by
    rw [heq]
    change b.dye.k * rk (H.ten.lcyl X b.dye.w ⊓ _) ≤ _
    rw [inf_comm, ← TensorPP.rect, H.rk_rect, mul_left_comm, H.rk_cyl, emb_one i hb.unit]
    exact mul_le_mul_of_nonneg_left hb.small (H.rk_nonneg _)
  have hr₁ : rk A.bead ≤ v.real E + r/8 :=
    (sub_le_iff_le_add'.mp (abs_le.mp hA.rank).2)
  have hr₂ : rk D.bead ≤ v.real E + s/8 :=
    (sub_le_iff_le_add'.mp (abs_le.mp hD.rank).2)
  obtain ⟨hx₁, hx₂⟩ := pair_bounds ha hb hx
  rw [← heq] at hx₂
  obtain ⟨t, h₁, h₂, h₃⟩ := cut_edge (v := D.dye.w)
    D.dye.nonneg a.dye.mass_nonneg ha.small (L.rk_nonneg D.bead)
    (by linarith only [hr]) (by linarith only [hs])
    hr₁ hr₂ hF hm hx₁ hx₂ hcap hf
  obtain ⟨z, hz, hp⟩ := hl t
  rw [hz] at h₁ h₂ h₃
  rw [i.rk_app] at h₁ h₃
  refine ⟨z, ?_, h₂.trans (by linarith only [hr, hs]), h₁.trans (by linarith only [hs])⟩
  change F.pair _ = (A.dye.mask D.bead).read _ at hp
  rw [hp, Dye.read_mask, ← j.rk_app z] at h₃
  exact h₃.trans (by linarith)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
