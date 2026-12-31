module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Calculus of gravitational operators

Smoothness, linearity, locality and dilation; exact remainder expressions for
the nonlinear operators; bridges to physical coordinates (to apply the identities
of `EAlg`); and the principal symbol. Also contracts:

* `Gravity.API`: Bianchi and Green identities; coefficient formulas and symmetry.
* `Gravity.StressAPI`: algebraic cap stress correction formulas.

The convention in `lin_expand` and `lin_expand_physical` is the reduced operator,
i.e., the linearization of the Einstein density plus the gauge fixing term.
In `linB_sym`, crucial for propagation, it is the first-order *matrix coefficient
of the non-divergence form* that has controlled symmetric part via the top-coefficient
correction (more precisely: skew after that correction).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ _root_.Matrix _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "U" => Mat 4 10

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}

/-! ## Linearity -/

namespace Gravity

variable {F : Type} [AddCommGroup F] [Module ℝ F]

/-- Operates linearly on fields of sufficient regularity. -/
structure Linear (k : ℕ∞ω) (D : (T → E) → F) : Prop where
  add {u v} : IsCd k u → IsCd k v → D (u + v) = D u + D v
  smul (c : ℝ) (u) : D (c • u) = c • D u

namespace Linear

variable {k : ℕ∞ω} {D : (T → E) → F}

theorem zero (h : Linear k D) : D 0 = 0 := by
  simpa only [zero_smul] using h.smul 0 0

theorem neg (h : Linear k D) (u) : D (-u) = -D u := by
  simpa only [neg_one_smul] using h.smul (-1) u

theorem sub (h : Linear k D) {u v} (hu : IsCd k u) (hv : IsCd k v) :
    D (u - v) = D u - D v := by
  rw [sub_eq_add_neg, h.add hu hv.neg, h.neg, ← sub_eq_add_neg]

theorem map_cscale (h : Linear k D) {u : Fin 2 → T → E}
    (hu : ∀ i, IsCd k (u i)) (z : ℂ) (i) :
    D (cscale z u i) = cscale z (fun j => D (u j)) i := by
  rw [cscale_apply, cscale_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    h.add ((hu 0).const_smul _) ((hu 1).const_smul _), h.smul, h.smul]

theorem twist [Dilate F] (h : Linear k D) {u : Fin 2 → T → E} {p : ℕ} {z : Circle}
    (hu : ∀ i, IsCd k (u i)) (ht : LoopTwist p z u)
    (hD : ∀ v, D (scroll p v) = scroll p (D v)) :
    LoopTwist p z (fun i => D (u i)) := fun i => by
  rw [← hD, ht.eq, h.map_cscale hu]

end Linear
end Gravity

/-! ## Jets -/

section
variable {f g : T → E} {x : T} {k l : ℕ∞ω}

@[simp] theorem rj2_fst (f : T → E) (x) : (rj2 f x).1 = rj1 f x := rfl
@[simp] theorem rj1_fst (f : T → E) (x) : (rj1 f x).1 = f x := rfl

theorem rj1_congr (h : f =ᶠ[𝓝 x] g) : rj1 f x = rj1 g x :=
  congrArg _ (j1_congr h)

theorem rj2_congr (h : f =ᶠ[𝓝 x] g) : rj2 f x = rj2 g x :=
  congrArg _ (j2_congr h)

theorem rj1_eq (f : T → E) (x : T) :
    rj1 f x = (f x, fun i => rpd i f x) := rfl

theorem pd_rad (i : Ix) (hx : x ≠ 0) : pd i rad x = dir x i := by
  rw [pd, fderiv_rad hx, dotProduct_single_one]

theorem rj2_eq (hf : IsCd 2 f) (x : T) :
    rj2 f x =
      (rj1 f x, fun i j => rpd i (rpd j f) x - dir x i • rpd j f x) := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  change rad x ^ 2 • pd i (pd j f) x =
    rad x • pd i ((rad : T → ℝ) • pd j f) x - dir x i • (rad x • pd j f x)
  by_cases hx : x = 0
  · simp only [hx, rad_zero, sq, zero_mul, zero_smul, smul_zero, sub_self]
  have hr : ContDiffAt ℝ 1 rad x := contDiffAt_rad hx
  have h : ContDiffAt ℝ 1 (pd j f) x := (hf.contDiffAt hx).pd _ le_rfl
  rw [pd_smul (hr.differentiableAt one_ne_zero) (h.differentiableAt one_ne_zero),
    pd_rad _ hx, smul_add, smul_comm (dir x i), add_sub_cancel_left,
    sq, mul_smul]

theorem rj1_linear : Gravity.Linear 1 (rj1 (E := E)) where
  add hf hg := funext fun x =>
    Prod.ext rfl (funext fun i => congrFun (rpd_add i hf hg) x)
  smul c f := funext fun x =>
    Prod.ext rfl (funext fun i => congrFun (rpd_const_smul i c f) x)

theorem rj2_linear : Gravity.Linear 2 (rj2 (E := E)) where
  add {f g} hf hg := by
    have h1f : IsCd 1 f := hf.of_le (by decide)
    have h1g : IsCd 1 g := hg.of_le (by decide)
    funext x
    rw [Pi.add_apply, rj2_eq (hf.add hg), rj2_eq hf, rj2_eq hg]
    refine Prod.ext (congrFun (rj1_linear.add h1f h1g) x) ?_
    simp only [Prod.snd_add]
    funext i j
    rw [Pi.add_apply, Pi.add_apply, rpd_add j h1f h1g,
      rpd_add i (hf.rpd j le_rfl) (hg.rpd j le_rfl),
      Pi.add_apply, Pi.add_apply, smul_add, add_sub_add_comm]
  smul c f := by
    funext x
    refine Prod.ext (congrFun (rj1_linear.smul c f) x)
      (funext fun i => funext fun j => ?_)
    change rad x ^ 2 • pd i (pd j (c • f)) x = c • rad x ^ 2 • pd i (pd j f) x
    rw [show pd j (c • f) = c • pd j f from funext fun _ => pd_const_smul c,
      pd_const_smul, smul_comm]

theorem rj1_dilate (ha : 0 ≤ a) (f : T → E) :
    rj1 (dilate a f) = dilate a (rj1 f) :=
  funext fun x => Prod.ext rfl (funext fun i => congrFun (rpd_dilate i f ha) x)

theorem rj2_dilate (ha : 0 ≤ a) (f : T → E) :
    rj2 (dilate a f) = dilate a (rj2 f) := by
  have h (i : Ix) (u : T → E) : pd i (dilate a u) = a • dilate a (pd i u) := by
    funext x
    change pd i (fun y => u (a • y)) x = _
    rw [pd, fderiv_comp_smul]
    rfl
  funext x
  refine Prod.ext (congrFun (rj1_dilate ha f) x) (funext fun i => funext fun j => ?_)
  change rad x ^ 2 • pd i (pd j (dilate a f)) x =
    rad (a • x) ^ 2 • pd i (pd j f) (a • x)
  rw [h, pd_const_smul, h, Pi.smul_apply, dilate_apply, rad_smul,
    abs_of_nonneg ha, mul_pow, mul_comm (a ^ 2), mul_smul, sq a, mul_smul]

theorem rj1_cd (hx : x ≠ 0) (hf : ContDiffAt ℝ k f x) (h : l+1 ≤ k) :
    ContDiffAt ℝ l (rj1 f) x :=
  let hj := j1_cd hf h
  hj.fst.prodMk ((contDiffAt_rad hx).smul hj.snd)

theorem rj2_cd (hx : x ≠ 0) (hf : ContDiffAt ℝ k f x) (h : l+2 ≤ k) :
    ContDiffAt ℝ l (rj2 f) x :=
  (rj1_cd hx hf ((show l+1 ≤ l+2 from add_le_add le_rfl (by decide)).trans h)).prodMk
    (((contDiffAt_rad hx).pow 2).smul (j2_cd hf h).snd)

theorem rj1_isCd (hf : IsCd k f) (h : l+1 ≤ k) : IsCd l (rj1 f) where
  at_zero := Prod.ext hf.at_zero (funext fun i => rpd_at_zero i f)
  contDiffAt hx := rj1_cd hx (hf.contDiffAt hx) h

theorem rj2_isCd (hf : IsCd k f) (h : l+2 ≤ k) : IsCd l (rj2 f) where
  at_zero := by
    refine Prod.ext (Prod.ext hf.at_zero (funext fun i => rpd_at_zero i f)) ?_
    change rad (0 : T)^2 • (j2 f 0).2 = 0
    rw [rad_zero, sq, zero_mul, zero_smul]
  contDiffAt hx := rj2_cd hx (hf.contDiffAt hx) h

end

open Gravity

/-! ## Dilation -/

section
variable (ha : 0 < a) (b : BlockField) (g h s : Tensor) (u : VField)
include ha

private theorem dilate_puncture (f : T → E) :
    dilate a (puncture f) = puncture (fun x => f (a • x)) := by
  funext x
  rw [dilate_apply]
  by_cases hx : x = 0
  · rw [hx, smul_zero, puncture_at_zero, puncture_at_zero]
  · rw [puncture_eq _ (smul_ne_zero ha.ne' hx), puncture_eq _ hx]

theorem canonical_dilate :
    canonical (dilate a g) = dilate a (canonical g) := by
  simp only [canonical, dilate_puncture ha, rj1_dilate ha.le, dilate_apply]

theorem grav_dilate :
    grav (dilate a g) = dilate a (grav g) := by
  simp only [grav, dilate_puncture ha, rj2_dilate ha.le, dilate_apply]

theorem gravLin_dilate :
    gravLin (dilate a g) (dilate a h) = dilate a (gravLin g h) := by
  simp only [gravLin, dilate_puncture ha, rj2_dilate ha.le, dilate_apply]

theorem gravPrin_dilate :
    gravPrin (dilate a g) (dilate a h) = dilate a (gravPrin g h) := by
  simp only [gravPrin, dilate_puncture ha, rj2_dilate ha.le, dilate_apply]

theorem divert_dilate :
    divert (dilate a g) (dilate a s) = dilate a (divert g s) := by
  simp only [divert, dilate_puncture ha, rj1_dilate ha.le, dilate_apply, dir_smul ha]

theorem divertLin_dilate :
    divertLin (dilate a g) (dilate a h) (dilate a s) = dilate a (divertLin g h s) := by
  simp only [divertLin, dilate_puncture ha, rj1_dilate ha.le, dilate_apply]

theorem gaugeZ_dilate :
    gaugeZ (dilate a b) (dilate a u) = dilate a (gaugeZ b u) := by
  simp only [gaugeZ, dilate_puncture ha, rj1_dilate ha.le, dilate_apply, dir_smul ha]

theorem gaugeC_dilate :
    gaugeC (dilate a b) (dilate a h) = dilate a (gaugeC b h) := by
  simp only [gaugeC, dilate_puncture ha, rj1_dilate ha.le, dilate_apply]

end

/-! ## Linearities -/

namespace Gravity

theorem Linear.post {F H : Type} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H] {k : ℕ∞ω} {D : (T → E) → T → F}
    (h : Linear k D) (B : T → F → H) (hB : ∀ x, IsLinearMap ℝ (B x)) :
    Linear k (fun u => puncture fun x => B x (D u x)) where
  add hu hv := by
    simp only [puncture, h.add hu hv, Pi.add_apply, (hB _).map_add]
    exact Set.indicator_add _ (fun x => B x (D _ x)) (fun x => B x (D _ x))
  smul r _ := by
    simp only [puncture, h.smul, Pi.smul_apply, (hB _).map_smul]
    exact Set.indicator_smul _ (fun _ => r) (fun x => B x (D _ x))

theorem prin_linear (g : G) : IsLinearMap ℝ (prin g) where
  map_add u v := by
    simp only [prin, Pi.add_apply, mulVec_add, Finset.sum_add_distrib, neg_add]
  map_smul c u := by
    simp only [prin, Pi.smul_apply, mulVec_smul, ← Finset.smul_sum, smul_neg]

theorem zJet_linear (η : T) (b : Block) : IsLinearMap ℝ (zJet η b) where
  map_add u v := by
    simp only [zJet, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, add_sub_add_comm,
      mulVec_add, Finset.sum_add_distrib]
  map_smul c u := by
    simp only [zJet, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_comm _ c,
      ← smul_sub, mulVec_smul, ← Finset.smul_sum]

theorem cJet_linear (b : Jet1 Block) : IsLinearMap ℝ (cJet b) where
  map_add u v := by
    unfold cJet
    rw [← mulVec_add, add_add_add_comm (_ *ᵥ u.1), Prod.fst_add, mulVec_add,
      Prod.snd_add, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, mulVec_add]
  map_smul c u := by
    simp only [cJet, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      mulVec_smul, ← Finset.smul_sum, ← smul_add]

end Gravity

theorem gravLin_linear (g : Tensor) : Gravity.Linear 2 (gravLin g) := by
  unfold gravLin
  exact rj2_linear.post (fun x => fderiv ℝ (ein 0) (rj2 g x)) fun _ =>
    ⟨map_add _, map_smul _⟩

theorem gravPrin_linear (g : Tensor) : Gravity.Linear 2 (gravPrin g) := by
  unfold gravPrin
  exact rj2_linear.post (fun x (z : Jet2 G) => prin (g x) z.2) fun x =>
    ⟨fun _ _ => (prin_linear _).map_add .., fun _ _ => (prin_linear _).map_smul ..⟩

theorem gaugeZ_linear (b : BlockField) : Gravity.Linear 1 (gaugeZ b) := by
  unfold gaugeZ
  exact rj1_linear.post (fun x => zJet (dir x) (b x)) fun _ => zJet_linear ..

theorem gaugeC_linear (b : BlockField) : Gravity.Linear 1 (gaugeC b) := by
  unfold gaugeC
  exact rj1_linear.post (fun x => cJet (rj1 b x)) fun _ => cJet_linear ..

theorem divertLin_linear (g s : Tensor) : Gravity.Linear 1 (fun h => divertLin g h s) := by
  unfold divertLin
  apply rj1_linear.post (fun x z => fderiv ℝ chr (rj1 g x) z *ᵥ s x) fun _ => ?_
  constructor
  · intro u v; rw [map_add, add_mulVec]
  · intro c u; rw [map_smul, smul_mulVec]

theorem divertLin_linear_right (g h : Tensor) : IsLinearMap ℝ (divertLin g h) where
  map_add s t := by
    simp only [divertLin, puncture, Pi.add_apply, mulVec_add, Set.indicator_add]
    rfl
  map_smul c s := by
    simp only [divertLin, puncture, Pi.smul_apply, mulVec_smul]
    exact Set.indicator_smul _ (fun _ => c) _

theorem Gravity.dJet_linear (η : T) (g : Jet1 G) : IsLinearMap ℝ (dJet η g) where
  map_add u v := by
    simp only [dJet, dvg, Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add,
      Finset.sum_add_distrib, smul_add]
    rw [add_add_add_comm (_ *ᵥ u.1), add_sub_add_comm]
  map_smul c u := by
    simp only [dJet, dvg, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul,
      smul_comm _ c, ← Finset.smul_sum, ← smul_add, ← smul_sub]

theorem divert_linear (g : Tensor) : Gravity.Linear 1 (divert g) := by
  unfold divert
  exact rj1_linear.post (fun x => dJet (dir x) (rj1 g x)) fun _ => dJet_linear ..

/-! ## Block structure -/

namespace Block

@[expose] def aMap : Block →L[ℝ] M := symmMat.comp (ContinuousLinearMap.fst ..)
@[expose] def bMap : Block →L[ℝ] N :=
  symmMat.comp ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))
@[expose] def gammaMap : Block →L[ℝ] U :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)

theorem isSymm_A (b : Block) : b.A.IsSymm := isSymm_symmMat _
theorem isSymm_B (b : Block) : b.B.IsSymm := isSymm_symmMat _

theorem isOpen_pos : IsOpen {b : Block | b.Pos} :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    (aMap.continuous.continuousAt.eventually_posDef h.1 (Eventually.of_forall isSymm_A)).and
      (bMap.continuous.continuousAt.eventually_posDef h.2 (Eventually.of_forall isSymm_B))

end Block

theorem canonical_pos (g : Tensor) : (canonical g).Pos := by
  intro x hx
  simp only [canonical, puncture_eq _ hx, Block.Pos, Block.A, Block.B,
    symmMat_of_isSymm isSymm_one]
  exact ⟨PosDef.one, PosDef.one⟩

theorem canonical_adapted (g : Tensor) : (canonical g).Adapted g := by
  intro x hx
  rw [canonical, puncture_eq _ hx]
  rfl

theorem det_ne_of_good {g : Tensor} (hg : Good g) {x} (hx : x ≠ 0) : (mat (g x)).det ≠ 0 :=
  (hg x hx).det_ne

/-! ## Smooth dependence of jet expressions -/

namespace Gravity
open scoped SmoothAt

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {x : E'} {k : ℕ∞ω}

theorem prin_cd {g : E' → G} {h : E' → Hess G} (hg : ContDiffAt ℝ k g x)
    (hh : ContDiffAt ℝ k h x) (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => prin (g y) (h y)) x := by
  unfold prin
  smooth_at [einA_cd]
  exact hd

theorem ein_fderiv_cd {g : E' → Jet2 G} (hg : ContDiffAt ℝ k g x)
    (hd : (mat (g x).1.1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => fderiv ℝ (ein 0) (g y)) x :=
  have h : ContDiffAt ℝ (k+1) (ein 0) (g x) :=
    ein_cd contDiffAt_const contDiffAt_id hd
  (h.fderiv_right le_rfl).comp x hg

theorem chr_fderiv_cd {g : E' → Jet1 G} (hg : ContDiffAt ℝ k g x)
    (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => fderiv ℝ chr (g y)) x :=
  have h : ContDiffAt ℝ (k+1) chr (g x) := chr_cd contDiffAt_id hd
  (h.fderiv_right le_rfl).comp x hg

theorem error_cd {g : E' → Jet2 G} {h : E' → Jet1 G} (hg : ContDiffAt ℝ k g x)
    (hh : ContDiffAt ℝ k h x) (hd : (mat (g x).1.1).det ≠ 0)
    (hd' : (mat ((g x).1.1 + (h x).1)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => error (g y) (h y)) x := by
  unfold error
  smooth_at [ein_cd, ein_fderiv_cd]
  all_goals first | exact hd | exact hd'

theorem dJet_cd {η : E' → T} {g : E' → Jet1 G} {s : E' → Jet1 G} (hη : ContDiffAt ℝ k η x)
    (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x) (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => dJet (η y) (g y) (s y)) x := by
  unfold dJet
  smooth_at [dvg_cd]
  all_goals exact hd

theorem dError_cd {g : E' → Jet1 G} {s : E' → G} {h : E' → Jet1 G} {t : E' → G}
    (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x) (hh : ContDiffAt ℝ k h x)
    (ht : ContDiffAt ℝ k t x) (hd : (mat (g x).1).det ≠ 0)
    (hd' : (mat ((g x).1 + (h x).1)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => dError (g y) (s y) (h y) (t y)) x := by
  unfold dError
  smooth_at [chr_cd, chr_fderiv_cd]
  all_goals first | exact hd | exact hd'

theorem zJet_cd {η : E' → T} {b : E' → Block} {u : E' → Jet1 T} (hη : ContDiffAt ℝ k η x)
    (hb : ContDiffAt ℝ k b x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => zJet (η y) (b y) (u y)) x := by
  unfold zJet Block.B Block.gamma
  smooth_at

theorem cTop_cd {b : E' → Block} (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => cTop (b y)) x := by
  unfold cTop Block.B
  smooth_at

theorem cLow_cd {b : E' → Jet1 Block} (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => cLow (b y)) x := by
  unfold cLow Block.B Block.gamma
  smooth_at

theorem cJet_cd {b : E' → Jet1 Block} {h : E' → Jet1 G} (hb : ContDiffAt ℝ k b x)
    (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun y => cJet (b y) (h y)) x := by
  unfold cJet Block.A
  smooth_at [cTop_cd, cLow_cd]

theorem einB_cd {g : E' → Jet1 G} (hg : ContDiffAt ℝ k g x) (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => einB (g y)) x := by
  unfold einB
  smooth_at [samples_cd, ein_fderiv_cd]
  all_goals exact hd

theorem einC_cd {g : E' → Jet2 G} (hg : ContDiffAt ℝ k g x) (hd : (mat (g x).1.1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => einC (g y)) x := by
  unfold einC
  smooth_at [samples_cd, ein_fderiv_cd]
  all_goals exact hd

theorem fixA_cd {b : E' → Block} (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => fixA (b y)) x := by
  unfold fixA Block.A
  smooth_at [cTop_cd]

theorem fixB_cd {b : E' → Jet1 Block} (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => fixB (b y)) x := by
  unfold fixB Block.A Block.B Block.gamma
  smooth_at [cTop_cd, cLow_cd]

theorem cLowDer_cd {η : E' → T} {b : E' → Jet2 Block} (hη : ContDiffAt ℝ k η x)
    (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => cLowDer (η y) (b y)) x := by
  unfold cLowDer Block.B Block.gamma
  smooth_at [cTop_cd]

theorem fixC_cd {η : E' → T} {b : E' → Jet2 Block} (hη : ContDiffAt ℝ k η x)
    (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => fixC (η y) (b y)) x := by
  unfold fixC Block.A Block.B Block.gamma
  smooth_at [cTop_cd, cLow_cd, cLowDer_cd]

theorem linA_cd {g : E' → G} {b : E' → Block} (hg : ContDiffAt ℝ k g x)
    (hb : ContDiffAt ℝ k b x) (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => linA (g y) (b y)) x := by
  unfold linA
  smooth_at [fixA_cd]
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    einA_cd contDiffAt_id hd i j

theorem linB_cd {g : E' → Jet1 G} {b : E' → Jet1 Block} (hg : ContDiffAt ℝ k g x)
    (hb : ContDiffAt ℝ k b x) (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => linB (g y) (b y)) x := by
  unfold linB
  smooth_at [einB_cd, fixB_cd]
  all_goals exact hd

theorem linC_cd {η : E' → T} {g : E' → Jet2 G} {b : E' → Jet2 Block} (hη : ContDiffAt ℝ k η x)
    (hg : ContDiffAt ℝ k g x) (hb : ContDiffAt ℝ k b x) (hd : (mat (g x).1.1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => linC (η y) (g y) (b y)) x := by
  unfold linC
  smooth_at [einC_cd, fixC_cd]
  all_goals exact hd

theorem gaugeSymbol_cd {b : E' → Block} {ξ : E' → T} (hb : ContDiffAt ℝ k b x)
    (hξ : ContDiffAt ℝ k ξ x) :
    ContDiffAt ℝ k (fun y => gaugeSymbol (b y) (ξ y)) x := by
  unfold gaugeSymbol
  smooth_at [cTop_cd]

theorem dLower_cd {η : E' → T} {g : E' → Jet1 G} {s : E' → Jet1 G} (hη : ContDiffAt ℝ k η x)
    (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun y => dLower (η y) (g y) (s y)) x := by
  unfold dLower
  smooth_at

theorem stressCorrection_cd {g : E' → G} {s : E' → G} {h : E' → G} (hg : ContDiffAt ℝ k g x)
    (hs : ContDiffAt ℝ k s x) (hh : ContDiffAt ℝ k h x) (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => stressCorrection (g y) (s y) (h y)) x := by
  unfold stressCorrection
  smooth_at
  all_goals exact hd

theorem stressJ_cd {g : E' → G} {s : E' → G} (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x)
    (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => stressJ (g y) (s y)) x := by
  unfold stressJ
  smooth_at [samples_cd, stressCorrection_cd]
  all_goals exact hd

theorem stressDJ_cd {g s : E' → Jet1 G} (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x)
    (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => stressDJ (g y) (s y)) x := by
  have h : ContDiffAt ℝ (k+1) (Function.uncurry stressJ) ((g x).1, (s x).1) :=
    stressJ_cd contDiffAt_id.fst contDiffAt_id.snd hd
  unfold stressDJ
  apply contDiffAt_pi.mpr
  intro i
  exact ((h.fderiv_right le_rfl).comp x (hg.fst.prodMk hs.fst)).clm_apply
    (((contDiffAt_pi.mp hg.snd) i).prodMk (contDiffAt_pi.mp hs.snd i))

theorem stressLinear_cd {η : E' → T} {g : E' → Jet1 G} {s : E' → Jet1 G}
    (hη : ContDiffAt ℝ k η x) (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x)
    (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => stressLinear (η y) (g y) (s y)) x := by
  unfold stressLinear
  smooth_at [samples_cd, dLower_cd, stressJ_cd, stressDJ_cd]
  all_goals exact hd

theorem stressFlux_cd {g : E' → G} {s : E' → G} {h : E' → G} (hg : ContDiffAt ℝ k g x)
    (hs : ContDiffAt ℝ k s x) (hh : ContDiffAt ℝ k h x) (hd : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => stressFlux (g y) (s y) (h y)) x := by
  unfold stressFlux
  smooth_at [stressJ_cd]
  all_goals exact hd

theorem stressLower_cd {η : E' → T} {g : E' → Jet1 G} {s : E' → Jet1 G} {h : E' → G}
    (hη : ContDiffAt ℝ k η x) (hg : ContDiffAt ℝ k g x) (hs : ContDiffAt ℝ k s x)
    (hh : ContDiffAt ℝ k h x) (hd : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ k (fun y => stressLower (η y) (g y) (s y) (h y)) x := by
  unfold stressLower
  smooth_at [stressJ_cd, stressDJ_cd]
  all_goals exact hd

end Gravity

/-! ## Regularity of fields -/

section

variable {k : ℕ∞ω} {g h s : Tensor} {b : BlockField} {u : VField}

theorem canonical_isCd (hd : Good g) (hg : IsCd (k+1) g) : IsCd k (canonical g) := by
  unfold canonical
  exact isCd_puncture fun _ hx => contDiffAt_const.prodMk (contDiffAt_const.prodMk
    (chr_cd ((rj1_isCd hg le_rfl).contDiffAt hx) (det_ne_of_good hd hx)))

theorem grav_isCd (hd : Good g) (hg : IsCd (k+2) g) : IsCd k (grav g) := by
  unfold grav
  exact isCd_puncture fun _ hx =>
    ein_cd contDiffAt_const ((rj2_isCd hg le_rfl).contDiffAt hx) (det_ne_of_good hd hx)

theorem gravLin_isCd (hd : Good g) (hg : IsCd (k+2) g) (hh : IsCd (k+2) h) :
    IsCd k (gravLin g h) := by
  unfold gravLin
  exact isCd_puncture fun _ hx =>
    (ein_fderiv_cd ((rj2_isCd hg le_rfl).contDiffAt hx) (det_ne_of_good hd hx)).clm_apply
      ((rj2_isCd hh le_rfl).contDiffAt hx)

theorem gravPrin_isCd (hd : Good g) (hg : IsCd k g) (hh : IsCd (k+2) h) :
    IsCd k (gravPrin g h) := by
  unfold gravPrin
  exact isCd_puncture fun _ hx =>
    prin_cd (hg.contDiffAt hx) ((rj2_isCd hh le_rfl).contDiffAt hx).snd (det_ne_of_good hd hx)

theorem divert_isCd (hd : Good g) (hg : IsCd (k+1) g) (hs : IsCd (k+1) s) :
    IsCd k (divert g s) := by
  unfold divert
  exact isCd_puncture fun _ hx =>
    dJet_cd (contDiffAt_dir hx) ((rj1_isCd hg le_rfl).contDiffAt hx)
      ((rj1_isCd hs le_rfl).contDiffAt hx) (det_ne_of_good hd hx)

theorem divertLin_isCd (hd : Good g) (hg : IsCd (k+1) g) (hh : IsCd (k+1) h) (hs : IsCd k s) :
    IsCd k (divertLin g h s) := by
  unfold divertLin
  exact isCd_puncture fun _ hx =>
    ((chr_fderiv_cd ((rj1_isCd hg le_rfl).contDiffAt hx) (det_ne_of_good hd hx)).clm_apply
      ((rj1_isCd hh le_rfl).contDiffAt hx)).matrix_mulVec (hs.contDiffAt hx)

theorem gaugeZ_isCd (hb : IsCd k b) (hu : IsCd (k+1) u) : IsCd k (gaugeZ b u) := by
  unfold gaugeZ
  exact isCd_puncture fun _ hx =>
    zJet_cd (contDiffAt_dir hx) (hb.contDiffAt hx) ((rj1_isCd hu le_rfl).contDiffAt hx)

theorem gaugeC_isCd (hb : IsCd (k+1) b) (hh : IsCd (k+1) h) : IsCd k (gaugeC b h) := by
  unfold gaugeC
  exact isCd_puncture fun _ hx =>
    cJet_cd ((rj1_isCd hb le_rfl).contDiffAt hx) ((rj1_isCd hh le_rfl).contDiffAt hx)

end

/-! ## Lowering Christoffel -/

/-- Lowered Christoffel, depending linearly on metric derivatives. -/
def chrLow : (Ix → G) →L[ℝ] U :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => chr (ten 1, d)
    map_add' := fun _ _ => chr_add ..
    map_smul' := fun _ _ => chr_smul ..
  }

theorem lower_chr {g : Jet1 G} (hg : (mat g.1).det ≠ 0) :
    mat g.1 * chr g = chrLow g.2 := by
  let h : Jet1 G := (ten 1, g.2)
  have e : mat h.1 = 1 := (mat_ten _).trans (symmMat_of_isSymm isSymm_one)
  have hd : (mat h.1).det ≠ 0 := by rw [e, det_one]; exact one_ne_zero
  calc
    _ = mat h.1 * chr h := by
      refine Matrix.ext fun i p => ?_
      induction p using ix_induction with
      | _ a b => exact (chr_lower hg i a b).trans (chr_lower hd i a b).symm
    _ = chr h := by rw [e, Matrix.one_mul]
    _ = _ := rfl

theorem lower_chr_lin {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (h : Jet1 G) :
    mat g.1 * fderiv ℝ chr g h = chrLow h.2 - mat h.1 * chr g := by
  let L : Jet1 G →L[ℝ] M := mat.comp (ContinuousLinearMap.fst ..)
  let R : Jet1 G →L[ℝ] U := chrLow.comp (ContinuousLinearMap.snd ..)
  have he : (fun k => L k * chr k) =ᶠ[𝓝 g] R := by
    have hc : ContinuousAt L g := L.continuous.continuousAt
    exact (hc.matrix_det.eventually_ne hg).mono fun _ hk => lower_chr hk
  have hc : DifferentiableAt ℝ chr g :=
    (chr_cd (n := 1) contDiffAt_id hg).differentiableAt one_ne_zero
  have d := isBoundedBilinearMap_matrix_mul.fderiv_comp_apply L.differentiableAt hc h
  rw [he.fderiv_eq, R.fderiv, L.fderiv] at d
  exact eq_sub_of_add_eq' d.symm

/-! ## Locality -/

@[simp] theorem canonical_at_zero (g) : canonical g 0 = 0 := by
  rw [canonical, puncture_at_zero]

@[simp] theorem grav_at_zero (g) : grav g 0 = 0 := by
  rw [grav, puncture_at_zero]

@[simp] theorem gravLin_at_zero (g h) : gravLin g h 0 = 0 := by
  rw [gravLin, puncture_at_zero]

@[simp] theorem gravPrin_at_zero (g h) : gravPrin g h 0 = 0 := by
  rw [gravPrin, puncture_at_zero]

@[simp] theorem divert_at_zero (g s) : divert g s 0 = 0 := by
  rw [divert, puncture_at_zero]

@[simp] theorem divertLin_at_zero (g h s) : divertLin g h s 0 = 0 := by
  rw [divertLin, puncture_at_zero]

@[simp] theorem gaugeZ_at_zero (b u) : gaugeZ b u 0 = 0 := by
  rw [gaugeZ, puncture_at_zero]

@[simp] theorem gaugeC_at_zero (b h) : gaugeC b h 0 = 0 := by
  rw [gaugeC, puncture_at_zero]

private theorem puncture_congr {E : Type} [Zero E] {x : T} {f g : T → E} (h : f x = g x) :
    puncture f x = puncture g x := by
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, puncture_at_zero]
  · rw [puncture_eq _ hx, puncture_eq _ hx, h]

section
variable {g g' h h' s s' : Tensor} {b b' : BlockField} {u u' : VField} {x : T}

theorem canonical_congr (hg : g =ᶠ[𝓝 x] g') :
    canonical g x = canonical g' x := by
  unfold canonical
  exact puncture_congr (by rw [rj1_congr hg])

theorem grav_congr (hg : g =ᶠ[𝓝 x] g') :
    grav g x = grav g' x := by
  unfold grav
  exact puncture_congr (by rw [rj2_congr hg])

theorem gravLin_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    gravLin g h x = gravLin g' h' x := by
  unfold gravLin
  exact puncture_congr (by rw [rj2_congr hg, rj2_congr hh])

theorem gravPrin_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    gravPrin g h x = gravPrin g' h' x := by
  unfold gravPrin
  exact puncture_congr (by rw [hg.self_of_nhds, rj2_congr hh])

theorem divert_congr (hg : g =ᶠ[𝓝 x] g') (hs : s =ᶠ[𝓝 x] s') :
    divert g s x = divert g' s' x := by
  unfold divert
  exact puncture_congr (by rw [rj1_congr hg, rj1_congr hs])

theorem divertLin_congr (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') (hs : s =ᶠ[𝓝 x] s') :
    divertLin g h s x = divertLin g' h' s' x := by
  unfold divertLin
  exact puncture_congr (by rw [rj1_congr hg, rj1_congr hh, hs.self_of_nhds])

theorem gaugeZ_congr (hb : b =ᶠ[𝓝 x] b') (hu : u =ᶠ[𝓝 x] u') :
    gaugeZ b u x = gaugeZ b' u' x := by
  unfold gaugeZ
  exact puncture_congr (by rw [hb.self_of_nhds, rj1_congr hu])

theorem gaugeC_congr (hb : b =ᶠ[𝓝 x] b') (hh : h =ᶠ[𝓝 x] h') :
    gaugeC b h x = gaugeC b' h' x := by
  unfold gaugeC
  exact puncture_congr (by rw [rj1_congr hb, rj1_congr hh])

end

/-! ## Remainders -/

namespace Gravity

variable {g : Jet2 G}

theorem ein_split (hd : (mat g.1.1).det ≠ 0) (h : Jet2 G) :
    ein 0 (g+h) = ein 0 g + fderiv ℝ (ein 0) g h +
      (prin (g.1.1 + h.1.1) h.2 - prin g.1.1 h.2) + error g h.1 := by
  have he : ein 0 (g+h) =
      ein 0 (g + (h.1, 0)) + prin (g.1.1 + h.1.1) h.2 := by
    rw [show g + h = (g.1+h.1, g.2+h.2) from rfl,
      ein_hess 0 (g.1 + h.1) (g.2 + h.2),
      show g + (h.1, 0) = (g.1 + h.1, g.2) from Prod.ext rfl (add_zero _),
      ein_hess 0 _ g.2]
    change ein 0 ((g.1 + h.1), 0) + prin (g.1.1 + h.1.1) (g.2 + h.2) = _
    rw [(prin_linear _).map_add, ← add_assoc]
    rfl
  have dh : fderiv ℝ (ein 0) g h =
      fderiv ℝ (ein 0) g (h.1, 0) + prin g.1.1 h.2 := by
    rw [prin, ← fderiv_ein_hess 0 g hd, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [he, dh, error]
  abel

theorem dJet_split (η : T) (g s h t : Jet1 G) :
    dJet η (g+h) (s+t) = dJet η g s + dJet η g t +
      fderiv ℝ chr g h *ᵥ s.1 + dError g s.1 h t.1 := by
  rw [← (dJet_linear η g).map_add]
  simp only [dJet, dvg, Prod.fst_add, dError, sub_mulVec]
  abel

@[simp] theorem error_zero (g : Jet2 G) : error g 0 = 0 := by
  rw [error, Prod.mk_zero_zero, add_zero, map_zero, sub_self, sub_self]

@[simp] theorem dError_zero (g : Jet1 G) (s t : G) : dError g s 0 t = 0 := by
  rw [dError, add_zero, sub_self, zero_mulVec, map_zero, zero_mulVec, sub_self]

theorem ein_diff (hd : (mat g.1.1).det ≠ 0) : DifferentiableAt ℝ (ein 0) g :=
  (ein_cd (n := 1) contDiffAt_const contDiffAt_id hd).differentiableAt one_ne_zero

theorem chr_diff {g : Jet1 G} (hd : (mat g.1).det ≠ 0) : DifferentiableAt ℝ chr g :=
  (chr_cd (n := 1) contDiffAt_id hd).differentiableAt one_ne_zero

private theorem diff_change {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : F → H} {x : F}
    (h : DifferentiableAt ℝ f x) (L : E →L[ℝ] F) :
    HasFDerivAt (fun z => f (x + L z) - f x) ((fderiv ℝ f x).comp L) 0 := by
  have hf : HasFDerivAt f (fderiv ℝ f x) (x + L 0) := by
    rw [map_zero, add_zero]
    exact h.hasFDerivAt
  exact (hf.comp 0 (L.hasFDerivAt.const_add _)).sub_const _

theorem fderiv_error (hd : (mat g.1.1).det ≠ 0) : fderiv ℝ (error g) 0 = 0 := by
  let L : Jet1 G →L[ℝ] Jet2 G := ContinuousLinearMap.inl ..
  exact ((diff_change (ein_diff hd) L).sub
    ((fderiv ℝ (ein 0) g).comp L).hasFDerivAt).fderiv.trans (sub_self _)

theorem fderiv_dError {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (s : G) :
    fderiv ℝ (Function.uncurry (dError g s)) 0 = 0 := by
  let L : (Jet1 G × G) →L[ℝ] Jet1 G := ContinuousLinearMap.fst ..
  let R : (Jet1 G × G) →L[ℝ] G := ContinuousLinearMap.snd ..
  let A := (fderiv ℝ chr g).comp L
  have hf := diff_change (chr_diff hd) L
  have hs : DifferentiableAt ℝ (fun z => s + R z) 0 := R.differentiableAt.const_add s
  change fderiv ℝ ((fun z => (chr (g + L z) - chr g) *ᵥ (s + R z)) -
    fun z => A z *ᵥ s) 0 = 0
  rw [fderiv_sub (hf.differentiableAt.matrix_mulVec hs)
    (A.differentiableAt.matrix_mulVec (differentiableAt_const _)), sub_eq_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply hf.differentiableAt hs v,
    isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply A.differentiableAt
      (differentiableAt_const _) v,
    hf.fderiv, A.fderiv, map_zero, map_zero, map_zero, add_zero, add_zero, sub_self,
    zero_mulVec, zero_mulVec]

end Gravity

theorem grav_split {g h : Tensor} (hd : Good g) (hg : IsCd 2 g) (hh : IsCd 2 h) :
    grav (g+h) =
      grav g + gravLin g h + (gravPrin (g+h) h - gravPrin g h) +
      puncture (fun x => error (rj2 g x) (rj1 h x)) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hx : x = 0
  · simp [hx]
  simp only [grav, gravLin, gravPrin, puncture_eq _ hx, rj2_linear.add hg hh, Pi.add_apply]
  exact ein_split (g := rj2 g x) (det_ne_of_good hd hx) _

theorem divert_split {g h s t : Tensor} (hg : IsCd 1 g) (hs : IsCd 1 s)
    (hh : IsCd 1 h) (ht : IsCd 1 t) :
    divert (g+h) (s+t) =
      divert g s + divert g t + divertLin g h s +
      puncture (fun x => dError (rj1 g x) (s x) (rj1 h x) (t x)) := by
  funext x
  simp only [Pi.add_apply]
  by_cases hx : x = 0
  · simp [hx]
  simp only [divert, divertLin, puncture_eq _ hx, rj1_linear.add hg hh,
    rj1_linear.add hs ht, Pi.add_apply]
  exact dJet_split ..

/-! ## Physical normalization -/

namespace Gravity

/-- Differentiate a value scaling identity. -/
private theorem fderiv_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {g : E}
    (L : E →L[ℝ] E) (r : ℝ) (he : ∀ x, f (L x) = r • f x)
    (hc : DifferentiableAt ℝ f g) (hc' : DifferentiableAt ℝ f (L g)) (v) :
    fderiv ℝ f (L g) (L v) = r • fderiv ℝ f g v := by
  have d : HasFDerivAt (fun x => f (L x)) ((fderiv ℝ f (L g)).comp L) g :=
    hc'.hasFDerivAt.comp g L.hasFDerivAt
  rw [funext he] at d
  exact DFunLike.congr_fun (d.unique (hc.hasFDerivAt.const_smul r)) v

private def scale1L (r : ℝ) : Jet1 G →L[ℝ] Jet1 G :=
  ContinuousLinearMap.prodMap (.id ..) (r • ContinuousLinearMap.id ℝ _)

private def scale2L (r : ℝ) : Jet2 G →L[ℝ] Jet2 G :=
  ContinuousLinearMap.prodMap (scale1L r) (r ^ 2 • ContinuousLinearMap.id ℝ _)

theorem ein_fderiv_scale (r : ℝ) {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) (v) :
    fderiv ℝ (ein 0) (scaleJet2 r g) (scaleJet2 r v) = r ^ 2 • fderiv ℝ (ein 0) g v :=
  fderiv_scale (scale2L r) _ (ein_scale_zero r) (ein_diff hd) (ein_diff hd) v

theorem chr_fderiv_scale (r : ℝ) {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (v) :
    fderiv ℝ chr (scaleJet1 r g) (scaleJet1 r v) = r • fderiv ℝ chr g v :=
  fderiv_scale (scale1L r) _ (chr_scale r) (chr_diff hd) (chr_diff hd) v

theorem error_scale (r : ℝ) {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) (h : Jet1 G) :
    error (scaleJet2 r g) (scaleJet1 r h) = r ^ 2 • error g h := by
  have e : (scaleJet1 r h, 0) = scaleJet2 r (h, 0) :=
    Prod.ext rfl (smul_zero (r ^ 2)).symm
  have e' : scaleJet2 r (g + (h, 0)) = scaleJet2 r g + scaleJet2 r (h, 0) :=
    map_add (scale2L r) _ _
  rw [error, error, e, ein_fderiv_scale r hd, ← e', ein_scale_zero, ein_scale_zero,
    ← smul_sub, ← smul_sub]

end Gravity

section
variable {x : T}

theorem grav_physical (hx : x ≠ 0) (g : Tensor) :
    grav g x = rad x ^ 2 • ein 0 (j2 g x) := by
  rw [grav, puncture_eq _ hx, rj2, ein_scale_zero]

theorem gravLin_physical (hx : x ≠ 0) {g : Tensor} (hd : (mat (g x)).det ≠ 0) (h : Tensor) :
    gravLin g h x = rad x ^ 2 • fderiv ℝ (ein 0) (j2 g x) (j2 h x) := by
  rw [gravLin, puncture_eq _ hx]
  exact ein_fderiv_scale _ (g := j2 g x) hd _

theorem Gravity.dJet_eq (η : T) (g s : Jet1 G) :
    dJet η g s = chr g *ᵥ s.1 + ∑ i, q i *ᵥ (s.2 i - (2 * η i) • s.1) := by
  simp only [dJet, dvg, mulVec_sub, mulVec_smul, mul_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, add_sub_assoc]

theorem divert_physical (hx : x ≠ 0) (g : Tensor) {s : Tensor} (hs : DifferentiableAt ℝ s x) :
    divert g (fun y => rad y ^ 2 • s y) x = rad x ^ 3 • dvg (j1 g x) (j1 s x) := by
  rw [divert, puncture_eq _ hx, dJet_eq, dvg, smul_add, Finset.smul_sum]
  congr 1
  · rw [rj1, chr_scale, rj1_fst, mulVec_smul, smul_mulVec, ← mul_smul, ← pow_succ]
    rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_smul]
  congr 1
  have hr := differentiableAt_rad hx
  simp only [pow_two]
  change rad x • pd i (((rad : T → ℝ) * rad) • s) x -
    (2 * dir x i) • ((rad x * rad x) • s x) = rad x ^ 3 • pd i s x
  rw [pd_smul (hr.mul hr) hs, pd_mul hr hr, pd_rad _ hx, Pi.mul_apply]
  module

theorem divertLin_physical (hx : x ≠ 0) {g : Tensor} (hd : (mat (g x)).det ≠ 0)
    (h s : Tensor) :
    divertLin g h (fun y => rad y ^ 2 • s y) x =
      rad x ^ 3 • (fderiv ℝ chr (j1 g x) (j1 h x) *ᵥ s x) := by
  rw [divertLin, puncture_eq _ hx, rj1, rj1, chr_fderiv_scale _ (g := j1 g x) hd,
    mulVec_smul, smul_mulVec, ← mul_smul, ← pow_succ]

theorem gaugeZ_physical (hx : x ≠ 0) {g : Tensor} {b : BlockField}
    (ha : (b x).gamma = chr (rj1 g x)) {u : VField} (hu : DifferentiableAt ℝ u x) :
    gaugeZ b (fun y => rad y • u y) x =
      rad x ^ 2 • ((b x).B *ᵥ killing (j1 g x) (j1 u x)) := by
  rw [gaugeZ, puncture_eq _ hx, zJet, killing, ← mulVec_smul,
    smul_sub, Finset.smul_sum, ha, rj1, chr_scale, transpose_smul, rj1_fst]
  congr 2
  · rw [mulVec_smul, smul_mulVec, ← mul_smul, ← sq]
    rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_smul]
  congr 1
  change rad x • pd i ((rad : T → ℝ) • u) x - dir x i • (rad x • u x) =
    rad x ^ 2 • pd i u x
  rw [pd_smul (differentiableAt_rad hx) hu, pd_rad _ hx]
  module

/-- Factoring the detector through divergence. -/
theorem gaugeC_eq (hx : x ≠ 0) {b : BlockField} {h : Tensor}
    (hb : DifferentiableAt ℝ b x) (hh : DifferentiableAt ℝ h x) :
    gaugeC b h x =
      (b x).A *ᵥ ((b x).gamma *ᵥ ((b x).B *ᵥ h x) +
        ∑ i, q i *ᵥ rpd i (fun y => (b y).B *ᵥ h y) x) := by
  rw [gaugeC, puncture_eq _ hx, cJet, cLow, rj1_fst, rj1_fst, add_mulVec, sum_mulVec,
    ← mulVec_mulVec, add_assoc, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cTop, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  congr 1
  let B := Block.bMap
  have hBi : pd i (B ∘ b) x = B (pd i b x) := by
    rw [pd, fderiv_comp _ B.differentiableAt hb, B.fderiv]
    rfl
  change B (rad x • pd i b x) *ᵥ h x + B (b x) *ᵥ (rad x • pd i h x) =
    rad x • pd i (fun y => (B ∘ b) y *ᵥ h y) x
  rw [pd_matrix_mulVec (B.differentiableAt.comp x hb) hh, hBi, map_smul,
    smul_mulVec, mulVec_smul, smul_add]
  rfl

theorem gaugeC_physical (hx : x ≠ 0) {g : Tensor} {b : BlockField}
    (ha : (b x).gamma = chr (rj1 g x)) {h : Tensor}
    (hb : DifferentiableAt ℝ b x) (hh : DifferentiableAt ℝ h x) :
    gaugeC b h x =
      rad x • ((b x).A *ᵥ dvg (j1 g x) (j1 (fun y => (b y).B *ᵥ h y) x)) := by
  rw [gaugeC_eq hx hb hh, ha, rj1, chr_scale, smul_mulVec]
  simp only [rpd, mulVec_smul, ← Finset.smul_sum, ← smul_add]
  rfl

end

/-! ## Parameter derivatives -/

section

theorem Gravity.dJet_deriv (η : T) {g s : ℝ → Jet1 G} {h t : Jet1 G} {z : ℝ}
    (hg : HasDerivAt g h z) (hs : HasDerivAt s t z) (hd : (mat (g z).1).det ≠ 0) :
    HasDerivAt (fun y => dJet η (g y) (s y))
      (dJet η (g z) t + fderiv ℝ chr (g z) h *ᵥ (s z).1) z := by
  have hc := (chr_diff hd).hasFDerivAt.comp_hasDerivAt z hg
  have h₁ : HasDerivAt (fun y => (s y).1) t.1 z :=
    (ContinuousLinearMap.fst ℝ G (Ix → G)).hasFDerivAt.comp_hasDerivAt z hs
  have h₂ : HasDerivAt (fun y => (s y).2) t.2 z :=
    (ContinuousLinearMap.snd ℝ G (Ix → G)).hasFDerivAt.comp_hasDerivAt z hs
  simp only [dJet_eq]
  rw [add_comm _ (fderiv ℝ chr (g z) h *ᵥ _), ← add_assoc]
  exact ((mulVecB.hasFDerivAt.comp_hasDerivAt z hc).clm_apply h₁).add
    (HasDerivAt.fun_sum fun i _ => (mulVecB (q i)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_pi.mp h₂ i).sub (h₁.const_smul (2 * η i))))

variable {g s : ℝ → Tensor} {h t : Tensor} {x : T} {z : ℝ}

theorem grav_deriv (hx : x ≠ 0) (hd : (mat (g z x)).det ≠ 0)
    (hg : HasDerivAt (fun y => rj2 (g y) x) (rj2 h x) z) :
    HasDerivAt (fun y => grav (g y) x) (gravLin (g z) h x) z := by
  simp only [grav, gravLin, puncture_eq _ hx]
  exact (ein_diff (g := rj2 (g z) x) hd).hasFDerivAt.comp_hasDerivAt z hg

theorem divert_deriv (hx : x ≠ 0) (hd : (mat (g z x)).det ≠ 0)
    (hg : HasDerivAt (fun y => rj1 (g y) x) (rj1 h x) z)
    (hs : HasDerivAt (fun y => rj1 (s y) x) (rj1 t x) z) :
    HasDerivAt (fun y => divert (g y) (s y) x)
      (divert (g z) t x + divertLin (g z) h (s z) x) z := by
  simp only [divert, divertLin, puncture_eq _ hx]
  exact dJet_deriv _ hg hs hd

theorem Gravity.Linear.deriv_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : (T → E) → T → F} {k} (hD : Linear k D) {f v} (hf : IsCd k f) (hv : IsCd k v) :
    HasDerivAt (fun y : ℝ => D (f + y • v) x) (D v x) z := by
  simp only [hD.add hf (hv.const_smul _), hD.smul, Pi.add_apply, Pi.smul_apply]
  simpa only [one_smul] using ((hasDerivAt_id' z).smul_const (D v x)).const_add (D f x)

end

/-! ## Reduced principal part -/

namespace Gravity

theorem transpose_linA {g : G} (hd : (mat g).det ≠ 0) (b : Block) (i j : Ix) :
    (linA g b i j)ᵀ = linA g b j i := by
  simp only [linA, fixA, Pi.add_apply, transpose_add, transpose_einA hd,
    transpose_mul, transpose_transpose, b.isSymm_A.eq, Matrix.mul_assoc]

theorem gaugeSymbol_eq (b : Block) (ξ : T) :
    gaugeSymbol b ξ = (2⁻¹ : ℝ) • ((symGauge ξ)ᵀ * b.B) := by
  simp only [gaugeSymbol, cTop, ← Matrix.smul_mul, ← Matrix.sum_mul, sum_q]

theorem gaugeSymbol_pos {b : Block} (hb : b.Pos) {ξ : T} (hξ : ξ ≠ 0) :
    (gaugeSymbol b ξ * symGauge ξ).PosDef := by
  rw [gaugeSymbol_eq, Matrix.smul_mul, ← conjTranspose_eq_transpose_of_trivial]
  exact (hb.2.conjTranspose_mul_mul_same (symGauge_inj hξ)).smul (by norm_num)

theorem sum_linA (g : G) (b : Block) (ξ : T) :
    ∑ i, ∑ j, (ξ i * ξ j) • linA g b i j = TT.symbol g ξ (gaugeSymbol b ξ) b.A := by
  simp only [linA, Pi.add_apply, smul_add, Finset.sum_add_distrib, ← einSymbol_eq,
    TT.symbol, gaugeSymbol, transpose_sum, transpose_smul, Matrix.sum_mul]
  simp only [fixA, Matrix.mul_sum, Matrix.smul_mul]
  simp only [Matrix.mul_smul, mul_smul]

/-! ## Gravitational identities -/

/-- Local variation identities and coefficient formulas. -/
class API : Prop where
  /- Geometric identities -/
  bianchi {g : Tensor} (hd : Good g) (hg : IsCd 3 g) : divert g (grav g) = 0
  bianchi_lin {g h : Tensor} (hd : Good g) (hg : IsCd 3 g) (hh : IsCd 3 h) :
    divert g (gravLin g h) + divertLin g h (grav g) = 0
  /-- Green's identity for the gauge-fixed linearized operator. -/
  green {g h k : Tensor} {b : BlockField}
    (hd : Good g) (hg : IsCd 2 g) (hb : IsCd 2 b) (hh : IsCd 2 h) (hk : IsCd 2 k) :
    ∃ F : Ix → T → ℝ, (∀ i, IsCd 1 (F i)) ∧
      (∀ x, (h =ᶠ[𝓝 x] 0 ∨ k =ᶠ[𝓝 x] 0) → ∀ i, F i x = 0) ∧
      ∀ x, x ≠ 0 →
        k x ⬝ᵥ (gravLin g h x + gaugeZ b (gaugeC b h) x) -
        h x ⬝ᵥ (gravLin g k x + gaugeZ b (gaugeC b k) x) =
          rad x ^ 2 * ∑ i, pd i (F i) x
  /- Coefficients -/
  ein_expand {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) (v : Jet2 G) :
    fderiv ℝ (ein 0) g v = prin g.1.1 v.2 - (∑ i, einB g.1 i *ᵥ v.1.2 i) -
      einC g *ᵥ v.1.1
  lin_expand {x : T} (hx : x ≠ 0) {g h : Tensor} {b : BlockField}
    (hd : (mat (g x)).det ≠ 0) (hb : ContDiffAt ℝ 2 b x) (hh : ContDiffAt ℝ 2 h x) :
    gravLin g h x + gaugeZ b (gaugeC b h) x =
      -(∑ i, ∑ j, linA (g x) (b x) i j *ᵥ (rj2 h x).2 i j) -
      (∑ i, linB (rj1 g x) (rj1 b x) i *ᵥ rpd i h x) -
      linC (dir x) (rj2 g x) (rj2 b x) *ᵥ h x
  lin_expand_physical {x : T} {g h : Tensor} {b : BlockField}
    (hd : (mat (g x)).det ≠ 0) (hb : ContDiffAt ℝ 2 b x) (hh : ContDiffAt ℝ 2 h x) :
    fderiv ℝ (ein 0) (j2 g x) (j2 h x) +
        zJet 0 (b x) (j1 (fun y => cJet (j1 b y) (j1 h y)) x) =
      -(∑ i, ∑ j, linA (g x) (b x) i j *ᵥ pd i (pd j h) x) -
      (∑ i, linB (j1 g x) (j1 b x) i *ᵥ pd i h x) -
      linC 0 (j2 g x) (j2 b x) *ᵥ h x
  linB_sym {x : T} {g : Tensor} {b : BlockField} (hd : (mat (g x)).det ≠ 0)
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b x) (i : Ix) :
    linB (rj1 g x) (rj1 b x) i + (linB (rj1 g x) (rj1 b x) i)ᵀ =
      ∑ j, rpd j (fun y => linA (g y) (b y) j i + linA (g y) (b y) i j) x
  linB_sym_physical {x : T} {g : Tensor} {b : BlockField} (hd : (mat (g x)).det ≠ 0)
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b x) (i : Ix) :
    linB (j1 g x) (j1 b x) i + (linB (j1 g x) (j1 b x) i)ᵀ =
      ∑ j, pd j (fun y => linA (g y) (b y) j i + linA (g y) (b y) i j) x
  einB_sym {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (j : Ix) :
    einB g j + (einB g j)ᵀ =
      (∑ i, dA g.1 i j (g.2 i)) + (∑ i, dA g.1 i j (g.2 i))ᵀ
  einB_scale (r : ℝ) {g : Jet1 G} (hd : (mat g.1).det ≠ 0) :
    einB (scaleJet1 r g) = r • einB g
  einC_scale (r : ℝ) {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) :
    einC (scaleJet2 r g) = r ^ 2 • einC g
  linB_scale (r : ℝ) {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (b : Jet1 Block) :
    linB (scaleJet1 r g) (scaleBlock1 r b) = r • linB g b
  linC_scale (r : ℝ) {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) (η : T) (b : Jet2 Block) :
    linC (r • η) (scaleJet2 r g) (scaleBlock2 r b) = r ^ 2 • linC η g b

/-- Algebraic stress correction and divergence cancellations. -/
class StressAPI : Prop where
  lower_dJet (η : T) {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (s : Jet1 G) :
    mat g.1 *ᵥ dJet η g s = dLower η g s
  dLower_left (η : T) (s : Jet1 G) : IsLinearMap ℝ (fun g => dLower η g s)
  dLower_right (η : T) (g : Jet1 G) : IsLinearMap ℝ (dLower η g)
  stressJ_symm (g s : G) : (stressJ g s).IsSymm
  stressJ_linear (g : G) : IsLinearMap ℝ (stressJ g)
  stressJ_mulVec (g s h : G) : stressJ g s *ᵥ h = stressCorrection g s h
  stressFlux_smul (g s h : G) (r : ℝ) : stressFlux g s (r • h) = r ^ 2 • stressFlux g s h
  stressLower_smul (η : T) (g s : Jet1 G) (h : G) (r : ℝ) :
    stressLower η g s (r • h) = r ^ 2 • stressLower η g s h
  stressLinear_exact {x : T} (η : T) {g s h : Tensor}
    (hd : (mat (g x)).det ≠ 0) (hg : DifferentiableAt ℝ g x)
    (hs : DifferentiableAt ℝ s x) (hh : DifferentiableAt ℝ h x) :
    dLower η (rj1 g x) (rj1 (fun y => stressJ (g y) (s y) *ᵥ h y) x) +
        dLower η (rj1 h x) (rj1 s x) =
      stressLinear η (rj1 g x) (rj1 s x) *ᵥ h x -
        mat (g x) *ᵥ dualMat (s x) *ᵥ
          ∑ i, lorenz (g x) (Pi.single i 1) *ᵥ rpd i h x
  stressFlux_exact {x : T} (η : T) {g s h : Tensor}
    (hd : (mat (g x)).det ≠ 0) (hg : DifferentiableAt ℝ g x)
    (hs : DifferentiableAt ℝ s x) (hh : DifferentiableAt ℝ h x) :
    dLower η (rj1 h x) (rj1 (fun y => stressJ (g y) (s y) *ᵥ h y) x) =
      (∑ i, rpd i (fun y => stressFlux (g y) (s y) (h y) i) x) +
      stressLower η (rj1 g x) (rj1 s x) (h x)

end Gravity

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
