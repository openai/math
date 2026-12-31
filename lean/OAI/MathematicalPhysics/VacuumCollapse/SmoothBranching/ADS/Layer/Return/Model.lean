module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.ReturnPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Flat PEC model for the reflection layer

Here we encode plane curvature (and the doubled plane profile)
in the Sweep Dirac block. This gives an explicit limiting solution,
including the parity condition on the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Return

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Sweep Cartan

open SmoothBranching.Extensions
open scoped PolyFamily TensorLinear VRing

/-- Flat tractor and Cartan connection. -/
def flatI (x : V 4) : Tcr := (depth x, tx 0 (-angle x), 0)
def flatA : Frm TAlg := fun i => (0, Pi.single i 1, 0, 0)
def flatRaw (x : V 4) : Raw := (flatI x, flatA, 0)

/-- Read/write all-down curvature and spin at given coframe. -/
def field (m : Mat 4 4) (s : Spin) : T4 4 := lowerR m (curvature m s)
def wave (m : Mat 4 4) (d : T4 4) : Spin :=
  CEFE.join 0 (pull₂ m⁻¹ (raiseD m d)).2

def getL (i j : Fin 4) : Two LorAlg →ₗ[ℝ] LorAlg :=
  IsLinearMap.mk' (fun r => r.get i j) (by poly_fam)

lemma lower_smul (m : Mat 4 4) (c : ℝ) (r : Two LorAlg) :
    lowerR m (c • r) = c • lowerR m r := by
  funext i j k l
  change pull (_ * LorAlg.matCL (getL k l _)) _ i j = _
  rw [map_smul, map_smul, Matrix.mul_smul, smul_pull]
  rfl

lemma wave_field {m : Mat 4 4} (hm : m.det ≠ 0) {s : Spin} (hs : s 0 = 0) :
    wave m (field m s) = s := by
  rw [wave, field, raiseD_lowerR hm, curvature, ← pull₂_mul, mat_mul_inv hm, pull₂_one]
  funext i; fin_cases i
  · exact hs.symm
  all_goals rfl

def toPair (m : Mat 4 4) (i j : Fin 4) : T4 4 →ₗ[ℝ] LorAlg :=
  let toMat : T4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun d => eta 4 * pull (pairMat d i j) m⁻¹
      map_add' := fun _ _ => (congrArg _ (add_pull _ _ _)).trans (Matrix.mul_add ..)
      map_smul' := fun _ _ => (congrArg _ (smul_pull _ _ _)).trans (Matrix.mul_smul ..) }
  LorAlg.ofMatCL.toLinearMap.comp toMat

def raiseL (m : Mat 4 4) : T4 4 →ₗ[ℝ] Two LorAlg where
  toFun := raiseD m
  map_add' _ _ := Prod.ext (funext fun i => map_add (toPair m 0 i.succ) ..) (funext fun i => by
    fin_cases i
    · exact map_add (toPair m 2 3) ..
    · exact map_add (toPair m 3 1) ..
    · exact map_add (toPair m 1 2) ..)
  map_smul' _ _ := Prod.ext (funext fun i => map_smul (toPair m 0 i.succ) ..) (funext fun i => by
    fin_cases i
    · exact map_smul (toPair m 2 3) ..
    · exact map_smul (toPair m 3 1) ..
    · exact map_smul (toPair m 1 2) ..)

def waveL (m : Mat 4 4) : T4 4 →L[ℝ] Spin :=
  ((IsLinearMap.mk' (fun r : Two LorAlg => CEFE.join 0 (pull₂ m⁻¹ r).2)
    (by poly_fam)).comp (raiseL m)).toContinuousLinearMap

lemma waveL_apply (m : Mat 4 4) (d) : waveL m d = wave m d := rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {x : E} {m : E → Mat 4 4}

lemma cd_field {s : E → Spin} (hm : ContDiffAt ℝ k m x) (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun y => field (m y) (s y)) x :=
  cd_lowerR hm (by poly_fam <;> assumption)

lemma cd_wave {d : E → T4 4} (hm : ContDiffAt ℝ k m x) (hne : (m x).det ≠ 0)
    (hd : ContDiffAt ℝ k d x) :
    ContDiffAt ℝ k (fun y => wave (m y) (d y)) x := by
  have hr := cd_raiseD hm hne hd
  unfold wave
  poly_fam [raiseD] <;> assumption

end

lemma det_one : (1 : Mat 4 4).det ≠ 0 := by rw [Matrix.det_one]; exact one_ne_zero

lemma frame_one : TimeFrame 1 := by
  refine ⟨det_one, ?_⟩
  rw [inv_one]
  constructor
  · exact zero_lt_one
  · change - (1 * 1 : ℝ) + (0 * 0 + 0 * 0 + 0 * 0) < 0
    norm_num

lemma legs_flat : legs flatA = (1 : Mat 4 4).col := by
  funext i j
  simp [legs, flatA, TAlg.e, Matrix.one_apply, Pi.single_apply]

lemma cof_flat : legsMat (legs flatA) = 1 := by rw [legs_flat]; rfl

def Weyl (d : T4 4) : Prop := AlgebraicCurv d ∧ ricContract (eta 4) d = 0

lemma plane_weyl {θ : V 3} {R : Mat 3 3} (hθ : rad θ = 1) (h : STF θ R) :
    Weyl (plane (tx 1 θ) R) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, Matrix.ext (fun i j => h.plane_trace hθ i j)⟩
  all_goals tensor_linear unfolding [plane, kulkarni] [h.transverse_symm.eq]

lemma Weyl.add {d e : T4 4} (hd : Weyl d) (he : Weyl e) : Weyl (d + e) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · tensor_linear [hd.1.left, he.1.left]
  · tensor_linear [hd.1.right, he.1.right]
  · tensor_linear [hd.1.cyclic, he.1.cyclic]
  · tensor_linear [hd.1.exch, he.1.exch]
  · tensor_linear unfolding [ricContract] [hd.2, he.2]

section
variable [BridgeAPI] [StateAPI]

lemma Weyl.field {d : T4 4} (h : Weyl d) :
    Return.field 1 (wave 1 d) = d := by
  let u : Raw := (0, flatA, raiseD 1 d)
  have hc : u.cof = 1 := cof_flat
  have hr : lowerR 1 u.r = d := h.1.toPairSkew.lowerR_raiseD det_one
  have hh : hWedge (legs u.A) u.r = 0 := by
    have eq := resH_iff det_one 0 u.r 0
    rw [hr, pull_one, zero_smul] at eq
    have eq := eq.mpr h
    have hz (y) : hTarget 0 y = 0 := by funext i; rw [hTarget, zero_smul]; rfl
    rw [resH, hz, sub_zero] at eq
    change hWedge (legs flatA) _ = _
    rwa [legs_flat]
  have hf : TimeFrame u.cof := hc.symm ▸ frame_one
  have hj := congrArg Raw.r (recode_eq_self hf hh)
  change (1 : ℝ) • curvature ((stateOf u.spatial).cof (u.A 0)) (stateOf u.spatial).spin = _ at hj
  rw [one_smul, stateOf_spatial_cof, stateOf_eq_encode hf hh, encode, hc] at hj
  change curvature 1 (wave 1 d) = _ at hj
  rw [Return.field, hj, hr]

def lowered : LorAlg →ₗ[ℝ] Mat 4 4 where
  toFun a := eta 4 * LorAlg.matCL a
  map_add' _ _ := by rw [map_add, Matrix.mul_add]
  map_smul' _ _ := by rw [map_smul, Matrix.mul_smul]; rfl

omit [BridgeAPI] [StateAPI] in
lemma raised (a : LorAlg) : eta 4 * lowered a = a.mat := by
  change eta 4 * (eta 4 * _) = _
  rw [← Matrix.mul_assoc, eta_mul_eta, Matrix.one_mul]; rfl

lemma Weyl.lowered {d : T4 4} (h : Weyl d) (i j : Fin 4) :
    Return.lowered ((diagonal (tail (wave 1 d))).get i j) = pairMat d i j := by
  have hh := congrArg (fun z => pairMat z i j) h.field
  rw [Return.field, curvature, pull₂_one] at hh
  change pull (Return.lowered _) 1 = _ at hh
  rwa [pull_one] at hh

/-! ## Spin equation -/

lemma dirac_plane {θ : V 3} {R : Mat 3 3} (hθ : rad θ = 1) (h : STF θ R) :
    dirac (fun i => tx 1 θ i • wave 1 (plane (tx 1 θ) R)) = 0 := by
  let l := tx 1 θ
  let s := wave 1 (plane l R)
  let r : Spin →ₗ[ℝ] Two LorAlg :=
    IsLinearMap.mk' (fun s => diagonal (tail s)) (by poly_fam)
  have he (i j k : Fin 4) :
      lowered (getL j k (r (l i • s))) = l i • pairMat (plane l R) j k := by
    rw [map_smul, map_smul, map_smul]
    exact congrArg _ ((plane_weyl hθ h).lowered j k)

  have hc (i j k) :
      getL j k (r (l i • s)) + getL k i (r (l j • s)) + getL i j (r (l k • s)) = 0 := by
    apply LorAlg.mat_injective
    rw [← raised, ← raised, map_add, map_add, map_zero, he, he, he]
    congr 1
    exact Matrix.ext fun a b => plane_wedge l R a b i j k
  have hd : d₂ (fun i => r (l i • s)) = 0 := by
    funext i; fin_cases i
    · exact hc 1 2 3
    · exact hc 0 3 2
    · exact hc 0 1 3
    · exact hc 0 2 1
  change (fun i => l i • (0 : LorAlg)) + flip3 (d₂ (fun i => r (l i • s))) = _
  rw [hd, show flip3 0 = 0 by vring, add_zero]
  exact funext fun i => smul_zero _

/-! ## Wall parity -/

lemma Weyl.odd {d : T4 4} (h : Weyl d) {n : V 3} (hn : CEFE.dot n n = 1)
    (hz : ∀ b u v : V 4, tx 0 n ⬝ᵥ u = 0 → tx 0 n ⬝ᵥ v = 0 →
      eval4 d (tx 0 n) b u v = 0) :
    oddSpin n (wave 1 d) = 0 := by
  let N := tx 0 n
  let T := Parity.plane N
  let D := diagonal (tail (wave 1 d))
  have unit : N ⬝ᵥ N = 1 := by simpa only [Parity.normal4_tx] using Parity.normal4_unit hn
  have orth (i) : N ⬝ᵥ T.col i = 0 := by
    rw [← Matrix.mulVec_single_one, Parity.plane_mulVec, dotProduct_sub, dotProduct_smul,
      unit, smul_eq_mul, mul_one, sub_self]

  have annihilates (i j) : ((pull₂ T D).get i j).act N = 0 := by
    have low : Return.lowered ((pull₂ T D).get i j) *ᵥ N = 0 := by
      have hdot (b : V 4) : b ⬝ᵥ Return.lowered ((pull₂ T D).get i j) *ᵥ N = 0 := by
        have hh := hz b _ _ (orth i) (orth j)
        change eval4 d N _ _ _ = 0 at hh
        rw [pull₂_get]
        simp only [sum4_eq, map_sum, map_smul, D, h.lowered]
        refine Eq.trans (b := -eval4 d N b (T.col i) (T.col j)) ?_ (by rw [hh, neg_zero])
        tensor_linear unfolding [pairMat, eval4] [h.1.left]
      funext k
      simpa using hdot (Pi.single k 1)
    rw [← LorAlg.mat_mulVec, ← raised, ← Matrix.mulVec_mulVec, low, Matrix.mulVec_zero]
  have vanishes : Parity.test N (pull₂ T D) = 0 := by
    refine Prod.ext (funext ?_) (funext ?_)
    · intro i; fin_cases i
      · exact annihilates 0 1
      · exact annihilates 0 2
      · exact annihilates 0 3
    · intro i; fin_cases i
      · exact annihilates 2 3
      · exact annihilates 3 1
      · exact annihilates 1 2
  rw [← Parity.read_sample hn (show wave 1 d 0 = 0 by rfl)]
  unfold Parity.sample
  rw [Parity.normal4_tx, ← Parity.test_pull, vanishes]
  change Parity.read n 0 = 0
  vring

end

/-! ## Model solution -/

def form (x : V 4) : Tr := (flatI x, tail flatA)

lemma form_A (x : V 4) (s : Spin) :
    State.A (form x, s) (flatA 0) = flatA := by
  funext i; fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma form_cof (x : V 4) (s : Spin) :
    State.cof (form x, s) (flatA 0) = 1 := by
  rw [State.cof, form_A, cof_flat]

variable {x : V 4} {k : ℕ∞ω}

lemma cd_form (hr : 0 < radius x) : ContDiffAt ℝ k form x :=
  ((cd_depth hr).prodMk ((contDiffAt_const.tx (cd_angle hr).neg).prodMk
    contDiffAt_const)).prodMk contDiffAt_const

set_option backward.isDefEq.respectTransparency.types false in
lemma lower_flat (x : V 4) (s : Spin) :
    lower 0 (flatA 0) 0 (form x, s) = 0 := by
  rw [lower, form_A, form_cof, inv_one, pull₁_one]
  refine Prod.ext ?_ ?_
  · change lowerTr 0 _ _ _ = 0
    vring
  · change lowerSpin _ _ = 0
    vring

lemma derivative_flat (L : Plan) (hr : 0 < radius x) :
    L.last.edgeParts form x 0 = 0 := by
  have hd := (cd_form hr).differentiableAt one_ne_zero
  change fderiv ℝ form x (L.last.push _ _ _) = _
  rw [Rig.push_zero, L.dD_last, dotProduct_single_one, dotProduct_single_one, tx_zero]
  refine fderiv_radial (E := Tr) (f := fun θ _ d => ((d, tx 0 (-θ), 0), tail flatA)) hr hd .rfl ?_
  simp only [mul_zero, add_zero]
  exact hasDerivAt_const (0:ℝ) (form x)

def mode (L : Plan) (x : V 4) : Spin := wave 1 (L.w.profile x)
def model (L : Plan) (x : V 4) : State := (form x, mode L x)

lemma model_cof (L : Plan) (x : V 4) : (model L x).cof (flatA 0) = 1 :=
  form_cof ..

structure Range (L : Plan) (x : V 4) : Prop where
  rad : 0 < radius x
  out : x 0 < L.w.hi (angle x) + L.w.gap
  inward : x 0 - 2 * depth x < L.w.hi (angle x) + L.w.gap

variable {L : Plan} {j : ℕ} (ho : L.Ok j)

namespace Range
include ho

lemma eventually (h : Range L x) : ∀ᶠ y in 𝓝 x, Range L y := by
  have c := ((ho.window.cd _ (rad_angle h.rad)).comp _ (cd_angle h.rad)).continuousAt.add_const L.w.gap
  have u := (cd_zero (k := 1)).continuous.continuousAt (x := x)
  have d := (cd_depth (k := 1) h.rad).continuousAt
  filter_upwards [u.eventually_lt c h.out, (u.sub (d.const_mul 2)).eventually_lt c h.inward,
    continuous_radius.continuousAt.eventually (lt_mem_nhds h.rad)] with y h₁ h₂ hr
  exact ⟨hr, h₁, h₂⟩

lemma profile_cd (h : Range L x) (hk : k+1 ≤ j) :
    ContDiffAt ℝ k L.w.profile x :=
  ho.window.profile_cd hk h.rad h.out.le h.inward.le

lemma cd_mode (h : Range L x) (hk : k+1 ≤ j) : ContDiffAt ℝ k (mode L) x :=
  cd_wave contDiffAt_const det_one (h.profile_cd ho hk)

lemma cd_model (h : Range L x) (hk : k+1 ≤ j) : ContDiffAt ℝ k (model L) x :=
  (cd_form h.rad).prodMk (h.cd_mode ho hk)

variable (hj : 2 ≤ j)
include hj

lemma weyl (h : Range L x) : Weyl (L.w.profile x) :=
  let a := rad_angle h.rad
  (plane_weyl (by rw [rad_neg, a]) (ho.window.R_stf (by omega) a h.out).neg).add
    (plane_weyl a (ho.window.R_stf (by omega) a h.inward))

variable [BridgeAPI] [StateAPI]

lemma field_mode (h : Range L x) : field 1 (model L x).spin = L.w.profile x :=
  (h.weyl ho hj).field

lemma parity (h : Range L x) (hd : depth x = 0) :
    oddSpin (-angle x) (model L x).spin = 0 := by
  refine (h.weyl ho hj).odd ?_ ?_
  · have hr : SmoothBranching.rad (-angle x) = 1 := by rw [rad_neg, rad_angle h.rad]
    have hz := rad_eq_one.mp hr
    rw [dotProduct, Fin.sum_univ_three] at hz
    exact hz
  · intro b u v hu hv
    simp only [Rig.tx_dot, zero_mul, zero_add, neg_dotProduct, neg_eq_zero] at hu hv
    rw [← neg_one_smul ℝ, ho.window.eval4_profile_normal (by omega) hd h.out,
      hu, hv, zero_mul, zero_mul, sub_self, mul_zero]

lemma dirac_mode (h : Range L x) :
    dirac (L.last.edgeParts (mode L) x) = 0 := by
  obtain ⟨R, S, hR, hS, e⟩ := ho.window.profile_phase hj L h.rad h.out h.inward
  have hk : (1 : ℕ∞ω)+1 ≤ j := by exact_mod_cast hj
  have hd := (h.profile_cd ho hk).differentiableAt one_ne_zero
  let a := tx 1 (-angle x)
  let b := tx 1 (angle x)
  have he : L.last.edgeParts (mode L) x =
      (fun i => a i • wave 1 (plane a R)) + (fun i => b i • wave 1 (plane b S)) := by
    funext i
    change fderiv ℝ ((waveL 1) ∘ L.w.profile) x (L.last.push 0 x _) = _
    rw [((waveL 1).hasFDerivAt.comp x hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        e, map_add, map_smul, map_smul, dotProduct_single_one, dotProduct_single_one]
    rfl
  have hl : IsLinearMap ℝ Sweep.dirac := by poly_fam
  rw [he, hl.map_add, dirac_plane (by rw [rad_neg, rad_angle h.rad]) hR.neg,
      dirac_plane (rad_angle h.rad) hS, add_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma principal_model (h : Range L x) :
    principal 1 (L.last.edgeParts (model L) x) = 0 := by
  have hk : (1 : ℕ∞ω)+1 ≤ j := by exact_mod_cast hj
  have hs := (h.cd_mode ho hk).differentiableAt one_ne_zero
  have hf := (cd_form h.rad).differentiableAt one_ne_zero
  have hd : HasFDerivAt (model L)
      ((fderiv ℝ form x).prod (fderiv ℝ (mode L) x)) x :=
    hf.hasFDerivAt.prodMk hs.hasFDerivAt
  have he : L.last.edgeParts (model L) x =
      fun i => (L.last.edgeParts form x i, L.last.edgeParts (mode L) x i) := by
    funext i
    change fderiv ℝ _ _ _ = _
    rw [hd.fderiv]; rfl
  unfold Sweep.principal
  rw [he, inv_one, pull₁_one]
  exact Prod.ext (derivative_flat L h.rad) (h.dirac_mode ho hj)

end Range

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Return
