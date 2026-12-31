module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Chart.ThreadEquation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Bands
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff Analysis.NormEstimates.FastNormed FastVector

namespace VorticityPreparation.VortexLayer.Graph

/-! ### Recipe -/

abbrev Endo := GS →L[ℝ] GS

/-- Action of velocity gradient on the tensor slots. -/
def stretch : Mat 3 3 →L[ℝ] Endo := by
  refine bilToCLM <| LinearMap.mk₂ ℝ (fun B u => GS.pack
    (transpCLM ℝ B (GS.m u)) (-B (GS.w u)) 0 (transpCLM ℝ B (GS.j u))) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [map_add, add_apply, GS.add_pack, neg_add, add_zero,
      map_smul, smul_apply, GS.smul_pack, smul_neg, smul_zero]

lemma stretch_apply (B : Mat 3 3) (u : GS) :
    stretch B u =
      GS.pack (transp B (GS.m u)) (-B (GS.w u)) 0 (transp B (GS.j u)) := rfl

/-- Drift data (first two components are prior to applying `A`). -/
abbrev Drift := R3 × Mat 3 3 × Endo

/-- A single time in a frame. -/
structure Slice where
  f : Frame
  t : ℝ

namespace Slice

variable (s : Slice)

def K : Mat 3 3 := vertScale (s.f.k s.t)

/-- Scale conversion: a physical vector v has frame components
`A (C v / b)`. Here b is the velocity scale; A has norm ≤ 1. -/
def A : Mat 3 3 := s.f.b s.t • s.f.up s.t

/-- Geometric factor. -/
def C (x : R3) : Mat 3 3 := (s.f.L s.t x).inverse

/-- Reciprocal of V, in units b. -/
def rate : ℝ := (s.f.V * s.f.b s.t)⁻¹

/-- Frame derivative. -/
def D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : R3 → F) (x : R3) :
    R3 →L[ℝ] F :=
  (fderiv ℝ u x).comp s.K

/-- Field q in the noise direction, at viscosity (r/V)².
The actual frame direction is `A q`. -/
def noise (r : ℝ) (i : Fin 3) (x : R3) : R3 := (r * s.rate) • s.C x (unitVec i)

/-- Physical direction r/V times i-th unit vector, in frame components. -/
def Y (r : ℝ) (x : R3) (i : Fin 3) : R3 := s.A (s.noise r i x)

/-- Gradient action in one square root. -/
def noiseStretch (r : ℝ) (x : R3) (i : Fin 3) : Endo :=
  stretch (s.A.comp (s.D (s.noise r i) x))

/-- The drift of one square. -/
def driftSq (r : ℝ) (x : R3) (i : Fin 3) : Drift :=
  let dq := s.D (s.noise r i) x
  let ddq := s.D (s.D (s.noise r i)) x
  let y := s.Y r x i
  let B := s.noiseStretch r x i
  (dq y,
    ddq.flip y + dq.comp (s.A.comp dq),
    stretch (s.A.comp (ddq y)) + B.comp B)

/-- Drift for a velocity given as scaled value and frame derivative. -/
def driftVel (x : R3) (β : R3 × Mat 3 3) : Drift :=
  let dq := (s.D s.C x).flip β.1 + (s.C x).comp β.2
  (s.C x β.1, dq, stretch (s.A.comp dq))

def drift (r : ℝ) (x : R3) (β : R3 × Mat 3 3) : Drift :=
  (∑ i, s.driftSq r x i) - s.driftVel x β

/-- Forcing of the longitude correction and its gradient. -/
def lonTerm (a : Drift) : GS :=
  if s.f.fast then 0 else
  s.f.c s.t • GS.pack 0 0 ((s.A a.1) 2) (transp (s.A.comp a.2.1) ez)

def lower (a : Drift) (u : GS) : GS :=
  a.2.2 u + s.lonTerm a

/-- Transport vector in graph equation, in derivative units. -/
def speed (a : Drift) : R3 :=
  put (hor (s.A a.1)) (if s.f.fast then a.1 2 else 0)

/-- Diffusion direction in graph equation, in derivative units. -/
def dir (r : ℝ) (x : R3) (u : GS) (i : Fin 3) : R3 :=
  put (hor (s.Y r x i)) (r * s.f.J s.t u (s.C x (unitVec i)) 2)

/-- The spatial coefficient bundle in the graph equation.
Inputs are:
* r (viscosity (r/V)²);
* x (flat label);
* u (state at the corresponding graph point);
* β (`Frame.beta` of relative velocity, at x). -/
def coeff (r : ℝ) (x : R3) (u : GS) (β : R3 × Mat 3 3) : Principal :=
  let a := s.drift r x β
  (s.lower a u,
    s.speed a,
    fun i => (s.dir r x u i, (2 : ℝ) • s.noiseStretch r x i))

lemma hor_J (u : GS) (v : R3) : hor (s.f.J s.t u v) = hor v := by
  rw [Frame.J]
  split <;> simp

/-! ### Unit conversions -/

variable {M : ℝ} (h : FrameScales s.f s.t M)

include h in
lemma A_graph (hg : s.f.fast = false) : s.A = 1 := by
  rw [A, s.f.up_graph hg h.R_pos.ne', smul_smul, Frame.b, ite_eq_right (by simp [hg]),
      inv_mul_cancel₀ h.R_pos.ne', one_smul]

include h in
lemma J_A (u : GS) (v : R3) :
    s.f.J s.t u (s.A v) = s.A (s.f.J s.t u v) := by
  cases hg : s.f.fast
  · simp [s.A_graph h hg]
  · simp [Frame.J, hg]

include h in
lemma K_A_vert (v : R3) :
    s.K (s.A v) 2 = s.f.b s.t * (s.f.R s.t ^ 2)⁻¹ * v 2 := by
  have hR := h.R_pos
  have hk := h.k_pos
  simp [K, A, Frame.up, Frame.aspect]
  field_simp

include h in
lemma dir_eq (r : ℝ) (x : R3) (u : GS) (i : Fin 3) :
    vertScale (s.f.d s.t) (s.dir r x u i) =
      s.K (s.f.J s.t u (s.Y r x i)) := by
  apply coord_ext
  · simp only [dir, K, hor_vertScale, hor_put, s.hor_J]
  have hb := h.b_pos
  have hv := h.V_pos
  have hR := h.R_pos
  rw [dir, vertScale_2, put_2, Y, s.J_A h, s.K_A_vert h]
  simp only [noise, map_smul, PiLp.smul_apply, smul_eq_mul, Frame.d, rate]
  field_simp

include h in
lemma speed_eq (a : Drift) :
    s.K (s.A a.1) = vertScale (s.f.d s.t) (s.speed a) +
      (s.f.k s.t / s.f.c s.t * GS.s (s.lonTerm a)) • ez := by
  apply coord_ext
  · simp [speed, K]
  cases hg : s.f.fast
  · simp [speed, lonTerm, hg, K, ← mul_assoc, h.c_pos.ne']
  · have e : s.f.b s.t * (s.f.R s.t ^ 2)⁻¹ = s.f.d s.t := by
      rw [Frame.d, mul_inv, Frame.b, ite_eq_left hg]
    rw [s.K_A_vert h, e]
    simp [speed, lonTerm, hg]

lemma dir_zero (x : R3) (u : GS) (i : Fin 3) : s.dir 0 x u i = 0 := by
  simp [dir, Y, noise]

/-- In the Euler case all vertical slots vanish, so we can set the vertical
length in the equation to zero to avoid loss of vertical derivatives. -/
lemma rescale_coeff_euler (hg : s.f.fast = false)
    (x : R3) (u : GS) (β : R3 × Mat 3 3) (d : ℝ) :
    (s.coeff 0 x u β).rescale d = s.coeff 0 x u β := by
  have hd (a : Drift) : vertScale d (s.speed a) = s.speed a := by
    simp [speed, hg]
  simp only [Principal.rescale, Principal.zeroth, Principal.drift, Principal.dir,
    Principal.cross, coeff, hd, dir_zero, map_zero]

end Slice

/-! ### Calculus helpers -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Line derivative (one direction is often all we need). -/
abbrev LineD (x v : E) (f : E → F) (y : F) := HasLineDerivAt ℝ f y x v

variable {x v : E} {f : E → F} {y : F}

lemma seed (hf : DifferentiableAt ℝ f x) (v : E) :
    LineD x v f (fderiv ℝ f x v) :=
  hf.hasFDerivAt.hasLineDerivAt v

namespace LineD

lemma add {g : E → F} {z} (hf : LineD x v f y) (hg : LineD x v g z) :
    LineD x v (fun a => f a + g a) (y + z) :=
  HasDerivAt.add hf hg

lemma sub {g : E → F} {z} (hf : LineD x v f y) (hg : LineD x v g z) :
    LineD x v (fun a => f a - g a) (y - z) :=
  HasDerivAt.sub hf hg

lemma ap {g : E → F →L[ℝ] G} {z} (hg : LineD x v g z) (hf : LineD x v f y) :
    LineD x v (fun a => g a (f a)) (g x y + z (f x)) := by
  rw [add_comm]
  simpa only [LineD, HasLineDerivAt, zero_smul, add_zero] using HasDerivAt.clm_apply hg hf

lemma post {g : F → G} {L : F →L[ℝ] G} (hf : LineD x v f y)
    (hg : HasFDerivAt g L (f x)) : LineD x v (fun a => g (f a)) (L y) :=
  HasFDerivAt.comp_hasDerivAt (l := g) _ (by simpa) hf

lemma map (hf : LineD x v f y) (L : F →L[ℝ] G) :
    LineD x v (fun a => L (f a)) (L y) :=
  hf.post L.hasFDerivAt

lemma scale (hf : LineD x v f y) (a : ℝ) :
    LineD x v (fun z => a • f z) (a • y) :=
  HasDerivAt.const_smul a hf

lemma const_add (hf : LineD x v f y) (c : F) :
    LineD x v (fun z => c + f z) y :=
  HasDerivAt.const_add c hf

lemma val (hf : LineD x v f y) {z} (e : y = z) : LineD x v f z := e ▸ hf

end LineD
end

lemma pack_deriv {a b d : ℝ → R3} {c : ℝ → ℝ} {a' b' c' d' t I}
    (ha : HasDerivWithinAt a a' I t) (hb : HasDerivWithinAt b b' I t)
    (hc : HasDerivWithinAt c c' I t) (hd : HasDerivWithinAt d d' I t) :
    HasDerivWithinAt (fun r => GS.pack (a r) (b r) (c r) (d r)) (GS.pack a' b' c' d') I t :=
  GS.packL.hasFDerivAt.comp_hasDerivWithinAt t (ha.prodMk (hb.prodMk (hc.prodMk hd)))

/-! ### Tensor transformation -/

open Chart

/-- Weighted tensor transformation (covector, vector, scalar, covector). -/
def transform (a b c : ℝ) (T : Mat 3 3) : Endo := LinearMap.toContinuousLinearMap {
  toFun := fun u => GS.pack
    (a • transp T (GS.m u)) (b • T.inverse (GS.w u))
    (c • GS.s u) (c • transp T (GS.j u))
  map_add' := by intros; simp only [map_add, smul_add, GS.add_pack]
  map_smul' := by
    intro r u
    simp only [RingHom.id_apply, map_smul, GS.smul_pack,
      smul_comm a r, smul_comm b r, smul_comm c r]
}

lemma transform_apply (a b c : ℝ) (T : Mat 3 3) (u : GS) :
    transform a b c T u = GS.pack
      (a • transp T (GS.m u)) (b • T.inverse (GS.w u))
      (c • GS.s u) (c • transp T (GS.j u)) := rfl

def weights (a b c : ℝ) (u : GS) : GS :=
  GS.pack (a • GS.m u) (b • GS.w u) (c • GS.s u) (c • GS.j u)

lemma weights_zero (u : GS) : weights 0 0 0 u = 0 := by
  simpa [weights] using GS.pack_eta 0

section

variable {T : ℝ → Mat 3 3} {P Q : Mat 3 3} {I : Set ℝ} {t : ℝ}

private lemma deriv_weighted {a : ℝ → ℝ} {u : ℝ → R3} {r u'}
    (hT : Thread I t P Q T) (ha : Scaling I t r a) (hu : HasDerivWithinAt u u' I t) :
    HasDerivWithinAt (fun x => a x • T x (u x))
      (a t • T t (u' - Q (u t)) + P (a t • T t (u t)) + r • a t • T t (u t)) I t := by
  refine (HasDerivWithinAt.smul ha (HasDerivWithinAt.clm_apply hT hu)).congr_deriv ?_
  rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_eq_add_sub,
    add_sub_assoc, ← map_sub, smul_add, add_comm (_ • _), map_smul, mul_smul]

/-- Differentiating a tensor transformation. -/
lemma transform_deriv
    {a b c : ℝ → ℝ} {u : ℝ → GS} {r s k u'}
    (hT : Thread I t P Q T)
    (hi : (T t).IsInvertible)
    (ha : Scaling I t r a) (hb : Scaling I t s b) (hc : Scaling I t k c)
    (hu : HasDerivWithinAt u u' I t) :
    let R := fun x => transform (a x) (b x) (c x) (T x)
    let z := R t (u t)
    HasDerivWithinAt (fun x => R x (u x))
      (R t (u' + stretch P (u t)) + stretch (-Q) z + weights r s k z) I t := by
  have hd := hT.transpose
  have hm := deriv_weighted hd ha (GS.m.hasFDerivAt.comp_hasDerivWithinAt t hu)
  have hw := deriv_weighted (hT.inverse hi) hb (GS.w.hasFDerivAt.comp_hasDerivWithinAt t hu)
  have hs := HasDerivWithinAt.smul hc (GS.s.hasFDerivAt.comp_hasDerivWithinAt t hu)
  have hj := deriv_weighted hd hc (GS.j.hasFDerivAt.comp_hasDerivWithinAt t hu)
  dsimp only
  refine (pack_deriv hm hw hs hj).congr_deriv ?_
  have transp_neg : transp (-Q) = -transp Q := (transpCLM ℝ).map_neg Q
  simp only [transform_apply]
  simp only [stretch_apply, weights, GS.add_pack, map_add, GS.m_pack,
    GS.w_pack, GS.s_pack, GS.j_pack, neg_apply, add_zero, mul_smul,
    Function.comp_apply, transp_neg, neg_neg, sub_eq_add_neg]

end

lemma transform_smooth {T : R3 → Mat 3 3} {x : R3} {u : R3 → GS}
    (hT : ContDiffAt ℝ 2 T x)
    (hi : (T x).IsInvertible)
    (hu : ContDiffAt ℝ 2 u x) (a b c : ℝ) :
    ContDiffAt ℝ 2 (fun z => transform a b c (T z) (u z)) x := by
  have hd := (transpCLM ℝ).contDiff.comp_contDiffAt x hT
  have hv := hi.contDiffAt_map_inverse.comp x hT
  have hm := (hd.clm_apply (GS.m.contDiff.comp_contDiffAt x hu)).const_smul a
  have hw := (hv.clm_apply (GS.w.contDiff.comp_contDiffAt x hu)).const_smul b
  have hs := (GS.s.contDiff.comp_contDiffAt x hu).const_smul c
  have hj := (hd.clm_apply (GS.j.contDiff.comp_contDiffAt x hu)).const_smul c
  exact GS.packL.contDiff.comp_contDiffAt x (hm.prodMk (hw.prodMk (hs.prodMk hj)))

/-! ### Spatial pull -/

/-- Lie differentiation on the four slots; use the vector representation
on vorticity. -/
def Lie (v : R3 → R3) (u : R3 → GS) (x : R3) : GS :=
  fderiv ℝ u x (v x) + stretch (fderiv ℝ v x) (u x)

lemma Lie_const (v : R3) (u : R3 → GS) (x : R3) :
    Lie (fun _ => v) u x = fderiv ℝ u x v := by simp [Lie]

namespace Slice

variable (s : Slice)

abbrev F := s.f.F s.t
abbrev T := s.f.col s.t

lemma seed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : R3 → E} {x} (hu : DifferentiableAt ℝ u x) (v : R3) :
    LineD x (s.K v) u (s.D u x v) :=
  Graph.seed hu _

structure Regular (M : ℝ) : Prop extends FrameScales s.f s.t M where
  dom_open : IsOpen s.f.dom
  smooth {x} : x ∈ s.f.dom → ContDiffAt ℝ ∞ s.F x
  smooth_C {x} : x ∈ s.f.dom → ContDiffAt ℝ ∞ s.C x
  invertible {x} : x ∈ s.f.dom → (s.T x).IsInvertible

/-- Transformation of state values at a flat label. -/
def pull (x : R3) : Endo :=
  transform (s.f.m s.t)⁻¹ (s.f.k s.t / s.f.m s.t) (s.f.c s.t / s.f.k s.t) (s.T x)

lemma pull_pack (x : R3) (m w : R3) (δ : ℝ) (j : R3) :
    s.pull x (GS.pack m w δ j) = s.f.state s.t x m w δ j := by
  rw [pull, transform_apply, GS.m_pack, GS.w_pack, GS.s_pack, GS.j_pack]
  rfl

/-- Pulled field in flat labels. -/
def field (u : R3 → GS) (x : R3) : GS :=
  s.pull x (u (s.F x))

namespace Regular

variable {s : Slice} {M : ℝ} (h : s.Regular M) {x : R3} (hx : x ∈ s.f.dom)

include h hx

lemma smooth_df : ContDiffAt ℝ 2 (fderiv ℝ s.F) x :=
  (h.smooth hx).fderiv_right (by decide)

lemma field_reg {u : R3 → GS} (hu : ContDiffAt ℝ 2 u (s.F x)) :
    ContDiffAt ℝ 2 (s.field u) x := by
  have hT : ContDiffAt ℝ 2 s.T x := (h.smooth_df hx).clm_comp contDiffAt_const
  exact transform_smooth hT (h.invertible hx) (hu.comp x ((h.smooth hx).of_le (by decide))) _ _ _

lemma deriv_F (v : R3) : LineD x (s.K v) s.F (s.T x v) :=
  s.seed ((h.smooth hx).differentiableAt (by simp)) v

lemma deriv_T (v : R3) : LineD x (s.K v) s.T
    ((fderiv ℝ (fderiv ℝ s.F) x (s.K v)).comp s.K) :=
  (s.seed ((h.smooth_df hx).differentiableAt (by norm_num)) v).map
    ((ContinuousLinearMap.compL ℝ R3 R3 R3).flip s.K)

variable {V Y : R3 → R3} {Y' : Mat 3 3}
    (hV : DifferentiableAt ℝ V (s.F x))
    (hY : ∀ v, LineD x (s.K v) Y (Y' v))
    (hr : ∀ z ∈ s.f.dom, s.T z (Y z) = V (s.F z))

include hV hY hr

/-- Connection term expressed through the gradients of the velocity in the
two frames. Uses that our frame vectors are coordinate vectors. -/
lemma deriv_T_along :
    LineD x (s.K (Y x)) s.T
      (fderiv ℝ V (s.F x) * s.T x - s.T x * Y') := by
  refine (h.deriv_T hx _).val ?_
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, sub_apply, mul_apply_eq_comp]
  have hs := (h.smooth hx).isSymmSndFDerivAt (by simp)
  rw [hs.eq, eq_sub_iff_add_eq, add_comm]
  refine ((h.deriv_T hx v).ap (hY v)).unique ?_
  exact ((h.deriv_F hx v).post hV.hasFDerivAt).congr_of_eventuallyEq
    ((h.dom_open.eventually_mem hx).mono hr)

/-- Intertwining. Here `Y` is `V` in frame components (`T Y = V ∘ F` on the domain),
`Y'` its frame derivative. -/
lemma pull_Lie {u : R3 → GS} (hu : DifferentiableAt ℝ u (s.F x))
    {d} (hd : LineD x (s.K (Y x)) (s.field u) d) :
    s.field (Lie V u) x = d + stretch Y' (s.field u x) := by
  let ℓ (t : ℝ) := x + t • s.K (Y x)
  have zero : ℓ 0 = x := by simp [ℓ]
  have ht : Thread univ 0 (fderiv ℝ V (s.F x)) Y' (fun t => s.T (ℓ t)) := by
    rw [Thread, zero, hasDerivWithinAt_univ]
    exact h.deriv_T_along hx hV hY hr
  have df : HasDerivAt (fun t => u (s.F (ℓ t))) (fderiv ℝ u (s.F x) (s.T x (Y x))) 0 :=
    (h.deriv_F hx _).post hu.hasFDerivAt
  have dt := transform_deriv ht (by rw [zero]; exact h.invertible hx)
    (.const (s.f.m s.t)⁻¹) (.const (s.f.k s.t / s.f.m s.t)) (.const (s.f.c s.t / s.f.k s.t))
    df.hasDerivWithinAt
  dsimp only at dt
  rw [zero, weights_zero, add_zero, hr x hx, map_neg stretch] at dt
  have uniq := (hasDerivWithinAt_univ.mp dt).unique hd
  apply sub_eq_iff_eq_add.mp
  exact uniq

end Regular

/-! ### Time pull -/

/-!
Time is different in that our weighting and vertical frame units may vary.
We track the resulting diagonal weights; these give precisely the damping
terms in the equation.
-/

def unwind : ℝ := if s.f.fast then 0 else s.f.γ s.t

lemma damping_eq : s.f.damping s.t = (fun i => s.unwind * GS.power i) := by
  ext i
  rw [Frame.damping, unwind]; split <;> simp

lemma damp_s (u : GS) :
    GS.s (s.f.damp s.t u) = s.unwind * 3.05 * GS.s u := by
  rw [Frame.damp, s.damping_eq]
  rfl

-- K⁻¹ dK/dt
private def q : Mat 3 3 := (s.unwind * 3) • outer ez ez

private lemma q_apply (v : R3) :
    s.q v = (s.unwind * 3 * v 2) • ez := by
  rw [q, smul_apply, outer_apply, smul_smul, show dot ez v = v 2 from dot_unitVec_left 2 v]

private lemma transp_q : transp s.q = s.q := by
  rw [← transpCLM_apply, q, map_smul, transpCLM_apply, transp_outer]

private lemma damp_split (u : GS) :
    let g := s.unwind;
    -s.f.damp s.t u = GS.pack
      (-(put ((g * 3) • hor (GS.m u)) (g * 0 * GS.m u 2)))
      (-(put ((g * 0) • hor (GS.w u)) (g * 3 * GS.w u 2)))
      (-(g * 3.05 * GS.s u))
      (-(put ((g * 3.05) • hor (GS.j u)) (g * 0.05 * GS.j u 2))) := by
  rw [Frame.damp, s.damping_eq]
  ext i; fin_cases i <;> rfl

private lemma correction (u : GS) :
    stretch s.q u + weights (-(s.unwind * 3)) 0 (-(s.unwind * 3.05)) u =
      -(s.f.damp s.t u) := by
  rw [stretch_apply, s.transp_q, weights, GS.add_pack, s.damp_split]
  congr 1
  · apply coord_ext <;> simp [s.q_apply]
  · apply coord_ext <;> simp [s.q_apply]
  · simp
  · apply coord_ext <;> simp [s.q_apply]
    ring

structure Deforming (I : Set ℝ) : Prop where
  dk : Scaling I s.t (s.unwind * 3) (fun t => s.f.k t)
  dm : Scaling I s.t (s.unwind * 3) (fun t => s.f.m t)
  dc : Scaling I s.t (-(s.unwind * 0.05)) (fun t => s.f.c t)

lemma deforming {I : Set ℝ} (h : s.f.fast = false →
    HasDerivWithinAt s.f.R (-s.f.γ s.t * s.f.R s.t) I s.t)
    (hr : 0 < s.f.R s.t) : s.Deforming I := by
  cases hf : s.f.fast
  · have hd : Scaling I s.t (-s.f.γ s.t) s.f.R := h hf
    have dk := hd.inverse_cube hr.ne'
    constructor <;>
      simp only [unwind, Frame.k, Frame.m, Frame.c, hf, Bool.false_eq_true, ↓reduceIte]
    · exact dk
    · exact dk
    · exact (hd.power 0.05 hr.ne').rate (neg_mul _ _)
  · constructor <;> simp [unwind, Frame.k, Frame.m, Frame.c, hf, Scaling.const]

namespace Deforming

variable {s : Slice} {I : Set ℝ} (hd : s.Deforming I) {M : ℝ}
    (h : s.Regular M)

include hd h

lemma shift_rate :
    HasDerivWithinAt (fun t => s.f.k t / s.f.c t)
      (s.unwind * 3.05 * (s.f.k s.t / s.f.c s.t)) I s.t :=
  (hd.dk.ratio hd.dc h.c_pos.ne').rate (by ring)

/-- Differentiating a pulled value in time. To apply to a field,
let `u` be its evaluation at the moving point F(t,x), and
`P` the velocity gradient there. -/
lemma time_pull {x : R3} (hx : x ∈ s.f.dom) {P : Mat 3 3}
    (hF : HasDerivWithinAt (fun t => fderiv ℝ (s.f.F t) x)
      (P.comp (fderiv ℝ s.F x)) I s.t)
    {u : ℝ → GS} {u' : GS} (hu : HasDerivWithinAt u u' I s.t) :
    HasDerivWithinAt (fun t => (Slice.mk s.f t).pull x (u t))
      (s.pull x (u' + stretch P (u s.t)) - s.f.damp s.t (s.pull x (u s.t))) I s.t := by
  -- Follow the moving frame: col = DF K.
  have df : Thread I s.t P 0 (fun t => fderiv ℝ (s.f.F t) x) := .from_zero hF
  have dt : Thread I s.t P (-s.q) (fun t => s.f.col t x) := df.mul hd.dk.vertical
  have ha := hd.dm.inverse h.m_pos.ne'
  have hb := (hd.dk.ratio hd.dm h.m_pos.ne').rate (sub_self _)
  have hc := (hd.dc.ratio hd.dk h.k_pos.ne').rate (b := -(s.unwind * 3.05)) (by ring)
  refine (transform_deriv dt (h.invertible hx) ha hb hc hu).congr_deriv ?_
  rw [neg_neg]
  rw [add_assoc, s.correction]
  rfl

end Deforming
end Slice
end VorticityPreparation.VortexLayer.Graph

end

end OAI.MathematicalPhysics.NavierStokes
