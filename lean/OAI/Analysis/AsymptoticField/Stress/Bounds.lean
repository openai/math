module

public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.JetSymbol
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Stress window estimates

The force only differentiates unit directions where a material weight
is nonzero. In uniform windows one can smoothly clip the denominators
elsewhere. This handles both regularity (joint in any parameters)
and uniform Lipschitz dependence in a spatial jet class, including
derivatives of differences by interpolation. See Paper II RT.r1.

At the end are interfaces for applying these estimates and constructing
physical solutions: in particular `Local.push` for verifying physical
equations from equations in a moving chart.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Stress.Raw.Proof

open Set Metric Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

public theorem expand {C C' : ℝ} {f : Raw} (hf : Window C f) (h : C ≤ C') : Window C' f where
  large := hf.large.trans h
  reg := hf.reg
  jetNorm x := ((hf.jetNorm x).mono h).mono_set (closedBall_subset_closedBall
    (inv_anti₀ (one_pos.trans_le hf.large) h))
  support := hf.support.trans (closedBall_subset_closedBall h)
  safe x ha := le_trans (inv_anti₀ (one_pos.trans_le hf.large) h) (hf.safe x ha)
  div := hf.div

public theorem off {E : Type} [Zero E] {q : AsymptoticVector3 → E} {R : ℝ}
    (h : Function.support q ⊆ closedBall 0 R) {x} (hx : R < ‖x‖) : q x = 0 :=
  of_not_not fun hn => hx.not_ge (mem_closedBall_zero_iff.mp (h hn))

/-- Smooth unit directions above any threshold. -/
private structure Clipped (r : ℝ) (U : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends CSymbol r U 1 where
  agree {w} : r < ‖w‖ → U w = dir w

private theorem clipped {r : ℝ} (hr : 0 < r) : ∃ U, Clipped r U := by
  obtain ⟨χ, hχ, jχ, sχ, eχ⟩ := exists_ballCut (0 : AsymptoticVector3) hr
  obtain ⟨ε, hε⟩ := exists_norm_col_eq hr
  let d (w : AsymptoticVector3) := w ⬝ᵥ w + (ε * χ w) ^ 2
  have nd (w : AsymptoticVector3) : (max r ‖w‖) ^ 2 ≤ ‖d w‖ := by
    unfold d
    rw [um_add_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _),
      norm_dotProduct_self, norm_pow, norm_mul, hε]
    rcases lt_or_ge ‖w‖ r with h | h
    · rw [eχ _ (mem_ball_zero_iff.mpr h), norm_one, mul_one, max_eq_left h.le]
      exact le_max_right ..
    · rw [max_eq_right h]
      exact le_max_left ..
  have pos (w : AsymptoticVector3) : 0 < d w :=
    lt_of_le_of_ne (add_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _))
      (Ne.symm (norm_pos_iff.mp (by trop [hr, nd w])))
  have nz (w) := (csqrt_pos.mpr (pos w)).ne'
  refine ⟨fun w => (csqrt (d w))⁻¹ • w, ⟨?_, ?_⟩, ?_⟩
  · have hd : Regular d := (RegularOn.id.dot .id).add (((RegularOn.const ε).mul hχ).pow 2)
    exact ((hd.csqrt (fun _ _ => pos _)).inv (fun _ _ => nz _)).smul .id
  · intro w
    have i : JetBound {v | ‖v‖ ≤ r} (fun v => v) w (max r ‖w‖) :=
      (JetBound.id_box (le_max_right ..)).mono_ball (le_max_left ..)
    have j : JetBound {v | ‖v‖ ≤ r} d w ((max r ‖w‖) ^ 2) :=
      ((i.dot i).add (((JetBound.const ε).mul (jχ w)).pow 2)).mono (by trop [hε])
    exact (((j.csqrt (pos w) (nd w)).inv (nz w) le_rfl).smul i).mono
      (by trop [hr, nd w, norm_csqrt (pos w).le])
  · intro w hw
    simp [d, off sχ hw, dir]

private theorem Clipped.formula {r : ℝ} {U : AsymptoticVector3 → AsymptoticVector3} (hU : Clipped r U)
    {f : Raw} {x : AsymptoticVector3} (hsafe : f.a x ≠ 0 → r < ‖f.W x‖)
    (hf : ContinuousAt f.W x) :
    f.force x = (f.a x) ^ 2 • dirDerivWithin univ (f.W x) (fun y => U (f.W y)) x := by
  unfold force
  by_cases h : f.a x = 0
  · simp [h]
  have h_eq : (fun y => U (f.W y)) =ᶠ[𝓝 x] fun y => dir (f.W y) :=
    (hf.norm.eventually (lt_mem_nhds (hsafe h))).mono (fun y => hU.agree)
  rw [dirDerivWithin_congr_near h_eq]

section
variable
    {I : Type} {I₀ : ℕ → Type} [Model I I₀] [NormedAddCommGroup I] [NormedSpace 𝓡 I]
    {S : Set I} (hs : IsOpen S) {f : I → Raw}
    (hf : RegularOn (Function.uncurry f) (S ×ˢ univ))
    {r : ℝ} (hr : 0 < r) (hsafe : ∀ i ∈ S, ∀ x, (f i).a x ≠ 0 → r ≤ ‖(f i).W x‖)
include hs hf hr hsafe

public theorem factor_force :
    ∃ u : I × AsymptoticVector3 → AsymptoticVector3, RegularOn u (S ×ˢ univ) ∧
      ∀ i ∈ S, ∀ x, (f i).force x = ((f i).a x) ^ 2 • u (i, x) := by
  obtain ⟨U, hU⟩ := clipped (half_pos hr)
  have ho : IsOpen (S ×ˢ (univ : Set AsymptoticVector3)) := hs.prod isOpen_univ
  have hW : RegularOn (fun q => (f q.1).W q.2) (S ×ˢ univ) := hf.snd.fst
  have h := hU.reg.after hW
  refine ⟨_, h.dir (.prod (.const 0) hW) ho, fun i hi x => ?_⟩
  have hint := ho.mem_nhds (x := (i, x)) ⟨hi, trivial⟩
  have hc : ContinuousAt (f i).W x := (hW.regAt hint).holdLeft.diff.continuousAt
  refine (hU.formula (fun hx => (half_lt_self hr).trans_le (hsafe i hi x hx)) hc).trans ?_
  exact congrArg _ ((h.regAt hint).dirDerivWithin_right _)

public theorem regularOn_force : RegularOn (fun q => (f q.1).force q.2) (S ×ˢ univ) := by
  obtain ⟨_, hu, h⟩ := factor_force hs hf hr hsafe
  exact ((hf.snd.snd.pow 2).smul hu).congr fun _ hi => h _ hi.1 _

end

/-! ## Spatial bandwidth -/

/-- Endpoint, by shrinking radius. -/
private theorem limit {ι : Type} {l : Filter ι} [l.NeBot] {n a : ι → ℝ}
    {N A : ℝ} {f : AsymptoticVector3 → AsymptoticVector3}
    (pos : 0 < N) (hn : Tendsto n l (𝓝 N)) (ha : Tendsto a l (𝓝 A))
    (h : ∀ᶠ i in l, CSymbol (n i)⁻¹ f (a i)) : CSymbol N⁻¹ f A := by
  have hr := h.exists.choose_spec.reg
  refine ⟨hr, fun x => JetBound.of_shrink_ball ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hlt : r < 1)
  refine ⟨hr.atPoint, fun vs hv => ge_of_tendsto ha ?_⟩
  have lt := mul_lt_of_lt_one_left (inv_pos.mpr pos) hlt
  filter_upwards [h, (hn.inv₀ pos.ne').eventually (lt_mem_nhds lt)] with i hi hwi
  exact ((hi.jetNorm x).mono_ball hwi.le).bound vs hv

variable {C : ℝ} {f g : Raw}

private theorem omega (hf : Window C f) : CSymbol C⁻¹ f.ω C :=
  ⟨hf.reg.fst, fun x => (hf.jetNorm x).fst.of_closedBall⟩

private theorem tagW (hf : Window C f) : CSymbol C⁻¹ f.W C :=
  ⟨hf.reg.snd.fst, fun x => (hf.jetNorm x).snd.fst.of_closedBall⟩

private theorem tagA (hf : Window C f) : CSymbol C⁻¹ f.a C :=
  ⟨hf.reg.snd.snd, fun x => (hf.jetNorm x).snd.snd.of_closedBall⟩

/-- Composition: test at finer wavelength, so every nonempty derivative
of `W` fits the clipped-direction cap. -/
private theorem Clipped.band {U} (hU : Clipped C⁻¹ U) (hf : Window C f) :
    CSymbol (C ^ 3)⁻¹ (fun x => U (f.W x)) 1 := by
  have hC := hf.large
  have h := tagW hf
  refine ⟨hU.reg.after h.reg, fun x => (hU.jetNorm (f.W x)).comp (f := f.W) ?_⟩
  apply (h.jetNorm x).map.narrow <;> trop [hC]

private theorem Clipped.force {U} {D : ℝ} (hU : Clipped D⁻¹ U)
    (h : C < D) (hf : Window C f) (x) :
    f.force x = (f.a x) ^ 2 • dirDerivWithin univ (f.W x) (fun x => U (f.W x)) x :=
  hU.formula (fun ha =>
    (inv_strictAnti₀ (one_pos.trans_le hf.large) h).trans_le (hf.safe x ha))
    (tagW hf).reg.atPoint.diff.continuousAt

/-- Safety licenses smooth clipping just below threshold; take bandwidth
to the endpoint keeping the underlying field (force) fixed. -/
public theorem forceBand (hf : Window C f) : CSymbol (C ^ 3)⁻¹ f.force (C ^ 6) := by
  have cp := one_pos.trans_le hf.large
  apply limit (l := 𝓝[>] C) (pow_pos cp _)
    (continuousWithinAt_id.tendsto.pow 3) (continuousWithinAt_id.tendsto.pow 6)
  filter_upwards [self_mem_nhdsWithin] with D (hd : C < D)
  change CSymbol (D ^ 3)⁻¹ _ (D ^ 6)
  obtain ⟨U, hU⟩ := clipped (inv_pos.mpr (cp.trans hd))
  have wide := expand hf hd.le
  have hC := wide.large
  have h := hU.band wide
  have hle : (D ^ 3)⁻¹ ≤ D⁻¹ := by trop [hC]
  have hw := (tagW wide).shrink hle
  have ha := (tagA wide).shrink hle
  have eq : f.force = (fun x => (f.a x) ^ 2 •
    (jacobianWithin univ (fun x => U (f.W x)) x *ᵥ f.W x)) :=
    funext fun x => by rw [jacobianWithin_mulVec]; exact hU.force hd hf x
  rw [eq]
  refine ⟨(ha.reg.pow _).smul ((h.reg.cjac uniqueDiffOn_univ).mulVec hw.reg), fun x => ?_⟩
  have p : 0 < (D ^ 3)⁻¹ := by trop [hC]
  have j := (h.jetNorm x).cjac p (fun _ => mem_closedBall_zero_iff.mp)
  exact (((ha.jetNorm x).pow 2).smul (j.mulVec (hw.jetNorm x))).mono (by trop [hC])

/-- Spatial advective derivative has Lipschitz dependence.
The field difference inherits its amplitude improvement even on derivatives. -/
private theorem advect_le
    {r A B : ℝ} {f g : AsymptoticVector3 → AsymptoticVector3}
      (hr : 0 < r) (hf : CSymbol r f A) (hg : CSymbol r g A)
    (h : ∀ x, ‖f x - g x‖ ≤ B) (x v w) :
    ‖dirDerivWithin univ v f x - dirDerivWithin univ w g x‖ ≤
      max (‖v‖ * (B / r)) (‖v - w‖ * (A / r)) := by
  apply um_via (dirDerivWithin univ v g x)
  · rw [← (hf.jetNorm x).reg.cdr.dirDerivWithin_sub (hg.jetNorm x).reg.cdr]
    exact ((((hf.sub hg).improve h).cd' hr v).norm x).trans (le_max_left ..)
  · unfold dirDerivWithin
    rw [← map_sub]
    exact ((hg.cd' hr (v - w)).norm x).trans (le_max_right ..)

/-- Lipschitz dependence on tags, by common clipping. -/
public theorem force_le (hf : Window C f) (hg : Window C g) {B : ℝ}
    (hw : ∀ x, ‖f.W x - g.W x‖ ≤ B) (ha : ∀ x, ‖f.a x - g.a x‖ ≤ B) (x) :
    ‖f.force x - g.force x‖ ≤ C ^ 7 * B := by
  apply ge_of_tendsto (x := 𝓝[>] C) ((continuousWithinAt_id.tendsto.pow 7).mul_const B)
  filter_upwards [self_mem_nhdsWithin] with D (hd : C < D)
  change _ ≤ D ^ 7 * B
  have wf := expand hf hd.le
  have wg := expand hg hd.le
  have hC := wf.large
  have hr : 0 < D⁻¹ := by trop [hC]
  obtain ⟨U, hU⟩ := clipped hr
  have p : 0 < (D ^ 3)⁻¹ := by trop [hC]
  have hu (y) : ‖U (f.W y) - U (g.W y)‖ ≤ D * B :=
    (hU.lip hr _ _).trans (by trop [hC, hw y])
  rw [hU.force hd hf, hU.force hd hg]
  apply um_via ((f.a x) ^ 2 • dirDerivWithin univ (g.W x) (fun y => U (g.W y)) x)
  · rw [← smul_sub, norm_smul, norm_pow]
    have hd := advect_le p (hU.band wf) (hU.band wg) hu x (f.W x) (g.W x)
    trop [hd, (tagA wf).norm x, (tagW wf).norm x, hw x, hC]
  · rw [← sub_smul, norm_smul, sq_sub_sq, norm_mul]
    trop [(tagA wf).norm x, (tagA wg).norm x, ha x, ((hU.band wg).cd' p (g.W x)).norm x,
      (tagW wg).norm x, hC]

/-! ## Induced field and derivatives -/

public theorem windowBand (hf : Window C f) : CSymbol C⁻¹ f C :=
  ⟨hf.reg, fun x => (hf.jetNorm x).of_closedBall⟩

public theorem wsupport {R : ℝ} (hf : Function.support f ⊆ closedBall 0 R) :
    Function.support f.ω ⊆ closedBall 0 R :=
  fun _ h => hf fun e => h (congrArg Prod.fst e)

public theorem bounded {E : Type} [Zero E] {q : AsymptoticVector3 → E} {R : ℝ}
    (h : Function.support q ⊆ closedBall 0 R) : BoundedSupport q :=
  ⟨R, fun _ => off h⟩

section
variable [NearlyInternal.ColKernelTheory]

/-- Biot–Savart at the same bandwidth. -/
public theorem _root_.OAI.Analysis.AsymptoticField.Stress.CSymbol.biotSavart
    {q : AsymptoticVector3 → AsymptoticVector3} {r A : ℝ} (h : CSymbol r q A)
    (hp : 0 < C) (hs : Function.support q ⊆ closedBall 0 C) :
    CSymbol r (NearlyInternal.cBs q) (C * A) := by
  have hb := bounded hs
  have hr := NearlyInternal.cBs_op.reg h.reg hb
  refine ⟨hr, fun x => ⟨hr.atPoint, fun vs hv => ?_⟩⟩
  have hc : Function.support (cds univ vs q) ⊆ closedBall 0 C :=
    subset_closure.trans ((tsupport_cds_subset ..).trans
      (closure_minimal hs isClosed_closedBall))
  rw [NearlyInternal.cBs_op.cds h.reg hb vs]
  exact NearlyInternal.cBs_le (h.reg.cds uniqueDiffOn_univ vs) hp hc
    (fun y => (h.jetNorm y).bound vs hv) x

public theorem induced (hf : Window C f) : CSymbol C⁻¹ f.b (C ^ 2) := by
  have h := omega hf
  rw [sq]
  exact CSymbol.biotSavart h (one_pos.trans_le hf.large) (wsupport hf.support)

private theorem induced_le (hf : Window C f) (hg : Window C g) {B : ℝ}
    (h : ∀ x, ‖f x - g x‖ ≤ B) :
    CSymbol C⁻¹ (fun x => f.b x - g.b x) (C * B) := by
  have rf := omega hf
  have rg := omega hg
  have sf := wsupport hf.support
  have sg := wsupport hg.support
  have s : Function.support (f.ω - g.ω) ⊆ closedBall 0 C :=
    (Function.support_sub _ _).trans (union_subset sf sg)
  change CSymbol _ (NearlyInternal.cBs f.ω - NearlyInternal.cBs g.ω) _
  rw [← NearlyInternal.cBs_op.sub rf.reg rg.reg (bounded sf) (bounded sg)]
  refine CSymbol.biotSavart ((rf.sub rg).improve (fun x => ?_)) (one_pos.trans_le hf.large) s
  exact (norm_fst_le (f x - g x)).trans (h x)

end

/-! ## Relative right-hand side -/

variable {u v : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ}

private theorem jacobian_le (p : 0 < C) (hu : CSymbol C⁻¹ u A)
    (x) : ‖jacobianWithin univ u x‖ ≤ A * C := by
  have j := (hu.jetNorm x).cjac (inv_pos.mpr p) (fun _ => mem_closedBall_zero_iff.mp)
  simpa only [div_inv_eq_mul] using j.norm

/-- Record at a point. -/
public abbrev Tile := AsymptoticVector3 × AsymptoticVector3 × 𝓡

public scoped instance : IsUltrametricDist Tile := ModelVectorSpace.ultraDist

/-- Infinitesimal actions on two-form, vector, scalar respectively. -/
@[expose] public def stretch (M : AsymptoticMatrix3) (w : Tile) : Tile :=
  (M *ᵥ w.1 - M.trace • w.1, M *ᵥ w.2.1, 0)

/-- Transport contribution from a velocity. -/
@[expose] public def act (u : AsymptoticVector3 → AsymptoticVector3)
    (f : Raw) (x : AsymptoticVector3) : Tile :=
  stretch (jacobianWithin univ u x) (f x) - dirDerivWithin univ (u x) f x

/-- Transport plus curl of stress. -/
@[expose] public def rhs (u : AsymptoticVector3 → AsymptoticVector3)
    (r : 𝓡) (f : Raw) (x : AsymptoticVector3) : Tile :=
  act u f x + (ccurl univ (fun y => r • f.force y) x, 0)

private theorem act_sub_f (u : AsymptoticVector3 → AsymptoticVector3)
    {x} (hf : RegularAt f x) (hg : RegularAt g x) :
    act u f x - act u g x = act u (fun y => f y - g y) x := by
  have h (M : AsymptoticMatrix3) (w z : Tile) : stretch M (w - z) = stretch M w - stretch M z := by
    simp only [stretch, Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_sub, smul_sub,
      Prod.mk_sub_mk, sub_self]
    rw [sub_sub_sub_comm]
  simp only [act, h, hf.cdr.dirDerivWithin_sub hg.cdr]
  rw [sub_sub_sub_comm]

public theorem act_sub_u {x} (hu : RegularAt u x) (hv : RegularAt v x) (f : Raw) :
    act u f x - act v f x = act (u - v) f x := by
  have h (M N : AsymptoticMatrix3) (w : Tile) : stretch (M - N) w = stretch M w - stretch N w := by
    simp only [stretch, Matrix.trace_sub, Matrix.sub_mulVec, sub_smul, Prod.mk_sub_mk, sub_self]
    rw [sub_sub_sub_comm]
  simp only [act, jacobianWithin_sub hu.diff hv.diff, h, dirDerivWithin, Pi.sub_apply, map_sub]
  rw [sub_sub_sub_comm]

public theorem act_zero (f : Raw) (x) : act 0 f x = 0 := by
  simpa only [sub_self] using (act_sub_u (x := x) (.const 0) (.const 0) f).symm

public theorem tile_norm_le {w : Tile} :
    ‖w‖ ≤ A ↔ ‖w.1‖ ≤ A ∧ ‖w.2.1‖ ≤ A ∧ ‖w.2.2‖ ≤ A := by
  rw [Prod.norm_def, Prod.norm_def w.2, max_le_iff, max_le_iff]

private theorem stretch_le (M : AsymptoticMatrix3) (w : Tile) : ‖stretch M w‖ ≤ ‖M‖ * ‖w‖ := by
  obtain ⟨h₁, h₂, -⟩ := tile_norm_le.mp (le_refl ‖w‖)
  rw [stretch, tile_norm_le]
  dsimp only
  refine ⟨?_, (norm_mulVec_le M w.2.1).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)),
    norm_zero.trans_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))⟩
  trop [norm_mulVec_le M w.1, norm_trace_ultra M, h₁]

private theorem act_le (p : 0 < C) (hf : CSymbol C⁻¹ f A) {x}
    (hu : ‖u x‖ ≤ B) (hj : ‖jacobianWithin univ u x‖ ≤ B * C) :
    ‖act u f x‖ ≤ A * B * C := by
  unfold act
  trop [hu, hj, p, hf.norm x, (hf.cd' (inv_pos.mpr p) (u x)).norm x,
    stretch_le (jacobianWithin univ u x) (f x)]

public theorem act_band_le (p : 0 < C) (hf : CSymbol C⁻¹ f A) (hu : CSymbol C⁻¹ u B) (x) :
    ‖act u f x‖ ≤ A * B * C :=
  act_le p hf (hu.norm x) (jacobian_le p hu x)

public theorem velocity_sub {μ : 𝓡} :
    f.vel u μ - g.vel u μ = fun y => μ • (f.b y - g.b y) :=
  funext fun y => by simp [vel, smul_sub]

variable [NearlyInternal.ColKernelTheory]

public theorem velocity_regularAt (hf : Window C f) {x} (hu : RegularAt u x) (μ : 𝓡) :
    RegularAt (f.vel u μ) x :=
  hu.add ((RegularAt.const _).smul ((induced hf).jetNorm x).reg)

/-- Lipschitz constant proportional to a bound for residual velocity and stress clock. -/
public theorem rhs_le (hf : Window C f) (hg : Window C g)
    (h : ∀ x, ‖f x - g x‖ ≤ B)
    {x} (hu : RegularAt u x) {L : ℝ} (hu₀ : ‖u x‖ ≤ L) (hu₁ : ‖jacobianWithin univ u x‖ ≤ L)
    {μ r : 𝓡} (hμ : ‖μ‖ ≤ L) (hr : ‖r‖ ≤ L) :
    ‖rhs (f.vel u μ) r f x - rhs (g.vel u μ) r g x‖ ≤ L * C ^ 13 * B := by
  have hC := hf.large
  have p := one_pos.trans_le hC
  have B₀ := (norm_nonneg _).trans (h x)
  have L₀ := (norm_nonneg _).trans hμ
  unfold rhs
  rw [add_sub_add_comm]
  apply um_add
  · apply um_via (act (f.vel u μ) g x)
    · -- transport of difference
      rw [act_sub_f _ (hf.jetNorm x).reg (hg.jetNorm x).reg]
      have ha := ((windowBand hf).sub (windowBand hg)).improve h
      have hb := (CSymbol.const μ).smul (induced hf)
      refine (act_le p ha (B := L * C ^ 2) ?_ ?_).trans (by trop [B₀, L₀, hC])
      · unfold vel
        trop [hC, hu₀, hμ, hb.norm x]
      · change ‖jacobianWithin univ (u + fun y => μ • f.b y) x‖ ≤ _
        rw [jacobianWithin_add hu.diff hb.reg.atPoint.diff]
        trop [hC, hu₁, hμ, jacobian_le p hb x]
    · rw [act_sub_u (velocity_regularAt hf hu μ) (velocity_regularAt hg hu μ), velocity_sub]
      have hb := (CSymbol.const μ).smul (induced_le hf hg h)
      exact (act_band_le p (windowBand hg) hb x).trans
        (by trop [B₀, hμ, hC])
  · -- force difference; interpolation reaches the curl
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]
    apply max_le _ (norm_zero.trans_le (by trop [B₀, L₀, hC]))
    have rf := forceBand hf
    have rg := forceBand hg
    dsimp only
    have m : RegularAt (fun _ => r) x := .const _
    rw [← (m.smul rf.reg.atPoint).ccurl_sub (m.smul rg.reg.atPoint)]
    simp_rw [← smul_sub]
    have hw (y) := (tile_norm_le.mp (h y)).2
    have ha := (rf.sub rg).improve (force_le hf hg (fun y => (hw y).1) (fun y => (hw y).2))
    rw [ccurl_eq_axial]
    have j := jacobian_le (pow_pos p 3) ((CSymbol.const r).smul ha) x
    exact ((norm_axial_le _).trans j).trans (by trop [hr, B₀, hC])

omit [NearlyInternal.ColKernelTheory] in
public theorem dirDerivWithin_tile {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : E → Tile} {x}
    (hf : RegularAt f x) (v : E) :
    dirDerivWithin univ v f x = (dirDerivWithin univ v (fun y => (f y).1) x,
      dirDerivWithin univ v (fun y => (f y).2.1) x, dirDerivWithin univ v (fun y => (f y).2.2) x) :=
  (hf.fst.cdr.dirDerivWithin_prod hf.snd.cdr v).trans
    (congrArg _ (hf.snd.fst.cdr.dirDerivWithin_prod hf.snd.snd.cdr v))

/-- Right-hand side in physical space, using divfree vorticity. -/
public theorem evolution {f : 𝓡 → Raw} {μ τ t : 𝓡} {x}
    (hf : Window C (f t))
    (hr : RegularAt (fun s => f s x) t) (hv : RegularAt v x) (h : Shader v μ τ t f) :
    dirDerivWithin univ 1 (fun s => f s x) t = rhs ((f t).vel v μ) (μ * τ) (f t) x := by
  rw [dirDerivWithin_tile hr]
  change (dirDerivWithin univ 1 (fun s => (f s).ω x) t, dirDerivWithin univ 1 (fun s => (f s).W x) t,
    dirDerivWithin univ 1 (fun s => (f s).a x) t) = _
  have vel := velocity_regularAt hf hv μ
  have w := (omega hf).reg.atPoint (x := x)
  have sf := (RegularAt.const (μ * τ)).smul ((forceBand hf).reg.atPoint (x := x))
  rw [h.vort, h.tangent, h.weight, (vel.cross w).ccurl_add sf, Material.curl_cross vel w,
    hf.div, zero_smul, sub_zero, rhs, act, stretch,
      trace_jacobianWithin, jacobianWithin_mulVec, jacobianWithin_mulVec,
    dirDerivWithin_tile (hf.jetNorm x).reg]
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, zero_sub, Prod.mk_add_mk, add_zero]
  rfl

end Stress.Raw.Proof

/-! ## Applying windows and physical equations -/

namespace Stress.Raw

open Proof Material Set Metric Filter Function
open scoped Topology Matrix FastCol

variable [Scale]

public section

section velocity

variable {C : ℝ}

theorem uniOmega {Y : Type} {I : Set Y} {f : Y → Raw}
    (w : ∀ t ∈ I, support (f t) ⊆ closedBall 0 C) :
    UniformSupportOn (fun p => (f p.1).ω p.2) I :=
  ⟨C, fun t ht _ => off (wsupport (w t ht))⟩

variable [NearlyInternal.ColKernelTheory]

theorem velocity_div {f : Raw} (h : Regular f) (w : support f ⊆ closedBall 0 C)
    {H x} (r : RegularAt H x) (μ) :
    cdiv univ (f.vel H μ) x = cdiv univ H x := by
  have k := bounded (wsupport w)
  have b : RegularAt f.b x := (NearlyInternal.cBs_op.reg h.fst k).atPoint
  unfold vel
  rw [r.cdiv_add ((RegularAt.const μ).smul b), cdiv_smul_post, Raw.b,
    NearlyInternal.KernelAPI.Newton.cdiv_cBs (f := f.ω) h.fst k, Pi.zero_apply, smul_zero, add_zero]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
  {I : Set Y} {f : Y → Raw}

theorem regularOn_b (o : IsOpen I) (h : RegularOn (uncurry f) (I ×ˢ univ))
    (w : ∀ t ∈ I, support (f t) ⊆ closedBall 0 C) :
    RegularOn (uncurry (fun t => (f t).b)) (I ×ˢ univ) := by
  change RegularOn (NearlyInternal.cSpatial NearlyInternal.cBs fun p => (f p.1).ω p.2) _
  exact NearlyInternal.cBs_op.regularOn_open o h.fst (uniOmega w)

theorem velocity_regularOn (o : IsOpen I) (h : RegularOn (uncurry f) (I ×ˢ univ))
    (w : ∀ t ∈ I, support (f t) ⊆ closedBall 0 C)
    {H} (r : RegularOn (uncurry H) (I ×ˢ univ)) {μ : Y → 𝓡} (m : RegularOn μ I) :
    RegularOn (uncurry (fun t => (f t).vel (H t) (μ t))) (I ×ˢ univ) :=
  r.add (m.liftLeft.smul (regularOn_b o h w))

end velocity

variable {v : AsymptoticVector3 → AsymptoticVector3}
  {μ τ t : 𝓡} {f g : 𝓡 → Raw} {x : AsymptoticVector3}

theorem Shader.congr (h : Shader v μ τ t f) (e : g =ᶠ[𝓝 t] f) : Shader v μ τ t g := by
  constructor <;> intro x <;> rw [e.eq_of_nhds]
  · exact (dirDerivWithin_congr_near (e.fun_comp (·.ω x)) 1).trans (h.vort x)
  · exact (dirDerivWithin_congr_near (e.fun_comp (·.W x)) 1).trans (h.tangent x)
  · exact (dirDerivWithin_congr_near (e.fun_comp (·.a x)) 1).trans (h.weight x)

/-- Physical equations at a point, in material form for the carried fields. -/
@[expose] def Local (v : AsymptoticVector3 → AsymptoticVector3)
    (μ τ t : 𝓡) (f : 𝓡 → Raw) (x : AsymptoticVector3) : Prop :=
  vort t ((f t).vel v μ) (fun s => (f s).ω) (fun y => (μ * τ) • (f t).force y) x ∧
  moves t ((f t).vel v μ) (fun s => (f s).W) x ∧
  rate t ((f t).vel v μ) (fun s => (f s).a) x = 0

theorem shader_of_local (r : ∀ x, RegularAt (uncurry f) (t, x)) (h : ∀ x, Local v μ τ t f x) :
    Shader v μ τ t f where
  vort x := (h x).1
  tangent x := by
    have i := (h x).2.1
    rw [moves, rate_eq (f := fun s => (f s).W) (r x).snd.fst] at i
    exact eq_sub_of_add_eq i
  weight x := by
    have i := (h x).2.2
    rw [rate_eq (f := fun s => (f s).a) (r x).snd.snd] at i
    exact eq_neg_of_add_eq_zero_left i

theorem Local.off (e : ∀ᶠ z in 𝓝 (t, x), f z.1 z.2 = 0) : Local v μ τ t f x := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun s => (f s).ω x) =ᶠ[𝓝 t] fun _ => 0 :=
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e).mono fun _ h =>
        congrArg Prod.fst h
    have hz : ∀ᶠ y in 𝓝 x, f t y = 0 := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e
    rw [vort, dirDerivWithin_congr_near h, dirDerivWithin_const]
    refine ((ccurl_congr (g := fun _ => 0) ?_).trans (ccurl_const ..)).symm
    filter_upwards [hz] with y hy using by simp [ω, force, a, hy]
  · have w : uncurry (fun s => (f s).W) =ᶠ[𝓝 (t, x)] uncurry (fun _ _ => 0) :=
      e.mono fun _ h => congrArg (·.2.1) h
    rw [moves, show (f t).W x = 0 from w.eq_of_nhds, dirDerivWithin_zero_dir, rate_congr w]
    exact dirDerivWithin_const ..
  · rw [rate_congr (g := fun _ _ => 0) (e.mono fun _ h => congrArg (·.2.2) h)]
    exact dirDerivWithin_const ..

/-- Verify physical equations in a chart carrying chart velocity `u`
to total physical velocity. In that chart it suffices to satisfy the
same equations for the transported fields: vorticity `w` as two-form
with forcing `F` as one-form, tangent `Z` as vector and material
weight `m` as scalar. -/
theorem Local.push {u} {P} (c : Change t u ((f t).vel v μ) P x)
    {C} (b : Window C (f t)) (r : RegularAt (uncurry f) (t, P t x))
    (n : (jacobianWithin univ (P t) x).det ≠ 0)
    {w F Z m}
    (hw : vort t u w F x) (hz : moves t u Z x)
    (hm : rate t u m x = (0 : 𝓡))
    (rz : RegularAt (uncurry Z) (t, x))
    (h : ∀ᶠ p in 𝓝 (t, x),
      w p.1 p.2 = (jacobianWithin univ (P p.1) p.2).adjugate *ᵥ (f p.1).ω (P p.1 p.2) ∧
      (f p.1).W (P p.1 p.2) = jacobianWithin univ (P p.1) p.2 *ᵥ Z p.1 p.2 ∧
      (f p.1).a (P p.1 p.2) = m p.1 p.2)
    (g : ∀ᶠ y in 𝓝 x,
      F y = (jacobianWithin univ (P t) y)ᵀ *ᵥ ((μ * τ) • (f t).force (P t y))) :
    Local v μ τ t f (P t x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (c.vort_iff (W := fun s => (f s).ω) n r.fst (b.div _)
      ((RegularAt.const _).smul (forceBand b).reg.atPoint)
      (h.mono fun _ e => e.1) g).mpr hw
  · exact (c.moves_iff (W := fun s => (f s).W) n r.snd.fst rz
      (h.mono fun _ e => e.2.1)).mpr hz
  · rw [← rate_change (f := fun s => (f s).a) c.chart c.drives.eq_of_nhds r.snd.snd]
    refine (rate_congr ?_).trans hm
    exact h.mono fun _ e => e.2.2

end

end Stress.Raw

end

end OAI.Analysis.AsymptoticField
