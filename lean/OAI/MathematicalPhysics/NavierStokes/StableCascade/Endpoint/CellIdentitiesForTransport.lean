module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Voices
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Cell identities for transport

For insertion and source tests in Paper IV §CA.5; see [Voices.lean](../Voices.lean).
Cell = marker coordinates in which packets stay compact.
(Compact means with bounded support, not sharp-topology compact.)
We treat vorticity as a two-form, hence an oriented flux vector;
velocities act on forms by Lie derivatives. Recall `ChronologicalExpansion.lie` on
closed two-forms; our transport generator for the forward equation
uses minus Lie derivative (but `burn` is plus).

* `burn_comm`: Lie algebra action on packets.
* `noise_laplacian`: diffusion as sum of squares in this action.
* `source_potential`: possible to test packets as sources by
  velocity, not potential. Use local de Rham homotopy.
* `send_burn`: source reading also intertwines the action,
  on solenoidal velocities.

In each case first handle ordinary fields, then fields carrying a variation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer MaterialKernel Observer ChronologicalExpansion Filter
open Set Metric
open SensingAperture hiding buffer Sol center
open scoped FastNormed FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

section Algebra

variable {u v w : Plume} {x : AsymptoticVector3}

/-! ## Identities on velocities -/

lemma br_skew (u v : Plume) : br u v = -br v u :=
  funext fun _ => (neg_sub ..).symm

lemma br_congr {z : Plume} (h : u =ᶠ[𝓝 x] w) (g : v =ᶠ[𝓝 x] z) :
    br u v x = br w z x := by
  rw [br, br, jacobianWithin_congr h, jacobianWithin_congr g, h.eq_of_nhds, g.eq_of_nhds]

lemma br_dirDerivWithin (u v : Plume) (x) :
    br u v x = dirDerivWithin univ (u x) v x - dirDerivWithin univ (v x) u x := by
  simp only [br, jacobianWithin_mulVec]

lemma br_add (hv : RegularAt v x) (hw : RegularAt w x) (u : Plume) :
    br u (v + w) x = br u v x + br u w x := by
  rw [br_dirDerivWithin, Pi.add_def, hv.cdr.dirDerivWithin_add hw.cdr,
    br_dirDerivWithin, br_dirDerivWithin]
  simp only [dirDerivWithin, map_add]
  abel

lemma br_add_left (hv : RegularAt v x) (hw : RegularAt w x) (u : Plume) :
    br (v + w) u x = br v u x + br w u x := by
  rw [br_skew, br_skew v, br_skew w, Pi.neg_apply, br_add hv hw, neg_add]
  rfl

lemma br_sub (hv : RegularAt v x) (hw : RegularAt w x) (u : Plume) :
    br u (v - w) x = br u v x - br u w x := by
  rw [eq_sub_iff_add_eq, ← br_add (v := v - w) (hv.sub hw) hw, sub_add_cancel]

private lemma br_smul_fn {f : AsymptoticVector3 → 𝓡}
    (hf : RegularAt f x) (hv : RegularAt v x) (u : Plume) :
    br u (f • v) x = dirDerivWithin univ (u x) f x • v x + f x • br u v x := by
  rw [br_dirDerivWithin, show f • v = fun z => f z • v z from rfl, hf.cdr.dirDerivWithin_smul hv.cdr,
    br_dirDerivWithin, smul_sub, ← add_sub_assoc]
  simp only [dirDerivWithin, map_smul]

lemma br_smul_left (c : 𝓡) (u v : Plume) :
    br (c • v) u = c • br v u :=
  funext fun _ => by
    rw [br, Pi.smul_def c v, Matrix.mulVec_smul, jacobianWithin_smul_left,
      Matrix.smul_mulVec, ← smul_sub]
    rfl

lemma br_jacobi (hu : RegularAt u x) (hv : RegularAt v x) (hw : RegularAt w x) :
    br u (br v w) x = br (br u v) w x + br v (br u w) x := by
  have aux {f g : Plume} (hf : RegularAt f x) (hg : RegularAt g x) :
      RegularAt (fun z => dirDerivWithin univ (f z) g z) x := by
    simp_rw [← jacobianWithin_mulVec]
    exact hg.cjac.mulVec hf
  have cd_br {f g : Plume} (hf : RegularAt f x) (hg : RegularAt g x) (a) :
      dirDerivWithin univ a (br f g) x =
      dirDerivWithin univ a (fun z => dirDerivWithin univ (f z) g z) x -
        dirDerivWithin univ a (fun z => dirDerivWithin univ (g z) f z) x := by
    rw [funext (br_dirDerivWithin f g)]
    exact (aux hf hg).cdr.dirDerivWithin_sub (aux hg hf).cdr a
  rw [br_dirDerivWithin u (br v w), br_dirDerivWithin (br u v), br_dirDerivWithin v (br u w),
    cd_br hv hw, cd_br hu hv, cd_br hu hw]
  simp only [br_dirDerivWithin]
  rw [Material.commutator hw hu hv, Material.commutator hv hu hw,
    Material.commutator hu hv hw]
  abel

lemma br_reg (hu : RegularAt u x) (hv : RegularAt v x) : RegularAt (br u v) x :=
  (hv.cjac.mulVec hu).sub (hu.cjac.mulVec hv)

/-! ## Bracket under change of coordinates -/

variable {μ d : Plume}

/-- Two velocities related at a point by a change of label. -/
structure Related (μ u w : Plume) (x : AsymptoticVector3) : Prop where
  reg : RegularAt μ x
  outer : RegularAt u (μ x)
  inner : RegularAt w x
  eq : ∀ᶠ z in 𝓝 x, jacobianWithin univ μ z *ᵥ w z = u (μ z)

lemma Related.here (h : Related μ u w x) :
    jacobianWithin univ μ x *ᵥ w x = u (μ x) :=
  h.eq.self_of_nhds

private lemma Related.chain (h : Related μ u w x) (v) :
    dirDerivWithin univ v (fun z => jacobianWithin univ μ z *ᵥ w z) x =
      jacobianWithin univ u (μ x) *ᵥ jacobianWithin univ μ x *ᵥ v := by
  have e : (fun z => jacobianWithin univ μ z *ᵥ w z) =ᶠ[𝓝 x] u ∘ μ := h.eq
  rw [← jacobianWithin_mulVec, jacobianWithin_congr e,
    jacobianWithin_comp h.outer.diff h.reg.diff, Matrix.mulVec_mulVec]

lemma Related.comm (h : Related μ u w x) (hd : RegularAt d x) :
    jacobianWithin univ μ x *ᵥ br w d x =
      dirDerivWithin univ (w x) (fun z => jacobianWithin univ μ z *ᵥ d z) x -
        jacobianWithin univ u (μ x) *ᵥ jacobianWithin univ μ x *ᵥ d x := by
  rw [← h.chain, eq_sub_iff_add_eq', br_dirDerivWithin]
  simp only [jacobianWithin_mulVec]
  exact (Material.commutator h.reg h.inner hd).symm

lemma Related.bracket (h : Related μ u w x) (g : Related μ v d x) :
    jacobianWithin univ μ x *ᵥ br w d x = br u v (μ x) := by
  rw [h.comm g.inner, g.chain, h.here, g.here, br]

lemma Related.div (h : Related μ u w x) {c : 𝓡} (hc : c ≠ 0)
    (hd : ∀ᶠ z in 𝓝 x, (jacobianWithin univ μ z).det = c) :
    cdiv univ w x = cdiv univ u (μ x) := by
  have e : (fun z => c • w z) =ᶠ[𝓝 x]
      fun z => (jacobianWithin univ μ z).adjugate *ᵥ u (μ z) := by
    filter_upwards [h.eq, hd] with z he he'
    rw [← he, adj_mulVec, he']
  apply mul_left_cancel₀ hc
  rw [← smul_eq_mul, ← cdiv_smul_post, cdiv_congr e,
    cdiv_pull h.reg h.outer, hd.self_of_nhds]

/-! ## Dual cell brackets -/

lemma both {X Y : Flame} (h : stem X = stem Y) (g : tip X = tip Y) : X = Y :=
  funext fun x => Prod.ext (congrFun h x) (congrFun g x)

lemma stem_light (u v : Plume) : stem (light u v) = u := rfl

lemma tip_light (u v : Plume) : tip (light u v) = v := rfl

lemma stem_sub (X Y : Flame) : stem (X - Y) = stem X - stem Y := rfl

lemma tip_sub (X Y : Flame) : tip (X - Y) = tip X - tip Y := rfl

private lemma stem_sum (z : Fin 3 → Flame) :
    stem (∑ i, z i) = ∑ i, stem (z i) := by
  funext; simp [stem, Prod.fst_sum]

private lemma tip_sum (z : Fin 3 → Flame) :
    tip (∑ i, z i) = ∑ i, tip (z i) := by
  funext; simp [tip, Prod.snd_sum]

/-- Bracket in value and variation. -/
def bracket (U V : Flame) : Flame :=
  light (br (stem U) (stem V)) (br (tip U) (stem V) + br (stem U) (tip V))

lemma pitch_one : closedBall 0 1 ⊆ pitch :=
  fun _ => mem_closedBall_zero_iff.mp

variable [Params]
variable {U V Z : Flame} {A B : ℝ}

lemma air_at (hu : Air u) (hx : x ∈ buffer) : RegularAt u x :=
  hu.reg.regAt (buffer_open.mem_nhds hx)

omit [Params] in
private lemma jet_br (hu : JetBound pitch u x A) (hv : JetBound pitch v x B) :
    JetBound pitch (br u v) x (A * B) := by
  simpa only [div_one] using box_br zero_lt_one pitch_one hu hv

lemma air_br (hu : Air u) (hv : Air v) : Air (br u v) := by
  obtain ⟨_, ju⟩ := hu.jetNorm
  obtain ⟨_, jv⟩ := hv.jetNorm
  exact ⟨reg_br buffer_open hu.reg hv.reg, _, fun x hx => jet_br (ju x hx) (jv x hx)⟩

lemma gas_bracket (hu : Gas U) (hv : Gas V) : Gas (bracket U V) :=
  ⟨air_br hu.stem hv.stem, (air_br hu.tip hv.stem).add (air_br hu.stem hv.tip)⟩

lemma bound_br (hu : Air u) (hv : Air v) (bu : WickBound u A) (bv : WickBound v B) :
    WickBound (br u v) (A * B) :=
  fun x hx => (jet_br (hu.jet_tight bu x hx) (hv.jet_tight bv x hx)).norm

/-! ## Lie commutator -/

lemma lie_br (hu : Air u) (hw : Wick w) (hx : x ∈ buffer) :
    lie u w x = br u w x + cdiv univ u x • w x := by
  rw [lie, Material.curl_cross (hw.atPt _) (air_at hu hx), hw.closed, zero_smul,
    sub_zero, sub_sub_eq_add_sub, br_dirDerivWithin]
  abel

private lemma br_lie (hv : Air v) (hw : Wick w) (u : Plume) (hx : x ∈ buffer) :
    br u (lie v w) x = br u (br v w) x +
      (dirDerivWithin univ (u x) (cdiv univ v) x • w x + cdiv univ v x • br u w x) := by
  have e : lie v w =ᶠ[𝓝 x] br v w + cdiv univ v • w :=
    eventually_of_mem (buffer_open.mem_nhds hx) fun _ hy => lie_br hv hw hy
  have rv := air_at hv hx
  have rw' := hw.atPt x
  have rs : RegularAt (cdiv univ v • w) x := rv.cdiv.smul rw'
  rw [br_congr .rfl e, br_add (br_reg rv rw') rs, br_smul_fn rv.cdiv rw']

lemma lie_comm (hu : Air u) (hv : Air v) (hw : Wick w) :
    lie u (lie v w) - lie v (lie u w) = lie (br u v) w := by
  funext x
  rw [Pi.sub_apply]
  by_cases ht : x ∈ tight
  · have hx := tight_subset_buffer ht
    have ru := air_at hu hx
    have rv := air_at hv hx
    rw [lie_br hu (hw.lie hv) hx, lie_br hv (hw.lie hu) hx,
      lie_br (air_br hu hv) hw hx, br_lie hv hw u hx, br_lie hu hw v hx,
      lie_br hu hw hx, lie_br hv hw hx, br_jacobi ru rv (hw.atPt x), cdiv_br ru rv,
      smul_add, smul_add, sub_smul, smul_comm (cdiv univ u x) (cdiv univ v x)]
    abel
  rw [((hw.lie hv).lie hu).out ht, ((hw.lie hu).lie hv).out ht,
    (hw.lie (air_br hu hv)).out ht, sub_self]

/-- Infinitesimal action on packets, with variation. -/
lemma burn_comm (hu : Gas U) (hv : Gas V) (hz : Lit Z) :
    burn U (burn V Z) - burn V (burn U Z) = burn (bracket U V) Z := by
  apply both
  · exact lie_comm hu.stem hv.stem hz.stem
  simp only [tip_sub, burn, bracket, tip_light, stem_light]
  rw [lie_add hu.stem (hz.tip.lie hv.stem) (hz.stem.lie hv.tip),
    lie_add hv.stem (hz.tip.lie hu.stem) (hz.stem.lie hu.tip),
    lie_add_left (air_br hu.tip hv.stem) (air_br hu.stem hv.tip) hz.stem,
    ← lie_comm hu.stem hv.stem hz.tip, ← lie_comm hu.tip hv.stem hz.stem,
    ← lie_comm hu.stem hv.tip hz.stem]
  abel

/-! ## Wick diffusion in the representation -/

lemma air_const (v : AsymptoticVector3) : Air (fun _ => v) :=
  ⟨RegularOn.const _, _, fun _ _ => JetBound.const _⟩

lemma gas_const (z : AsymptoticVector3 × AsymptoticVector3) : Gas (fun _ => z) :=
  ⟨air_const _, air_const _⟩

private abbrev dx (v : AsymptoticVector3) := lie (fun _ => v)

private lemma dx_eq (hw : Wick w) (v : AsymptoticVector3) :
    dx v w = dirDerivWithin univ v w := by
  funext x
  rw [dx, lie, Material.curl_cross (hw.atPt _) (RegularAt.const _), hw.closed, cdiv_const,
    dirDerivWithin_const, zero_smul, zero_smul, sub_zero, sub_zero, sub_zero]

private lemma dx_dx (hw : Wick w) (v : AsymptoticVector3) :
    dx v (dx v w) = ∑ i, ∑ j, (v i * v j) • dirDerivWithin univ (asymptoticUnitVec i)
      (dirDerivWithin univ (asymptoticUnitVec j) w) := by
  rw [dx_eq (w := dx v w) (hw.lie (air_const v)), dx_eq hw]
  funext x
  rw [dirDerivWithin_eq_sum_asymptoticUnitVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hw.atPt x).dirDerivWithin_comm,
    dirDerivWithin_eq_sum_asymptoticUnitVec, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(hw.atPt x).dirDerivWithin_comm,
    smul_smul, Pi.smul_apply]

private lemma diffuse_dx (hw : Wick w) (M : AsymptoticMatrix3) :
    ChronologicalExpansion.diffuse (M * Mᵀ) w = ∑ i, dx (M.col i) (dx (M.col i) w) := by
  symm
  simp only [ChronologicalExpansion.diffuse, dx_dx hw,
    Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Constant-cell diffusion vector, varied by half the clock-rate variation. -/
def noiseVector (e : 𝓡) (v : AsymptoticVector3) : Flame :=
  light (fun _ => v) ((e / 2) • (fun _ => v))

private lemma tip_noise (hz : Lit Z) (v : AsymptoticVector3) (e : 𝓡) :
    tip (burn (noiseVector e v) (burn (noiseVector e v) Z)) =
    dx v (dx v (tip Z)) + e • dx v (dx v (stem Z)) := by
  simp only [burn, noiseVector, tip_light, stem_light, dx]
  have h := air_const v
  rw [lie_smul_left, lie_smul_left,
    lie_add h (hz.tip.lie h) ((hz.stem.lie h).smul _), lie_smul,
    add_assoc, ← add_smul, add_halves]

/-- Diffusion with variation as a sum of squares of Lie derivatives,
using constant-cell velocities (variation `e/2` times the velocity). -/
lemma noise_laplacian (hz : Lit Z) (M : AsymptoticMatrix3) (e γ : 𝓡) :
    melt (γ • (M * Mᵀ), e • γ • (M * Mᵀ)) Z = γ • ∑ i,
      burn (noiseVector e (M.col i)) (burn (noiseVector e (M.col i)) Z) := by
  simp only [melt, diffuse_smul_left, diffuse_dx hz.stem, diffuse_dx hz.tip]
  apply both
  · rw [stem_light, stem_smul, stem_sum]
    rfl
  · simp only [tip_light, tip_smul, tip_sum, tip_noise hz, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rw [smul_add, smul_comm e γ]

end Algebra

/-!
## Testing packets by velocities

Radial homotopy gives a linear reading `source v Z` of compact
vorticity Z against a cellular velocity v. If solenoidal,
v arises as curl of a potential w, and

    source v Z = ∫ w·Z.

For estimates and spatial differentiations (voices tested
componentwise against kernels) we also need this reading on not
necessarily solenoidal velocities; it suffices to use the same
radial homotopy.
-/

/-- Velocity solenoidal on the cell buffer. -/
def Free [Params] (v : Plume) := ∀ x ∈ buffer, cdiv univ v x = 0

variable [Params] {v w Z : Plume} {x : AsymptoticVector3}

/-! ## Integration against compact vorticity -/

open DeRham

lemma cell : DeRham.Star buffer where
  isOpen := buffer_open
  shrink hx ht := by
    show ‖_‖ < _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le' ht)).trans_lt hx

private lemma extend_tight {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : AsymptoticVector3 → E}
    (hf : RegularOn f buffer) :
    ∃ g, Regular g ∧ EqOn g f tight := by
  obtain ⟨r, hlo, hhi⟩ := exists_between buffer_gap
  obtain ⟨z, zr, zm, zid⟩ := exists_ballClip (0 : AsymptoticVector3) ((Real.exp_pos _).trans hlo)
  have hm : MapsTo z univ buffer :=
    fun x _ => (mem_closedBall_zero_iff.mp (zm x)).trans_lt hhi
  exact ⟨_, hf.comp zr hm, fun x hx =>
    congrArg f (zid x (mem_ball_zero_iff.mpr (lt_of_le_of_lt hx hlo)))⟩

lemma wick_bounded (hz : Wick Z) : BoundedSupport Z :=
  ⟨_, fun _ h => hz.out (not_le_of_gt h)⟩

private lemma density_eq (hz : Wick Z) (he : EqOn v w tight) :
    (fun x => v x ⬝ᵥ Z x) = (fun x => w x ⬝ᵥ Z x) := by
  funext x
  by_cases hx : x ∈ tight
  · rw [he hx]
  rw [hz.out hx, dotProduct_zero, dotProduct_zero]

lemma density (hz : Wick Z) (hv : RegularOn v buffer) :
    Spaceable (fun x => v x ⬝ᵥ Z x) := by
  obtain ⟨g, hg, e⟩ := extend_tight hv
  rw [density_eq hz e.symm]
  exact ⟨(hg.dot hz.reg).ni, (wick_bounded hz).of_support
    fun _ h => by rw [h, dotProduct_zero]⟩

private lemma kill (hz : Wick Z) (hv : RegularOn v buffer) (hc : ∀ z ∈ buffer, ccurl univ v z = 0) :
    spaceIntegral (fun x => v x ⬝ᵥ Z x) = 0 := by
  obtain ⟨f, r, hf⟩ := cell.scalar hv hc
  obtain ⟨g, hg, e⟩ := extend_tight r
  refine Eq.trans (congrArg spaceIntegral (funext fun x => ?_))
    (NearlyInternal.spaceIntegral_cgrad_sol' hg hz.reg
    ((wick_bounded hz).smul_left g) (funext hz.closed))
  rw [cgrad_dotProduct]
  by_cases hx : x ∈ tight
  · rw [← hf _ (tight_subset_buffer hx)]
    exact cds_congr_nhds (e.symm.eventuallyEq_of_mem (tight_open.mem_nhds hx)) (vs := [_])
  rw [hz.out hx, dotProduct_zero, dirDerivWithin, map_zero]

/-- For velocity equal to a curl, test with that potential. -/
lemma source_potential (hz : Wick Z) (hw : RegularOn w buffer)
    (he : EqOn (ccurl univ w) v buffer) :
    source v Z = spaceIntegral (fun x => w x ⬝ᵥ Z x) := by
  -- v is solenoidal; the difference of its two potentials
  -- is a gradient, which Z doesn't see.
  have hv := (hw.ccurl_univ buffer_open).congr he.symm
  have s : Free v := by
    intro x hx
    have hn := buffer_open.mem_nhds hx
    rw [cdiv_congr (he.symm.eventuallyEq_of_mem hn), (hw.regAt hn).cdiv_ccurl]
  have r := cell.reg_primitive hv
  have hc : ∀ x ∈ buffer, ccurl univ (fun z => primitive v z - w z) x = 0 := by
    intro x hx
    have hn := buffer_open.mem_nhds hx
    rw [(r.regAt hn).ccurl_sub (hw.regAt hn), cell.curl_primitive hv s hx, he hx, sub_self]
  have h := kill hz (r.sub hw) hc
  simp only [sub_dotProduct, spaceIntegral_sub (density hz r) (density hz hw)] at h
  exact sub_eq_zero.mp h

/-- Infinitesimal intertwining for the source reading. -/
lemma source_lie (hz : Wick Z) (hv : Air v) (hw : Air w) (sv : Free v) (sw : Free w) :
    source v (lie w Z) = source (br v w) Z := by
  -- Potential of the bracket is w × v.
  have he : EqOn (ccurl univ (fun x => w x ⨯₃ v x)) (br v w) buffer := by
    intro x hx
    rw [Material.curl_cross (air_at hw hx) (air_at hv hx), sw _ hx, sv _ hx, br_dirDerivWithin,
      zero_smul, zero_smul, sub_zero, sub_zero]
  -- Extend the potential for integration by parts.
  obtain ⟨g, hg, e⟩ := extend_tight (cell.reg_primitive hv.reg)
  have hc : EqOn (ccurl univ g) v tight := by
    intro x hx
    rw [ccurl_congr (e.eventuallyEq_of_mem (tight_open.mem_nhds hx)),
      cell.curl_primitive hv.reg sv (tight_subset_buffer hx)]
  have hb : BoundedSupport (stir w Z) := ⟨_, fun _ h => hz.stir_out w (not_le_of_gt h)⟩
  -- Curl IBP leaves ∫ v · (Z × w), as desired.
  rw [source_potential hz (hw.reg.cross hv.reg) he, source, density_eq (hz.lie hw) e.symm]
  refine (congrArg spaceIntegral (funext fun x => dotProduct_comm _ _)).trans ?_
  refine (NearlyInternal.spaceIntegral_ccurl_dot (hz.stir hw).reg hg hb).trans ?_
  refine congrArg spaceIntegral (funext fun x => ?_)
  rw [stir, dotProduct_comm _ (ccurl univ g x), triple_product_permutation, dotProduct_comm _ (Z x)]
  by_cases hx : x ∈ tight
  · rw [hc hx]
  rw [hz.out hx, zero_dotProduct, zero_dotProduct]

/-! ## The reading on general velocities -/

lemma source_add_left (hv : Air v) (hw : Air w) (hz : Wick Z) :
    source (v + w) Z = source v Z + source w Z := by
  have e : EqOn (primitive (v + w)) (primitive v + primitive w) tight :=
    fun _ hx =>
      let h := tight_subset_buffer hx
      (cell.primitive_ci (hv.add hw).reg h).equal
        ((cell.primitive_ci hv.reg h).add (cell.primitive_ci hw.reg h)) fun _ _ => by simp
  unfold source
  rw [density_eq hz e]
  simp only [Pi.add_apply, add_dotProduct]
  exact spaceIntegral_add (density hz (cell.reg_primitive hv.reg))
    (density hz (cell.reg_primitive hw.reg))

lemma source_smul_left (hv : Air v) (hz : Wick Z) (c : 𝓡) :
    source (c • v) Z = c • source v Z := by
  have e : EqOn (primitive (c • v)) (c • primitive v) tight :=
    fun _ hx =>
      let h := tight_subset_buffer hx
      (cell.primitive_ci (hv.smul c).reg h).equal
        ((cell.primitive_ci hv.reg h).smul c) fun t _ => by simp [smul_comm t c]
  unfold source
  rw [density_eq hz e]
  simp only [Pi.smul_apply, smul_dotProduct]
  exact spaceIntegral_smul (density hz (cell.reg_primitive hv.reg)) _

lemma source_add (hv : Air v) (hz : Wick Z) (hw : Wick w) :
    source v (Z + w) = source v Z + source v w := by
  simp only [source, Pi.add_apply, dotProduct_add]
  exact spaceIntegral_add (density hz (cell.reg_primitive hv.reg))
    (density hw (cell.reg_primitive hv.reg))

lemma source_smul (hv : Air v) (hz : Wick Z) (c : 𝓡) :
    source v (c • Z) = c • source v Z := by
  simp only [source, Pi.smul_apply, dotProduct_smul]
  exact spaceIntegral_smul (density hz (cell.reg_primitive hv.reg)) _

lemma source_const (hz : Wick Z) (d : AsymptoticVector3) :
    source (fun _ => d) Z = Deletion.dipole Z d := by
  refine source_potential hz ((RegularOn.const _).smul ((RegularOn.const d).cross RegularOn.id)) ?_
  intro x _
  refine (ccurl_smul_post (fun x => crossProduct d x) (2 : 𝓡)⁻¹ x).trans ?_
  rw [curl_Euler (RegularAt.const d) (cdiv_const ..), dirDerivWithin_const, zero_add,
    ← two_smul 𝓡, inv_smul_smul₀ (by norm_num)]

lemma source_bound [FarApart] {A B : ℝ} (hv : Air v) (hz : Wick Z)
    (bv : WickBound v A) (bz : WickBound Z B) : ‖source v Z‖ ≤ Q 1 * A * B := by
  have R : 0 < wickRadius 0.25 := Real.exp_pos _
  let s := wickRadius 0.25
  have out : ∀ x, x ∉ tight → primitive v x ⬝ᵥ Z x = 0 :=
    fun _ hx => by rw [hz.out hx, dotProduct_zero]
  refine (norm_spaceIntegral_le (density hz (cell.reg_primitive hv.reg)).ni R.le
    (fun x hx => out x (not_le_of_gt hx)) (A := A * s * B) (fun x => ?_)).trans ?_
  · by_cases hx : x ∈ tight
    · have b : ‖primitive v x‖ ≤ A * s := by
        refine (cell.primitive_ci hv.reg (tight_subset_buffer hx)).bound_unit fun t ht => ?_
        have bx : ‖x‖ ≤ s := hx
        have bt : ‖t • x‖ ≤ s := by trop [bx, col_unit_le' ht]
        trop [bv _ bt, bt, norm_crossProduct_le (v (t • x)) (t • x)]
      trop [norm_dotProduct_le (primitive v x) (Z x), bv.nonneg, b, bz x hx]
    rw [out x hx, norm_zero]
    trop [R, bv.nonneg, bz.nonneg]
  trop [bv.nonneg, bz.nonneg]

variable {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α}

lemma ni_source {v Z : α → Plume} (hv : AirFamily v S) (hz : WickFamily Z S) :
    NearlyInternalOn (fun p => source (v p) (Z p)) S := by
  have hp : NearlyInternalOn (fun p => primitive (v p.1) p.2) (S ×ˢ buffer) :=
    NearlyInternalOn.intervalIntegral_const (by
      have m := NearlyInternalOn.id.snd.smul NearlyInternalOn.id.fst.snd
        (S := (S ×ˢ buffer) ×ˢ uIcc (0 : 𝓡) 1)
      exact (hv.ni.comp (NearlyInternalOn.id.fst.fst.prod m)
        (fun _ h => ⟨h.1.1, cell.shrink h.1.2 h.2⟩)).cross m)
  let f p x := primitive (v p) x ⬝ᵥ Z p x
  have hout : ∀ p ∈ S, ∀ x ∉ tight, f p x = 0 := by
    intro p hp x hx
    dsimp [f]
    rw [(hz.wick hp).out hx, dotProduct_zero]
  exact NearlyInternalOn.spaceIntegral (f := f) (ni_extend
    (hp.dot (hz.ni.mono (fun _ h => ⟨h.1, trivial⟩))) hout)
    ⟨_, fun p hp x hx => hout p hp x (not_le_of_gt hx)⟩

/-! ## Dual version -/

lemma ni_send {U Z : α → Flame} (hu : Smoke U S) (hz : Lantern Z S) :
    NearlyInternalOn (fun p => send (U p) (Z p)) S :=
  (ni_source hu.stem hz.stem).prod
    ((ni_source hu.tip hz.stem).add (ni_source hu.stem hz.tip))

variable {U W X Y : Flame}

lemma send_add_left (hu : Gas U) (hw : Gas W) (hx : Lit X) :
    send (U + W) X = send U X + send W X := by
  simp only [send, stem_add, tip_add,
    source_add_left hu.stem hw.stem hx.stem, source_add_left hu.stem hw.stem hx.tip,
    source_add_left hu.tip hw.tip hx.stem]
  exact Prod.ext rfl (add_add_add_comm _ _ _ _)

lemma send_smul_left (hu : Gas U) (hx : Lit X) (c : 𝓡) :
    send (c • U) X = c • send U X := by
  rw [send, send, stem_smul, tip_smul, source_smul_left hu.stem hx.stem,
    source_smul_left hu.stem hx.tip, source_smul_left hu.tip hx.stem, ← smul_add]
  rfl

lemma send_add (hu : Gas U) (hx : Lit X) (hy : Lit Y) :
    send U (X + Y) = send U X + send U Y := by
  simp only [send, stem_add, tip_add,
    source_add hu.stem hx.stem hy.stem, source_add hu.stem hx.tip hy.tip,
    source_add hu.tip hx.stem hy.stem]
  exact Prod.ext rfl (add_add_add_comm _ _ _ _)

lemma send_smul (hu : Gas U) (hx : Lit X) (c : 𝓡) :
    send U (c • X) = c • send U X := by
  rw [send, send, stem_smul, tip_smul, source_smul hu.stem hx.stem,
    source_smul hu.stem hx.tip, source_smul hu.tip hx.stem, ← smul_add]
  rfl

/-- Solenoidal, also in variation. -/
structure FreePair (U : Flame) : Prop where
  stem : Free (stem U)
  tip : Free (tip U)

/-- The action through reading the packet as a source. -/
lemma send_burn (hx : Lit X) (hu : Gas U) (hw : Gas W) (su : FreePair U) (sw : FreePair W) :
    send U (burn W X) = send (bracket U W) X := by
  simp only [send, burn, bracket, stem_light, tip_light]
  rw [source_add hu.stem (hx.tip.lie hw.stem) (hx.stem.lie hw.tip),
    source_lie hx.stem hu.stem hw.stem su.stem sw.stem,
    source_lie hx.tip hu.stem hw.stem su.stem sw.stem,
    source_lie hx.stem hu.tip hw.stem su.tip sw.stem,
    source_lie hx.stem hu.stem hw.tip su.stem sw.tip,
    source_add_left (air_br hu.tip hw.stem) (air_br hu.stem hw.tip) hx.stem,
    add_comm (source _ (tip X)), add_assoc]

lemma send_bound [FarApart] {d A B : ℝ} (hd : 0 < d) (hu : Gas U) (hx : Lit X)
    (bu : Price d U A) (bx : Price d X B) :
    dm d (send U X) ≤ Q 1 * A * B := by
  rw [send, dm_le_iff hd, Prod.fst, Prod.snd]
  refine ⟨source_bound hu.stem hx.stem bu.stem bx.stem,
    um_add
      ((source_bound hu.tip hx.stem (bu.tip hd) bx.stem).trans ?_)
      ((source_bound hu.stem hx.tip bu.stem (bx.tip hd)).trans ?_)⟩
  · rw [← mul_div_assoc, div_mul_eq_mul_div]
  · rw [← mul_div_assoc]

end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
