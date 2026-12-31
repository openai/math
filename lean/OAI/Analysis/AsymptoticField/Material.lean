module

public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Regular

/-!
# Material transport calculus over the sharp field

We do these identities locally in spacetime. At a time t, with velocity u,
`Material.rate t u f` is the material derivative of f; `moves` and
`vort` describe the transport equations for a vector field and (allowing
a force) a closed two-form.

Regimes used in Paper II include very anisotropic moving coordinates,
not necessarily volume-preserving. Thus for the vorticity transport
it is essential to retain the full Piola transform.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.Material

open Matrix Set Filter Function
open scoped Topology Matrix.Norms.Elementwise FastCol

variable [Scale]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Material derivative, given instantaneous velocity. -/
def rate (t : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3)
    (f : 𝓡 → AsymptoticVector3 → Y) (x : AsymptoticVector3) :=
  dirDerivWithin univ (1, u x) (uncurry f) (t, x)

/-- Homogeneous transport equation on vector fields. -/
def moves (t : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3)
    (W : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : Prop :=
  rate t u W x = dirDerivWithin univ (W t x) u x

/-- Vorticity transport equation in curl form; `F` is forcing (one-form). -/
def vort (t : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3) (ω : 𝓡 → AsymptoticVector3 →
    AsymptoticVector3) (F : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : Prop :=
  dirDerivWithin univ 1 (fun s => ω s x) t =
    ccurl univ (fun y => (u y ⨯₃ ω t y) + F y) x

/-! ## Commuting derivatives -/

section General
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

/-- Commutator of variable-coefficient derivatives. -/
theorem commutator {f : X → Y} {a b : X → X} {x} (hf : RegularAt f x)
    (ha : RegularAt a x) (hb : RegularAt b x) :
    dirDerivWithin univ (a x) (fun z => dirDerivWithin univ (b z) f z) x =
      dirDerivWithin univ (b x) (fun z => dirDerivWithin univ (a z) f z) x +
      dirDerivWithin univ (dirDerivWithin univ (a x) b x - dirDerivWithin univ (b x) a x) f x := by
  rw [hf.dirDerivWithin_field hb, hf.dirDerivWithin_field ha, hf.dirDerivWithin_comm (a x) (b x)]
  simp [sub_eq_add_neg, dirDerivWithin_add_dir,
    dirDerivWithin_neg_dir, add_assoc, add_comm, add_left_comm]

end General

variable {x : AsymptoticVector3} {u b : AsymptoticVector3 → AsymptoticVector3}

/-! ## Spatial differentiation and parameter rates

For changing coordinates we'll need the rates of change of the spatial
Jacobian and its determinant. Work these calculations once for a
general parameter direction `d` (we also use them with multidimensional
"time"); hence `paramRate`. After that we'll specialize to ordinary
`rate`, which is what you want for most applications. -/

section

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀] [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {t : T}

/-- Material rate with directional "time" parameter. `rate` is the case `d = 1`. -/
def paramRate (t d : T) (u : AsymptoticVector3 → AsymptoticVector3)
    (f : T → AsymptoticVector3 → Y) (x : AsymptoticVector3) :=
  dirDerivWithin univ (d, u x) (uncurry f) (t, x)

theorem spatial_jacobianWithin {W : T → AsymptoticVector3 → AsymptoticVector3}
    (hW : RegularAt (uncurry W) (t, x)) :
    RegularAt (uncurry (fun s => jacobianWithin univ (W s))) (t, x) :=
  hW.jacobianWithin_slice

variable [ModelVectorSpace T T₀]

/-- Taking the rate of the spatial derivative along `W`, via commutator.
The last term vanishes in the important special case where the vector
field is transported. -/
theorem paramRate_dirDerivWithin (d : T) [ModelVectorSpace Y Y₀]
    {f : T → AsymptoticVector3 → Y} {W : T → AsymptoticVector3 → AsymptoticVector3}
    (hu : RegularAt u x) (hf : RegularAt (uncurry f) (t, x))
    (hW : RegularAt (uncurry W) (t, x)) :
    paramRate t d u (fun s y => dirDerivWithin univ (W s y) (f s) y) x =
      dirDerivWithin univ (W t x) (paramRate t d u f) x +
      dirDerivWithin univ (paramRate t d u W x - dirDerivWithin univ (W t x) u x) (f t) x := by
  -- Spacetime directions. Extend u arbitrarily (we simply hold it
  -- constant in time); its time derivative doesn't enter.
  let a (p : T × AsymptoticVector3) := (d, u p.2)
  let b (p : T × AsymptoticVector3) := ((0 : T), uncurry W p)
  have ha : RegularAt a (t, x) := (RegularAt.const _).prod hu.liftRight
  have hb : RegularAt b (t, x) := (RegularAt.const _).prod hW
  have h1 : uncurry (fun s y => dirDerivWithin univ (W s y) (f s) y)
      =ᶠ[𝓝 (t, x)] fun p => dirDerivWithin univ (b p) (uncurry f) p := by
    filter_upwards [hf.eventually]
    rintro ⟨s, y⟩ hp
    exact hp.dirDerivWithin_right _
  refine (dirDerivWithin_congr_near h1 (a (t, x))).trans ((commutator hf ha hb).trans ?_)
  congr 1
  · exact ((hf.dir ha).dirDerivWithin_right (W t x)).symm
  have hab : dirDerivWithin univ (a (t, x)) b (t, x) = (0, paramRate t d u W x) := by
    unfold b
    rw [(RegularAt.const _).cdr.dirDerivWithin_prod hW.cdr, dirDerivWithin_const]
    rfl
  have hba : dirDerivWithin univ (b (t, x)) a (t, x) = (0, dirDerivWithin univ (W t x) u x) := by
    refine (ha.dirDerivWithin_right (W t x)).symm.trans ?_
    exact ((RegularAt.const _).cdr.dirDerivWithin_prod hu.cdr _).trans (by rw [dirDerivWithin_const])
  rw [hab, hba, Prod.mk_sub_mk, sub_self, ← hf.dirDerivWithin_right]
  rfl

/-- How taking a rate commutes with spatial differentiation. -/
theorem paramRate_jacobianWithin (d : T) {W : T → AsymptoticVector3 → AsymptoticVector3}
    (hu : RegularAt u x) (hW : RegularAt (uncurry W) (t, x)) :
    paramRate t d u (fun s => jacobianWithin univ (W s)) x =
      jacobianWithin univ (paramRate t d u W) x -
        jacobianWithin univ (W t) x * jacobianWithin univ u x := by
  suffices ∀ j, (paramRate t d u (fun s => jacobianWithin univ (W s)) x).col j =
      dirDerivWithin univ (asymptoticUnitVec j) (paramRate t d u W) x -
      jacobianWithin univ (W t) x *ᵥ dirDerivWithin univ (asymptoticUnitVec j) u x by
    ext i j
    exact congrFun (this j) i
  intro j
  refine ((spatial_jacobianWithin hW).cdr.dirDerivWithin_col _ _).symm.trans ?_
  refine (paramRate_dirDerivWithin d (W := fun _ _ => asymptoticUnitVec j) hu hW (.const _)).trans ?_
  rw [show paramRate t d u (fun _ _ => asymptoticUnitVec j) x = 0 from dirDerivWithin_const ..,
    zero_sub, dirDerivWithin_neg_dir, jacobianWithin_mulVec, sub_eq_add_neg]

/-! Apply when `P` intertwines base and space velocities:
`paramRate t d b P = u ∘ P t`. -/

variable {P : T → AsymptoticVector3 → AsymptoticVector3} {d : T}
variable (hp : RegularAt (uncurry P) (t, x)) (hb : RegularAt b x) (hu : RegularAt u (P t x))
variable (h : paramRate t d b P =ᶠ[𝓝 x] u ∘ P t)
include hp hb hu h

theorem change_jacobianWithin :
    paramRate t d b (fun s => jacobianWithin univ (P s)) x =
      jacobianWithin univ u (P t x) * jacobianWithin univ (P t) x -
      jacobianWithin univ (P t) x * jacobianWithin univ b x := by
  rw [paramRate_jacobianWithin d hb hp, jacobianWithin_congr h,
    jacobianWithin_comp hu.diff hp.holdLeft.diff]

/-- Determinant evolution via Jacobi's rule. Like `change_jacobianWithin`,
this doesn't require invertibility. -/
theorem change_det :
    paramRate t d b (fun s y => (jacobianWithin univ (P s) y).det) x =
      (jacobianWithin univ (P t) x).det * (cdiv univ u (P t x) - cdiv univ b x) := by
  refine (dirDerivWithin_det (spatial_jacobianWithin hp).diff (d, b x)).trans ?_
  change ((jacobianWithin univ (P t) x).adjugate * paramRate t d b
    (fun s => jacobianWithin univ (P s)) x).trace = _
  rw [change_jacobianWithin hp hb hu h, mul_sub, trace_sub, trace_adj_mul_right, trace_adj_mul_left,
    trace_jacobianWithin, trace_jacobianWithin, mul_sub]

end

/-! ## Scalar time -/

variable {t : 𝓡} {P : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

theorem slice {f : 𝓡 → AsymptoticVector3 → Y} (hf : RegularAt (uncurry f) (t, x)) :
    RegularAt (f t) x :=
  hf.holdLeft

theorem rate_eq {f : 𝓡 → AsymptoticVector3 → Y} (hf : RegularAt (uncurry f) (t, x)) :
    rate t u f x = dirDerivWithin univ 1 (fun s => f s x) t + dirDerivWithin univ (u x) (f t) x :=
  hf.dirDerivWithin_pair _ _

theorem rate_dirDerivWithin [ModelVectorSpace Y Y₀]
    {f : 𝓡 → AsymptoticVector3 → Y} {W : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hu : RegularAt u x) (hf : RegularAt (uncurry f) (t, x))
    (hW : RegularAt (uncurry W) (t, x)) :
    rate t u (fun s y => dirDerivWithin univ (W s y) (f s) y) x =
      dirDerivWithin univ (W t x) (rate t u f) x +
      dirDerivWithin univ (rate t u W x - dirDerivWithin univ (W t x) u x) (f t) x :=
  paramRate_dirDerivWithin 1 hu hf hW

theorem rate_jacobianWithin {W : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hu : RegularAt u x) (hW : RegularAt (uncurry W) (t, x)) :
    rate t u (fun s => jacobianWithin univ (W s)) x =
      jacobianWithin univ (rate t u W) x - jacobianWithin univ (W t) x * jacobianWithin univ u x :=
  paramRate_jacobianWithin 1 hu hW

/-! ## Moving coordinates -/

/-- Naturality of the rate along a chart. -/
theorem rate_change {f : 𝓡 → AsymptoticVector3 → Y}
    (hP : RegularAt (uncurry P) (t, x)) (hr : rate t b P x = u (P t x))
    (hf : RegularAt (uncurry f) (t, P t x)) :
    rate t b (fun s y => f s (P s y)) x = rate t u f (P t x) := by
  refine (hf.cdr.dirDerivWithin_after (f := fun p => (p.1, uncurry P p))
    (RegularAt.id.fst.prod hP).cdr _).trans ?_
  rw [RegularAt.id.fst.cdr.dirDerivWithin_prod hP.cdr,
    RegularAt.id.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ, rate, ← hr]
  rfl

theorem rate_congr {f g : 𝓡 → AsymptoticVector3 → Y}
    (h : uncurry f =ᶠ[𝓝 (t, x)] uncurry g) :
    rate t u f x = rate t u g x :=
  dirDerivWithin_congr_near h _

/-- How a local spacetime chart relates velocities b (coordinates)
and u (space). No invertibility needed. -/
structure Change (t : 𝓡) (b u : AsymptoticVector3 → AsymptoticVector3)
    (P : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : Prop where
  base : RegularAt b x
  space : RegularAt u (P t x)
  chart : RegularAt (uncurry P) (t, x)
  drives : rate t b P =ᶠ[𝓝 x] u ∘ P t

theorem Change.rate_jacobianWithin (h : Change t b u P x) :
    rate t b (fun s => jacobianWithin univ (P s)) x =
      jacobianWithin univ u (P t x) * jacobianWithin univ (P t) x -
      jacobianWithin univ (P t) x * jacobianWithin univ b x :=
  change_jacobianWithin h.chart h.base h.space h.drives

theorem Change.rate_det (h : Change t b u P x) :
    rate t b (fun s y => (jacobianWithin univ (P s) y).det) x =
      (jacobianWithin univ (P t) x).det * (cdiv univ u (P t x) - cdiv univ b x) :=
  change_det h.chart h.base h.space h.drives

theorem rate_mulVec {A : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3}
    {Z : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (ha : RegularAt (uncurry A) (t, x)) (hz : RegularAt (uncurry Z) (t, x)) :
    rate t b (fun s y => A s y *ᵥ Z s y) x =
      rate t b A x *ᵥ Z t x + A t x *ᵥ rate t b Z x :=
  ha.cdr.dirDerivWithin_mulVec hz.cdr _

theorem rate_smul {A : 𝓡 → AsymptoticVector3 → 𝓡}
    {Z : 𝓡 → AsymptoticVector3 → Y} [ModelVectorSpace Y Y₀]
    (ha : RegularAt (uncurry A) (t, x)) (hz : RegularAt (uncurry Z) (t, x)) :
    rate t b (fun s y => A s y • Z s y) x =
      rate t b A x • Z t x + A t x • rate t b Z x :=
  ha.cdr.dirDerivWithin_smul hz.cdr _

variable {Z W : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

private theorem via_chart (h : Change t b u P x)
    (hZ : RegularAt (uncurry Z) (t, x)) :
    let V := fun s y => jacobianWithin univ (P s) y *ᵥ Z s y
    rate t b V x - dirDerivWithin univ (V t x) u (P t x) =
      jacobianWithin univ (P t) x *ᵥ (rate t b Z x - dirDerivWithin univ (Z t x) b x) := by
  simp only [rate_mulVec (spatial_jacobianWithin h.chart) hZ, h.rate_jacobianWithin, sub_mulVec,
    ← jacobianWithin_mulVec, mulVec_sub, mulVec_mulVec]
  abel

/-- Lifting a vector field through a chart: transport defect. -/
theorem Change.rate_vector (h : Change t b u P x)
    (hW : RegularAt (uncurry W) (t, P t x)) (hZ : RegularAt (uncurry Z) (t, x))
    (he : ∀ᶠ p in 𝓝 (t, x),
      W p.1 (P p.1 p.2) = jacobianWithin univ (P p.1) p.2 *ᵥ Z p.1 p.2) :
    rate t u W (P t x) - dirDerivWithin univ (W t (P t x)) u (P t x) =
      jacobianWithin univ (P t) x *ᵥ (rate t b Z x - dirDerivWithin univ (Z t x) b x) := by
  have e : W t (P t x) = _ := he.self_of_nhds
  rw [e, ← rate_change h.chart (show _ = u (P t x) from h.drives.eq_of_nhds) hW,
    rate_congr (f := fun s y => W s (P s y))
      (g := fun s y => jacobianWithin univ (P s) y *ᵥ Z s y) he]
  exact via_chart h hZ

private theorem inj (A : AsymptoticMatrix3) (h : A.det ≠ 0) : Injective A.mulVec :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

/-- Coordinate change for vector field transport. -/
theorem Change.moves_iff (h : Change t b u P x)
    (hne : (jacobianWithin univ (P t) x).det ≠ 0)
    (hW : RegularAt (uncurry W) (t, P t x)) (hZ : RegularAt (uncurry Z) (t, x))
    (he : ∀ᶠ p in 𝓝 (t, x),
      W p.1 (P p.1 p.2) = jacobianWithin univ (P p.1) p.2 *ᵥ Z p.1 p.2) :
    moves t u W (P t x) ↔ moves t b Z x := by
  rw [moves, ← sub_eq_zero, h.rate_vector hW hZ he]
  conv_lhs => rhs; rw [← mulVec_zero (jacobianWithin univ (P t) x)]
  rw [(inj _ hne).eq_iff, sub_eq_zero]
  rfl

/-! ## Vorticity transport

Rewrite in material form before taking the Piola transform.
We do not have to differentiate cofactors directly: we get to
reuse `via_chart` (transport defect on vectors) and `Change.rate_det`. -/

theorem curl_eq_sum (u : AsymptoticVector3 → AsymptoticVector3) (x) :
    ccurl univ u x = ∑ i, asymptoticUnitVec i ⨯₃ dirDerivWithin univ (asymptoticUnitVec i) u x := by
  ext i
  simp [ccurl_apply, cross_product_apply, Finset.sum_sub_distrib, asymptoticUnitVec, Pi.single_apply]

/-- Curl identity for the two-form transport calculation. -/
theorem curl_cross (hu : RegularAt u x) (hb : RegularAt b x) :
    ccurl univ (fun y => u y ⨯₃ b y) x =
      dirDerivWithin univ (b x) u x - cdiv univ u x • b x -
      (dirDerivWithin univ (u x) b x - cdiv univ b x • u x) := by
  rw [curl_eq_sum, dirDerivWithin_eq_sum_asymptoticUnitVec _ _ u,
    dirDerivWithin_eq_sum_asymptoticUnitVec _ _ b]
  simp only [hu.cdr.dirDerivWithin_cross hb.cdr, map_add, cross_cross_eq_smul_sub_smul']
  simp [asymptoticUnitVec, cdiv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_smul]
  abel

/-- Lie derivative of a vector density (= two-form) plus time derivative. -/
def rateTwo (t : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3)
    (W : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  rate t u W x - dirDerivWithin univ (W t x) u x + cdiv univ u x • W t x

theorem vort_iff {F : AsymptoticVector3 → AsymptoticVector3} (hu : RegularAt u x)
    (hw : RegularAt (uncurry W) (t, x))
    (hd : cdiv univ (W t) x = 0) (hF : RegularAt F x) :
    vort t u W F x ↔ rateTwo t u W x = ccurl univ F x := by
  rw [vort, rateTwo, (hu.cross (slice hw)).ccurl_add hF,
    curl_cross hu (slice hw), hd, zero_smul, sub_zero, rate_eq hw,
    ← sub_eq_iff_eq_add']
  abel_nf

private theorem matrix_adj (A : AsymptoticMatrix3) (v : AsymptoticVector3) :
    A *ᵥ A.adjugate *ᵥ v = A.det • v := by
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

-- To transform rateTwo: use the correspondence A Z = det A · W ∘ P
-- with A the spatial Jacobian. Differentiate it; the divergences
-- in the two rateTwo expressions precisely account for the rate of det A.
private theorem density_mul (h : Change t b u P x)
    (hw : RegularAt (uncurry W) (t, P t x))
    (hz : RegularAt (uncurry Z) (t, x))
    (he : ∀ᶠ p in 𝓝 (t, x),
      jacobianWithin univ (P p.1) p.2 *ᵥ Z p.1 p.2 =
        (jacobianWithin univ (P p.1) p.2).det • W p.1 (P p.1 p.2)) :
    jacobianWithin univ (P t) x *ᵥ rateTwo t b Z x =
      (jacobianWithin univ (P t) x).det • rateTwo t u W (P t x) := by
  let V := fun s y => W s (P s y)
  have hv : RegularAt (uncurry V) (t, x) :=
    hw.comp (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, uncurry P p)) (RegularAt.id.fst.prod h.chart)
  have e : jacobianWithin univ (P t) x *ᵥ Z t x = (jacobianWithin univ (P t) x).det • W t (P t x) :=
    he.self_of_nhds
  have r := rate_congr (f := fun s y => jacobianWithin univ (P s) y *ᵥ Z s y)
    (g := fun s y => (jacobianWithin univ (P s) y).det • V s y) (u := b) he
  rw [rate_smul (A := fun s y => (jacobianWithin univ (P s) y).det)
    (spatial_jacobianWithin h.chart).det hv, h.rate_det,
    rate_change h.chart (show _ = u (P t x) from h.drives.eq_of_nhds) hw] at r
  rw [rateTwo, rateTwo, mulVec_add, ← via_chart h hz, mulVec_smul, r]
  dsimp only
  rw [e, dirDerivWithin_smul_dir]
  simp only [V, smul_add, smul_sub, smul_smul, mul_sub, sub_smul]
  rw [mul_comm (cdiv _ b _)]
  abel

private theorem regularAt_piola (h : Change t b u P x)
    (hw : RegularAt (uncurry W) (t, P t x))
    (he : ∀ᶠ p in 𝓝 (t, x),
      Z p.1 p.2 = (jacobianWithin univ (P p.1) p.2).adjugate *ᵥ W p.1 (P p.1 p.2)) :
    RegularAt (uncurry Z) (t, x) := by
  have hv : RegularAt (uncurry (fun s y => W s (P s y))) (t, x) :=
    hw.comp (f := fun p => (p.1, uncurry P p)) (RegularAt.id.fst.prod h.chart)
  exact ((spatial_jacobianWithin h.chart).adjugate.mulVec hv).congr he

/-- Transport derivative of the Piola pullback. -/
theorem Change.rateTwo_pull (h : Change t b u P x)
    (hne : (jacobianWithin univ (P t) x).det ≠ 0)
    (hw : RegularAt (uncurry W) (t, P t x))
    (he : ∀ᶠ p in 𝓝 (t, x),
      Z p.1 p.2 = (jacobianWithin univ (P p.1) p.2).adjugate *ᵥ W p.1 (P p.1 p.2)) :
    rateTwo t b Z x = (jacobianWithin univ (P t) x).adjugate *ᵥ rateTwo t u W (P t x) := by
  apply inj _ hne
  rw [matrix_adj]
  refine density_mul h hw (regularAt_piola h hw he) ?_
  filter_upwards [he] with p hp
  rw [hp, matrix_adj]

/-- Closed vorticity equation through a spacetime chart. `u` is
the space velocity and `b` is the velocity in coordinates.
`Z` is vorticity in coordinates and `G` is the pulled-back forcing
one-form. Both correspondences just need to hold locally. -/
theorem Change.vort_iff {F G : AsymptoticVector3 → AsymptoticVector3} (h : Change t b u P x)
    (hne : (jacobianWithin univ (P t) x).det ≠ 0)
    (hw : RegularAt (uncurry W) (t, P t x)) (hd : cdiv univ (W t) (P t x) = 0)
    (hF : RegularAt F (P t x))
    (he : ∀ᶠ p in 𝓝 (t, x),
      Z p.1 p.2 = (jacobianWithin univ (P p.1) p.2).adjugate *ᵥ W p.1 (P p.1 p.2))
    (hg : G =ᶠ[𝓝 x] fun y => (jacobianWithin univ (P t) y)ᵀ *ᵥ F (P t y)) :
    vort t u W F (P t x) ↔ vort t b Z G x := by
  have hp := slice h.chart
  have hG := (hp.cjac.transpose.mulVec (hF.comp hp)).congr hg
  have hd' : cdiv univ (Z t) x = 0 := by
    have e : Z t =ᶠ[𝓝 x] fun y => (jacobianWithin univ (P t) y).adjugate *ᵥ W t (P t y) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
    rw [cdiv_congr e, cdiv_pull hp (slice hw), hd, mul_zero]
  rw [Material.vort_iff h.space hw hd hF, Material.vort_iff h.base (regularAt_piola h hw he) hd' hG,
    h.rateTwo_pull hne hw he, ccurl_congr hg, ccurl_pull hp hF]
  exact ((inj _ (by rw [det_adjugate]; exact pow_ne_zero _ hne)).eq_iff).symm

end AsymptoticField.Material

end

end OAI.Analysis
