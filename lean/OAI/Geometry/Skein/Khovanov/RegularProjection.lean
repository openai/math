import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.Geometry.Skein.StrandChart

/-!
Almost every quadratic shear of a compact framed curve gives an immersed planar projection with
transverse double points and no triple points. The double points form a finite set.
-/

/-! Shear degree two. -/

namespace OAI.Geometry.Skein.Khovanov.RegularProjection

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open MeasureTheory
variable {D : FramedCurve} (c d f : OrientedStrandChart D)

abbrev ShearParams := ℂ × ℂ

abbrev XY := ContinuousLinearMap.fst ℝ ℂ ℝ

abbrev Z := ContinuousLinearMap.snd ℝ ℂ ℝ

local notation "μ₀" => (Measure.addHaar (G:=ShearParams))
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma null_critical_values {F : E→ ShearParams} {A : Set E} (v : Module.finrank ℝ E = 4)
    (e : ∀ x ∈ A, DifferentiableAt ℝ F x)
    (h : ∀ x ∈ A, ¬ Injective (fderiv ℝ F x)) : μ₀ (F '' A) = 0 := by
  let k : E ≃L[ℝ] ShearParams := ContinuousLinearEquiv.ofFinrankEq (by simp [ShearParams, v])
  have d : (F ∘ k.symm) '' (k '' A)=F '' A := by simp [image_image]
  rw [← d]; apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ₀ (f' := fderiv ℝ _)
  · rintro _ ⟨x, p, rfl⟩; exact ((e (k.symm _) (by simpa)).comp (k x) k.symm.differentiableAt).hasFDerivAt.hasFDerivWithinAt
  rintro _ ⟨x, p, rfl⟩; rw [fderiv_comp _ (k.symm_apply_apply x|>.symm ▸ e x p) k.symm.differentiableAt, ContinuousLinearEquiv.symm_apply_apply, k.symm.hasFDerivAt.fderiv]
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr; intro j; apply h x p
  have H : Injective ((fderiv ℝ F x).comp k.symm.toContinuousLinearMap) := LinearMap.ker_eq_bot.mp j
  intro x y i; exact k.injective (H (by simpa using i))

lemma null_image_of_dim_three {F : E → ShearParams} {A : Set E} (v : Module.finrank ℝ E = 3)
    (e : ∀ x ∈ A, DifferentiableAt ℝ F x) :
    μ₀ (F '' A) = 0 := by
  let g : E × ℝ→ShearParams := F ∘ Prod.fst
  have h : g '' (A ×ˢ univ)= F '' A := by ext x; refine ⟨?_,?_⟩; rintro ⟨x,h,rfl⟩; exact ⟨_,h.1,rfl⟩; rintro ⟨x,h,rfl⟩; exact ⟨(x,0),⟨h,trivial⟩,rfl⟩
  rw [← h]; apply null_critical_values (by simp [v]) (fun (x, y) p => (e x p.1).comp _ differentiableAt_fst)
  intro x h k; unfold g at k; rw [fderiv_comp _ (e _ h.1) differentiableAt_fst, fderiv_fst] at k
  have d : ((0, 0) : E ×ℝ) = (0, 1) := k rfl
  exact zero_ne_one ((Prod.mk.inj d).2)

end

def shearedProjection (A : ShearParams) (x : DiagramSpace) := x.1 + x.2 • A.1+x.2^2 • A.2

lemma shearedProjection_sm (A) : ContDiff ℝ ∞ (shearedProjection A) := by
  unfold shearedProjection; fun_prop

def shear (A : ShearParams) : DiagramSpace ≃ₘ[ℝ] DiagramSpace where
  toFun x := (shearedProjection A x, x.2)
  invFun x := (shearedProjection (-A) x, x.2)
  left_inv x := Prod.ext (by change x.1 +_+_+_+_ = x.1; simp; abel) rfl
  right_inv x := Prod.ext (by change x.1+_+_+_+_ = x.1; simp; abel) rfl
  contMDiff_toFun := ((shearedProjection_sm A).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((shearedProjection_sm (-A)).prodMk contDiff_snd).contMDiff

lemma z_ne_of_coincidence (A) (x y : DiagramSpace) (h : x ≠ y) (p : shearedProjection A x =
      shearedProjection A y) :
    x.2 ≠ y.2 :=
  fun m => h ((shear A).injective (Prod.ext p m))

namespace Immersion
variable {w : ℝ} (A : ShearParams)

def pos (s : ℝ) := (c.parametrize s).1

def Zc (s : ℝ) := (c.parametrize s).2

def tangent (s : ℝ) :=
  fderiv ℝ (shearedProjection A) (c.parametrize s) (c.positiveTangent (c.parametrize s))

lemma tangent_der (p : w ∈ c.ParameterDomain) :
    HasDerivAt (shearedProjection A ∘ c.parametrize) (Immersion.tangent c A w) w :=
  ((shearedProjection_sm A).differentiable (by simp) (c.parametrize w)).hasFDerivAt.comp_hasDerivAt
    _ (c.hasDerivAt_parametrize p)

lemma coordinates {t} (p : t ∈ c.ParameterDomain) :
    ContDiffAt ℝ ∞ (pos c) t ∧ ContDiffAt ℝ ∞ (Zc c) t :=
  ⟨(contDiff_fst.contDiffAt.comp t (c.parametrize_td p)), contDiff_snd.contDiffAt.comp t
      (c.parametrize_td p)⟩

lemma tangent_coords (p : w ∈ c.ParameterDomain) :
    (c.positiveTangent (c.parametrize w)).1 = deriv (pos c) w ∧
      (c.positiveTangent (c.parametrize w)).2 = deriv (Zc c) w :=
  ⟨((XY.hasFDerivAt.comp_hasDerivAt _ (c.hasDerivAt_parametrize p)).deriv).symm,
      ((Z.hasFDerivAt.comp_hasDerivAt _ (c.hasDerivAt_parametrize p)).deriv).symm⟩

lemma tangent_formula {t} (p : t ∈ c.ParameterDomain) :
    Immersion.tangent c A t = deriv (pos c) t + deriv (Zc c) t • A.1 +
      (2 * Zc c t * deriv (Zc c) t) • A.2 := by
  have q := ((coordinates c p).2.differentiableAt (by simp)).hasDerivAt
  apply (tangent_der c A p |>.unique); change HasDerivAt (fun x => pos c x+ Zc c x • A.1 + Zc c x ^ 2 • A.2) _ t

  convert! (((coordinates c p).1.differentiableAt (by simp)).hasDerivAt.add (q.smul_const A.1)).add ((q.pow 2).smul_const A.2) using 1; simp

def singularParams (v : ℝ × ℂ) : ShearParams :=
  ((deriv (Zc c) v.1)⁻¹ • -(deriv (pos c) v.1 + (2 * Zc c v.1 * deriv (Zc c) v.1) • v.2), v.2)

theorem ae_tangent_ne_zero :
    ∀ᵐ (A : ShearParams) ∂μ₀, ∀ w ∈ c.ParameterDomain, Immersion.tangent c A w ≠ 0 := by
  let S : Set (ℝ × ℂ) := {v | v.1∈ c.ParameterDomain ∧ deriv (Zc c) v.1≠0}
  have g {v : ℝ × ℂ} (p : v ∈ S) : DifferentiableAt ℝ (singularParams c) v := by
    have H := coordinates c p.1
    have a : ContDiffAt ℝ ∞ (fun v : ℝ × ℂ => deriv (Zc c) v.1) v :=
      (((H.2.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).comp v
          contDiff_fst.contDiffAt)
    have b : ContDiffAt ℝ ∞ (fun v : ℝ × ℂ => deriv (pos c) v.1) v :=
      (((H.1.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).comp v
          contDiff_fst.contDiffAt)
    have d := H.2.comp (f := Prod.fst (β := ℂ)) v contDiff_fst.contDiffAt
    unfold singularParams; apply ContDiffAt.differentiableAt (n:=∞) (_ ) (by simp)
    exact (((a.inv p.2).smul ((b.add ((((contDiffAt_const.mul d).mul a)).smul
            contDiff_snd.contDiffAt)).neg)).prodMk contDiff_snd.contDiffAt)
  rw [ae_iff]; apply measure_mono_null _ (null_image_of_dim_three (A := S) (F := singularParams c) (by simp) (fun x => g))
  rintro A (v : ¬∀ w ∈ _, Immersion.tangent c A w ≠ 0)
  push Not at v; obtain ⟨s, v, m⟩ := v; rw [tangent_formula ..] at m; swap; exact v
  have a : deriv (Zc c) s ≠ 0 := by
    intro h; simp [h] at m
    have t := tangent_coords c v; exact c.positiveTangent_ne (c.parametrize_mem_source v) (Prod.ext (t.1.trans m) (t.2.trans h))
  refine ⟨(s, A.2), ⟨v, a⟩, Prod.ext ?_ rfl⟩
  change _⁻¹ • _ = A.1; have d : -(deriv (pos c) s+(2 * Zc c s * deriv (Zc c) s) • A.2) = deriv (Zc c) s • A.1 := by
    grind
  rw [d, inv_smul_smul₀ a]

end Immersion

end

end OAI.Geometry.Skein.Khovanov.RegularProjection

namespace OAI.Geometry.Skein.Khovanov.RegularProjection

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open MeasureTheory
variable {D : FramedCurve} (c d f : OrientedStrandChart D) {r s t : ℝ}
local notation "μ₀" => (Measure.addHaar (G:=ShearParams))
open Immersion

def Independent (a b : ℂ) := ∀ p q : ℝ, p • a = q • b → p = 0 ∧ q = 0

namespace MultiplePoints

def negativeSlope (x y : DiagramSpace) := -(x.2-y.2)⁻¹ • (x.1-y.1)

def linearCoeff (x y : DiagramSpace) (b : ℂ) := negativeSlope x y - (x.2+y.2) • b

lemma factor (a : ShearParams) (x y : DiagramSpace) (h : x.2 ≠ y.2) :
    shearedProjection a x-shearedProjection a y = (x.2-y.2) • (a.1-linearCoeff x y a.2) := by
  unfold linearCoeff shearedProjection negativeSlope; rw [neg_smul, sub_sub_eq_add_sub, sub_neg_eq_add, smul_add, smul_add, smul_inv_smul₀ (sub_ne_zero.mpr h), smul_smul, show (x.2-y.2)*(x.2+y.2) = x.2^2-y.2^2 from by ring, sub_smul, sub_smul]; abel

lemma eq_linearCoeff {x y : DiagramSpace} (m : x.2 ≠ y.2) {a : ShearParams}
    (t : shearedProjection a x = shearedProjection a y) :
    linearCoeff x y a.2 = a.1 :=
  Eq.symm (sub_eq_zero.mp
  ((smul_eq_zero.mp ((factor a x y m).symm.trans (sub_eq_zero.mpr t))).resolve_left (sub_ne_zero.mpr m)))

lemma negativeSlope_smooth (x y : DiagramSpace) (m : x.2 ≠ y.2) :
    ContDiffAt ℝ ∞ (fun (p : DiagramSpace×DiagramSpace) => negativeSlope p.1 p.2) (x, y) := by
  let h :=
    (contDiff_snd (𝕜 := ℝ)).comp ((contDiff_fst) : ContDiff ℝ ∞ (Prod.fst : DiagramSpace ×
          DiagramSpace→DiagramSpace))
  let k :=
    (contDiff_snd (𝕜 := ℝ)).comp ((contDiff_snd) : ContDiff ℝ ∞ (Prod.snd : DiagramSpace ×
          DiagramSpace→DiagramSpace))
  change ContDiffAt _ _ (fun p : DiagramSpace × DiagramSpace => -(p.1.2-p.2.2)⁻¹ • _) _
  exact (((h.sub k).contDiffAt (x := (x, y)) |>.inv (sub_ne_zero.mpr m)).neg).smul
    (((contDiff_fst.comp (contDiff_fst : ContDiff ℝ ∞ _)).sub
    (contDiff_fst.comp contDiff_snd)).contDiffAt)

lemma linearCoeff_d {b : ℂ} (x y : DiagramSpace) (m : x.2 ≠ y.2) :
    ContDiffAt ℝ ∞ (fun (p : (DiagramSpace×DiagramSpace) × ℂ) => linearCoeff p.1.1 p.1.2 p.2)
      ((x, y), b) := by
  refine ((negativeSlope_smooth x y m).comp ((x, y), b) contDiff_fst.contDiffAt).sub ?_
  change ContDiffAt _ _ (fun p : (DiagramSpace×DiagramSpace) × ℂ => (p.1.1.2+p.1.2.2) • p.2) _; fun_prop

abbrev PairParams := (ℝ × ℝ) × ℂ

def doublePointParams (p : PairParams) :=
  (linearCoeff (c.parametrize p.1.1) (d.parametrize p.1.2) p.2, p.2)

lemma doublePointParams_d {p : PairParams} (m : p.1.1 ∈ c.ParameterDomain)
    (t : p.1.2 ∈ d.ParameterDomain) (k : (c.parametrize p.1.1).2 ≠ (d.parametrize p.1.2).2) :
    ContDiffAt ℝ ∞ (doublePointParams c d) p :=
  ((linearCoeff_d (b := p.2) _ _ k).comp p
      ((((c.parametrize_td m).comp p ((contDiff_fst.comp contDiff_fst).contDiffAt)).prodMk
          ((d.parametrize_td t).comp p ((contDiff_snd.comp contDiff_fst).contDiffAt))).prodMk
        contDiff_snd.contDiffAt)).prodMk contDiff_snd.contDiffAt

abbrev line (r i τ : ℝ) := r+τ*i

@[simp] lemma line_zero (r i) : line r i 0 = r := by simp [line]

lemma line_der (r i) : HasDerivAt (line r i) i 0 := by
  apply HasDerivAt.congr_deriv (f := line r i) (hasDerivAt_const _ r |>.add (hasDerivAt_id' 0 |>.mul_const i)); simp

lemma critical_of_dependent (m : r ∈ c.ParameterDomain) (t : s ∈ d.ParameterDomain)
    (k : (c.parametrize r).2 ≠ (d.parametrize s).2)
    {a : ShearParams} (b : doublePointParams c d ((r, s), a.2) = a)
      (n : ¬ Independent (Immersion.tangent c a r) (Immersion.tangent d a s)) :
      ¬ Injective (fderiv ℝ (doublePointParams c d) ((r, s), a.2)) := by
  unfold Independent at n; push Not at n
  obtain ⟨i, j, h, e⟩ := n
  let p := ((r, s), a.2); let σ := line r i; let τ := line s j
  let F := fun u => c.parametrize (σ u); let G := fun u => d.parametrize (τ u); let f (u : ℝ) := ((σ u, τ u), a.2)
  have x : σ 0 = r := line_zero ..; have y : τ 0 = s := line_zero ..
  have P : f 0 = p := Prod.ext (Prod.ext x y) rfl
  have w : (doublePointParams c d ∘ f) 0 = a := (congrArg (doublePointParams c d) P).trans b
  let σ' := i • Immersion.tangent c a r; let τ' := j • Immersion.tangent d a s
  have sF : HasDerivAt (shearedProjection a ∘ F) σ' 0 :=
    (tangent_der c a m).scomp_of_eq _ (line_der r i) x.symm
  have sG : HasDerivAt (shearedProjection a ∘ G) τ' 0 :=
    (tangent_der d a t).scomp_of_eq _ (line_der s j) y.symm
  have dF : DifferentiableAt ℝ F 0 :=
    ((c.hasDerivAt_parametrize m).scomp_of_eq _ (line_der r i) x.symm).differentiableAt
  have dG : DifferentiableAt ℝ G 0 :=
    ((d.hasDerivAt_parametrize t).scomp_of_eq _ (line_der s j) y.symm).differentiableAt
  let ell := ((i, j), (0 : ℂ)); let k' := fderiv ℝ (doublePointParams c d) p
  let R := k' ell; let l := fun z => (F z).2-(G z).2
  have dl : HasDerivAt l (deriv l 0) 0 := ((dF.snd).sub dG.snd).hasDerivAt
  have pR : HasDerivAt (doublePointParams c d ∘ f) R 0 := by
    unfold R k'; rw [← P]; refine (?_ : DifferentiableAt ℝ (doublePointParams c d) (f 0)).hasFDerivAt.comp_hasDerivAt 0 (((line_der r i).prodMk (line_der s j)).prodMk (hasDerivAt_const 0 a.2))
    rw [P]; exact (doublePointParams_d c d (p := p) m t k).differentiableAt (by simp)
  have a' : HasDerivAt (Prod.fst ∘ (doublePointParams c d ∘ f)) R.1 0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 pR; have b' : R.2 = 0 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 pR).unique (hasDerivAt_const 0 a.2)
  let φ := (fun _ : ℝ => a.1)-(Prod.fst ∘ (doublePointParams c d ∘ f))
  have L := dl.smul ((hasDerivAt_const 0 a.1).sub a')
  have K : l 0 ≠ 0 := sub_ne_zero.mpr (by change (c.parametrize (σ _)).2 ≠ (d.parametrize (τ _)).2; rw [x, y]; exact k)
  have f0 : φ 0 = 0 := sub_eq_zero.mpr (congrArg Prod.fst w.symm)
  change HasDerivAt (l • φ) (l 0 • (0-R.1) + deriv l 0 • φ 0) _ at L
  have yz : (shearedProjection a ∘ F)-(shearedProjection a ∘ G)=ᶠ[𝓝 0] l • φ := by filter_upwards [dl.continuousAt.eventually (isOpen_ne.mem_nhds K)] with i E; exact factor a (F i) (G i) (sub_ne_zero.mp E)
  have z := (sF.sub sG).unique (L.congr_of_eventuallyEq yz) -- t deriving equality.
  rw [f0, smul_zero, add_zero, zero_sub, show σ' = τ' from h, sub_self] at z
  have U : R = 0 := Prod.ext (neg_eq_zero.mp ((smul_eq_zero.mp z.symm).resolve_left K)) b'
  intro g; have j := g (U.trans (map_zero k').symm)
  exact e (congrArg (fun p : PairParams => p.1.1) j) (congrArg (fun p : PairParams => p.1.2) j)

set_option maxHeartbeats 500000 in
lemma ae_transverse :
    ∀ᵐ (a : ShearParams) ∂μ₀, ∀ r ∈ c.ParameterDomain, ∀ s ∈ d.ParameterDomain, c.parametrize r ≠
      d.parametrize s → shearedProjection a (c.parametrize r) = shearedProjection a
      (d.parametrize s) → Independent (Immersion.tangent c a r) (Immersion.tangent d a s) := by
  let S : Set PairParams := {p | p.1.1∈ c.ParameterDomain ∧ p.1.2∈d.ParameterDomain ∧ (c.parametrize p.1.1).2≠ (d.parametrize p.1.2).2 ∧ ¬Injective (fderiv ℝ (doublePointParams c d) p)}
  rw [ae_iff]; apply measure_mono_null _ (null_critical_values (F := doublePointParams c d) (A := S) (by simp [PairParams]) (fun x t => (doublePointParams_d c d t.1 t.2.1 t.2.2.1).differentiableAt (by simp)) (fun _ h => h.2.2.2))
  rintro a (j : ¬∀ r ∈ c.ParameterDomain, _); push Not at j
  obtain ⟨r, m, s, t, p, v, k⟩ := j; let z := z_ne_of_coincidence a (c.parametrize r) (d.parametrize s) p v
  have e : doublePointParams c d ((r, s), a.2) = a := Prod.ext (eq_linearCoeff z v) rfl
  exact ⟨_, ⟨m, t, z, critical_of_dependent c d m t z e k⟩, e⟩

end MultiplePoints

end

end OAI.Geometry.Skein.Khovanov.RegularProjection

namespace OAI.Geometry.Skein.Khovanov.RegularProjection

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open MeasureTheory
variable {D : FramedCurve} (c d f : OrientedStrandChart D) {r s t : ℝ}
local notation "μ₀" => (Measure.addHaar (G:=ShearParams))

namespace MultiplePoints

private def quadraticCoeff (x y z : DiagramSpace) :=
  (y.2-z.2)⁻¹ • (negativeSlope x y-negativeSlope x z)

private lemma quadraticCoeff_h {x y z : DiagramSpace} {a : ShearParams} (u : y.2 ≠ z.2)
    (v : linearCoeff x y a.2 = linearCoeff x z a.2) :
    quadraticCoeff x y z = a.2 := by
  unfold linearCoeff at v; unfold quadraticCoeff
  have e : negativeSlope x y-negativeSlope x z = (y.2-z.2) • a.2 := by
    simp only [sub_smul, add_smul] at *; grind
  rw [e, inv_smul_smul₀ (sub_ne_zero.mpr u)]

private lemma triplePointParams_smooth (X Y Z : DiagramSpace) (j : X.2 ≠ Y.2) (k : X.2 ≠ Z.2)
    (l : Y.2 ≠ Z.2) :
    ContDiffAt ℝ ∞
    (fun p : DiagramSpace × DiagramSpace × DiagramSpace => quadraticCoeff p.1 p.2.1 p.2.2)
      (X, Y, Z) := by
  unfold quadraticCoeff
  have p : ContDiff ℝ ∞ (fun p : DiagramSpace × DiagramSpace×DiagramSpace=> p.2.1.2 - p.2.2.2) := by fun_prop
  exact ((p.contDiffAt (x := (X, Y, Z))).inv (sub_ne_zero.mpr l)).smul
    (((negativeSlope_smooth X Y j).comp (X, Y, Z) (contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt))).sub
      ((negativeSlope_smooth X Z k).comp (X, Y, Z) (contDiffAt_fst.prodMk ((contDiff_snd.comp contDiff_snd).contDiffAt))))

def DistinctTriple (x y z : DiagramSpace) := x ≠ y ∧ x ≠ z ∧ y ≠ z

def NoTriple (p : DiagramSpace→ℂ) (x y z : DiagramSpace) :=
  DistinctTriple x y z → p x = p y → p x = p z → False

lemma ae_noTriple :
    ∀ᵐ (a : ShearParams) ∂μ₀, ∀ r ∈ c.ParameterDomain, ∀ s ∈ d.ParameterDomain, ∀ t ∈
      f.ParameterDomain,
    NoTriple (shearedProjection a) (c.parametrize r) (d.parametrize s) (f.parametrize t) := by
  let S : Set (ℝ × ℝ×ℝ) := {p | p.1∈c.ParameterDomain ∧ p.2.1∈ d.ParameterDomain ∧ p.2.2∈f.ParameterDomain ∧ (c.parametrize p.1).2 ≠ (d.parametrize p.2.1).2 ∧
    (c.parametrize p.1).2 ≠ (f.parametrize p.2.2).2 ∧ (d.parametrize p.2.1).2 ≠ (f.parametrize p.2.2).2}
  let F (p : ℝ × ℝ × ℝ) := (c.parametrize p.1, d.parametrize p.2.1, f.parametrize p.2.2); let G : DiagramSpace × DiagramSpace × DiagramSpace→ℂ := fun p => quadraticCoeff p.1 p.2.1 p.2.2; let H (p : ℝ × ℝ × ℝ) := (linearCoeff (F p).1 (F p).2.1 (G (F p)), G (F p))
  have θ (x : ℝ × ℝ × ℝ) (e : x ∈ S) : ContDiffAt ℝ ∞ H x := by
    have a :=
      ((c.parametrize_td e.1).comp x contDiffAt_fst).prodMk
        (((d.parametrize_td e.2.1).comp x (contDiff_fst.comp contDiff_snd).contDiffAt).prodMk
      ((f.parametrize_td e.2.2.1).comp x (contDiff_snd.comp contDiff_snd).contDiffAt))
    have t : ContDiffAt ℝ ∞ (G ∘ F) x :=
      (triplePointParams_smooth (F x).1 (F x).2.1 (F x).2.2 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2).comp
        x a
    exact (((linearCoeff_d (b := G (F x)) (F x).1 (F x).2.1 e.2.2.2.1).comp x
          (((contDiffAt_fst.comp x a).prodMk (contDiffAt_fst.comp x
            (contDiffAt_snd.comp x a))).prodMk t)).prodMk t)
  rw [ae_iff]; apply measure_mono_null _ (null_image_of_dim_three (F := H) (A := S) (by simp) (fun x t => (θ x t).differentiableAt (by simp)))
  rintro A (h : ¬∀ r ∈ _, ∀ s ∈ _, ∀ t ∈ _, NoTriple (shearedProjection A) _ _ _); unfold NoTriple at h; push Not at h; obtain ⟨r, m, s, n, t, p, b, i, j, _⟩ := h
  have k := z_ne_of_coincidence A (c.parametrize r) (d.parametrize s) b.1 i; have v := z_ne_of_coincidence A (c.parametrize r) (f.parametrize t) b.2.1 j
  have l := z_ne_of_coincidence A (d.parametrize s) (f.parametrize t) b.2.2 (i.symm.trans j)
  have B : G (F (r, s, t)) = A.2 :=
    quadraticCoeff_h (x := c.parametrize r) (a := A) l ((eq_linearCoeff k i).trans
        (eq_linearCoeff v j).symm)
  use (r, s, t), show (r, s, t) ∈ S from ⟨m, n, p, k, v, l⟩; exact Prod.ext ((congrArg (linearCoeff (F (r, s, t)).1 (F (r, s, t)).2.1) B).trans (eq_linearCoeff k i)) B

end MultiplePoints

lemma independent_smul {x y : ℂ} (i j : ℝ) (u : i ≠ 0) (v : j ≠ 0) (e : Independent x y) :
    Independent (i • x) (j • y) := by
  intro p q t; simp only [smul_smul] at t; specialize e _ _ t; exact ⟨(mul_eq_zero.mp e.1).resolve_right u, (mul_eq_zero.mp e.2).resolve_right v⟩

open Immersion

structure IsRegular (F : DiagramSpace→ℂ) (D : FramedCurve) : Prop where
  immersed {x : DiagramSpace} : x ∈ D.support → ∀ w : DiagramSpace, w ≠ 0 → D.frame x w = 0 → fderiv ℝ F x w ≠ 0
  transverse {x y : DiagramSpace} : x ∈ D.support → y ∈ D.support → x ≠ y→ F x = F y→
    ∀ v w : DiagramSpace, v ≠ 0 → w ≠ 0→ D.frame x v = 0→ D.frame y w = 0→ Independent (fderiv ℝ F x v) (fderiv ℝ F y w)
  noTriple {x y w : DiagramSpace} : x ∈ D.support→ y ∈ D.support→ w ∈ D.support→ MultiplePoints.NoTriple F x y w

lemma ae_regular (j : IsCompact D.support) :
    ∀ᵐ (A : ShearParams) ∂μ₀, IsRegular (shearedProjection A) D := by
  obtain ⟨t, h⟩ :=
    j.elim_finite_subcover (fun c : OrientedStrandChart D => c.chart.source)
      (fun c => c.chart.open_source)
    (fun x p => mem_iUnion.mpr (OrientedStrandChart.exists_chart p))
  have k {x} (p : x∈D.support) : ∃ d∈t,x ∈ d.chart.source := by obtain ⟨d,m,k⟩ := mem_iUnion₂.mp (h p); exact ⟨d,m,k⟩
  have m : ∀ᵐ A : ShearParams ∂μ₀, ∀ c ∈ t, ∀ r ∈ c.ParameterDomain, Immersion.tangent c A r ≠ 0 :=
    t.eventually_all.mpr fun c _ => ae_tangent_ne_zero c
  have a :
      ∀ᵐ A : ShearParams ∂μ₀, ∀ c ∈ t, ∀ d ∈ t, ∀ r ∈ c.ParameterDomain, ∀ u ∈ d.ParameterDomain,
        c.parametrize r ≠ d.parametrize u→ shearedProjection A (c.parametrize r) =
        shearedProjection A (d.parametrize u) → Independent (Immersion.tangent c A r)
        (Immersion.tangent d A u) :=
    t.eventually_all.mpr fun c _ => t.eventually_all.mpr fun d _ => MultiplePoints.ae_transverse c d
  have b :
      ∀ᵐ A : ShearParams ∂μ₀, ∀ c ∈ t, ∀ d ∈ t, ∀ e ∈ t, ∀ r ∈ c.ParameterDomain,
        ∀ s ∈ d.ParameterDomain, ∀ w ∈ e.ParameterDomain, MultiplePoints.NoTriple
        (shearedProjection A) (c.parametrize r) (d.parametrize s) (e.parametrize w) :=
    t.eventually_all.mpr fun c _ => t.eventually_all.mpr fun d _ => t.eventually_all.mpr fun f _ => MultiplePoints.ae_noTriple c d f
  filter_upwards [m, a, b] with A m b d
  constructor <;> intro x y
  · intro w i z; obtain ⟨c, v, C⟩ := k y; obtain ⟨s, rfl⟩ := (c.ker_frame_eq_tangent C y).1 z
    specialize m c v _ (c.parameter_mem C y); rw [Immersion.tangent, c.parametrize_parameter C y] at m
    rw [map_smul]; exact smul_ne_zero (smul_ne_zero_iff.mp i).1 m
  · intro i j e t u v m n p q
    obtain ⟨f, r, F⟩ := k i; obtain ⟨g, h, G⟩ := k j
    specialize b f r g h _ (f.parameter_mem F i) _ (g.parameter_mem G j); rw [Immersion.tangent, Immersion.tangent, f.parametrize_parameter F i, g.parametrize_parameter G j] at b
    obtain ⟨u, rfl⟩ := (f.ker_frame_eq_tangent F i).1 p; obtain ⟨v, rfl⟩ := (g.ker_frame_eq_tangent G j).1 q
    rw [map_smul, map_smul]; exact independent_smul _ _ (smul_ne_zero_iff.mp m).1 (smul_ne_zero_iff.mp n).1 (b e t)
  intro z i j v
  obtain ⟨a, g, p⟩ := k i; obtain ⟨c, f, q⟩ := k j; obtain ⟨e, h, s⟩ := k v
  specialize d a g c f e h _ (a.parameter_mem p i) _ (c.parameter_mem q j) _ (e.parameter_mem s v); rwa [a.parametrize_parameter p i, c.parametrize_parameter q j, e.parametrize_parameter s v] at d

lemma IsRegular.alter {F G : DiagramSpace → ℂ} (c : IsRegular F D) (d : LinkChart.CoordinateChange)
    (u : G ∘ d = F)
    (s : Differentiable ℝ G) : IsRegular G (D.pushforward d.toPartialDiffeomorph) := by
  have v (x : DiagramSpace) :
      (fderiv ℝ G (d x)).comp (d.toPartialDiffeomorph.tangent x) = fderiv ℝ F x := by
    rw [Manifold.PartialDiffeomorph.tangent, mfderiv_eq_fderiv, ← u]; exact (fderiv_comp x (s (d x)) (contMDiff_iff_contDiff.mp d.contMDiff |>.differentiable (by simp) x)).symm
  let g (x : DiagramSpace) := d.toPartialDiffeomorph.tangentIso (x := x) (by trivial)
  have k (x z : DiagramSpace) (p : (D.pushforward d.toPartialDiffeomorph).frame (d x) (g x z) = 0) :
      D.frame x z = 0 :=
    (D.pushforward_frame_apply d.toPartialDiffeomorph (x := x) trivial z).symm.trans p
  have a (x z : DiagramSpace) : fderiv ℝ G (d x) (g x z) = fderiv ℝ F x z :=
    DFunLike.congr_fun (v x) z
  have j (x : DiagramSpace) (p : d x ∈ (D.pushforward d.toPartialDiffeomorph).support) :
      x ∈ D.support :=
    (D.mem_pushforward_apply d.toPartialDiffeomorph (x := x) trivial).1 p
  constructor
  · intro x h t m P; obtain ⟨x, rfl⟩ := d.surjective x; obtain ⟨t, rfl⟩ := (g x).surjective t
    change fderiv ℝ G (d x) (g x t) ≠ 0; rw [a]; exact c.immersed (j x h) t ((g x).map_ne_zero_iff.1 m) (k x t P)
  · intro x y h r i m l n P Q t s; obtain ⟨x, rfl⟩ := d.surjective x; obtain ⟨y, rfl⟩ := d.surjective y
    obtain ⟨l, rfl⟩ := (g x).surjective l; obtain ⟨n, rfl⟩ := (g y).surjective n
    change Independent (fderiv ℝ G (d x) (g x l)) (fderiv ℝ G (d y) (g y n)); rw [a, a]
    exact c.transverse (j x h) (j y r) (fun e => i (congrArg d e)) (u ▸ m) l n
      ((g x).map_ne_zero_iff.1 P) ((g y).map_ne_zero_iff.1 Q) (k x l t) (k y n s)
  intro x y z p r s h e f; obtain ⟨x, rfl⟩ := d.surjective x; obtain ⟨y, rfl⟩ := d.surjective y; obtain ⟨z, rfl⟩ := d.surjective z
  exact c.noTriple (j x p) (j y r) (j z s) ⟨fun m => h.1 (congrArg d m),
      fun m => h.2.1 (congrArg d m), fun m => h.2.2 (congrArg d m)⟩ (u ▸ e) (u ▸ f)

abbrev RegularXY (D : FramedCurve) := IsRegular XY D

theorem exists_regular_chart {K : FramedLink} :
    ∃ c : LinkChart K, c.Positive ∧ RegularXY c.drawing := by
  obtain ⟨c⟩ := LinkChart.exists_chart K; obtain ⟨a, h⟩ := (ae_regular c.drawing_compact).exists
  let d := c.changeCoordinates (shear a)
  have i : RegularXY d.drawing := by rw [show d=c.changeCoordinates _ from rfl,c.changeCoordinates_wire]; exact h.alter _ rfl XY.differentiable
  by_cases g : d.Positive; exact ⟨_, g, i⟩
  exact ⟨_, d.back_iff.mpr g, by rw [LinkChart.reversed, d.changeCoordinates_wire]; exact i.alter _ rfl XY.differentiable⟩

end

end OAI.Geometry.Skein.Khovanov.RegularProjection

namespace OAI.Geometry.Skein.Khovanov.DoublePoints

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open MeasureTheory RegularProjection
variable {D : FramedCurve} (Q : IsCompact D.support) (q : RegularXY D) (c d : OrientedStrandChart D)
  {x y : DiagramSpace}

def projectedTangent (x) := XY (c.positiveTangent x)

def projectedCurve (t) := XY (c.parametrize t)

variable {t r : ℝ}

lemma hasDerivAt_projectedCurve (p : t ∈ c.ParameterDomain) :
    HasDerivAt (projectedCurve c) (projectedTangent c (c.parametrize t)) t :=
  XY.hasFDerivAt.comp_hasDerivAt _ (c.hasDerivAt_parametrize p)

include q in
lemma projectedTangent_ne_zero (p : x ∈ c.chart.source) (g : x ∈ D.support) :
    projectedTangent c x ≠ 0 := by
  have h := q.immersed g _ (c.positiveTangent_ne p) (c.positiveTangent_norm p g); rwa [ContinuousLinearMap.fderiv] at h

abbrev SameProjection (x y : DiagramSpace) := x ∈ D.support ∧ y ∈ D.support ∧ XY x = XY y

abbrev DoublePoint (x y : DiagramSpace) := SameProjection x y (D := D) ∧ x ≠ y

lemma doublePoint_symm (h : DoublePoint x y (D := D)) : DoublePoint y x (D := D) :=
  ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, Ne.symm h.2⟩
include q
lemma transverse_at_doublePoint (h : DoublePoint x y (D := D)) (e : x ∈ c.chart.source)
    (f : y ∈ d.chart.source) :
    Independent (projectedTangent c x) (projectedTangent d y) := by
  have m :=
    q.transverse h.1.1 h.1.2.1 h.2 h.1.2.2 _ _ (c.positiveTangent_ne e) (d.positiveTangent_ne f)
      (c.positiveTangent_norm e h.1.1) (d.positiveTangent_norm f h.1.2.1)
  rwa [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at m
omit q

lemma trans_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (v : Module.finrank ℝ E = Module.finrank ℝ F) {G : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y) {u : E →L[ℝ] F} (i : HasFDerivAt G u x)
    (b : ∀ x : E, u x = 0→ x = 0) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G x :=
  let T :=
    (show u.toLinearMap.ker=⊥ from le_antisymm (fun x p => (Submodule.mem_bot ℝ).mpr (b x p))
        bot_le)
  let f := ContinuousLinearEquiv.ofBijective u T (LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank v).1 (LinearMap.ker_eq_bot.mp T)))
  Manifold.isLocalDiffeomorphAt_of_invertible_fderiv h (show _ from ⟨f, i.fderiv.symm⟩)

lemma plane_smooth (h : t ∈ c.ParameterDomain) : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ (projectedCurve c) y :=
  (c.domain_open.eventually_mem h).mono fun y p => XY.contDiff.contDiffAt.comp y
    (c.parametrize_td p)

lemma localDiffeomorphAt_of_deriv_ne_zero (h : t ∈ c.ParameterDomain) (l : ℂ →L[ℝ] ℝ)
    (i : l (projectedTangent c (c.parametrize t)) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (l ∘ projectedCurve c) t := by
  have F := l.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_projectedCurve c h)
  exact trans_near rfl ((plane_smooth c h).mono fun x y => l.contDiff.contDiffAt.comp x y) F
    (fun r v => (smul_eq_zero.mp v).resolve_right i)
include q
lemma locally_injOn (p : x ∈ D.support) :
    ∃ V : Set DiagramSpace, V ∈𝓝 x ∧ InjOn XY (V∩D.support) := by
  obtain ⟨c, k⟩ := OrientedStrandChart.exists_chart p
  let t := c.parameter x
  have T : t ∈ c.ParameterDomain := c.parameter_mem k p
  let u := projectedTangent c (c.parametrize t)
  have i := projectedTangent_ne_zero q c (c.parametrize_mem_source T) (c.parametrize_mem_support T)
  obtain ⟨L, l⟩ : ∃ L : ℂ →L[ℝ] ℝ, L u ≠ 0 := by
    by_contra! m; exact i (Complex.ext (m Complex.reCLM) (m Complex.imCLM))
  obtain ⟨P, j, F⟩ := localDiffeomorphAt_of_deriv_ne_zero c T L l
  have v (y : DiagramSpace) (h : y∈ D.support) (j : y∈c.chart.source) : XY y=projectedCurve c (c.parameter y) := by rw [projectedCurve,c.parametrize_parameter j h]
  refine ⟨(c.chart.source∩ c.parameter ⁻¹' P.source), inter_mem (c.chart.open_source.mem_nhds k)
    ((c.parameter_td k).continuousAt (P.open_source.mem_nhds j)), fun a i b j t => ?_⟩
  have l : c.parameter a = c.parameter b :=
    P.injOn_source i.1.2 j.1.2 ((F i.1.2).symm.trans
        ((congrArg L ((v a i.2 i.1.1).symm.trans (t.trans (v b j.2 j.1.1)))).trans (F j.1.2)))
  exact (c.parametrize_parameter i.1.1 i.2).symm.trans ((congrArg c.parametrize l).trans
      (c.parametrize_parameter j.1.1 j.2))

lemma isolated (h : DoublePoint x y (D := D)) :
    ∀ᶠ k : DiagramSpace×DiagramSpace in 𝓝 (x, y), SameProjection k.1 k.2 (D := D) → k = (x, y) := by
  obtain ⟨a, k⟩ := OrientedStrandChart.exists_chart h.1.1; obtain ⟨b, l⟩ := OrientedStrandChart.exists_chart h.1.2.1
  let p := a.parameter x; let r := b.parameter y
  have v := a.parameter_mem k h.1.1; have d := b.parameter_mem l h.1.2.1
  let F (x : ℝ ×ℝ) := projectedCurve a x.1-projectedCurve b x.2
  have H : ∀ᶠ z in 𝓝 (p, r), ContDiffAt ℝ ∞ F z := by
    filter_upwards [(continuous_fst.continuousAt (x := (p, r))).eventually (plane_smooth a v),
        (continuous_snd.continuousAt (x := (p, r))).eventually (plane_smooth b d)] with w i j
    exact (i.comp w contDiffAt_fst).sub (j.comp w contDiffAt_snd)
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let k₁ := ContinuousLinearMap.toSpanSingleton ℝ (projectedTangent a (a.parametrize p)); let k₂ := ContinuousLinearMap.toSpanSingleton ℝ (projectedTangent b (b.parametrize r))
  have H₁ : HasFDerivAt (projectedCurve a ∘ π₁) (k₁.comp π₁) (p, r) :=
    HasFDerivAt.comp (f := (π₁ : _→_)) _ (hasDerivAt_projectedCurve a v |>.hasFDerivAt)
      π₁.hasFDerivAt
  have H₂ : HasFDerivAt (projectedCurve b ∘ π₂) (k₂.comp π₂) (p, r) :=
    HasFDerivAt.comp (f := (π₂ : _→_)) _ (hasDerivAt_projectedCurve b d |>.hasFDerivAt)
      π₂.hasFDerivAt
  have t : HasFDerivAt F (k₁.comp π₁-k₂.comp π₂) (p, r) := H₁.sub H₂
  have Ut : ∀ w, (k₁.comp π₁-k₂.comp π₂) w = 0→ w = 0 := by
    rintro ⟨s, z⟩ u
    change s • projectedTangent a (a.parametrize (a.parameter x))-z • projectedTangent b
      (b.parametrize (b.parameter y)) = 0 at u
    rw [a.parametrize_parameter k h.1.1, b.parametrize_parameter l h.1.2.1] at u
    have a0 := sub_eq_zero.mp u
    exact Prod.ext ((transverse_at_doublePoint q a b h k l) _ _ a0).1
      ((transverse_at_doublePoint q a b h k l) _ _ a0).2
  obtain ⟨P, i, e⟩ := trans_near (E := ℝ ×ℝ) (F := ℂ) (by simp) H t Ut
  · have θ :
        ContinuousAt (fun z : DiagramSpace × DiagramSpace => (a.parameter z.1, b.parameter z.2))
          (x, y) :=
      (a.parameter_td k).continuousAt.prodMap (b.parameter_td l).continuousAt
    have L (x y) (h : SameProjection x y (D := D)) (k : x ∈ a.chart.source) (l : y ∈ b.chart.source)
        (p : (a.parameter x, b.parameter y) ∈ P.source) :
        P (a.parameter x, b.parameter y) = 0 :=
      (e p).symm.trans (sub_eq_zero.mpr (by
      change XY (a.parametrize (a.parameter x)) = XY (b.parametrize (b.parameter y)); rw [a.parametrize_parameter k h.1, b.parametrize_parameter l h.2.1]; exact h.2.2))
    filter_upwards [θ.eventually (P.open_source.eventually_mem i),
        continuous_fst.continuousAt.eventually (a.chart.open_source.eventually_mem k),
        continuous_snd.continuousAt.eventually (b.chart.open_source.eventually_mem l)] with z t u v
    intro j; have a1 := P.injOn_source t i ((L _ _ j u v t).trans (L _ _ h.1 k l i).symm)
    rw [← a.parametrize_parameter k h.1.1, ← b.parametrize_parameter l h.1.2.1]; apply Prod.ext; exacts [(a.parametrize_parameter u j.1).symm.trans (congrArg a.parametrize (Prod.mk.inj a1).1), (b.parametrize_parameter v j.2.1).symm.trans (congrArg b.parametrize (Prod.mk.inj a1).2)]

abbrev pairs (D : FramedCurve) := {p : DiagramSpace×DiagramSpace| DoublePoint p.1 p.2 (D:=D)}

include Q q in
lemma compact : IsCompact (pairs D) := by
  refine (Q.prod Q).of_isClosed_subset (closure_eq_iff_isClosed.mp (le_antisymm ?_ subset_closure))
    (fun x h => ⟨h.1.1, h.1.2.1⟩)
  rintro ⟨p, s⟩ m; let e := closure_minimal (t := D.support ×ˢ D.support) (fun x (h : x ∈ pairs D) => ⟨h.1.1, h.1.2.1⟩) (Q.prod Q).isClosed m
  have r : XY p=XY s := closure_minimal (t:={x : DiagramSpace × DiagramSpace| XY x.1=XY x.2}) (fun x (h : x∈ pairs D)=> h.1.2.2)
    (isClosed_eq (XY.continuous.comp continuous_fst) (XY.continuous.comp continuous_snd)) m
  refine ⟨⟨e.1, e.2, r⟩, ?_⟩; change p ≠ s; rintro rfl; obtain ⟨V, k, n⟩ := locally_injOn q e.1
  obtain ⟨x, ⟨h, w⟩, d⟩ := mem_closure_iff_nhds.mp m (V ×ˢ V) (prod_mem_nhds k k)
  exact d.2 (n ⟨h, d.1.1⟩ ⟨w, d.1.2.1⟩ d.1.2.2)

include Q q in
lemma finite : (pairs D).Finite := by
  have := isCompact_iff_compactSpace.mp (compact Q q)
  have : DiscreteTopology (pairs D) := discreteTopology_subtype_iff'.mpr (fun x p => by
    let u (z : DiagramSpace×DiagramSpace) := SameProjection z.1 z.2 (D := D) → z = x
    obtain ⟨U,H,W,G⟩ := mem_nhds_iff.mp (show {z| u z}∈𝓝 x from isolated q p)
    exact ⟨U, W, Set.Subset.antisymm (fun x (s : _ ∈ _ ∩ pairs D) => H s.1 s.2.1) (Set.singleton_subset_iff.mpr ⟨G, p⟩)⟩)
  exact finite_coe_iff.mp finite_of_compact_of_discrete

omit q
-- Oriented crossing count.

def det (x y : ℂ) := x.re*y.im-y.re*x.im

lemma det_ne_zero {x y : ℂ} (j : Independent x y) : det x y ≠ 0 := by
  unfold det; intro m; have s := sub_eq_zero.mp m
  have p : y.re • x = x.re • y := Complex.ext (by simp [mul_comm]) (by simpa using s.symm)
  have t : y.im • x = x.im • y := Complex.ext (by simp only [Complex.smul_re, smul_eq_mul]; linarith) (by simp [mul_comm])
  have k : x = 0 := Complex.ext ((j _ _ p).2) ((j _ _ t).2)
  exact one_ne_zero ((j 1 0 (by simp [k])).1)

open Classical in
def positiveTangent (D : FramedCurve) (x : DiagramSpace) : DiagramSpace :=
  if h : x ∈ D.support then (OrientedStrandChart.exists_chart h).choose.positiveTangent x else 0

lemma positiveTangent_proportional (i : x ∈ D.support) (p : x ∈ c.chart.source) :
    ∃ s : ℝ, s > 0 ∧ positiveTangent D x = s • c.positiveTangent x := by
  classical dsimp only [positiveTangent]; rw [dite_eq_left i]; exact (OrientedStrandChart.exists_chart i).choose.tangents_pos_proportional c (OrientedStrandChart.exists_chart i).choose_spec p i

include q
lemma tangent_det_ne_zero (h : DoublePoint x y (D := D)) :
    det (XY (positiveTangent D x)) (XY (positiveTangent D y)) ≠ 0 := by
  obtain ⟨a, k⟩ := OrientedStrandChart.exists_chart h.1.1; obtain ⟨b, l⟩ := OrientedStrandChart.exists_chart h.1.2.1
  obtain ⟨p, P, i⟩ := positiveTangent_proportional a h.1.1 k; obtain ⟨d, D, j⟩ := positiveTangent_proportional b h.1.2.1 l; rw [i, j, map_smul, map_smul]; apply det_ne_zero; exact independent_smul p d P.ne' D.ne' (transverse_at_doublePoint q a b h k l)

end

end OAI.Geometry.Skein.Khovanov.DoublePoints
