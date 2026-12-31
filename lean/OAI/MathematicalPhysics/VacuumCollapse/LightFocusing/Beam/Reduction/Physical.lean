module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Res
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeFinish

/-!
# Local Palatini geometry

* Solving for the spin connection.
* Bianchi identities for the residuals T, H (used for subsidiary evolution).
* Recovering Einstein from H.
* Equivalence at the initial hypersurface: spatial constraints, reading off
  ADM data from spatial leg/spin components, determining spatial spin.
* `Certified` expresses spatial admissibility (and localization of the
  data change) for the packed seeds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily SmoothBranching.VRing

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.CEFE

/-! ## Pullback cancellations -/

section
open _root_.Matrix

variable {E : Type} [AddCommGroup E] [Module ℝ E] {P : Mat 4 4}

lemma pull₁_cancel (h : P.det ≠ 0) (x : Frm E) : pull₁ P (pull₁ P⁻¹ x) = x := by
  rw [← pull₁_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), pull₁_one]

lemma pull₁_cancel' (h : P.det ≠ 0) (x : Frm E) : pull₁ P⁻¹ (pull₁ P x) = x := by
  rw [← pull₁_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), pull₁_one]

lemma pull₁_inj (h : P.det ≠ 0) : Function.Injective (pull₁ (E := E) P) :=
  Function.LeftInverse.injective (pull₁_cancel' h)

lemma pull₂_cancel (h : P.det ≠ 0) (x : Two E) : pull₂ P (pull₂ P⁻¹ x) = x := by
  rw [← pull₂_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), pull₂_one]

lemma pull₂_cancel' (h : P.det ≠ 0) (x : Two E) : pull₂ P⁻¹ (pull₂ P x) = x := by
  rw [← pull₂_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), pull₂_one]

lemma pull₂_inj (h : P.det ≠ 0) : Function.Injective (pull₂ (E := E) P) :=
  Function.LeftInverse.injective (pull₂_cancel' h)

lemma pull₃_cancel (h : P.det ≠ 0) (x : Tri E) : pull₃ P (pull₃ P⁻¹ x) = x := by
  rw [← pull₃_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), pull₃_one]

lemma pull₃_cancel' (h : P.det ≠ 0) (x : Tri E) : pull₃ P⁻¹ (pull₃ P x) = x := by
  rw [← pull₃_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), pull₃_one]

lemma pull₃_inj (h : P.det ≠ 0) : Function.Injective (pull₃ (E := E) P) :=
  Function.LeftInverse.injective (pull₃_cancel' h)

end

/-! ## Solving the torsion equation -/

section

lemma act_bil : IsBilinearMap ℝ LorAlg.act := by poly_fam
lemma br_bil : IsBilinearMap ℝ LorAlg.br := by poly_fam

/-- Inverse of `w11 act · flatLegs`. -/
def untwistFlat (t : Two (V 4)) : Spin :=
  let l i j k := row4 (-t.get i j 0) (t.get i j 1) (t.get i j 2) (t.get i j 3) k
  let b i j k := (1/2 : ℝ) * (l i j k - l j k i + l k i j)
  fun i => (tail (b i 0), row3 (b i 2 3) (b i 3 1) (b i 1 2))

private lemma twist_flat (t) : w11 LorAlg.act (untwistFlat t) flatLegs = t := by vring

lemma untwist_flat (a) : untwistFlat (w11 LorAlg.act a flatLegs) = a := by vring

def untwist (m : Mat 4 4) (t : Two (V 4)) : Spin :=
  pull₁ m (untwistFlat (pull₂ m⁻¹ t))

lemma untwist_linear (m) : IsLinearMap ℝ (untwist m) := by poly_fam

private lemma twist_untwist {m : Mat 4 4} (hm : m.det ≠ 0) (t) :
    w11 LorAlg.act (untwist m t) (colegs m) = t := by
  have e : colegs m = pull₁ m flatLegs := by rw [flatLegs, ← colegs_mul, one_mul]
  rw [untwist, e, w11_pull _ act_bil, twist_flat, pull₂_cancel hm]

private lemma untwist_twist {m : Mat 4 4} (hm : m.det ≠ 0) (a) :
    untwist m (w11 LorAlg.act a (colegs m)) = a := by
  rw [untwist, ← w11_pull _ act_bil, pull₁_colegs_inv hm, untwist_flat, pull₁_cancel hm]

lemma tors_zero_iff {m : Mat 4 4} (hm : m.det ≠ 0) (a de) :
    tors m (a, de) = 0 ↔ a = untwist m (-de) := by
  change de + w11 LorAlg.act a (colegs m) = 0 ↔ _
  rw [add_comm, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    rw [← h, untwist_twist hm]
  · rintro rfl
    exact twist_untwist hm _

variable {m : V 4 → Mat 4 4} {z : V 4}

lemma torsion_zero (hm : (m z).det ≠ 0) :
    torsionAt m z (spinOf m z) = 0 :=
  Classical.epsilon_spec (p := fun a => torsionAt m z a = 0)
    ⟨_, (tors_zero_iff hm ..).mpr rfl⟩

lemma spin_eq (hm : (m z).det ≠ 0) :
    spinOf m z = untwist (m z) (-d₁ (parts (fun z => colegs (m z)) z)) :=
  (tors_zero_iff hm ..).mp (torsion_zero hm)

lemma torsion_unique (hm : (m z).det ≠ 0) {a} (ha : torsionAt m z a = 0) :
    spinOf m z = a := by
  rw [spin_eq hm]
  exact ((tors_zero_iff hm ..).mp ha).symm

lemma cd_untwist {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω}
    {x : S} {m : S → Mat 4 4} {t : S → Two (V 4)}
    (hm : ContDiffAt ℝ k m x) (hd : (m x).det ≠ 0)
    (ht : ContDiffAt ℝ k t x) :
    ContDiffAt ℝ k (fun x => untwist (m x) (t x)) x := by
  poly_fam <;> assumption

lemma cd_spinOf (hm : ContDiffAt ℝ ∞ m z) (hd : (m z).det ≠ 0) :
    ContDiffAt ℝ ∞ (spinOf m) z := by
  have he : ContDiffAt ℝ ∞ (fun z => colegs (m z)) z := by poly_fam; exact hm
  have ht : ContDiffAt ℝ ∞ (fun z => -d₁ (parts (fun z => colegs (m z)) z)) z := by
    poly_fam [parts]
    exact cd_parts (by simpa using he)
  refine (cd_untwist hm hd ht).congr_of_eventuallyEq ?_
  exact (hm.matrix_det.continuousAt.eventually_ne hd).mono fun _ => spin_eq

lemma cd_curvAt {a} (ha : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (curvAt a) z := by
  poly_fam [parts]
  · exact cd_parts (by simpa using ha)
  · exact ha

end

/-! ## Bianchi identities -/

section

def hAction (M : LorAlg) (v : HP) : HP :=
  (M.act v.1, M.act v.2)

def hProduct (v : V 4) (M : LorAlg) : HP :=
  (M.act v, M.dual.act v)

/-- First half of H (the torsion Bianchi identity). -/
def halfH (h : Tri HP) : Tri (V 4) := fun i => (h i).1

lemma hAction_bil : IsBilinearMap ℝ hAction := by poly_fam
lemma hProduct_bil : IsBilinearMap ℝ hProduct := by poly_fam

private lemma hWedge_eq (e r) : hWedge e r = w12 hProduct e r := by
  unfold hWedge w12 cyc hProduct
  congr 1
  funext i j k
  exact add_rotate ..

private lemma br_flip (m n) : LorAlg.br m n = -LorAlg.br n m := by vring

open SmoothBranching.CEFE.FormCalc

private lemma lsq (a i j) : (lSquare a).get i j = (a i).br (a j) :=
  get_two (fun _ _ => br_flip ..) ..

private lemma t_alg (a e) :
    w12 LorAlg.act a (w11 LorAlg.act a e) = w21 LorAlg.act (lSquare a) e := by
  have rep (x y : LorAlg) v : (x.br y).act v = x.act (y.act v) - y.act (x.act v) := by vring
  simp only [w12, w21, get_w11, (rgt act_bil _).map_sub, lsq, rep, cyc]
  exact tri_congr fun _ _ _ => by abel

private lemma r_alg (a) : w12 LorAlg.br a (lSquare a) = 0 := by
  have jac (x y z : LorAlg) : x.br (y.br z) + y.br (z.br x) + z.br (x.br y) = 0 := by vring
  simp only [w12, lsq, cyc, jac, tri_zero]

private lemma h_alg (a e r) :
    w13 hAction a (hWedge e r) =
      w22 hProduct (w11 LorAlg.act a e) r - w13 hProduct e (w12 LorAlg.br a r) := by
  have rep x v y : hAction x (hProduct v y) =
      hProduct (x.act v) y + hProduct v (x.br y) := by vring
  rw [hWedge_eq, faces112 _ _ hAction_bil hProduct_bil, faces22,
    faces112 _ _ hProduct_bil br_bil, faces_sub]
  simp only [rep, w11, face_two, (lft hProduct_bil _).map_sub]
  exact faces_congr fun _ => by abel

variable {z : V 4} {a : V 4 → Spin}

def cov₀ (a : V 4 → Spin) (v : V 4 → V 4) (z : V 4) : Leg :=
  parts v z + fun i => LorAlg.act (a z i) (v z)

def cov₁ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (op : LorAlg → E → E) (a : V 4 → Spin) (u : V 4 → Frm E) (z : V 4) : Two E :=
  d₁ (parts u z) + w11 op (a z) (u z)

def fieldH (a : V 4 → Spin) (e : V 4 → Leg) (z : V 4) :=
  hWedge (e z) (curvAt a z)

private lemma cov_sq_alg (a : Spin) (da : Two LorAlg) (v : V 4) (dv : Leg) :
    w11 (fun x M => LorAlg.act M x) dv a +
        map₂ (fun M => LorAlg.act M v) da +
        w11 LorAlg.act a (dv + fun i => LorAlg.act (a i) v) =
      map₂ (fun M => LorAlg.act M v) (da + lSquare a) := by vring

lemma cov_sq {v : V 4 → V 4} (ha : DifferentiableAt ℝ a z)
    (hv : ContDiffAt ℝ 2 v z) :
    cov₁ LorAlg.act a (cov₀ a v) z =
      map₂ (fun M => LorAlg.act M (v z)) (curvAt a z) := by
  let b x M := LorAlg.act M x
  have hb : IsBilinearMap ℝ b := by unfold b; poly_fam
  have da : HasD alt₁ a z (d₁ (parts a z)) := ⟨ha, rfl⟩
  have dv := HasD.parts₀ (hv.differentiableAt (by decide))
  have d := ((HasD.dd0 hv).add (dv.wedge01 da hb)).val
  change d₁ (parts (cov₀ a v) z) = _ at d
  rw [cov₁, d, zero_add, cov₀, curvAt]
  exact cov_sq_alg ..

private lemma d_curv (ha : ContDiffAt ℝ 2 a z) :
    HasD alt₂ (curvAt a) z (-w12 LorAlg.br (a z) (curvAt a z)) := by
  have da : HasD alt₁ a z (d₁ (parts a z)) := ⟨ha.differentiableAt (by decide), rfl⟩
  apply ((HasD.dd1 ha).add (da.square br_bil br_flip)).val_eq
  rw [curvAt, (bil12 br_bil).add_right, r_alg, add_zero, zero_add]

lemma bianchi_t {e} (ha : DifferentiableAt ℝ a z) (he : ContDiffAt ℝ 2 e z) :
    d₂ (parts (cov₁ LorAlg.act a e) z) +
        w12 LorAlg.act (a z) (cov₁ LorAlg.act a e z) = halfH (fieldH a e z) := by
  have da : HasD alt₁ a z (d₁ (parts a z)) := ⟨ha, rfl⟩
  have de : HasD alt₁ e z (d₁ (parts e z)) := ⟨he.differentiableAt (by decide), rfl⟩
  have d := ((HasD.dd1 he).add (da.wedge11 de act_bil)).val
  change d₂ (parts (cov₁ LorAlg.act a e) z) = _ at d
  rw [d, zero_add, cov₁, (bil12 act_bil).add_right, t_alg, ← add_assoc, sub_add_cancel]
  have b : IsBilinearMap ℝ (w21 LorAlg.act) := by poly_fam
  rw [← b.add_left]
  funext i
  fin_cases i <;> rfl

lemma bianchi_h {e} (ha : ContDiffAt ℝ 2 a z) (he : DifferentiableAt ℝ e z) :
    d₃ (parts (fieldH a e) z) + w13 hAction (a z) (fieldH a e z) =
      w22 hProduct (cov₁ LorAlg.act a e z) (curvAt a z) := by
  have de : HasD alt₁ e z (d₁ (parts e z)) := ⟨he, rfl⟩
  have d := de.wedge12 (d_curv ha) hProduct_bil
  simp only [← hWedge_eq] at d
  have ed : d₃ (parts (fieldH a e) z) = _ := d.val
  rw [ed, fieldH, h_alg, cov₁, (bil22 hProduct_bil).add_left,
    (rgt (bil13 hProduct_bil) _).map_neg, sub_neg_eq_add]
  abel

private lemma lSquare_add (a b) :
    lSquare (a + b) = lSquare a + w11 LorAlg.br a b + lSquare b := by vring

private lemma d₁_parts_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : V 4 → Frm E} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁ (parts (fun x => u x + v x) z) = d₁ (parts u z) + d₁ (parts v z) := by
  exact (HasD.add (alt := alt₁) ⟨hu, rfl⟩ ⟨hv, rfl⟩).val

lemma curv_add {b} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    curvAt (fun x => a x + b x) z =
      curvAt a z + cov₁ LorAlg.br a b z + lSquare (b z) := by
  rw [curvAt, d₁_parts_add ha hb, lSquare_add, curvAt, cov₁]
  abel

lemma torsion_add {e f} (he : DifferentiableAt ℝ e z) (hf : DifferentiableAt ℝ f z)
    (b : V 4 → Spin) :
    cov₁ LorAlg.act (fun x => a x + b x) (fun x => e x + f x) z =
      cov₁ LorAlg.act a e z + cov₁ LorAlg.act a f z +
        w11 LorAlg.act (b z) (e z + f z) := by
  unfold cov₁
  rw [d₁_parts_add he hf, (bil11 act_bil).add_left, (bil11 act_bil).add_right]
  abel

end

/-!
## Identifying the Einstein slot

Embed the torsion-free coframe/connection and its curvature in a CEFE
system with constant scale, then use existing Cartan results. No
trace assumption on the matter.
-/

def coMetric (m : V 4 → Mat 4 4) (z : V 4) := pull (eta 4) (m z)

namespace Physical

private def scale : Tcr := (1, 0, 0)
private def wire (e : Leg) (a : Spin) : Frm TAlg := fun i => (0, e i, 0, a i)

private def raw (m : V 4 → Mat 4 4) (a : V 4 → Spin) (z : V 4) : Raw :=
  (scale, wire (colegs (m z)) (a z), curvAt a z)

private lemma par_eq (e a) : par scale (wire e a) 0 = 0 := by vring
private lemma scale_null : scale.dot scale = 0 := by vring

private lemma wire_eq (e a) (de : Frm Leg) (da : Frm Spin) :
    resF scale (wire e a) (d₁ da + lSquare a) (d₁ (fun i => wire (de i) (da i))) =
      map₂ (fun v => ((0, v, 0, 0) : TAlg)) (d₁ de + w11 LorAlg.act a e) := by vring

private lemma wire_pd {z : V 4} {e : V 4 → Leg} {a : V 4 → Spin}
    (de : DifferentiableAt ℝ e z) (da : DifferentiableAt ℝ a z) :
    parts (fun x => wire (e x) (a x)) z = fun i => wire (parts e z i) (parts a z i) := by
  have l : IsLinearMap ℝ (Function.uncurry wire) := by poly_fam
  let L := (l.mk' _).toContinuousLinearMap
  funext i
  change pd i (fun x => L (e x, a x)) z = _
  rw [pd_clm_comp L (de.prodMk da), pd_prodMk de da]
  rfl

variable {m : V 4 → Mat 4 4} {a : V 4 → Spin} {z : V 4}

private lemma raw_E : (unsplitAt (raw m a) z 0).E = 0 := by
  have e : parts (fun _ => scale) z = 0 := funext fun _ => pd_const _
  change par scale (wire _ _) (parts (fun _ => scale) z) = _
  rw [e, par_eq]

private lemma raw_F (dm : DifferentiableAt ℝ m z) (da : DifferentiableAt ℝ a z)
    (ht : torsionAt m z (a z) = 0) :
    (unsplitAt (raw m a) z 0).F = 0 := by
  have de : DifferentiableAt ℝ (fun x => colegs (m x)) z := by poly_fam; exact dm
  change resF scale (wire (colegs (m z)) (a z)) (curvAt a z)
    (d₁ (parts (fun x => wire (colegs (m x)) (a x)) z)) = 0
  rw [wire_pd de da, curvAt, wire_eq]
  change map₂ _ (torsionAt m z (a z)) = 0
  rw [ht]
  rfl

private lemma raw_cd (dm : ContDiffAt ℝ ∞ m z) (da : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (raw m a) z := by
  poly_fam [curvAt]
  · exact dm
  · exact da
  · exact cd_curvAt da

private lemma einstein_eq (g : V 4 → Mat 4 4) (x) :
    Coord.einstein g x = reverseTr (g x) (Coord.ricci g x) := by
  rw [Coord.einstein, reverseTr, div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹]
  rfl

private lemma get_z (i j) : Two.get (0 : Two TAlg) i j = 0 :=
  (Cov.lin_get ..).map_zero

variable [CurvatureAPI] [CoreAPI]

private lemma raw_exact (dm : ContDiffAt ℝ ∞ m z) (da : ContDiffAt ℝ ∞ a z)
    (hd : (m z).det ≠ 0) (ht : ∀ᶠ x in 𝓝 z, torsionAt m x (a x) = 0) :
    Exact (raw m a) 0 z
      (current (m z) (Coord.einstein (coMetric m) z)) := by
  let g := (cap (raw m a)).g
  have phys : (cap (raw m a)).physical = g := by
    funext x
    change (1 : ℝ)⁻¹ ^ 2 • g x = g x
    simp
  have hf : ∀ᶠ x in 𝓝 z, (unsplitAt (raw m a) x 0).F = 0 := by
    filter_upwards [(dm.of_le (by simp : 1 ≤ ∞)).eventually (by decide),
      (da.of_le (by simp : 1 ≤ ∞)).eventually (by decide), ht] with x hm ha k
    exact raw_F (hm.differentiableAt one_ne_zero) (ha.differentiableAt one_ne_zero) k
  rw [einstein_eq]
  refine (Manufacture.exact_of_torsion (s := Coord.ricci g z) (κ := 0)
    ((raw_cd dm da).of_le (by decide)) hd (show (1:ℝ) ≠ 0 from one_ne_zero)
    scale_null (Filter.Eventually.of_forall fun _ => raw_E)
    (hf.mono fun _ h i j => by rw [h, get_z]; rfl)
    (hf.mono fun _ h i j => by rw [h, get_z]; rfl) ?_).1
  rw [phys, show (raw m a z).I.Ω = 1 from rfl]
  simp

private lemma fieldH_eq (dm : ContDiffAt ℝ ∞ m z) (da : ContDiffAt ℝ ∞ a z)
    (hd : (m z).det ≠ 0) (ht : ∀ᶠ x in 𝓝 z, torsionAt m x (a x) = 0) :
    hWedge (colegs (m z)) (curvAt a z) =
      hTarget 1 (current (m z) (Coord.einstein (coMetric m) z)) := by
  apply sub_eq_zero.mp
  exact congrArg Res.H (raw_exact dm da hd ht).eqn

lemma spinH_eq (dm : ContDiffAt ℝ ∞ m z) (hd : (m z).det ≠ 0) :
    hWedge (colegs (m z)) (curvAt (spinOf m) z) =
      hTarget 1 (current (m z) (Coord.einstein (coMetric m) z)) :=
  fieldH_eq dm (cd_spinOf dm hd) hd
    ((dm.matrix_det.continuousAt.eventually_ne hd).mono fun _ => torsion_zero)

lemma vacuum (dm : ContDiffAt ℝ ∞ m z) (da : ContDiffAt ℝ ∞ a z)
    (hd : (m z).det ≠ 0) (ht : ∀ᶠ x in 𝓝 z, torsionAt m x (a x) = 0)
    (hh : hWedge (colegs (m z)) (curvAt a z) = 0) :
    Coord.ricci (coMetric m) z = 0 := by
  rw [fieldH_eq dm da hd ht] at hh
  have e : Coord.einstein (coMetric m) z = 0 := by
    apply current_injective hd
    rw [current_zero]
    funext i
    have s := congrArg (fun u : Tri HP => (u i).2) hh
    rw [hTarget, one_smul] at s
    exact s
  rw [einstein_eq] at e
  have hs : (coMetric m z).IsSymm := (isSymm_eta 4).pull _
  rw [← reverseTr_invol hs (det_pull_eta hd) (Coord.ricci _ _), e, reverseTr_zero]

end Physical

/-!
## Horizontal coframes, slice readback and charges
-/

section

open SmoothBranching.CEFE.Wave _root_.Matrix _root_.Filter

section

variable {m : Mat 4 4} (h : Adapt m)
include h

lemma hor_zero (i : Fin 3) : m 0 i.succ = 0 := congrFun h.hor i

private lemma hor_vec (v) : (m *ᵥ v) 0 = m 0 0 * v 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, hor_zero h]

private lemma hor_inv_mul (j) : m 0 0 * m⁻¹ 0 j = (1 : Mat 4 4) 0 j :=
  (hor_vec h (m⁻¹.col j)).symm.trans (congrFun (congrFun (mat_mul_inv h.det) 0) j)

private lemma hor_lapse : sliceLapse (pull (eta 4) m) = m 0 0 := by
  have e : m 0 0 = (m⁻¹ 0 0)⁻¹ := eq_inv_of_mul_eq_one_left (hor_inv_mul h 0)
  have hi : m 0 0 ≠ 0 := by rw [e]; exact inv_ne_zero h.dt.1.ne'
  have hs (i : Fin 3) : m⁻¹ 0 i.succ = 0 :=
    (mul_eq_zero.mp (by rw [hor_inv_mul h]; simp [(Fin.succ_ne_zero i).symm])).resolve_left hi
  have g : (pull (eta 4) m)⁻¹ 0 0 = -(m⁻¹ 0 0)^2 := by
    simp [inv_pull, inv_eta, mul_apply, Fin.sum_univ_succ, hs, sq, eta_zero]
  rw [sliceLapse, g, neg_neg, Real.sqrt_sq h.dt.1.le]
  exact e.symm

end

def boostRead (l : LegSp) (a : SpinSp) : Mat 3 3 :=
  Matrix.of fun i j => (a i).act (l j) 0

section

variable {m : V 4 → Mat 4 4} {z : V 4} {a : Spin}

lemma pd_colegs (hm : DifferentiableAt ℝ m z) (i) :
    parts (fun z => colegs (m z)) z i = colegs (pd i m z) :=
  pd_matrix_transpose hm

lemma torsion_symm (hm : DifferentiableAt ℝ m z)
    (ht : torsionAt m z a = 0) (i j) :
    colegs (pd i m z) j + (a i).act (colegs (m z) j) =
      colegs (pd j m z) i + (a j).act (colegs (m z) i) := by
  have e : (torsionAt m z a).get i j = 0 := by
    rw [ht]
    exact (Cov.lin_get ..).map_zero
  simp only [torsionAt, tors, (Cov.lin_get ..).map_add, Cov.d₁_get,
    FormCalc.get_w11, pd_colegs hm] at e
  rw [sub_add_sub_comm, sub_eq_zero] at e
  exact e

private lemma spin_christ (hm : DifferentiableAt ℝ m z) (hd : (m z).det ≠ 0)
    (ht : torsionAt m z a = 0) (i j) :
    m z *ᵥ (fun k => Coord.christ (coMetric m) z k i j) =
      colegs (pd i m z) j + (a i).act (colegs (m z) j) := by
  have g (i j) : (CEFE.Spin.gradLeg m a z i).col j =
      colegs (pd i m z) j + (a i).act (colegs (m z) j) := by
    rw [CEFE.Spin.gradLeg, CEFE.Spin.col_add', CEFE.Spin.col_mul', LorAlg.mat_mulVec]
    rfl
  have h : CEFE.Spin.Adapted m a z :=
    ⟨hm, hd, fun i j => by rw [g, g, torsion_symm hm ht]⟩
  have e : (fun k => Coord.christ (coMetric m) z k i j) =
      (m z)⁻¹ *ᵥ (CEFE.Spin.gradLeg m a z i).col j := funext (h.christ i j)
  rw [e, mulVec_mulVec, mat_mul_inv hd, one_mulVec, g]

lemma boost_slice [SecondAPI] {t : ℝ} {x : V 3}
    (hm : DifferentiableAt ℝ m (tx t x))
    (ha : ∀ᶠ y in 𝓝 x, Adapt (m (tx t y)))
    (ht : torsionAt m (tx t x) a = 0) :
    (Coord.sliceData (coMetric m) t x).2 =
      boostRead (tail (colegs (m (tx t x)))) (tail a) := by
  have h := ha.self_of_nhds
  have hs : Sliced (coMetric m (tx t x)) := h.toTimeFrame.sliced
  ext i j
  have e : (fun y => m (tx t y) 0 j.succ) =ᶠ[𝓝 x] fun _ => 0 :=
    ha.mono fun _ k => hor_zero k j
  have d := e.pd_eq (i := i)
  rw [pd_const, pd_tx_right (hm.matrix_elem 0 j.succ), pd_matrix_elem hm] at d
  change -bil _ _ (Coord.acc _ _ _ _ _) = _
  rw [hs.bil_sliceNormal, neg_mul, neg_neg,
    show sliceLapse (coMetric m (tx t x)) = _ from hor_lapse h, ← hor_vec h,
    Coord.acc_tx,
    spin_christ hm h.det ht, Pi.add_apply]
  exact (congrArg (· + _) d).trans (zero_add _)

lemma coMetric_good {k} (hm : ContDiffAt ℝ k m z) (hd : (m z).det ≠ 0) :
    Coord.IsMetricAt k (coMetric m) z :=
  ⟨(hm.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul hm,
    Eventually.of_forall fun _ => (isSymm_eta 4).pull _, det_pull_eta hd⟩

end

abbrev Sap := V 3 → State

def sap (m : V 4 → Mat 4 4) (a : V 4 → Spin) (t : ℝ) : Sap :=
  fun x => (tail (colegs (m (tx t x))), tail (a (tx t x)))

def spAct (a : SpinSp) (e : LegSp) : LegSp :=
  (w11 LorAlg.act (join 0 a) (join 0 e)).2

def sapT (s : Sap) (x : V 3) : LegSp :=
  curl3 (parts3 (fun y => (s y).1) x) + spAct (s x).2 (s x).1

def sapH (s : Sap) (x : V 3) : HP :=
  hWedgeSp (s x).1 (curl3 (parts3 (fun y => (s y).2) x) + pair3 LorAlg.br (s x).2)

def legGram (l : LegSp) : Mat 3 3 :=
  Matrix.of fun i j => bil (eta 4) (l i) (l j)

/-- Constraints, horizontality, and readback of ADM data. -/
structure Sprouts (s : Sap) (x : V 3) (hk : Mat 3 3 × Mat 3 3) : Prop where
  tors : sapT s x = 0
  charge : sapH s x = 0
  hor (i) : (s x).1 i 0 = 0
  gram : legGram (s x).1 = hk.1
  boost : boostRead (s x).1 (s x).2 = hk.2

lemma Sprouts.congr {s r : Sap} {x hk} (h : Sprouts s x hk)
    (e : r =ᶠ[𝓝 x] s) : Sprouts r x hk := by
  have e₁ : (fun x => (r x).1) =ᶠ[𝓝 x] fun x => (s x).1 :=
    e.mono fun _ => congrArg Prod.fst
  have e₂ : (fun x => (r x).2) =ᶠ[𝓝 x] fun x => (s x).2 :=
    e.mono fun _ => congrArg Prod.snd
  rcases h with ⟨t, c, o, g, b⟩
  constructor
  · rw [sapT, parts3_congr e₁, e.self_of_nhds]
    exact t
  · rw [sapH, parts3_congr e₂, e.self_of_nhds]
    exact c
  · rw [e.self_of_nhds]; exact o
  · rw [e.self_of_nhds]; exact g
  · rw [e.self_of_nhds]; exact b

lemma legGram_colegs (m : Mat 4 4) :
    legGram (tail (colegs m)) = sliceMetric (pull (eta 4) m) :=
  Matrix.ext fun _ _ => (pull_apply ..).symm

variable {m : V 4 → Mat 4 4} {a : V 4 → Spin} {t : ℝ} {x : V 3}

lemma sapT_eq (hm : DifferentiableAt ℝ m (tx t x)) :
    sapT (sap m a t) x = (torsionAt m (tx t x) (a (tx t x))).2 := by
  have de : DifferentiableAt ℝ (fun z => colegs (m z)) (tx t x) :=
    hm.matrix_transpose
  simp only [sapT, sap, curl3_slice de]
  rfl

lemma sapH_eq (ha : DifferentiableAt ℝ a (tx t x)) :
    sapH (sap m a t) x = hWedge (colegs (m (tx t x))) (curvAt a (tx t x)) 0 := by
  simp only [sapH, sap, curl3_slice ha]
  rfl

private lemma current_zero_at {e : Mat 4 4} (he : TimeFrame e) {G : Mat 4 4}
    (hz : G *ᵥ sliceNormal (pull (eta 4) e) = 0) : current e G 0 = 0 := by
  rw [sliceNormal_eq, mulVec_smul] at hz
  have g := (smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr he.sliced.lapse_pos.ne')
  simp only [current, CEFE.Spin.col_mul']
  rw [← mulVec_mulVec, g, mulVec_zero, smul_zero]

lemma sprouts_spin [CurvatureAPI] [SecondAPI] [CoreAPI]
    (dm : ContDiffAt ℝ ∞ m (tx t x))
    (ha : ∀ᶠ y in 𝓝 x, Adapt (m (tx t y)))
    (d : Constraint.Pair) (he : Coord.sliceData (coMetric m) t = d)
    (hv : Constraint.Valid d) (hs : Constraint.Res 0 d x = 0) :
    Sprouts (sap m (spinOf m) t) x (d x) := by
  have h := ha.self_of_nhds
  have g := h.toTimeFrame.sliced
  have f (y) : (d y).1 = sliceMetric (coMetric m (tx t y)) := by rw [← he]; rfl
  have ht := torsion_zero (m := m) h.det
  constructor
  · rw [sapT_eq (dm.differentiableAt (by simp)), ht]; rfl
  · have hc : current (m (tx t x)) (Coord.einstein (coMetric m) (tx t x)) 0 = 0 := by
      apply current_zero_at h.toTimeFrame
      have k := (Constraint.res_zero 0 hv x).mp hs
      rw [mul_zero] at k
      exact (Coord.slice_vac_iff (h := fun y => (d y).1) (k := fun y => (d y).2)
        (coMetric_good (dm.of_le (by decide)) h.det) g (.of_forall f)
        (.of_forall fun _ => by rw [← he]; rfl)).mp k
    rw [sapH_eq ((cd_spinOf dm h.det).differentiableAt (by simp)), Physical.spinH_eq dm h.det]
    rw [hTarget, hc, smul_zero]
    rfl
  · exact hor_zero h
  · rw [f]
    exact legGram_colegs _
  · rw [← he]
    exact (boost_slice (dm.differentiableAt (by simp)) ha ht).symm

def legsSp (F : Mat 3 3) : LegSp := tail (colegs (block F))

lemma boost_legsSp (F : Mat 3 3) (a : SpinSp) (i) :
    boostRead (legsSp F) a i = Fᵀ *ᵥ (a i).1 := by
  rw [← rotate_v3]
  vring

private lemma mixed_act (F : Mat 3 3) (a : SpinSp) :
    (w11 LorAlg.act (join 0 a) (colegs (block F))).1 =
      fun i => join 0 (-(a i).1) := by vring

private lemma spAct_unique {F : Mat 3 3} (h : F.det ≠ 0) {a b}
    (hb : boostRead (legsSp F) a = boostRead (legsSp F) b)
    (he : spAct a (legsSp F) = spAct b (legsSp F)) :
    a = b := by
  have ht : Fᵀ.det ≠ 0 := by simpa
  have k (i) : (a i).1 = (b i).1 := by
    have g := congrArg (fun m : Mat 3 3 => Fᵀ⁻¹ *ᵥ m i) hb
    simp only [boost_legsSp, mulVec_mulVec, mat_inv_mul ht, one_mulVec] at g
    exact g
  have e : w11 LorAlg.act (join 0 a) (colegs (block F)) =
      w11 LorAlg.act (join 0 b) (colegs (block F)) := by
    apply Prod.ext
    · simp only [mixed_act, k]
    · exact he
  apply_fun untwist (block F) at e
  have h' : (block F).det ≠ 0 := by rwa [block_det]
  rw [untwist_twist h', untwist_twist h'] at e
  simpa only [tail_join] using congrArg tail e

lemma spin_sp_eq [SecondAPI] {F : Mat 3 3} (h : F.det ≠ 0)
    {m n : V 4 → Mat 4 4}
    (dm : DifferentiableAt ℝ m (tx t x)) (dn : DifferentiableAt ℝ n (tx t x))
    (hm : ∀ᶠ y in 𝓝 x, Adapt (m (tx t y)))
    (hn : ∀ᶠ y in 𝓝 x, Adapt (n (tx t y)))
    (hl : tail (colegs (m (tx t x))) = legsSp F)
    (he : ∀ᶠ y in 𝓝 x, tail (colegs (m (tx t y))) = tail (colegs (n (tx t y))))
    (hk : Coord.sliceData (coMetric m) t x = Coord.sliceData (coMetric n) t x) :
    tail (spinOf m (tx t x)) = tail (spinOf n (tx t x)) := by
  have tm := torsion_zero hm.self_of_nhds.det
  have tn := torsion_zero hn.self_of_nhds.det
  have hl' := he.self_of_nhds.symm.trans hl
  apply spAct_unique h
  · simpa only [boost_slice dm hm tm, boost_slice dn hn tn, hl, hl'] using
      congrArg Prod.snd hk
  · have g : sapT (sap m (spinOf m) t) x = sapT (sap n (spinOf n) t) x := by
      rw [sapT_eq dm, sapT_eq dn, tm, tn]
    have e := parts3_congr (f := fun y => tail (colegs (m (tx t y))))
      (g := fun y => tail (colegs (n (tx t y)))) he
    simpa only [sapT, sap, e, hl, hl', add_right_inj] using g

end

/-! ## Slice certificate in the packed geometry -/

open Pack

variable {Y : Mfd 3} [Pack Y] (b : Auxiliary Y)

def sample (e : V 3 → LegSp) (a : V 3 → SpinSp) : Sap := fun x =>
  (tail (colegs (b.e (tx 0 x))) + spPull (b.F x) (e x),
   tail (b.γ (tx 0 x)) + spPull (b.F x) (a x))

def Certified (D : Set Y) (s : Sap) : Prop :=
  ∀ ⦃i : Disk Y⦄ ⦃x⦄, x ∈ disk i 0.52 → ∃ hk,
    Sprouts s x hk ∧ ((patch i).symm x ∉ D → hk = Coord.sliceData b.G 0 x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
