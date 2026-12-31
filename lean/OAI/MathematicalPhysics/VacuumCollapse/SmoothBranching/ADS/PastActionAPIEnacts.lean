module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomSpectral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Lifting real physical operators to rigid cylinder matrices

`Enacts d e U T` means `T` is a rigid matrix acting by `U` on packed smooth
real fields. This is closed under composition and linear combinations. Use
`Enacts.transfer` to lift identities and `Enacts.rfn` to compute the real part
of the action on any complex smooth data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Action
open scoped Extensions.Matrix
open RM Micro
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

variable {I J K E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [Period]

namespace Pack
section
variable [Fintype I] [BaseAPI] {x y : CField I}

theorem toFn_add (hx : SwiftC x) (hy : SwiftC y) : toFn (x + y) = toFn x + toFn y :=
  ((CRep.to_fn hx.fits_one).add (CRep.to_fn hy.fits_one)).toFn_eq
    (hx.cm.continuous.add hy.cm.continuous)

theorem toFn_smul (hx : SwiftC x) (c : ℂ) : toFn (c • x) = c • toFn x :=
  ((CRep.to_fn hx.fits_one).smul c).toFn_eq (hx.cm.continuous.const_smul _)

theorem toFn_rsmul (hx : SwiftC x) (c : ℝ) : toFn (c • x) = c • toFn x := by
  rw [← Complex.coe_smul c x, toFn_smul hx, Complex.coe_smul]

end

variable (d : E ≃ₗ[ℝ] (I → ℝ)) {x y : CField I} {f g : ESU → E}

/-- Real part of a packed field (use on smooth fields). -/
def rfn (x : CField I) (p : ESU) : E := re d (toFn x p)

theorem per_rfn (x : CField I) : Per (rfn d x) := (toFn_per x).map (re d)

variable [Fintype I] [BaseAPI]

theorem smooth_rfn (hx : SwiftC x) : Cm ESU ∞ (rfn d x) :=
  hx.cm.postcomp (contDiff_re d)

theorem swift_cf (hp : Per f) (hf : Cm ESU ∞ f) : SwiftC (cf d f) := fits_full_cf d hp hf

theorem rfn_add (hx : SwiftC x) (hy : SwiftC y) : rfn d (x + y) = rfn d x + rfn d y := by
  funext p
  simp only [Pi.add_apply, rfn, toFn_add hx hy, map_add]

theorem rfn_smul (hx : SwiftC x) (c : ℝ) : rfn d (c • x) = c • rfn d x := by
  funext p
  simp only [Pi.smul_apply, rfn, toFn_rsmul hx, map_smul]

theorem rfn_neg (hx : SwiftC x) : rfn d (-x) = -rfn d x := by
  simpa only [neg_one_smul] using rfn_smul d hx (-1)

theorem rfn_sub (hx : SwiftC x) (hy : SwiftC y) : rfn d (x - y) = rfn d x - rfn d y := by
  rw [sub_eq_add_neg, rfn_add d hx hy.neg, rfn_neg d hy, sub_eq_add_neg]

theorem rfn_zero : rfn d 0 = 0 := by
  simpa only [zero_smul] using rfn_smul d SwiftC.zero 0

theorem rfn_cf (hp : Per f) (hf : Continuous f) : rfn d (cf d f) = f := by
  funext p
  rw [rfn, toFn_cf d hp hf, re_enc]

theorem cf_inj (hp : Per f) (hf : Continuous f) (hq : Per g) (hg : Continuous g)
    (h : cf d f = cf d g) : f = g :=
  (rfn_cf d hp hf).symm.trans ((congrArg (rfn d) h).trans (rfn_cf d hq hg))

theorem cf_rfn (hx : SwiftC x) (h : barOp x = x) : cf d (rfn d x) = x :=
  cf_toFn d hx.fits_one h

theorem rfn_I (hx : SwiftC x) (p) :
    rfn d (Complex.I • x) p = -im d (toFn x p) := by
  rw [rfn, toFn_smul hx, Pi.smul_apply, re_I]

theorem rfn_I_cf (hp : Per f) (hf : Cm ESU ∞ f) :
    rfn d (Complex.I • cf d f) = 0 := by
  funext p
  rw [rfn_I d (swift_cf d hp hf), toFn_cf d hp hf.continuous, im_enc, neg_zero]
  rfl

theorem rfn_split (hx : SwiftC x) :
    cf d (rfn d x) - Complex.I • cf d (rfn d (Complex.I • x)) = x := by
  have h : rfn d (Complex.I • x) = -(fun p => im d (toFn x p)) :=
    funext (rfn_I d hx)
  rw [h, map_neg, smul_neg, sub_neg_eq_add]
  exact (cf_re_add_im d _).trans (coeff_toFn hx.fits_one)

theorem rfn_ext (hx : SwiftC x) (hy : SwiftC y) (h : rfn d x = rfn d y)
    (hi : rfn d (Complex.I • x) = rfn d (Complex.I • y)) : x = y :=
  (rfn_split d hx).symm.trans (by rw [h, hi, rfn_split d hy])

end Pack

variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {e' : G ≃ₗ[ℝ] (K → ℝ)}
  {U V : (ESU → E) → ESU → F} {T S : COp I J}

/-- A rigid matrix acting by a real physical operator on smooth fields. -/
structure Enacts (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (U : (ESU → E) → ESU → F) (T : COp I J) : Prop where
  rigid : Rigid T
  smooth {f} : Per f → Cm ESU ∞ f → Cm ESU ∞ (U f)
  per {f} : Per f → Cm ESU ∞ f → Per (U f)
  cf {f} : Per f → Cm ESU ∞ f → T (Pack.cf d f) = Pack.cf e (U f)

namespace Enacts

theorem congr (h : Enacts d e U T) (he : ∀ f, Per f → Cm ESU ∞ f → U f = V f) :
    Enacts d e V T where
  rigid := h.rigid
  smooth hp hf := he _ hp hf ▸ h.smooth hp hf
  per hp hf := he _ hp hf ▸ h.per hp hf
  cf hp hf := by rw [h.cf hp hf, he _ hp hf]

theorem zero (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) :
    Enacts d e 0 0 where
  rigid := .zero
  smooth _ _ := cm_const
  per _ _ := .const _
  cf _ _ := by rw [MatOp.zero_ap, Pi.zero_apply, map_zero]

theorem one (d : E ≃ₗ[ℝ] (I → ℝ)) : Enacts d d id 1 where
  rigid := .one
  smooth _ hf := hf
  per hp _ := hp
  cf _ _ := MatOp.one_ap _

theorem add (h : Enacts d e U T) (k : Enacts d e V S) :
    Enacts d e (U + V) (T + S) where
  rigid := h.rigid.add k.rigid
  smooth hp hf := (h.smooth hp hf).add (k.smooth hp hf)
  per hp hf := (h.per hp hf).add (k.per hp hf)
  cf hp hf := by rw [MatOp.add_ap, h.cf hp hf, k.cf hp hf, Pi.add_apply, map_add]

theorem smul (h : Enacts d e U T) (c : ℝ) : Enacts d e (c • U) (c • T) where
  rigid := h.rigid.rsmul c
  smooth hp hf := cm_const.smul (h.smooth hp hf)
  per hp hf := (h.per hp hf).map (c • ·)
  cf hp hf := by rw [MatOp.smul_ap, h.cf hp hf, Pi.smul_apply, map_smul]

theorem neg (h : Enacts d e U T) : Enacts d e (-U) (-T) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : Enacts d e U T) (k : Enacts d e V S) :
    Enacts d e (U - V) (T - S) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem sum {α : Type*} {s : Finset α}
    {w : α → (ESU → E) → ESU → F} {m : α → COp I J}
    (h : ∀ i ∈ s, Enacts d e (w i) (m i)) :
    Enacts d e (∑ i ∈ s, w i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero d e
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable [Fintype I] [BaseAPI]

theorem comp {W : (ESU → F) → ESU → G} {R : COp J K}
    (k : Enacts e e' W R) (h : Enacts d e U T) :
    Enacts d e' (W ∘ U) (R ⊚ T) where
  rigid := k.rigid.mul h.rigid
  smooth hp hf := k.smooth (h.per hp hf) (h.smooth hp hf)
  per hp hf := k.per (h.per hp hf) (h.smooth hp hf)
  cf hp hf := by
    rw [k.rigid.mul_ap h.rigid (Pack.swift_cf d hp hf), h.cf hp hf]
    exact k.cf (h.per hp hf) (h.smooth hp hf)

theorem transfer (h : Enacts d e U T) (k : Enacts d e V S)
    (he : ∀ f, Per f → Cm ESU ∞ f → U f = V f) : T = S := by
  refine Pack.cop_ext d fun _ hp hf => ?_
  rw [h.cf hp hf, k.cf hp hf, he _ hp hf]

theorem bar (h : Enacts d e U T) : barMat T = T := by
  refine Pack.cop_ext d fun f hp hf => ?_
  have he := barMat_ap_barOp (h.rigid.appOK (Pack.swift_cf d hp hf))
  rw [Pack.bar_cf] at he
  rw [he, h.cf hp hf, Pack.bar_cf]

variable [Fintype J]

theorem rfn (h : Enacts d e U T) {x} (hx : SwiftC x) :
    Pack.rfn e (T x) = U (Pack.rfn d x) := by
  have pf := Pack.per_rfn d x
  have hf := Pack.smooth_rfn d hx
  have pg := Pack.per_rfn d (Complex.I • x)
  have hg := Pack.smooth_rfn d (hx.smul Complex.I)
  have qf := h.per pf hf
  have kf := h.smooth pf hf
  have qg := h.per pg hg
  have kg := h.smooth pg hg
  conv_lhs => rw [← Pack.rfn_split d hx]
  rw [MatOp.ap_sub, MatOp.ap_smul, h.cf pf hf, h.cf pg hg,
    Pack.rfn_sub e (Pack.swift_cf e qf kf) ((Pack.swift_cf e qg kg).smul _),
    Pack.rfn_cf e qf kf.continuous, Pack.rfn_I_cf e qg kg, sub_zero]

/-- Kernel triviality lifts from real periodic data. -/
theorem inject (h : Enacts d e U T)
    (hi : ∀ f, Per f → Cm ESU ∞ f → U f = 0 → f = 0)
    {x} (hx : SwiftC x) (hz : T x = 0) : x = 0 := by
  have aux {y} (hy : SwiftC y) (he : T y = 0) : Pack.rfn d y = 0 :=
    hi _ (Pack.per_rfn d y) (Pack.smooth_rfn d hy) (by rw [← h.rfn hy, he, Pack.rfn_zero])
  refine Pack.rfn_ext d hx .zero ?_ ?_
  · rw [Pack.rfn_zero, aux hx hz]
  · rw [smul_zero, Pack.rfn_zero]
    exact aux (hx.smul _) (by rw [MatOp.ap_smul, hz, smul_zero])

end Enacts

/-! ## Pointwise operators -/

variable (d e)

namespace Pack
section
omit [Period]

variable [Fintype I] {m : ℕ} {M : Mfd m} {k : ℕ∞ω} {L : M → E → F} {f : M → E}

include d in
theorem cm_act (lin : ∀ p, IsLinearMap ℝ (L p))
    (h : ∀ x, Cm M k (fun p => L p x)) (hf : Cm M k f) :
    Cm M k (fun p => L p (f p)) := by
  have he : (fun p => L p (f p)) = fun p => ∑ i, d (f p) i • L p (vector d i) := by
    funext p
    let u := IsLinearMap.mk' _ (lin p)
    change u (f p) = _
    conv_lhs => rw [← sum_vector d (f p), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul u _ _
  rw [he]
  have := d.symm.finiteDimensional
  have hco : Cm M k (d ∘ f) := hf.postcomp (asCLM d.toLinearMap).contDiff
  exact Cm.sum fun i _ => (hco.apply i).smul (h _)

variable [Fintype J]

theorem cm_matrix (h : ∀ x, Cm M k (fun p => L p x)) :
    Cm M k (fun p => matrix d e (L p)) := by
  change Cm M k (fun p i j => matrix d e (L p) i j)
  refine cm_pi.mpr fun i => cm_pi.mpr fun j => ?_
  simp only [matrix_apply_enc]
  exact ((h _).postcomp (contDiff_enc e)).apply i

end
end Pack

variable [Fintype I] [Fintype J] [BaseAPI]

theorem Enacts.matrixOp {L : ESU → E → F} (lin : ∀ p, IsLinearMap ℝ (L p))
    (hp : Per L) (h : ∀ x, Cm ESU ∞ (fun p => L p x)) :
    Enacts d e (fun f p => L p (f p)) (RM.matrixOp fun p => Pack.matrix d e (L p)) where
  rigid := rigid_matrixOp (hp.map _) (Pack.cm_matrix d e h)
  smooth _ hf := Pack.cm_act d lin h hf
  per pf _ p := by dsimp only; rw [hp p, pf p]
  cf _ hf := Pack.matrixOp_cf d e lin
    (memLp_cylVol (Pack.cm_matrix d e h).continuous) (memLp_cylVol hf.continuous)

theorem Enacts.const {L : E → F} (lin : IsLinearMap ℝ L) :
    Enacts d e (fun f p => L (f p)) (RM.matrixOp fun _ => Pack.matrix d e L) :=
  .matrixOp d e (fun _ => lin) (.const _) fun _ => cm_const

theorem Enacts.stationary {L : S3 → E → F} (lin : ∀ q, IsLinearMap ℝ (L q))
    (h : ∀ x, Cm S3 ∞ (fun q => L q x)) :
    Enacts d e (fun f p => L p.2 (f p)) (RM.matrixOp fun p => Pack.matrix d e (L p.2)) :=
  .matrixOp d e (fun p => lin p.2) (fun _ => rfl) fun x => (h x).comp (cd_snd S3.reg)

theorem Enacts.flipOp (r : Reflection) :
    Enacts d d (fun f => f ∘ r.map) (flipOp r) where
  rigid := .of_maps_zero fun s => (mbd_flipOp (radial_full s) r).maps
  smooth _ hf := hf.comp (by
    cases r
    · exact ESU.cd_mirror
    · exact ESU.cd_inversion)
  per pf _ p := pf (r.map p)
  cf _ hf := by
    rw [Pack.cf_def, Pack.cf_def]
    exact flipOp_coeff ((Pack.memLp_enc d (memLp_cylVol hf.continuous)).integrable one_le_two) _

theorem Enacts.turnOp {n} {L : S3 → E → E} (h : Turns L n) (r : Reflection) :
    Enacts d d (r.pull L) (turnOp d L r) := by
  have hm := memLp_area3 (p := 2) (Pack.cm_matrix d d h.smooth).continuous
  rw [Action.turnOp, pullOp_eq (hm.integrable one_le_two)]
  exact (Enacts.stationary d d h.lin h.smooth).comp (.flipOp d r)

end Action
end

/-! ## Homotopy operators -/

namespace RM
open Action Micro
open scoped FastInstances FastInstances.Normed

variable [Period] [StationAPI] {I J E F : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}

@[elab_without_expected_type]
theorem FirstOp.enacts {A B m w z U} {D : PerOp I J}
    (h : FirstOp d e A B m w z U D) :
    Enacts d e U D where
  rigid := h.station.rigid
  smooth _ hf := h.smooth hf
  per hp _ := h.per hp
  cf hp hf := h.cf_smooth hp hf

@[elab_without_expected_type]
theorem RetardedSpec.enacts {A B m a T} {S : PerOp I J}
    (h : RetardedSpec d e A B m a T S)
    (k : Retarded T) : Enacts d e T S where
  rigid := h.station.rigid
  smooth _ hf := k.smooth hf
  per {f} hp hf := k.per ⟨f, f, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => .of_forall hf, fun _ _ => .of_forall hf⟩ hp
  cf hp hf := h.cf_smooth hp hf

end RM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
