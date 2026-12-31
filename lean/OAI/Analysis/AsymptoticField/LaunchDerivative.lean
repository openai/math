module

public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.Analysis.AsymptoticField.MatrixNorm


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Physical operators (one time)
-/

section

variable {S : Set AsymptoticVector3}
  {Y Z v w : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}
  {p q : AsymptoticVector3 → 𝓡} {σ τ : AsymptoticVector3 → AsymptoticMatrix3}

namespace MovingDomain

lemma jacobianWithin_const (a : AsymptoticVector3) : jacobianWithin univ (fun _ => a) x = 0 :=
  jacobianWithin_const_univ _

lemma jacAt_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    jacAt Y v x = jacAt Z w x := by
  unfold jacAt
  rw [jacobianWithin_congr hy, jacobianWithin_congr hv]

lemma jacAt_const (c : AsymptoticVector3) : jacAt Y (fun _ => c) x = 0 := by
  rw [jacAt, jacobianWithin_const, zero_mul]

lemma jacAt_const_smul (v : AsymptoticVector3 → AsymptoticVector3) (a : 𝓡) :
    jacAt Y (fun z => a • v z) x = a • jacAt Y v x := by
  unfold jacAt
  rw [jacobianWithin_smul_left, Matrix.smul_mul]

lemma jacAt_add (hv : RegularAt v x) (hw : RegularAt w x) :
    jacAt Y (fun z => v z + w z) x = jacAt Y v x + jacAt Y w x := by
  unfold jacAt
  change jacobianWithin univ (v + w) x * _ = _
  rw [jacobianWithin_add hv.diff hw.diff, add_mul]

lemma jacAt_sub (hv : RegularAt v x) (hw : RegularAt w x) :
    jacAt Y (fun z => v z - w z) x = jacAt Y v x - jacAt Y w x := by
  unfold jacAt
  change jacobianWithin univ (v - w) x * _ = _
  rw [jacobianWithin_sub hv.diff hw.diff, sub_mul]

lemma curlAt_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    curlAt Y v x = curlAt Z w x := by
  unfold curlAt
  rw [jacAt_congr hy hv]

lemma curlAt_const (c : AsymptoticVector3) : curlAt Y (fun _ => c) x = 0 := by
  rw [curlAt, jacAt_const, axial_zero]

lemma curlAt_const_smul (v : AsymptoticVector3 → AsymptoticVector3) (a : 𝓡) :
    curlAt Y (fun z => a • v z) x = a • curlAt Y v x := by
  unfold curlAt
  rw [jacAt_const_smul, axial_smul]

lemma curlAt_add (hv : RegularAt v x) (hw : RegularAt w x) :
    curlAt Y (fun z => v z + w z) x = curlAt Y v x + curlAt Y w x := by
  unfold curlAt
  rw [jacAt_add hv hw, axial_add]

lemma curlAt_sub (hv : RegularAt v x) (hw : RegularAt w x) :
    curlAt Y (fun z => v z - w z) x = curlAt Y v x - curlAt Y w x := by
  unfold curlAt
  rw [jacAt_sub hv hw, axial_sub]

lemma divAt_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    divAt Y v x = divAt Z w x := by
  unfold divAt
  rw [jacAt_congr hy hv]

lemma divAt_const (c : AsymptoticVector3) : divAt Y (fun _ => c) x = 0 := by
  rw [divAt, jacAt_const, Matrix.trace_zero]

lemma divAt_const_smul (v : AsymptoticVector3 → AsymptoticVector3) (a : 𝓡) :
    divAt Y (fun z => a • v z) x = a • divAt Y v x := by
  unfold divAt
  rw [jacAt_const_smul, Matrix.trace_smul]

lemma divAt_add (hv : RegularAt v x) (hw : RegularAt w x) :
    divAt Y (fun z => v z + w z) x = divAt Y v x + divAt Y w x := by
  unfold divAt
  rw [jacAt_add hv hw, Matrix.trace_add]

lemma divAt_sub (hv : RegularAt v x) (hw : RegularAt w x) :
    divAt Y (fun z => v z - w z) x = divAt Y v x - divAt Y w x := by
  unfold divAt
  rw [jacAt_sub hv hw, Matrix.trace_sub]

lemma gradAt_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : p =ᶠ[𝓝 x] q) :
    gradAt Y p x = gradAt Z q x := by
  unfold gradAt
  rw [jacobianWithin_congr hy, cgrad_congr hv]

lemma sdivAt_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : σ =ᶠ[𝓝 x] τ) :
    sdivAt Y σ x = sdivAt Z τ x := by
  ext i
  exact divAt_congr hy (hv.mono fun _ he => congrArg (fun A : AsymptoticMatrix3 => A i) he)

lemma sdivAt_const (c : AsymptoticMatrix3) : sdivAt Y (fun _ => c) x = 0 := by
  ext i
  exact divAt_const (c i)

lemma sdivAt_const_smul (σ : AsymptoticVector3 → AsymptoticMatrix3) (a : 𝓡) :
    sdivAt Y (fun z => a • σ z) x = a • sdivAt Y σ x := by
  ext i
  exact divAt_const_smul (fun z => σ z i) a

lemma sdivAt_add (hv : RegularAt σ x) (hw : RegularAt τ x) :
    sdivAt Y (fun z => σ z + τ z) x = sdivAt Y σ x + sdivAt Y τ x := by
  ext i
  exact divAt_add (hv.rowApply i) (hw.rowApply i)

lemma sdivAt_sub (hv : RegularAt σ x) (hw : RegularAt τ x) :
    sdivAt Y (fun z => σ z - τ z) x = sdivAt Y σ x - sdivAt Y τ x := by
  ext i
  exact divAt_sub (hv.rowApply i) (hw.rowApply i)

lemma jacAt_id : jacAt id v x = jacobianWithin univ v x := by simp [jacAt]

lemma curlAt_id : curlAt id v x = ccurl univ v x := by
  rw [curlAt, jacAt_id, ccurl_eq_axial]

lemma divAt_id : divAt id v x = cdiv univ v x := by rw [divAt, jacAt_id, trace_jacobianWithin]

lemma gradAt_id : gradAt id p x = cgrad univ p x := by simp [gradAt]

lemma curlAt_eq_zero : curlAt Y v x = 0 ↔ (jacAt Y v x).IsSymm := axial_eq_zero _

lemma gradAt_dotProduct (d : AsymptoticVector3) :
    gradAt Y p x ⬝ᵥ d = dirDerivWithin univ ((jacobianWithin univ Y x)⁻¹ *ᵥ d) p x := by
  rw [gradAt, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, cgrad_dotProduct]

lemma jacAt_row (hv : RegularAt v x) (i) :
    jacAt Y v x i = gradAt Y (fun z => v z i) x := by
  rw [gradAt, ← jacobianWithin_row hv.diff i, Matrix.mulVec_transpose]
  rfl

lemma jacAt_right (h : (jacobianWithin univ Y x).det ≠ 0) :
    jacAt Y v x * jacobianWithin univ Y x = jacobianWithin univ v x := by
  rw [jacAt, Matrix.nonsing_inv_mul_cancel_right _ _ h.isUnit]

/-! ## Change of labels -/

variable {g : AsymptoticVector3 → AsymptoticVector3}

lemma jacAt_comp (hx : RegularAt g x) (hd : (jacobianWithin univ g x).det ≠ 0)
    (hy : RegularAt Y (g x)) (hv : RegularAt v (g x)) :
    jacAt (Y ∘ g) (v ∘ g) x = jacAt Y v (g x) := by
  unfold jacAt
  rw [jacobianWithin_comp hv.diff hx.diff, jacobianWithin_comp hy.diff hx.diff, Matrix.mul_inv_rev,
    mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd.isUnit]

lemma curlAt_comp (hx : RegularAt g x) (hd : (jacobianWithin univ g x).det ≠ 0)
    (hy : RegularAt Y (g x)) (hv : RegularAt v (g x)) :
    curlAt (Y ∘ g) (v ∘ g) x = curlAt Y v (g x) := by
  unfold curlAt
  rw [jacAt_comp hx hd hy hv]

lemma divAt_comp (hx : RegularAt g x) (hd : (jacobianWithin univ g x).det ≠ 0)
    (hy : RegularAt Y (g x)) (hv : RegularAt v (g x)) :
    divAt (Y ∘ g) (v ∘ g) x = divAt Y v (g x) := by
  unfold divAt
  rw [jacAt_comp hx hd hy hv]

lemma gradAt_comp (hx : RegularAt g x) (hd : (jacobianWithin univ g x).det ≠ 0)
    (hy : RegularAt Y (g x)) (hv : RegularAt p (g x)) :
    gradAt (Y ∘ g) (p ∘ g) x = gradAt Y p (g x) := by
  ext i
  rw [← dotProduct_single_one (gradAt _ _ _) i, ← dotProduct_single_one (gradAt Y p _) i,
    gradAt_dotProduct, gradAt_dotProduct, Function.comp_def p,
    hv.cdr.dirDerivWithin_after hx.cdr, ← jacobianWithin_mulVec,
      Matrix.mulVec_mulVec, jacobianWithin_comp hy.diff hx.diff,
    Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ hd.isUnit]

lemma sdivAt_comp (hx : RegularAt g x) (hd : (jacobianWithin univ g x).det ≠ 0)
    (hy : RegularAt Y (g x)) (hv : RegularAt σ (g x)) :
    sdivAt (Y ∘ g) (σ ∘ g) x = sdivAt Y σ (g x) := by
  ext i
  exact divAt_comp (v := fun z => σ z i) hx hd hy (hv.rowApply i)

end MovingDomain

/-! ## On a chart -/

namespace SpatialIntegral.IsChange

open MovingDomain

variable {K : Set AsymptoticVector3} (h : IsChange S Y)
include h

lemma reg_invJac :
    RegularOn (fun x => (jacobianWithin univ Y x)⁻¹) S :=
  (h.reg.jacobianWithin_univ h.isOpen).matInv h.det

lemma reg_jacAt (hv : RegularOn v S) :
    RegularOn (jacAt Y v) S :=
  (hv.jacobianWithin_univ h.isOpen).matMul h.reg_invJac

lemma reg_curlAt (hv : RegularOn v S) :
    RegularOn (curlAt Y v) S :=
  (h.reg_jacAt hv).axial

lemma reg_divAt (hv : RegularOn v S) :
    RegularOn (divAt Y v) S :=
  (h.reg_jacAt hv).trace

lemma reg_gradAt (hv : RegularOn p S) :
    RegularOn (gradAt Y p) S :=
  h.reg_invJac.transpose.mulVec (hv.cgrad_univ h.isOpen)

lemma reg_sdivAt (hv : RegularOn σ S) :
    RegularOn (sdivAt Y σ) S :=
  RegularOn.pi fun i => h.reg_divAt (hv.rowApply i)

lemma jacAt_comp (hx : x ∈ S) (hv : RegularAt v (Y x)) :
    jacAt Y (v ∘ Y) x = jacobianWithin univ v (Y x) :=
  (MovingDomain.jacAt_comp (Y := id) (h.regAt hx) (h.det _ hx) .id hv).trans jacAt_id

lemma jacobianWithin_put_image (hv : RegularOn v S) (hx : x ∈ S) :
    jacobianWithin univ (put S Y v) (Y x) = jacAt Y v x := by
  rw [← h.jacAt_comp hx (h.regularAt_put hv hx)]
  exact jacAt_congr .rfl (h.eventually_put _ hx)

lemma curlAt_comp (hx : x ∈ S) (hv : RegularAt v (Y x)) :
    curlAt Y (v ∘ Y) x = ccurl univ v (Y x) :=
  (MovingDomain.curlAt_comp (Y := id) (h.regAt hx) (h.det _ hx) .id hv).trans curlAt_id

lemma ccurl_put_image (hv : RegularOn v S) (hx : x ∈ S) :
    ccurl univ (put S Y v) (Y x) = curlAt Y v x := by
  rw [ccurl_eq_axial, h.jacobianWithin_put_image hv hx, curlAt]

lemma ccurl_put (hk : Inset S K) (hv : RegularOn v S) (hi : Inside S K v) :
    ccurl univ (put S Y v) = put S Y (curlAt Y v) := by
  symm
  apply h.put_unique (fun _ hx => h.ccurl_put_image hv hx)
  intro z hz
  exact (ccurl_congr (h.eventually_put_off hk hi hz)).trans (ccurl_const _ 0 _)

lemma divAt_comp (hx : x ∈ S) (hv : RegularAt v (Y x)) :
    divAt Y (v ∘ Y) x = cdiv univ v (Y x) :=
  (MovingDomain.divAt_comp (Y := id) (h.regAt hx) (h.det _ hx) .id hv).trans divAt_id

lemma cdiv_put_image (hv : RegularOn v S) (hx : x ∈ S) :
    cdiv univ (put S Y v) (Y x) = divAt Y v x := by
  rw [← trace_jacobianWithin, h.jacobianWithin_put_image hv hx, divAt]

lemma cdiv_put (hk : Inset S K) (hv : RegularOn v S) (hi : Inside S K v) :
    cdiv univ (put S Y v) = put S Y (divAt Y v) := by
  symm
  apply h.put_unique (fun _ hx => h.cdiv_put_image hv hx)
  intro z hz
  exact (cdiv_congr (h.eventually_put_off hk hi hz)).trans (cdiv_const _ 0 _)

lemma gradAt_comp (hx : x ∈ S) (hv : RegularAt p (Y x)) :
    gradAt Y (p ∘ Y) x = cgrad univ p (Y x) :=
  (MovingDomain.gradAt_comp (Y := id) (h.regAt hx) (h.det _ hx) .id hv).trans gradAt_id

lemma cgrad_put_image (hv : RegularOn p S) (hx : x ∈ S) :
    cgrad univ (put S Y p) (Y x) = gradAt Y p x := by
  rw [← h.gradAt_comp hx (h.regularAt_put hv hx)]
  exact gradAt_congr .rfl (h.eventually_put _ hx)

lemma cgrad_put (hk : Inset S K) (hv : RegularOn p S) (hi : Inside S K p) :
    cgrad univ (put S Y p) = put S Y (gradAt Y p) := by
  symm
  apply h.put_unique (fun _ hx => h.cgrad_put_image hv hx)
  intro z hz
  exact (cgrad_congr (h.eventually_put_off hk hi hz)).trans (cgrad_const _ 0 _)

lemma div_curlAt (hv : RegularOn v S) (hx : x ∈ S) : divAt Y (curlAt Y v) x = 0 := by
  have he : curlAt Y v =ᶠ[𝓝 x] ccurl univ (put S Y v) ∘ Y :=
    mem_of_superset (h.nhds hx) fun _ hz => (h.ccurl_put_image hv hz).symm
  have hr := h.regularAt_put hv hx
  rw [divAt_congr .rfl he, h.divAt_comp hx hr.ccurl, hr.cdiv_ccurl]

lemma curl_gradAt (hp : RegularOn p S) (hx : x ∈ S) : curlAt Y (gradAt Y p) x = 0 := by
  have he : gradAt Y p =ᶠ[𝓝 x] cgrad univ (put S Y p) ∘ Y :=
    mem_of_superset (h.nhds hx) fun _ hz => (h.cgrad_put_image hp hz).symm
  have hr := h.regularAt_put hp hx
  rw [curlAt_congr .rfl he, h.curlAt_comp hx hr.cgrad, hr.ccurl_cgrad]

end SpatialIntegral.IsChange

namespace MovingDomain

/-! ## Piola -/

lemma piola_div (hy : RegularAt Y x) (hd : (jacobianWithin univ Y x).det ≠ 0) (hv : RegularAt v x) :
    cdiv univ (fun z => (jacobianWithin univ Y z).adjugate *ᵥ v z) x =
      (jacobianWithin univ Y x).det * divAt Y v x := by
  rw [cdiv_piola hy hv, Matrix.trace_mul_comm, adj_of_det_ne hd, Matrix.mul_smul,
    Matrix.trace_smul, divAt, jacAt, smul_eq_mul]

lemma piola_curl (hy : RegularAt Y x) (hd : (jacobianWithin univ Y x).det ≠ 0) (hv : RegularAt v x) :
    ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v z) x =
      (jacobianWithin univ Y x).adjugate *ᵥ curlAt Y v x := by
  rw [ccurl_jacobianWithin_transpose hy hv, curlAt, ← axial_pull, mul_assoc, jacAt_right hd]

namespace Place

lemma adjugate (h : Place S Y) (hx : x ∈ S) :
    (jacobianWithin univ Y x).adjugate = (jacobianWithin univ Y x)⁻¹ :=
  (inv_of_det_one (h.vol _ hx)).symm

lemma div_pull (h : Place S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    cdiv univ (fun z => (jacobianWithin univ Y z)⁻¹ *ᵥ v z) x = divAt Y v x := by
  have he : (fun z => (jacobianWithin univ Y z)⁻¹ *ᵥ v z) =ᶠ[𝓝 x]
      (fun z => (jacobianWithin univ Y z).adjugate *ᵥ v z) :=
    mem_of_superset (h.nhds hx) fun z hz => by dsimp; rw [h.adjugate hz]
  rw [cdiv_congr he, piola_div (h.regAt hx) (h.det _ hx) hv, h.vol _ hx, one_mul]

lemma curl_pull (h : Place S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v z) x =
      (jacobianWithin univ Y x)⁻¹ *ᵥ curlAt Y v x := by
  rw [piola_curl (h.regAt hx) (h.det _ hx) hv, h.adjugate hx]

lemma curl_unpull (h : Place S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    jacobianWithin univ Y x *ᵥ ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v z) x =
      curlAt Y v x := by
  rw [h.curl_pull hv hx, mulVec_inv _ (h.det _ hx).isUnit]

lemma sdiv_pull (h : Place S Y) (hσ : RegularAt σ x) (hx : x ∈ S) (i) :
    cdiv univ (fun z => (σ z * ((jacobianWithin univ Y z)⁻¹)ᵀ) i) x = sdivAt Y σ x i := by
  have he (z) : (σ z * ((jacobianWithin univ Y z)⁻¹)ᵀ) i = (jacobianWithin univ Y z)⁻¹ *ᵥ σ z i :=
    Matrix.vecMul_transpose _ _
  simp_rw [he]
  exact h.div_pull (hσ.rowApply i) hx

end Place

end MovingDomain

end

/-!
## The launch law (label curl datum)
-/

namespace MovingDomain

variable {Ω D : Set AsymptoticVector3}
  {Y Z v w m n : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

namespace Launch

lemma mono (h : Launch Ω Y v m) (ho : OpenRep D) (hs : D ⊆ Ω) :
    Launch D Y v m where
  place := h.place.mono ho hs
  reg := h.reg.mono hs
  reg_m := h.reg_m.mono hs
  curl _ hx := h.curl _ (hs hx)

lemma of_curl (h : Place Ω Y) (hv : RegularOn v Ω) (hm : RegularOn m Ω)
    (he : ∀ x ∈ Ω, curlAt Y v x = jacobianWithin univ Y x *ᵥ ccurl univ m x) :
    Launch Ω Y v m where
  place := h
  reg := hv
  reg_m := hm
  curl x hx := by
    rw [h.curl_pull (hv.regAt (h.nhds hx)) hx, he x hx, inv_mulVec _ (h.det x hx).isUnit]

lemma curl_eq (h : Launch Ω Y v m) (hx : x ∈ Ω) :
    curlAt Y v x = jacobianWithin univ Y x *ᵥ ccurl univ m x := by
  rw [← h.curl x hx, h.place.curl_unpull (h.reg.regAt (h.place.nhds hx)) hx]

lemma congr (h : Launch Ω Y v m) (hy : EqOn Z Y Ω) (hv : EqOn w v Ω)
    (hm : EqOn n m Ω) : Launch Ω Z w n := by
  apply of_curl (h.place.congr hy) (h.reg.congr hv) (h.reg_m.congr hm)
  intro x hx
  have ho := h.place.nhds hx
  rw [curlAt_congr (hy.eventuallyEq_of_mem ho) (hv.eventuallyEq_of_mem ho), h.curl_eq hx,
    jacobianWithin_congr (hy.eventuallyEq_of_mem ho), ccurl_congr (hm.eventuallyEq_of_mem ho)]

lemma datum (h : Launch Ω Y v m) (hn : RegularOn n Ω) (he : EqOn (ccurl univ n) (ccurl univ m) Ω) :
    Launch Ω Y v n where
  place := h.place
  reg := h.reg
  reg_m := hn
  curl x hx := (h.curl x hx).trans (he hx).symm

lemma self (h : Place Ω Y) (hv : RegularOn v Ω) :
    Launch Ω Y v (fun x => (jacobianWithin univ Y x)ᵀ *ᵥ v x) where
  place := h
  reg := hv
  reg_m := (h.reg.jacobianWithin_univ h.isOpen).transpose.mulVec hv
  curl _ _ := rfl

lemma zero (h : Place Ω Y) : Launch Ω Y (fun _ => 0) (fun _ => 0) := by
  apply of_curl h (by fun_prop) (by fun_prop)
  intros
  rw [curlAt_const, ccurl_const, Matrix.mulVec_zero]

lemma add (h : Launch Ω Y v m) (g : Launch Ω Y w n) :
    Launch Ω Y (fun x => v x + w x) (fun x => m x + n x) := by
  apply of_curl h.place (h.reg.add g.reg) (h.reg_m.add g.reg_m)
  intro x hx
  have ho := h.place.nhds hx
  rw [curlAt_add (h.reg.regAt ho) (g.reg.regAt ho), h.curl_eq hx, g.curl_eq hx,
    (h.reg_m.regAt ho).ccurl_add (g.reg_m.regAt ho), Matrix.mulVec_add]

lemma sub (h : Launch Ω Y v m) (g : Launch Ω Y w n) :
    Launch Ω Y (fun x => v x - w x) (fun x => m x - n x) := by
  apply of_curl h.place (h.reg.sub g.reg) (h.reg_m.sub g.reg_m)
  intro x hx
  have ho := h.place.nhds hx
  rw [curlAt_sub (h.reg.regAt ho) (g.reg.regAt ho), h.curl_eq hx, g.curl_eq hx,
    (h.reg_m.regAt ho).ccurl_sub (g.reg_m.regAt ho), Matrix.mulVec_sub]

lemma smul (h : Launch Ω Y v m) (a : 𝓡) :
    Launch Ω Y (fun x => a • v x) (fun x => a • m x) := by
  have ha : RegularOn (fun _ => a) Ω := by fun_prop
  apply of_curl h.place (ha.smul h.reg) (ha.smul h.reg_m)
  intro x hx
  rw [curlAt_const_smul, h.curl_eq hx, ccurl_smul_post, Matrix.mulVec_smul]

lemma comp (h : Launch Ω Y v m) (g : Place D Z) (hg : MapsTo Z D Ω) :
    Launch D (Y ∘ Z) (v ∘ Z) (fun x => (jacobianWithin univ Z x)ᵀ *ᵥ m (Z x)) := by
  apply of_curl (v := v ∘ Z) (h.place.comp g hg) (h.reg.comp g.reg hg)
    ((g.reg.jacobianWithin_univ g.isOpen).transpose.mulVec (h.reg_m.comp g.reg hg))
  intro x hx
  have hy := h.place.regAt (hg hx)
  have ho := h.place.nhds (hg hx)
  rw [curlAt_comp (g.regAt hx) (g.det x hx) hy (h.reg.regAt ho), h.curl_eq (hg hx),
    ccurl_pull (g.regAt hx) (h.reg_m.regAt ho), jacobianWithin_comp hy.diff (g.regAt hx).diff,
    Matrix.mulVec_mulVec, mul_assoc, mul_adj_cancel (g.vol x hx), mul_one]

end Launch

end MovingDomain

end AsymptoticField

end

end OAI.Analysis
