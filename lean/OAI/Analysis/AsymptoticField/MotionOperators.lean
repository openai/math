module

public import OAI.Analysis.AsymptoticField.LaunchDerivative
public import OAI.Analysis.AsymptoticField.Pushforward
import OAI.Analysis.AsymptoticField.MatrixNorm


open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Physical operators, parametrized
-/

section

variable [Scale]

variable {T : Type}
variable {S : Set (T × AsymptoticVector3)}
  {Y Z v w : T × AsymptoticVector3 → AsymptoticVector3} {x : T × AsymptoticVector3}
  {p : T × AsymptoticVector3 → 𝓡} {σ τ : T × AsymptoticVector3 → AsymptoticMatrix3}

/-- Label gradient of a scalar field. -/
def labelGrad (p : T × AsymptoticVector3 → 𝓡) (x : T × AsymptoticVector3) : AsymptoticVector3 :=
  cgrad univ (freeze p x.1) x.2

lemma gradY_eq :
    gradY Y p x = ((frame Y x)⁻¹)ᵀ *ᵥ labelGrad p x := rfl

lemma jacY_const (c : AsymptoticVector3) : jacY Y (fun _ => c) x = 0 :=
  jacAt_const (Y := freeze Y x.1) (x := x.2) c

lemma curlY_const (c : AsymptoticVector3) : curlY Y (fun _ => c) x = 0 :=
  curlAt_const (Y := freeze Y x.1) (x := x.2) c

lemma curlY_const_smul (v : T × AsymptoticVector3 → AsymptoticVector3) (a : 𝓡) :
    curlY Y (fun z => a • v z) x = a • curlY Y v x :=
  curlAt_const_smul (Y := freeze Y x.1) (x := x.2) (freeze v x.1) a

lemma divY_const (c : AsymptoticVector3) : divY Y (fun _ => c) x = 0 :=
  divAt_const (Y := freeze Y x.1) (x := x.2) c

lemma divY_const_smul (v : T × AsymptoticVector3 → AsymptoticVector3) (a : 𝓡) :
    divY Y (fun z => a • v z) x = a • divY Y v x :=
  divAt_const_smul (Y := freeze Y x.1) (x := x.2) (freeze v x.1) a

lemma sdivY_const (c : AsymptoticMatrix3) : sdivY Y (fun _ => c) x = 0 :=
  sdivAt_const (Y := freeze Y x.1) (x := x.2) c

lemma sdivY_const_smul (σ : T × AsymptoticVector3 → AsymptoticMatrix3) (a : 𝓡) :
    sdivY Y (fun z => a • σ z) x = a • sdivY Y σ x :=
  sdivAt_const_smul (Y := freeze Y x.1) (x := x.2) (freeze σ x.1) a

lemma freeze_jacY (t : T) :
    freeze (jacY Y v) t = jacAt (freeze Y t) (freeze v t) := rfl

lemma freeze_curlY (t : T) :
    freeze (curlY Y v) t = curlAt (freeze Y t) (freeze v t) := rfl

lemma freeze_divY (t : T) :
    freeze (divY Y v) t = divAt (freeze Y t) (freeze v t) := rfl

lemma freeze_gradY (t : T) :
    freeze (gradY Y p) t = gradAt (freeze Y t) (freeze p t) := rfl

lemma freeze_sdivY (t : T) :
    freeze (sdivY Y σ) t = sdivAt (freeze Y t) (freeze σ t) := rfl

lemma curlY_eq_zero : curlY Y v x = 0 ↔ (jacY Y v x).IsSymm := axial_eq_zero _

lemma jacY_along {p : T × AsymptoticVector3} {S} (h : IsChange S (freeze Y p.1)) (hp : p.2 ∈ S)
    (r : RegularAt (freeze w p.1) (Y p)) :
    jacY Y (w ∘ along Y) p = frame w (along Y p) := by
  change jacAt _ (freeze (w ∘ along Y) p.1) p.2 = _
  rw [show freeze (w ∘ along Y) p.1 = freeze w p.1 ∘ freeze Y p.1 from rfl]
  exact h.jacAt_comp hp r

variable [TopologicalSpace T] {K : Set (T × AsymptoticVector3)}

lemma jacY_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    jacY Y v x = jacY Z w x :=
  jacAt_congr (eventually_freeze hy) (eventually_freeze hv)

lemma curlY_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    curlY Y v x = curlY Z w x :=
  curlAt_congr (eventually_freeze hy) (eventually_freeze hv)

lemma divY_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    divY Y v x = divY Z w x :=
  divAt_congr (eventually_freeze hy) (eventually_freeze hv)

lemma sdivY_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : σ =ᶠ[𝓝 x] τ) :
    sdivY Y σ x = sdivY Z τ x :=
  sdivAt_congr (eventually_freeze hy) (eventually_freeze hv)

lemma Inside.curlY (h : Inside S K v) (ho : IsOpen (S \ K)) : Inside S K (curlY Y v) :=
  h.of_local ho fun _ _ he => (curlY_congr .rfl he).trans (curlY_const 0)

lemma Inside.sdivY (h : Inside S K σ) (ho : IsOpen (S \ K)) : Inside S K (sdivY Y σ) :=
  h.of_local ho fun _ _ he => (sdivY_congr .rfl he).trans (sdivY_const 0)

end

/-! ## Joint operations -/

section

variable [Scale]
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {S : Set (T × AsymptoticVector3)}
  {Y Z v w : T × AsymptoticVector3 → AsymptoticVector3} {x : T × AsymptoticVector3}
  {p : T × AsymptoticVector3 → 𝓡} {σ τ : T × AsymptoticVector3 → AsymptoticMatrix3}

lemma jacY_add (hv : RegularAt v x) (hw : RegularAt w x) :
    jacY Y (fun z => v z + w z) x = jacY Y v x + jacY Y w x :=
  jacAt_add (Y := freeze Y x.1) hv.freeze hw.freeze

lemma curlY_add (hv : RegularAt v x) (hw : RegularAt w x) :
    curlY Y (fun z => v z + w z) x = curlY Y v x + curlY Y w x :=
  curlAt_add (Y := freeze Y x.1) hv.freeze hw.freeze

lemma curlY_sub (hv : RegularAt v x) (hw : RegularAt w x) :
    curlY Y (fun z => v z - w z) x = curlY Y v x - curlY Y w x :=
  curlAt_sub (Y := freeze Y x.1) hv.freeze hw.freeze

lemma divY_add (hv : RegularAt v x) (hw : RegularAt w x) :
    divY Y (fun z => v z + w z) x = divY Y v x + divY Y w x :=
  divAt_add (Y := freeze Y x.1) hv.freeze hw.freeze

lemma divY_sub (hv : RegularAt v x) (hw : RegularAt w x) :
    divY Y (fun z => v z - w z) x = divY Y v x - divY Y w x :=
  divAt_sub (Y := freeze Y x.1) hv.freeze hw.freeze

lemma sdivY_add (hv : RegularAt σ x) (hw : RegularAt τ x) :
    sdivY Y (fun z => σ z + τ z) x = sdivY Y σ x + sdivY Y τ x :=
  sdivAt_add (Y := freeze Y x.1) hv.freeze hw.freeze

lemma sdivY_sub (hv : RegularAt σ x) (hw : RegularAt τ x) :
    sdivY Y (fun z => σ z - τ z) x = sdivY Y σ x - sdivY Y τ x :=
  sdivAt_sub (Y := freeze Y x.1) hv.freeze hw.freeze

lemma jacY_comp (hx : RegularAt Z x) (hd : (frame Z x).det ≠ 0)
    (hy : RegularAt Y (along Z x)) (hv : RegularAt v (along Z x)) :
    jacY (Y ∘ along Z) (v ∘ along Z) x = jacY Y v (along Z x) :=
  jacAt_comp (Y := freeze Y x.1) (v := freeze v x.1)
    hx.freeze hd hy.freeze hv.freeze

lemma curlY_comp (hx : RegularAt Z x) (hd : (frame Z x).det ≠ 0)
    (hy : RegularAt Y (along Z x)) (hv : RegularAt v (along Z x)) :
    curlY (Y ∘ along Z) (v ∘ along Z) x = curlY Y v (along Z x) :=
  curlAt_comp (Y := freeze Y x.1) (v := freeze v x.1)
    hx.freeze hd hy.freeze hv.freeze

lemma divY_comp (hx : RegularAt Z x) (hd : (frame Z x).det ≠ 0)
    (hy : RegularAt Y (along Z x)) (hv : RegularAt v (along Z x)) :
    divY (Y ∘ along Z) (v ∘ along Z) x = divY Y v (along Z x) :=
  divAt_comp (Y := freeze Y x.1) (v := freeze v x.1)
    hx.freeze hd hy.freeze hv.freeze

lemma sdivY_comp (hx : RegularAt Z x) (hd : (frame Z x).det ≠ 0)
    (hy : RegularAt Y (along Z x)) (hv : RegularAt σ (along Z x)) :
    sdivY (Y ∘ along Z) (σ ∘ along Z) x = sdivY Y σ (along Z x) :=
  sdivAt_comp (Y := freeze Y x.1) (σ := freeze σ x.1)
    hx.freeze hd hy.freeze hv.freeze

lemma jacY_mulVec (hv : RegularAt v x) (d : AsymptoticVector3) :
    jacY Y v x *ᵥ d = dirDerivWithin univ (0, (frame Y x)⁻¹ *ᵥ d) v x := by
  rw [jacY, ← Matrix.mulVec_mulVec, frame_mulVec hv]

lemma gradY_dotProduct (hp : RegularAt p x) (d : AsymptoticVector3) :
    gradY Y p x ⬝ᵥ d = dirDerivWithin univ (0, (frame Y x)⁻¹ *ᵥ d) p x := by
  rw [← dirDerivWithin_freeze hp, gradY, gradAt_dotProduct, frame]

lemma Travel.div_curlY (h : Travel S Y) (hv : RegularOn v S) (hx : x ∈ S) :
    divY Y (curlY Y v) x = 0 := by
  change freeze (divY Y (curlY Y v)) x.1 x.2 = 0
  rw [freeze_divY, freeze_curlY]
  exact (h.slice x.1).div_curlAt (hv.freeze x.1) hx

lemma Travel.curl_gradY (h : Travel S Y) (hp : RegularOn p S) (hx : x ∈ S) :
    curlY Y (gradY Y p) x = 0 := by
  change freeze (curlY Y (gradY Y p)) x.1 x.2 = 0
  rw [freeze_curlY, freeze_gradY]
  exact (h.slice x.1).curl_gradAt (hp.freeze x.1) hx

/-! ## Joint regularity -/

lemma labelGrad_apply (hp : RegularAt p x) (i) :
    labelGrad p x i = dirDerivWithin univ (0, asymptoticUnitVec i) p x := dirDerivWithin_freeze hp _

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.labelGrad (hp : RegularOn p S) (ho : IsOpen S) :
    RegularOn (labelGrad p) S := by
  apply RegularOn.pi
  intro i
  exact (hp.cds_univ ho [(0, asymptoticUnitVec i)]).congr fun x hx =>
    labelGrad_apply (hp.regAt (ho.mem_nhds hx)) i

lemma _root_.OAI.Analysis.AsymptoticField.RegularAt.labelGrad (hp : RegularAt p x) :
    RegularAt (labelGrad p) x := by
  obtain ⟨U, hu, hx, hr⟩ := hp
  exact ⟨_, hu, hx, hr.labelGrad hu⟩

variable [ModelVectorSpace T T₀]

lemma dirDerivWithin_labelGrad (hp : RegularAt p x) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (labelGrad p) x = labelGrad (dirDerivWithin univ d p) x := by
  ext i
  rw [← hp.labelGrad.cdr.dirDerivWithin_apply, labelGrad_apply (hp.cd d), hp.dirDerivWithin_comm]
  exact dirDerivWithin_congr (hp.eventually.mono fun _ hy => labelGrad_apply hy i) d

lemma Travel.reg_jacY (h : Travel S Y) (hv : RegularOn v S) :
    RegularOn (jacY Y v) S :=
  (hv.frame h.isOpen).matMul h.reg_inv

lemma Travel.reg_curlY (h : Travel S Y) (hv : RegularOn v S) :
    RegularOn (curlY Y v) S :=
  (h.reg_jacY hv).axial

lemma Travel.reg_divY (h : Travel S Y) (hv : RegularOn v S) :
    RegularOn (divY Y v) S :=
  (h.reg_jacY hv).trace

lemma Travel.reg_gradY (h : Travel S Y) (hv : RegularOn p S) :
    RegularOn (gradY Y p) S :=
  h.reg_inv.transpose.mulVec (hv.labelGrad h.isOpen)

lemma Travel.reg_sdivY (h : Travel S Y) (hv : RegularOn σ S) :
    RegularOn (sdivY Y σ) S :=
  RegularOn.pi fun i => h.reg_divY (hv.rowApply i)

/-! ## Differentiation -/

lemma dirDerivWithin_frame_inv (hy : RegularAt Y x)
    (hd : (frame Y x).det ≠ 0) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (fun z => (frame Y z)⁻¹) x =
      -((frame Y x)⁻¹ * jacY Y (dirDerivWithin univ d Y) x) := by
  rw [hy.frame.cdr.dirDerivWithin_matInv hd, dirDerivWithin_frame hy, mul_assoc, jacY]

lemma dirDerivWithin_jacY (hy : RegularAt Y x) (hd : (frame Y x).det ≠ 0) (hv : RegularAt v x)
    (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (jacY Y v) x =
      jacY Y (dirDerivWithin univ d v) x - jacY Y v x * jacY Y (dirDerivWithin univ d Y) x := by
  unfold jacY
  rw [hv.frame.cdr.dirDerivWithin_matMul (hy.frame.cdr.matInv hd), dirDerivWithin_frame hv,
    dirDerivWithin_frame_inv hy hd, mul_neg, ← mul_assoc, sub_eq_add_neg, jacY]

lemma dirDerivWithin_gradY (hy : RegularAt Y x) (hd : (frame Y x).det ≠ 0) (hp : RegularAt p x)
    (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (gradY Y p) x =
      gradY Y (dirDerivWithin univ d p) x - (jacY Y (dirDerivWithin univ d Y) x)ᵀ *ᵥ gradY Y p x := by
  have hi := hy.frame.cdr.matInv hd
  change dirDerivWithin univ d (fun z => ((frame Y z)⁻¹)ᵀ *ᵥ labelGrad p z) x = _
  rw [hi.transpose.dirDerivWithin_mulVec hp.labelGrad.cdr,
    hi.dirDerivWithin_transpose, dirDerivWithin_frame_inv hy hd,
    dirDerivWithin_labelGrad hp, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, sub_eq_add_neg, add_comm]
  rfl

lemma dirDerivWithin_divY (hy : RegularAt Y x) (hd : (frame Y x).det ≠ 0) (hv : RegularAt v x)
    (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (divY Y v) x =
      divY Y (dirDerivWithin univ d v) x -
        (jacY Y v x * jacY Y (dirDerivWithin univ d Y) x).trace := by
  have hj : RegularAt (jacY Y v) x := hv.frame.matMul (hy.frame.matInv hd)
  unfold divY
  rw [hj.cdr.dirDerivWithin_trace, dirDerivWithin_jacY hy hd hv, Matrix.trace_sub]

omit [ModelVectorSpace T T₀] in
lemma dirDerivWithin_axial {A : T → AsymptoticMatrix3} {z} (h : RegularAt A z) (d : T) :
    dirDerivWithin univ d (fun t => axial (A t)) z = axial (dirDerivWithin univ d A z) :=
  h.cdr.dirDerivWithin_clm ((axial_linear.mk' axial).mkContinuous 1 fun B =>
    (norm_axial_le B).trans (one_mul _).ge) _

lemma Travel.dirDerivWithin_det (h : Travel S Y) (hx : x ∈ S) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (fun z => (frame Y z).det) x =
      (frame Y x).det * divY Y (dirDerivWithin univ d Y) x := by
  rw [AsymptoticField.dirDerivWithin_det (h.regAt hx).frame.diff, dirDerivWithin_frame (h.regAt hx),
    Matrix.trace_mul_comm, adj_of_det_ne (h.det _ hx), Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, divY, jacY]

lemma Move.div_dirDerivWithin (h : Move S Y) (hx : x ∈ S) (d : T × AsymptoticVector3) :
    divY Y (dirDerivWithin univ d Y) x = 0 := by
  have he := h.dirDerivWithin_det_zero hx d
  rw [h.dirDerivWithin_det hx, h.vol _ hx, one_mul] at he
  exact he

end

/-! ## Time evolution -/

section

variable [Scale]
variable {S : Set (𝓡 × AsymptoticVector3)}
  {Y Z v w : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {x : 𝓡 × AsymptoticVector3}
  {p : 𝓡 × AsymptoticVector3 → 𝓡}

namespace Travel

lemma reg_dot (h : Travel S Y) : RegularOn (dot Y) S := h.reg.timeDot h.isOpen

lemma reg_strainY (h : Travel S Y) : RegularOn (strainY Y) S := h.reg_jacY h.reg_dot

lemma reg_recoil (h : Travel S Y) (hv : RegularOn v S) : RegularOn (recoil Y v) S :=
  (hv.timeDot h.isOpen).add (h.reg_strainY.mulVec hv)

lemma dot_frame (h : Travel S Y) (hx : x ∈ S) :
    dot (frame Y) x = strainY Y x * frame Y x := by
  rw [MovingDomain.dot_frame (h.regAt hx), strainY, jacY,
    Matrix.nonsing_inv_mul_cancel_right _ _ (h.det _ hx).isUnit]

lemma dot_frame_inv (h : Travel S Y) (hx : x ∈ S) :
    dot (fun z => (frame Y z)⁻¹) x = -((frame Y x)⁻¹ * strainY Y x) :=
  dirDerivWithin_frame_inv (h.regAt hx) (h.det _ hx) _

lemma dot_jacY (h : Travel S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    dot (jacY Y v) x = jacY Y (dot v) x - jacY Y v x * strainY Y x :=
  dirDerivWithin_jacY (h.regAt hx) (h.det _ hx) hv _

lemma dot_gradY (h : Travel S Y) (hp : RegularAt p x) (hx : x ∈ S) :
    dot (gradY Y p) x = gradY Y (dot p) x - (strainY Y x)ᵀ *ᵥ gradY Y p x :=
  dirDerivWithin_gradY (h.regAt hx) (h.det _ hx) hp _

lemma dot_divY (h : Travel S Y) (hv : RegularAt v x) (hx : x ∈ S) :
    dot (divY Y v) x = divY Y (dot v) x - (jacY Y v x * strainY Y x).trace :=
  dirDerivWithin_divY (h.regAt hx) (h.det _ hx) hv _

end Travel

lemma Move.div_dot (h : Move S Y) (hx : x ∈ S) : divY Y (dot Y) x = 0 := h.div_dirDerivWithin hx _

lemma Move.trace_strainY (h : Move S Y) (hx : x ∈ S) : (strainY Y x).trace = 0 :=
  h.div_dot hx

lemma strainY_congr (hy : Y =ᶠ[𝓝 x] Z) : strainY Y x = strainY Z x :=
  jacY_congr hy (eventually_dot hy)

lemma recoil_congr (hy : Y =ᶠ[𝓝 x] Z) (hv : v =ᶠ[𝓝 x] w) :
    recoil Y v x = recoil Z w x := by
  unfold recoil
  rw [dot_congr hv, strainY_congr hy, hv.self_of_nhds]

lemma recoil_zero : recoil Y (fun _ => 0) x = 0 := by
  rw [recoil, dot, dirDerivWithin_const, Matrix.mulVec_zero, add_zero]

lemma recoil_add (hv : RegularAt v x) (hw : RegularAt w x) :
    recoil Y (fun z => v z + w z) x = recoil Y v x + recoil Y w x := by
  unfold recoil dot
  rw [hv.cdr.dirDerivWithin_add hw.cdr, Matrix.mulVec_add]
  abel

lemma recoil_const_smul (v : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (a : 𝓡) :
    recoil Y (fun z => a • v z) x = a • recoil Y v x := by
  unfold recoil dot
  rw [dirDerivWithin_smul_post, Matrix.mulVec_smul, smul_add]

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
