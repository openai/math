module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt.BeltPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Keeping the C bearings off the scan cone

In the private disks there is a static margin for angular separation.
Work in the unboosted Cartesian frame. We at first retain only the null
equation (up to a small error). Thus proximity to resonance, by a sum
of squares, would put the test momentum well away from the scan
aperture: neither of the angular alternatives in `signal` holds.
Here we quantify this flat-space input (holding in particular at late
stages).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bearing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Glide ZoomCalc Ultra
open scoped Matrix

open scoped KBnd KArith

variable [Zoom]

def sq (q : KV 4) : K := q 1^2 + q 2^2 + q 3^2

lemma sq_nn (q : KV 4) : 0 ≤ sq q := by unfold sq; positivity

private theorem twist (x y z : K) :
    (z.cos*x + z.sin*y)^2 + (-z.sin*x + z.cos*y)^2 = x^2 + y^2 := by
  linear_combination (x^2+y^2) * z.sin_sq_add_cos_sq

private theorem wt {l u a : K} (hl : 0 ≤ l) (ha : a ∈ Set.Icc l u) (x : K) :
    (a*x)^2 ∈ Set.Icc (l^2*x^2) (u^2*x^2) := by
  rw [mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl ha.1 _) (by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl.trans ha.1) ha.2 _) (by positivity)⟩

section
open ZoomCalc.Cart
variable [Request] [Design] [Block] [Ridge] [Loop] [GenericAPI.SizeTheory]

lemma frame_sq {b : Belt} {w : ℝ} (s : b.Regular w) (t z : K) {p : KV 2} (h : size p ≤ 20)
    (q : KV 4) :
    sq ((b.frame t z p)ᵀ *ᵥ q) ∈ Set.Icc (0.25 * sq q) (1.21 * sq q) := by
  let r := b.toPolar p 0
  let y := b.toPolar p 1
  let x := z.cos*q 1 + z.sin*q 2
  let d := -z.sin*q 1 + z.cos*q 2
  let e := y.cos*x + y.sin*q 3
  let f := -y.sin*x + y.cos*q 3
  have norm : d^2+e^2+f^2 = sq q := by
    rw [add_assoc, twist x (q 3) y, ← add_assoc, add_comm (d^2), twist]
    rfl
  let u := r*y.cos/3
  let v := b.mag.scaleR (b.x p 0)
  let w' := r*b.mag.rad⁻¹
  have : sq ((b.frame t z p)ᵀ *ᵥ q) = (u*d)^2 + (v*e)^2 + (w'*f)^2 := by
    rw [sq, b.frame_eq, b.polar_eq]
    dsimp only [u,v,w',d,e,f,x,r,y]
    refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (·^2) ?_) (congrArg (·^2) ?_))
      (congrArg (·^2) ?_) <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
        Matrix.mul_diagonal, AxK.polarJac, rows4_0, rows4_1, rows4_2, rows4_3,
        vec4_1, vec4_2, vec4_3] <;> ring
  rw [this]
  have loc := Belt.atom (s.toPolar_near h)
  have near : |r - 3| ≤ 0.000001 := loc 0
  have y0 : |y - 0| ≤ 0.000001 := loc 1
  have U : u ∈ Set.Icc 0.5 1.1 := by
    dsimp only [u]
    kbnd [near,y0]
  have V : v ∈ Set.Icc 0.5 1.1 := by unfold v; kbnd [s.scaleR_bounds h]
  have W : w' ∈ Set.Icc 0.5 1.1 := by unfold w'; kbnd [near,s.rad_near]
  obtain ⟨d1,d2⟩ := wt (by kbnd []) U d
  obtain ⟨e1,e2⟩ := wt (by kbnd []) V e
  obtain ⟨f1,f2⟩ := wt (by kbnd []) W f
  exact ⟨by karith [norm,d1,e1,f1], by karith [norm,d2,e2,f2]⟩
end

def η : KMat 4 4 := Matrix.diagonal (vec4 (-1) 1 1 1)

def Flat (g : KMat 4 4) := ∀ i j, |(g - η) i j| ≤ 1e-12

lemma quad_η (q : KV 4) : q ⬝ᵥ η *ᵥ q = sq q - q 0^2 := by
  simp only [η,sq,dotProduct,Fin.sum_univ_four,Matrix.mulVec_diagonal,
    vec4_0,vec4_1,vec4_2,vec4_3]
  ring

lemma dot_eq (q : KV 4) : q ⬝ᵥ q = q 0^2 + sq q := by
  simp only [sq,dotProduct,Fin.sum_univ_four]; ring

lemma dot_lb (q : KV 4) (i) : q i^2 ≤ q ⬝ᵥ q := by
  rw [pow_two]
  exact Finset.single_le_sum (f:=fun i => q i*q i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

variable {q v : KV 4} {g : KMat 4 4}

lemma Flat.approx (h : Flat g) (hq : q ⬝ᵥ g *ᵥ q = 0) :
    |sq q - q 0^2| ≤ 16*(1e-12 * (q 0^2 + sq q)) := by
  rw [← dot_eq, ← quad_η, ← abs_neg, ← zero_sub, ← hq,
    ← dotProduct_sub, ← Matrix.sub_mulVec]
  conv_lhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, 1e-12 * (q ⬝ᵥ q) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [mul_left_comm, abs_mul]
      refine mul_le_mul (h i j) (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _) (by kbnd [])
      · karith [dot_lb q i, dot_lb q j, sq_nonneg (q i + q j)]
      · karith [dot_lb q i, dot_lb q j, sq_nonneg (q i - q j)]
    _ = _ := by rw [Fin.sum_univ_four,Fin.sum_univ_four]; ring

structure ScaleQ (q : KV 4) : Prop where
  time : |q 0| ∈ Set.Icc 0.49 1.11
  err : |sq q - q 0^2| ≤ 1e-8

lemma Flat.scaleQ (h : Flat g) (hq : q ⬝ᵥ g *ᵥ q = 0)
    (hs : sq q ∈ Set.Icc 0.25 1.21) : ScaleQ q := by
  obtain ⟨a,b⟩ := abs_le.mp (h.approx hq)
  have I : q 0^2 ∈ Set.Icc 0.249 1.211 :=
    ⟨by karith [b,hs.1], by karith [a,hs.2]⟩
  constructor
  · rw [← K.sqrt_sq_eq_abs]
    kbnd [I]
  · exact (h.approx hq).trans (by kbnd [I,hs])

structure Aim (v : KV 4) : Prop where
  time : v 0 ∈ Set.Icc 0.95 1.05
  axial : |v 1| ∈ Set.Icc 0.065 0.085
  err : |sq v - v 0^2| ≤ 1e-8

lemma Flat.aim (h : Flat g) (hv : v ⬝ᵥ g *ᵥ v = 0)
    (ht : v 0 ∈ Set.Icc 0.95 1.05) (hx : |v 1| ∈ Set.Icc 0.065 0.085) : Aim v := by
  have d : v 0^2 ≤ 1.2 := by kbnd [ht]
  have u : sq v ≤ 1.21 := by karith [d,(abs_le.mp (h.approx hv)).2]
  exact ⟨ht,hx,(h.approx hv).trans (by karith [d,u])⟩

lemma danger (a : Aim v) (s : ScaleQ q) (h : |q ⬝ᵥ v| ≤ 1e-6) :
    |q 1| ∈ Set.Icc 0.02 0.12 := by
  let x := v 0 • q + q 0 • v
  have e : sq x =
      (v 0)^2 * (sq q - q 0^2) + (q 0)^2 * (sq v - v 0^2) +
      2*v 0*q 0*(q ⬝ᵥ v) := by
    simp only [x,sq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dotProduct,Fin.sum_univ_four]
    ring
  have bound : sq x ≤ 3e-6 := by
    rw [e]; kbnd [a.time,s.time,a.err,s.err,h]
  have d : x 1^2 ≤ 3e-6 := by
    unfold sq at bound
    karith [bound,sq_nonneg (x 2), sq_nonneg (x 3)]
  have k : |x 1| ≤ 0.002 := by
    rw [← K.sqrt_sq_eq_abs]
    kbnd [d]
  rw [show q 1 = (x 1 - q 0 * v 1) / v 0 from
    (eq_div_iff (by kbnd [a.time])).2 (by rw [mul_comm];exact (add_sub_cancel_right ..).symm)]
  constructor
  · rw [abs_div, abs_sub_comm]
    refine le_trans ?_ (div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub ..) (abs_nonneg _))
    rw [abs_mul]
    kbnd [a.time,k,s.time,a.axial]
  · kbnd [a.time,k,s.time,a.axial]

lemma misses {X : KV 4} {a : Hall K}
    (radius : |Hall.radius X - 3| ≤ 1e-6)
    (ridge : |a.R X - 1/200| ≤ 1e-6)
    {ξ} (u : ξ ⬝ᵥ ξ = 1) (h : |Hall.pPhi X ξ / 3| ∈ Set.Icc 0.02 0.12)
    {μ} (hμ : μ ≤ 1e-3) : ¬a.Cone μ X ξ := by
  have i : |Hall.inclination X ξ| ∈ Set.Icc 0.019 0.13 := by
    unfold Hall.inclination Hall.length
    rw [u, show Hall.Scalar.sqrt (1:K) = 1 from K.sqrt_one,
      show Hall.pPhi X ξ = Hall.pPhi X ξ / 3 * 3 by ring,
      abs_div, abs_neg, abs_mul]
    kbnd [h,radius]
  have far : μ < |a.R X - Hall.inclination X ξ| := by
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by kbnd [hμ,i,ridge]) (abs_sub_abs_le_abs_sub ..)
  rintro ⟨_,f⟩
  obtain d | d := min_le_iff.mp (max_le_iff.mp f).2
  · exact far.not_ge d
  · karith [i.2,hμ,(max_le_iff.mp d).2]

section
variable [Request] [Design] [Block] [Ridge] [Loop]
open ZoomCalc.Cart

lemma cov_time (b : Belt) (t z p q) :
    ((b.frame t z p)ᵀ *ᵥ q) 0 = K.real (√3) * q 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
    Belt.frame_zero, AxK.dt, vec4_0, vec4_1, vec4_2, vec4_3, mul_one, mul_zero, zero_mul, add_zero]

lemma cov_axis (b : Belt) (t z p q) :
    ((b.frame t z p)ᵀ *ᵥ q) 1 = q ⬝ᵥ AxK.axis (b.send t z p) / 3 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Belt.frame_one,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cov_phi (b : Belt) (t z p q) :
    ((b.frame t z p)ᵀ *ᵥ q) 1 =
      Hall.pPhi (b.send t z p) (Hall.spatialPart q) / 3 := by
  rw [cov_axis]
  congr 1
  simp only [dotProduct,Fin.sum_univ_four,AxK.axis,Hall.pPhi,vec4_0,vec4_1,vec4_2,vec4_3,
    Hall.spatialPart]
  ring!

variable [GenericAPI.SizeTheory]

/-- Cone test for an aiming ray. No sign hypothesis on root. -/
lemma clear {b : Belt} {w} (s : b.Regular w) {t z : K} {p : KV 2} (h : size p ≤ 20)
    {μ} (hμ : μ ≤ 1e-3) {a : Hall K} (scale : a.s = b.mag.s)
    (u : Hall.spatialPart q ⬝ᵥ Hall.spatialPart q = 1)
    (cone : a.Cone μ (b.send t z p) (Hall.spatialPart q))
    (d : Flat g)
    (null : let Q := (b.frame t z p)ᵀ *ᵥ q; Q ⬝ᵥ g *ᵥ Q = 0)
    (aim : Aim v) :
    1e-6 < |q ⬝ᵥ b.frame t z p *ᵥ v| ∧ q ⬝ᵥ q ≤ 4 := by
  have eq : sq q = 1 := by
    rw [← u]
    simp only [sq,pow_two,dotProduct,Fin.sum_univ_three]
    rfl
  have k := d.scaleQ null (by simpa only [eq,mul_one] using frame_sq s t z h q)
  constructor
  · by_contra! bad
    refine misses ?_ ?_ u ?_ hμ cone
    · exact (s.send_near t z h).1
    · rw [Hall.R,scale]
      exact s.ridge t z h
    · rw [← cov_phi]
      exact danger aim k (by rw [dotProduct_comm, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_comm]; exact bad)
  · have bnd := k.time
    rw [dot_eq,eq]
    rw [show q 0 = ((b.frame t z p)ᵀ *ᵥ q) 0 / K.sqrt 3 by
      rw [cov_time,Belt.rt3,mul_div_cancel_left₀ _ (by kbnd [])]]
    kbnd [bnd]

end

lemma dot_pull (F : KMat 4 4) (u v : KV 4) :
    (Fᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ F *ᵥ v := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

lemma quad_pull {F : KMat 4 4} (h : IsUnit F.det) :
    (Fᵀ *ᵥ q) ⬝ᵥ (Fᵀ * g * F)⁻¹ *ᵥ Fᵀ *ᵥ q = q ⬝ᵥ g⁻¹ *ᵥ q := by
  have ht : IsUnit Fᵀ.det := by rwa [Matrix.det_transpose]
  rw [dot_pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec,
    ← mul_assoc, Matrix.mul_nonsing_inv _ h, one_mul, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.nonsing_inv_mul _ ht, mul_one]

structure OnCourse (g : KMat 4 4) (v : KV 4) (b ε : K) : Prop where
  small : ε ≤ 1e-12
  nonneg : 0 ≤ ε
  near (i j) : |(g-η) i j| ≤ ε
  inv : Flat g⁻¹
  null : v ⬝ᵥ g *ᵥ v = 0
  time : |v 0 - 1| ≤ ε
  yaw : |v 1 - b| ≤ ε
  pitch : b ∈ Set.Icc (-0.08) (-0.07)

namespace OnCourse
variable {b ε : K} (h : OnCourse g v b ε)
include h

lemma flat : Flat g := fun i j => (h.near i j).trans h.small

lemma aim : Aim v :=
  h.flat.aim h.null (by kbnd [h.time.trans h.small]) (by
    have : (v 1) ∈ Set.Icc (-0.085) (-0.065) := by
      constructor <;> obtain ⟨z,t⟩ := abs_le.mp (h.yaw.trans h.small)
      · karith [z, h.pitch.1]
      · karith [t, h.pitch.2]
    kbnd [this])

lemma bound (i) : |v i| ≤ 2 := by
  have : sq v ≤ 1.2 := by
    rw [← sub_add_cancel (sq v) (v 0^2)]
    kbnd [h.aim.err,h.aim.time]
  rw [← K.sqrt_sq_eq_abs]
  have d : v i^2 ≤ 3 := (dot_lb v i).trans (by rw [dot_eq];kbnd [this,h.aim.time])
  kbnd [d]

lemma pull (i) : |(g *ᵥ v) i - (η *ᵥ v) i| ≤ 8*ε := by
  rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
  calc
    |∑ j, (g - η) i j * v j| ≤ ∑ _ : Fin 4, ε * 2 := (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (h.near i j) (h.bound j) (abs_nonneg _) h.nonneg)
    _ = 8*ε := by rw [Fin.sum_univ_four]; ring

lemma forward : |(g *ᵥ v) 0 + 1| ≤ 9*ε := by
  obtain ⟨l,u⟩ := abs_le.mp (h.pull 0)
  simp only [η,Matrix.mulVec_diagonal,vec4_0] at l u
  obtain ⟨l',u'⟩ := abs_le.mp h.time
  exact abs_le.mpr ⟨by karith [l,u'], by karith [u,l']⟩

lemma yawing : |(g *ᵥ v) 1 - b| ≤ 9*ε := by
  obtain ⟨l,u⟩ := abs_le.mp (h.pull 1)
  simp only [η,Matrix.mulVec_diagonal,vec4_1] at l u
  obtain ⟨l',u'⟩ := abs_le.mp h.yaw
  exact abs_le.mpr ⟨by karith [l,l'], by karith [u,u']⟩

lemma field_sq : sq (g *ᵥ v) ≤ 27 := by
  have f (i : Fin 4) (hi : (η *ᵥ v) i = v i) : |(g *ᵥ v) i| ≤ 3 := by
    rw [← sub_add_cancel ((g *ᵥ v) i) ((η *ᵥ v) i)]
    kbnd [h.bound i, hi, (h.pull i).trans
      (show 8*ε ≤ 1 from by karith [h.small])]
  have b1 := f 1 (by rw [η,Matrix.mulVec_diagonal,vec4_1,one_mul])
  have b2 := f 2 (by rw [η,Matrix.mulVec_diagonal,vec4_2,one_mul])
  have b3 := f 3 (by rw [η,Matrix.mulVec_diagonal,vec4_3,one_mul])
  unfold sq; kbnd [b1,b2,b3]
end OnCourse

/-- Bearing diagnostics in Cartesian coordinates. -/
structure Yaw (X Q : KV 4) (b ε : K) : Prop where
  small : ε ≤ 1e-10
  pitch : b ∈ Set.Icc (-0.08) (-0.07)
  forward : |K.sqrt 3 * Q 0 + 1| ≤ ε
  axial : |Q ⬝ᵥ AxK.axis X / 3 - b| ≤ ε

structure Stamp (a : Hall K) (X : KV 4) (g : KMat 4 4) (V : KV 4) (b ε : K) : Prop where
  yaw : Yaw X (g *ᵥ V) b ε
  momentum : sq (g *ᵥ V) ≤ 108
  time : V 0 ∈ Set.Icc 1.6 1.9
  clock : g⁻¹ 0 0 ∈ Set.Icc (-4) (-2)
  clear {μ} : μ ≤ 1e-3 → ∀ {q}, Hall.spatialPart q ⬝ᵥ Hall.spatialPart q = 1 →
    a.Cone μ X (Hall.spatialPart q) → q ⬝ᵥ g⁻¹ *ᵥ q = 0 →
    1e-6 < |q ⬝ᵥ V| ∧ q ⬝ᵥ q ≤ 4

section
variable [Request] [Design] [Block] [Ridge] [Loop]
open ZoomCalc.Cart

lemma velocity_time (b : Belt) (t z p v) :
    (b.frame t z p *ᵥ v) 0 = K.sqrt 3 * v 0 := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four,b.frame_eq,Matrix.mul_diagonal,
    AxK.polarJac,rows4_0,vec4_0,vec4_1,vec4_2,vec4_3,Belt.rt3,one_mul, zero_mul, add_zero]

lemma time_cov (b : Belt) (t z p) (x : K) :
    (b.frame t z p)ᵀ *ᵥ Pi.single 0 x = Pi.single 0 (K.sqrt 3 * x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply,Matrix.transpose_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [b.frame_eq,Matrix.mul_diagonal]
  simp only [AxK.polarJac,rows4_0]
  fin_cases i <;> simp [vec4_0,vec4_1,vec4_2,vec4_3,Belt.rt3]

variable [GenericAPI.SizeTheory]

lemma OnCourse.stamp
    {b : Belt} {w} (s : b.Regular w) {t z : K} {p : KV 2} (h : size p ≤ 20)
    {a : Hall K} (scale : a.s = b.mag.s) {β ε}
    (d : let F := b.frame t z p; OnCourse (Fᵀ * g * F) v β ε) :
    Stamp a (b.send t z p) g (b.frame t z p *ᵥ v) β (9*ε) := by
  have hf := (s.frame_det t z h).ne_zero.isUnit
  have e : (b.frame t z p)ᵀ *ᵥ g *ᵥ b.frame t z p *ᵥ v =
      ((b.frame t z p)ᵀ * g * b.frame t z p) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  dsimp only at d
  refine ⟨⟨by karith [d.small], d.pitch, ?_,?_⟩, ?_,?_,?_,?_⟩
  · rw [← Belt.rt3, ← cov_time, e]
    exact d.forward
  · rw [← cov_axis, e]
    exact d.yawing
  · have a := (frame_sq s t z h (g *ᵥ b.frame t z p *ᵥ v)).1
    rw [e] at a
    karith [a,d.field_sq]
  · rw [velocity_time]; kbnd [d.aim.time]
  · have k := quad_pull (q := Pi.single 0 1) (g := g) hf
    rw [time_cov] at k
    simp only [Matrix.mulVec,single_dotProduct,dotProduct_single,mul_one,one_mul] at k
    rw [← k]
    have r := d.inv 0 0
    simp only [η,Matrix.sub_apply,Matrix.diagonal_apply_eq,vec4_0] at r
    kbnd [r]
  · intro μ hμ q u cone null
    exact clear s h hμ scale u cone d.inv ((quad_pull hf).trans null) d.aim

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bearing
