module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Tone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Dawn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Optical input on a private disk

Resonant optics (end of ADS ttorus).

Take in a shell in Cartesian coordinates and its sharp class
in atlas coordinates. Compare with the meridian-cylinder model;
we spell out a geometric criterion on all chart relations,
and finally check it for the gear of the private disk. Gives the
`Dawn` provider.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false -- work in fixed context per section; helpers internal

@[expose] public section

noncomputable section

/-!
# Pitch windows

For the disk lanes we cut the incoming Hamiltonian down to
a neighborhood of a few resonances. A key calculation is the
relation of the *inclination* (momentum cosine in the lab)
to transverse momentum in the cylinder.
-/

section
namespace Pitch
open ZoomCalc
variable [Request] [Design] [Block]

def den (z : E) := Hall.radius z.1 * Hall.length z.2
def C (z : E) := Hall.inclination z.1 z.2
def D (z : E) := Hall.radial z.1 z.2

def p (z : E) := (C z - 1/200) * (1 - (C z)^2)
def score (z : E) := p z ^ 2 + D z ^ 2

def mask (u : K) (z : E) := K.smoothTransition (2 - score z / u)

abbrev ξ (z : E) := Hall.spatialPart z.1

theorem length_sq (x : KV 3) : Hall.length x ^ 2 = x ⬝ᵥ x :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem length_nonneg (x : KV 3) : 0 ≤ Hall.length x := K.sqrt_nonneg _

theorem length_bound (x : KV 3) (i) : |x i| ≤ Hall.length x := by
  apply le_of_sq_le_sq _ (length_nonneg _)
  rw [sq_abs,length_sq,sq]
  exact Finset.single_le_sum (f := fun i => x i * x i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem length_limited {x : KV 3} (l : Limited (Hall.length x)) : Limited x := by
  rw [limited_pi_iff]
  exact fun i => l.of_abs_le ((length_bound _ i).trans (le_abs_self _))

theorem den_nonneg (z) : 0 ≤ den z := mul_nonneg (length_nonneg _) (length_nonneg _)

theorem pPhi_le (z) : |Plate.pPhi z| ≤ den z := by
  apply le_of_sq_le_sq _ (den_nonneg _)
  generalize hx : ξ z = x
  generalize hy : z.2 = y
  change |ξ z 0*z.2 1 - ξ z 1*z.2 0| ^ 2 ≤ (Hall.length (ξ z) * Hall.length z.2)^2
  rw [hx,hy,sq_abs,mul_pow,length_sq,length_sq]
  unfold dotProduct
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  apply le_trans (b := (x 0*x 0 + x 1*x 1) * (y 0*y 0 + y 1*y 1))
  · linear_combination sq_nonneg (x 0*y 0 + x 1*y 1)
  · exact mul_le_mul (le_add_of_nonneg_right (mul_self_nonneg _))
      (le_add_of_nonneg_right (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))

theorem C_le (z) : |C z| ≤ 1 := by
  change |-Plate.pPhi z / den z| ≤ _
  rcases (den_nonneg z).eq_or_lt with e|e
  · simp [← e]
  rw [abs_div,abs_neg,abs_of_pos e,div_le_one e]
  exact pPhi_le z

theorem den_zoom (z) {r} (a : 0 < r) : den (Plate.zoom r z) = r * den z := by
  change Hall.radius z.1 * ((r • z.2) ⬝ᵥ (r • z.2)).sqrt = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc r,
    ← sq,K.sqrt_mul (sq_nonneg _),K.sqrt_sq a.le,mul_left_comm]
  rfl

theorem axial_zoom (z r) : Plate.pPhi (Plate.zoom r z) = r * Plate.pPhi z := by
  simp [Plate.pPhi,Hall.pPhi,Plate.zoom]
  ring

theorem C_zoom (z) {r} (a : 0 < r) : C (Plate.zoom r z) = C z := by
  change -Plate.pPhi _ / den _ = _
  rw [den_zoom _ a,axial_zoom,← mul_neg,mul_div_mul_left _ _ a.ne']; rfl

theorem D_zoom (z) {r} (a : 0 < r) : D (Plate.zoom r z) = D z := by
  change ξ z ⬝ᵥ (r • z.2) / den (Plate.zoom r z) = _
  rw [den_zoom _ a,dotProduct_smul,smul_eq_mul,mul_div_mul_left _ _ a.ne']; rfl

theorem zoom (u z) {r} (a : 0 < r) : mask u (Plate.zoom r z) = mask u z := by
  unfold mask score p
  rw [C_zoom _ a,D_zoom _ a]

def rotate (θ : K) (x : KV 3) :=
  triple (θ.cos*x 0 - θ.sin*x 1) (θ.sin*x 0 + θ.cos*x 1) (x 2)

theorem dot_rotate (θ x y) : rotate θ x ⬝ᵥ rotate θ y = x ⬝ᵥ y := by
  simp only [rotate,dotProduct,Fin.sum_univ_three,triple_0,triple_1,triple_2]
  linear_combination (x 0*y 0 + x 1*y 1) * θ.sin_sq_add_cos_sq

theorem length_rotate (θ x) : Hall.length (rotate θ x) = Hall.length x :=
  congrArg K.sqrt (dot_rotate θ x x)

theorem ξ_rot (t θ z) : ξ (Plate.rigid t θ z) = rotate θ (ξ z) := by
  rw [rigid_eq]; ext j; fin_cases j <;> rfl

theorem snd_rot (t θ z) : (Plate.rigid t θ z).2 = rotate θ z.2 := by rw [rigid_eq]; rfl

theorem den_rigid (t θ z) : den (Plate.rigid t θ z) = den z := by
  change Hall.length (ξ _) * Hall.length _ = _
  rw [ξ_rot,snd_rot,length_rotate,length_rotate]; rfl

theorem axial_rigid (t θ z) : Plate.pPhi (Plate.rigid t θ z) = Plate.pPhi z := by
  simp only [rigid_eq,Plate.pPhi,Hall.pPhi,basept_1,basept_2,triple_0,triple_1]
  linear_combination (z.1 1*z.2 1 - z.1 2*z.2 0) * θ.sin_sq_add_cos_sq

theorem rigid (u t θ z) : mask u (Plate.rigid t θ z) = mask u z := by
  have c : C (Plate.rigid t θ z) = C z := by
    change -Plate.pPhi _ / den _ = _
    rw [axial_rigid,den_rigid]; rfl
  have d : D (Plate.rigid t θ z) = D z := by
    change ξ _ ⬝ᵥ _ / den _ = _
    rw [den_rigid,ξ_rot,snd_rot,dot_rotate]; rfl
  unfold mask score p
  rw [c,d]

structure Thin (u : K) : Prop where
  pos : 0 < u
  sh : Shadows u 0
  exact : ExactPrice 0 u

theorem price (u z) : Price 0 (mask u z) :=
  Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)

/-- The mask covers the desired cone if its width dominates
both the aperture and the radial offset of the torus. -/
theorem covers {u} (k : Thin u) {a : Hall K} {v} {z : E}
    (h : a.Cone v z.1 z.2) (r : |a.R z.1 - 1 / 200| ≤ u)
    (w : v ≤ u) (s : 0 < a.s) (l : a.s ≤ 1) :
    mask u z = 1 := by
  obtain ⟨d,c⟩ := max_le_iff.mp (h.2.trans w)
  have d' : |D z| ≤ u :=
    ((div_le_iff₀ s).mp d).trans (mul_le_of_le_one_right k.pos.le l)
  have cp : |p z| ≤ 4 * u := by
    rw [p,abs_mul]
    have b := C_le z
    have bb := sq_le_sq.mpr (b.trans (le_abs_self _))
    rw [one_pow] at bb
    rw [abs_of_nonneg (sub_nonneg.mpr bb)]
    rcases min_le_iff.mp c with g | g
    · apply (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans
      change |a.R z.1 - C z| ≤ _ at g
      rw [abs_le] at r g ⊢
      constructor <;> linarith only [r,g]
    have j : 1 - |C z| ≤ u := (max_le_iff.mp g).2
    have s : 1 - C z ^ 2 ≤ 2 * u := by
      rw [← sq_abs]
      linarith only [j,sq_nonneg (1 - |C z|)]
    rw [show (4:K)*u = 2*(2*u) by ring]
    refine mul_le_mul ?_ s (sub_nonneg.mpr bb) (by norm_num)
    rw [abs_le] at b ⊢
    constructor <;> linarith only [b]
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_comm,div_le_iff₀ k.pos]
  have small := ((Shadows.ofNat 17).mul k.sh).lt Shadows.one (by norm_num)
  unfold score
  linarith only [sq_le_sq.mpr (d'.trans (le_abs_self _)),
    sq_le_sq.mpr (cp.trans (le_abs_self _)),
    mul_le_mul_of_nonneg_right small.le k.pos.le]

structure Warm (z : E) (c : ℝ) : Prop where
  inc : Shadows (C z) c
  d : Shadows (D z) 0
  type : c = 1 / 200 ∨ c ^ 2 = 1

theorem warm {u} (k : Thin u) {z} (h : mask u z ≠ 0) : ∃ c, Warm z c := by
  have l : 0 < 2 - score z / u :=
    lt_of_not_ge (fun e => h (K.smoothTransition.zero_of_nonpos e))
  rw [sub_pos,div_lt_iff₀ k.pos,score] at l
  have small {x} (a : x^2 ≤ 2*u) : Shadows x 0 := by
    have g : Shadows (2*u).sqrt 0 := by simpa using ((Shadows.ofNat 2).mul k.sh).sqrt
    apply g.of_abs_le
    apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
    rwa [sq_abs,K.sq_sqrt ((sq_nonneg _).trans a)]
  have d := small ((le_add_of_nonneg_left (sq_nonneg _)).trans l.le)
  have b := small ((le_add_of_nonneg_right (sq_nonneg _)).trans l.le)
  obtain ⟨_,c⟩ := Limited.one.of_abs_le ((C_le z).trans (le_abs_self _))
  refine ⟨_,c,d,?_⟩
  have e := ((c.sub (Shadows.one.div (.ofNat _) (by norm_num))).mul
    (Shadows.one.sub (c.pow _))).uniq b
  rcases mul_eq_zero.mp e with e|e
  · exact .inl (sub_eq_zero.mp e)
  exact .inr (sub_eq_zero.mp e).symm

namespace Warm
variable {z c} (p : Warm z c)
include p

theorem c_ne : c ≠ 0 := by
  intro e; have k := p.type; rw [e] at k; norm_num at k

theorem inc_ne : C z ≠ 0 := (p.inc.low p.c_ne).ne_zero

theorem axial : Plate.pPhi z ≠ 0 := by
  intro e; apply p.inc_ne
  change -Plate.pPhi _ / _ = 0
  rw [e,neg_zero,zero_div]

theorem zoom {r} (l : 0 < r) : Warm (Plate.zoom r z) c :=
  ⟨by rw [C_zoom _ l]; exact p.inc,by rw [D_zoom _ l]; exact p.d,p.type⟩

theorem den_unit (a : |Plate.pPhi z| = 1) : Shadows (den z) |c|⁻¹ := by
  have h := p.inc.abs.inv (abs_ne_zero.mpr p.c_ne)
  change Shadows |-Plate.pPhi _ / den _|⁻¹ _ at h
  rwa [abs_div,abs_neg,a,abs_of_nonneg (den_nonneg _),one_div,inv_inv] at h

theorem bounded (a : |Plate.pPhi z| = 1) (r : Shadows (Hall.radius z.1) 3) :
    Limited z.2 := by
  have h := (p.den_unit a).div r (by norm_num)
  rw [den,mul_div_cancel_left₀ _ (r.pos (by norm_num)).ne'] at h
  exact length_limited h.limited

theorem choose : ∃ (r : K) (i : Hand), 0 < r ∧ Plate.pPhi (Plate.zoom r z) = sign i := by
  rcases p.axial.lt_or_gt with n|n
  · refine ⟨-(Plate.pPhi z)⁻¹,1,neg_pos.mpr (inv_neg''.mpr n),?_⟩
    rw [axial_zoom,neg_mul,inv_mul_cancel₀ p.axial]; rfl
  · refine ⟨_,0,inv_pos.mpr n,?_⟩
    rw [axial_zoom,inv_mul_cancel₀ p.axial]; rfl

end Warm
end Pitch
end

section
namespace Tone
open ZoomCalc Glide Vortex
open scoped Matrix
variable [Request] [Design] [Block] [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [Belt.Geometry] [AxK.Theory]
variable (f : Tone) (i : Hand)

/-! ## Disk geometry at the block scale -/

abbrev back := f.belt.mag.rad

theorem s_pos : 0 < sZ := mon_pos _
theorem s_sh : Shadows sZ 0 := ((Price.mon _).high (by eprice [])).shadows

theorem back_sh : Shadows f.back 3 := by
  have h := (Shadows.ofNat 3).add (s_sh.mul (Shadows.real ridgeR))
  rw [zero_mul,add_zero] at h
  exact h

theorem polar_fee {v} (m : Cart.size v ≤ 20) (j) :
    Price DVal (f.belt.toPolar v j - vec2 f.back 0 j) := by
  have b := (Paper.Active.bounds.mp (f.regular.toPolar_bound m)).2 j
  have h := ((Price.mon DVal).mul (Price.real _)).of_abs_le (b.trans (le_abs_self _))
  rw [add_zero] at h; exact h

theorem polar_radius {v} (m : Cart.size v ≤ 20) :
    Shadows (f.belt.toPolar v 0) 3 := by
  have e : Shadows (f.belt.toPolar v 0 - f.back) 0 :=
    ((f.polar_fee m 0).high (by eprice [])).shadows
  simpa using e.add f.back_sh

theorem polar_lat {v} (m : Cart.size v ≤ 20) :
    Shadows (f.belt.toPolar v 1) 0 :=
  sub_zero (f.belt.toPolar v 1) ▸ ((f.polar_fee m 1).high (by eprice [])).shadows

theorem radius_send {v} (m : Cart.size v ≤ 20) (t y) :
    Hall.radius (f.belt.send t y v) = f.belt.toPolar v 0 := f.regular.srad_send _ _ m

theorem point_radius {Z} (m : Cart.size (f.coord Z) ≤ 20) (t y) :
    Shadows (Hall.radius (f.point Z t y)) 3 := by
  rw [point,f.radius_send m]; exact f.polar_radius m

theorem lab_radius {z} (x : pos z ∈ scope) :
    Shadows (Hall.radius (f.lab i z).1) 3 := by
  rw [lab_fst]
  exact f.point_radius ((f.coord_small (f.place_limited i x).price).trans (by norm_num)) ..

theorem ridge {v} (m : Cart.size v ≤ 20) (t y) :
    High 0 ((Hall.radius (f.belt.send t y v) - 3) / sZ - 1 / 200) := by
  rw [f.radius_send m]
  have b : f.back = 3 + sZ * (1/200) := by
    rw [back,Magnitude.rad,ridgeR,map_div₀,map_one,map_ofNat]; rfl
  have h : Price DVal (f.belt.toPolar v 0 - f.back) := f.polar_fee m 0
  rw [b, ← sub_sub] at h
  have a := (h.div (ExactPrice.mon sVal).low).high (show 0 < _ by eprice [])
  rwa [sub_div,mul_div_cancel_left₀ _ s_pos.ne'] at a

/-! ## Pitch versus transverse momentum -/

def plane (y : K) (p : KV 3) := y.cos * p 0 + y.sin * p 1
def east (y : K) (p : KV 3) := -y.sin * p 0 + y.cos * p 1
def out (y l : K) (p : KV 3) := l.cos * plane y p + l.sin * p 2
def north (y l : K) (p : KV 3) := -l.sin * plane y p + l.cos * p 2

theorem length_eq (p y l) : Hall.length p ^ 2 =
    east y p ^ 2 + (out y l p ^ 2 + north y l p ^ 2) := by
  rw [Pitch.length_sq,dotProduct,Fin.sum_univ_three]
  have k : out y l p ^ 2 + north y l p ^ 2 = plane y p ^ 2 + p 2 ^ 2 := by
    unfold out north
    linear_combination (plane y p ^ 2 + p 2 ^ 2) * l.sin_sq_add_cos_sq
  rw [k,plane,east]
  linear_combination -(p 0 ^ 2 + p 1 ^ 2) * y.sin_sq_add_cos_sq

section
variable (t y : K) (v : KV 2)

def framed (p : KV 3) := (f.belt.frame t y v)ᵀ *ᵥ Paper.bare p

theorem east_eq (p) :
    Hall.pPhi (f.belt.send t y v) p =
      f.belt.toPolar v 0 * (f.belt.toPolar v 1).cos * east y p := by
  let r := f.belt.toPolar v 0
  let l := f.belt.toPolar v 1
  change r*(l.cos*y.cos)*p 1 - r*(l.cos*y.sin)*p 0 = r*l.cos*_
  rw [east]; ring

theorem out_eq (p : KV 3) :
    Hall.spatialPart (f.belt.send t y v) ⬝ᵥ p =
      f.belt.toPolar v 0 * out y (f.belt.toPolar v 1) p := by
  let r := f.belt.toPolar v 0
  let l := f.belt.toPolar v 1
  rw [dotProduct,Fin.sum_univ_three]
  change r*(l.cos*y.cos)*p 0 + r*(l.cos*y.sin)*p 1 + r*l.sin*p 2 = r*out y l p
  rw [out,plane]; ring

theorem framed_out (p) : f.framed t y v p 2 =
    f.belt.mag.scaleR (f.belt.x v 0) * out y (f.belt.toPolar v 1) p := by
  rw [framed,Belt.frame,Matrix.transpose_mul,← Matrix.mulVec_mulVec]
  let u := (AxK.polarJac (f.belt.polar t y v))ᵀ *ᵥ Paper.bare p
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  change 0*u 0 + 0*u 1 + f.belt.mag.scaleR (f.belt.x v 0)*u 2 + 0*u 3 = _
  simp only [zero_mul,zero_add,add_zero]
  congr 1
  dsimp only [u]
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  let l := f.belt.toPolar v 1
  change 0*0 + l.cos*y.cos*p 0 + l.cos*y.sin*p 1 + l.sin*p 2 = out y l p
  rw [out,plane]; ring

theorem framed_north (p) : f.framed t y v p 3 =
    f.back⁻¹ * (f.belt.toPolar v 0 * north y (f.belt.toPolar v 1) p) := by
  rw [framed,Belt.frame,Matrix.transpose_mul,← Matrix.mulVec_mulVec]
  let u := (AxK.polarJac (f.belt.polar t y v))ᵀ *ᵥ Paper.bare p
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  change 0*u 0 + 0*u 1 + 0*u 2 + f.back⁻¹*u 3 = _
  simp only [zero_mul,zero_add]
  congr 1
  dsimp only [u]
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  let r := f.belt.toPolar v 0
  let l := f.belt.toPolar v 1
  change 0*0 + (-r*l.sin*y.cos)*p 0 + (-r*l.sin*y.sin)*p 1 +
    (r*l.cos)*p 2 = r*north y l p
  rw [north,plane]; ring

theorem scaleR_limited (m : Cart.size v ≤ 20) :
    Limited (f.belt.mag.scaleR (f.belt.x v 0)) := by
  obtain ⟨a,b⟩ := f.regular.scaleR_bounds m
  apply Limited.one.of_abs_le
  rw [abs_one,abs_le]
  exact ⟨le_trans (by norm_num) a,b.trans (by norm_num)⟩

def polarSq (p) := (f.framed t y v p 2)^2 + (f.framed t y v p 3)^2

theorem polar_shadow (m : Cart.size v ≤ 20) {z : E} {c}
    (x : z.1 = f.belt.send t y v) (k : Pitch.Warm z c) (p : |Plate.pPhi z| = 1) :
    Shadows (1 + 9 * f.polarSq t y v z.2) (|c|⁻¹ ^ 2) := by
  let r := f.belt.toPolar v 0
  let l := f.belt.toPolar v 1
  have a : Shadows r 3 := f.polar_radius m
  have b : Shadows l.cos 1 := by simpa using (f.polar_lat m).cos
  have e : Hall.radius z.1 = r := by rw [x,f.radius_send m]
  have d := k.den_unit p
  have n : Pitch.den z ≠ 0 := (d.low (inv_ne_zero (abs_ne_zero.mpr k.c_ne))).ne_zero
  have o : Shadows (r * out y l z.2) 0 := by
    have h := k.d.mul d
    change Shadows (Hall.spatialPart z.1 ⬝ᵥ z.2 / Pitch.den z * _) _ at h
    rwa [div_mul_cancel₀ _ n,zero_mul,x,out_eq] at h
  have os : Shadows (f.framed t y v z.2 2) 0 := by
    obtain ⟨_,s⟩ := f.scaleR_limited v m
    have h := s.mul (o.div a (by norm_num))
    rw [mul_div_cancel_left₀ _ (a.pos (by norm_num)).ne',zero_div,mul_zero] at h
    rw [framed_out]
    exact h
  have w : Shadows ((r * east y z.2)^2) 1 := by
    have h : |r * l.cos * east y z.2| = 1 := by
      rw [Plate.pPhi,x,east_eq] at p; exact p
    rw [mul_right_comm] at h
    have g : (r * east y z.2)^2 = 1 / l.cos^2 := by
      rw [eq_div_iff (pow_ne_zero _ (b.pos zero_lt_one).ne'), ← mul_pow, ← sq_abs,h,one_pow]
    rw [g]; simpa using Shadows.one.div (b.pow 2) (by norm_num)
  have nw : Shadows ((r * north y l z.2)^2) (|c|⁻¹ ^ 2 - 1) := by
    convert! ((d.pow 2).sub w).sub (o.pow 2) using 1
    · rw [Pitch.den,e,mul_pow r (Hall.length _),length_eq z.2 y l]
      ring
    · ring
  rw [polarSq,framed_north,mul_pow (f.back⁻¹)]
  have k := Shadows.one.add ((Shadows.ofNat 9).mul
    ((os.pow 2).add (((f.back_sh.inv (by norm_num)).pow 2).mul nw)))
  convert! k using 1
  ring

end

/-- Compare model kinetic energy to inclination. -/
theorem transverse {z} (a : z ∈ f.domain i) {c} (k : Pitch.Warm (f.lab i z) c)
    {u v} (m : f.Image i z u v) :
    1 + 2 * f.square i u v = |c|⁻¹ ^ 2 := by
  have n := a.1.1.ne'
  let w := Plate.zoom (P z)⁻¹ (f.lab i z)
  let b := f.coord (f.place i z)
  have bp := f.coord_small (f.place_limited i m.pos).price
  have p : |Plate.pPhi w| = 1 := by
    rw [Pitch.axial_zoom,f.pphi i m.pos,mul_left_comm,inv_mul_cancel₀ n,mul_one,sign_abs]
  have sh := f.polar_shadow _ _ b (bp.trans (by norm_num))
    (z := w) (f.lab_fst i z) (k.zoom (inv_pos.mpr a.1.1)) p
  have g : f.framed (f.time i z) (f.lon i z) b w.2 = f.oar i z := by
    have bare : Paper.bare w.2 = (P z)⁻¹ • Paper.bare (f.lab i z).2 := by
      ext j; fin_cases j
      · exact (mul_zero _).symm
      all_goals rfl
    have mat : f.belt.frame (f.time i z) (f.lon i z) b = f.belt.frame4 (f.flat i z).1 := by
      rw [Belt.frame4,bot_flat,flat_fst]; rfl
    rw [framed,bare,mat,Matrix.mulVec_smul,(f.active i m.pos).mom,
      f.oar_eq i n, inv_smul_smul₀ n]
  rw [polarSq,g] at sh
  symm
  apply sh.uniq
  convert! Shadows.one.add ((Shadows.ofNat 9).mul
    (((factor_sh.inv factor_pos.ne').pow 2).mul (((f.correction_sh i).pow 2).mul m.mer)))
    using 1
  · rw [← meridian_sq,dotProduct,Fin.sum_univ_two]
    change 1 + 9*((factor⁻¹*f.meridian i z 0)^2 + (factor⁻¹*f.meridian i z 1)^2) = _
    ring
  · rw [inv_pow,ff_sq]; ring

theorem thermal {z} (a : z ∈ f.domain i) {c} (k : Pitch.Warm (f.lab i z) c)
    (x : Price 0 (pos z)) : (f.model i).Hot z := by
  refine ⟨x,?_⟩
  obtain ⟨_,_,m⟩ := f.image i a
  have sh := m.y
  rw [f.transverse i a k m] at sh
  rcases k.type with h|h
  · rw [Real.sqrt_sq (by positivity),h] at sh
    right; convert! sh using 1; norm_num
  · rw [inv_pow,sq_abs,h] at sh
    left; convert! sh using 1; norm_num

/-! ## Sharp angles -/
open Pitch

theorem dotPrice {x y : KV 3} (a : Price 0 x) (b : Price 0 y) : Price 0 (x ⬝ᵥ y) := by
  rw [dotProduct,Fin.sum_univ_three]
  have h i := (a.apply i).mul (b.apply i)
  simpa using ((h 0).add (h 1)).add (h 2)

theorem length_exact {x : KV 3} (a : ExactPrice 0 x) : ExactPrice 0 (Hall.length x) := by
  constructor
  · simpa only [zero_div] using! (dotPrice a.price a.price).sqrt
  · intro k
    apply a.low
    rw [high_pi_iff]
    exact fun i => k.of_abs_le ((Pitch.length_bound _ i).trans (le_abs_self _))

theorem spatial_price {z} (a : z ∈ f.domain i) : Price 0 (ξ (f.lab i z)) :=
  (length_limited (f.lab_radius i a.2.1).limited).price

theorem momentum {z} (a : z ∈ f.domain i) : ExactPrice 0 (f.lab i z).2 :=
  Plate.mem_band.mp (f.band i a)

theorem space {z} (a : z ∈ f.domain i) : ExactPrice 0 (Hall.radius (f.lab i z).1) :=
  (f.lab_radius i a.2.1).exactPrice (by norm_num)

theorem norm {z} (a : z ∈ f.domain i) : ExactPrice 0 (Hall.length (f.lab i z).2) :=
  length_exact (f.momentum i a)

theorem denominator {z} (a : z ∈ f.domain i) : ExactPrice 0 (den (f.lab i z)) := by
  simpa using! (f.space i a).mul (f.norm i a)

theorem score_price {z} (a : z ∈ f.domain i) : Price 0 (score (f.lab i z)) := by
  have d : Price 0 (Pitch.D (f.lab i z)) := by
    simpa using! (dotPrice (f.spatial_price i a) (f.momentum i a).price).div (f.denominator i a).low
  have c := Price.one.of_abs_le ((C_le (f.lab i z)).trans (le_abs_self _))
  have b : Price 0 (1/200 : K) := (Shadows.one.div (.ofNat 200) (by norm_num)).price
  unfold score p
  simp only [sq]
  have s : Price 0 (Pitch.C (f.lab i z)*Pitch.C (f.lab i z)) := by simpa using c.mul c
  have k := (c.sub b).mul (Price.one.sub s)
  rw [add_zero] at k
  simpa using (k.mul k).add (d.mul d)

variable {f i}

theorem Shine.dot {u v : E → KV 3} (a : f.Shine i u) (b : f.Shine i v) :
    f.Shine i (fun z => u z ⬝ᵥ v z) := by
  simp only [dotProduct,Fin.sum_univ_three]
  have h j := (a.ap j).mul (b.ap j)
  exact ((h 0).add (h 1)).add (h 2)

theorem Shine.length {v : E → KV 3} (a : f.Shine i v)
    (d : ∀ z ∈ f.domain i, ExactPrice 0 (Hall.length (v z))) :
    f.Shine i (fun z => Hall.length (v z)) := by
  refine ⟨(a.dot a).lifts.sqrt,?_⟩
  intro z r
  have k {t} (h : t ∈ delta) : ExactPrice 0 (v (z t) ⬝ᵥ v (z t)) := by
    rw [← length_sq]
    simpa using (d _ (r.mem h)).pow 2
  exact ((a.dot a).arc r).sqrt (k zero_mem_delta).low
    (fun _ h => (k h).price.sub (k zero_mem_delta).price)

variable (i)

theorem Good.shineScore (g : f.Good) : f.Shine i (fun z => score (f.lab i z)) := by
  have l := g.shineLab (i := i)
  have a : f.Shine i (fun z => ξ (f.lab i z)) := by
    exact Shine.pi (fun j => ⟨l.lifts.fst.apply j.succ,fun r => (l.arc r).fst.apply j.succ⟩)
  have b : f.Shine i (fun z => (f.lab i z).2) :=
    ⟨l.lifts.snd,fun r => (l.arc r).snd⟩
  have k := (a.length (fun _ => f.space i)).mul (b.length (fun _ => f.norm i))
  have d := (a.dot b).div k (fun _ => f.denominator i)
  have ax : f.Shine i (fun z => Plate.pPhi (f.lab i z)) :=
    ((a.ap 0).mul (b.ap 1)).sub ((a.ap 1).mul (b.ap 0))
  have c : f.Shine i (fun z => Pitch.C (f.lab i z)) :=
    Shine.div ⟨ax.lifts.neg,fun r => (ax.arc r).neg⟩ k (fun _ => f.denominator i)
  simp only [score,p,sq]
  have s := (c.sub (.const (1/200))).mul ((Shine.const 1).sub (c.mul c))
  exact (s.mul s).add (d.mul d)

theorem Good.shineMask (g : f.Good) {u} (k : Thin u) :
    f.Shine i (fun z => mask u (f.lab i z)) := by
  have b := (Shine.const 2).sub ((g.shineScore i).divc u)
  refine ⟨b.lifts.smoothTransition,?_⟩
  intro z r
  apply (b.arc r).smoothTransition
  have m {t} (h : t ∈ delta) : Price 0 (2 - score (f.lab i (z t)) / u) :=
    (Price.ofNat _).sub (by simpa using (f.score_price i (r.mem h)).div k.exact.low)
  exact fun _ h => (m h).sub (m zero_mem_delta)

end Tone
end

section
namespace Tone
open ZoomCalc Glide Vortex
variable [Request] [Design] [Block] [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [Belt.Geometry] [AxK.Theory]
variable (f : Tone) (i : Hand)

/-! ## Disk energy -/

/-- Outside the wavetrain the energy must already be axisymmetric. -/
structure Gentle (T : Plate.Fn K) (w : ℝ) : Prop where
  regular : Plate.Regular w T
  quiet : ∀ {Z}, Cart.size (f.coord Z) ≤ 2 → ¬ Luma.Ring Z →
    ∀ {z}, z ∈ Plate.slit → ∀ {t y}, z.1 = f.point Z t y →
    ∀ a b, T (Plate.rigid a b z) = T z

abbrev spot (u : K) (z : E) := Pitch.mask u (f.lab i z)

def raw (T : Plate.Fn K) (z : E) := T (f.lab i z) - f.V i * P z
def excess (T : Plate.Fn K) (z : E) := f.raw i T z / (P z * f.c) - f.y i z

open scoped Classical in
def blend (u : K) (T : Plate.Fn K) (z : E) :=
  if pos z ∈ scope then (f.model i).H₀ z +
    f.spot i u z * (f.raw i T z - (f.model i).H₀ z) else 0

theorem paint (u T) {z} (x : pos z ∈ scope) : f.blend i u T z =
    (f.model i).H₀ z + f.spot i u z * (f.raw i T z - (f.model i).H₀ z) := ite_eq_left x

theorem spot_pair {z w} (x : pos z ∈ scope) (p : f.Pair i z w) (u) :
    f.spot i u w = f.spot i u z := by rw [spot,p.lab x,Pitch.rigid]

theorem slit {z} (x : pos z ∈ scope) (n : 0 < P z) : f.lab i z ∈ Plate.slit := by
  intro e
  have h := f.pphi i x
  rw [Plate.pPhi,e] at h
  simp only [Hall.pPhi,Pi.zero_apply,mul_zero,sub_self] at h
  exact mul_ne_zero (abs_ne_zero.mp ((sign_abs i).symm ▸ one_ne_zero)) n.ne' h.symm

theorem on_disk {z} (x : pos z ∈ scope) : Cart.size (f.coord (f.place i z)) ≤ 2 :=
  (f.coord_small (f.place_limited i x).price).trans (by norm_num)

namespace Good
variable {f} (g : f.Good) {w} {T} (h : f.Gentle T w) {u} (n : Pitch.Thin u)
include g

theorem c_pos : 0 < f.c := g.c.pos (mul_pos (by norm_num) speed_pos)

theorem owed (u T) {z} (m : z ∈ f.domain i) :
    f.blend i u T z = (f.model i).H₀ z + f.spot i u z * (P z * f.c * f.excess i T z) := by
  rw [paint _ _ _ _ m.2.1,excess,mul_sub (P z * f.c),mul_div_cancel₀ _ (mul_ne_zero m.1.1.ne' g.c_pos.ne')]
  rfl

include h

theorem conic (u) : Conic (f.blend i u T) := by
  intro z r p q
  by_cases x : pos z ∈ scope
  · have y : pos (Plate.zoom r z) ∈ scope := x
    rw [paint _ _ _ _ y,paint _ _ _ _ x,H_zoom _ _ q.ne']
    unfold raw spot
    rw [P_zoom,g.lab_zoom x,Pitch.zoom _ _ q,h.regular.conic (f.slit i x p) q]
    ring
  · simp [blend,pos_zoom,x]

theorem lifts : LiftsOn (f.excess i T) (f.domain i) :=
  let p := (f.shineP i).lifts
  let t := h.regular.lifts.comp g.shineLab.lifts (fun _ => f.band i)
  (((t.sub ((LiftsOn.const _).mul p)).div (p.mul (.const _))
    (fun _ m => mul_ne_zero m.1.1.ne' g.c_pos.ne')).sub (f.shineY i).lifts)

omit g
include n

theorem cold {z} (m : z ∈ f.domain i) (d : ¬(f.model i).Hot z) :
    ToricAt (f.blend i u T) z := by
  intro t a
  have x := m.2.1
  have p := f.pair_move i t a z
  rw [paint _ _ _ _ (f.domain_move i t a 0 m).2.1,paint _ _ _ _ x,H_move,
    f.spot_pair i x p]
  by_cases b : f.spot i u z = 0
  · simp [b]
  have o : ¬Luma.Ring (f.place i z) := by
    intro r
    obtain ⟨_,k⟩ := Pitch.warm n b
    exact d (f.thermal i m k (f.place_ring i x r))
  rw [raw,p.lab x,h.quiet (f.on_disk i x) o (f.slit i x m.1.1) (f.lab_fst i z)]
  rfl

include g
omit h

theorem shine (a : f.Shine i (f.excess i T)) : f.Shine i (f.blend i u T) :=
  let k := (f.shineH i).add ((g.shineMask i n).mul (((f.shineP i).mul (.const f.c)).mul a))
  ⟨k.lifts.congr (fun _ m => (g.owed i u T m).symm),
   fun r => (k.arc r).congr (fun _ d => (g.owed i u T (r.mem d)).symm)⟩

omit n

theorem paid (u T) {z} (m : z ∈ f.domain i)
    (p : Price gain (f.excess i T z / f.weight i z)) :
    Price (f.model i).pay ((f.blend i u T z - (f.model i).H₀ z) / f.weight i z) := by
  rw [g.owed i u T m,add_sub_cancel_left,mul_div_assoc,mul_div_assoc (P z*f.c)]
  exact ((Pitch.price ..).mul ((m.1.2.price.mul g.c.price).mul p)).mono
    ((f.pay_le i).trans (by eprice []))

end Good
end Tone
end

section
namespace Morning
open Ultra ZoomCalc Glide Vortex Stage Stage.Scenario
variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Belt.Geometry]
variable [AxK.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
variable [Aperture] [Silo.Vista] [Script] [Cap] [Echo]
variable [Desk] [Desk.Compact] [Scenario] [Ext.Bell] [AlmanacTables]
variable [Radii.Spec] [Ridge.Valid] [Loop.Layout] [Book] [WindowLaw] [IntegrationTheory]

variable [Aperture.Valid]

def margin := hall.aperture + 3/year.X
def maskWidth := |margin| + K.logSize⁻¹

theorem Start.aperture (st : Start) : Shadows hall.aperture 0 := by
  have w : Ev (0 ≤ Aperture.slow) := Aperture.Valid.bounds.mono fun k =>
    (one_div_nonneg.mpr (neg_nonneg.mpr (Real.log_neg d_pos d_lt_one).le)).trans k.1
  have r : Moderate Aperture.slow := by
    rw [moderate_iff]
    refine ⟨0,?_⟩
    exact (w.and (Aperture.Valid.small _ zero_lt_one)).mono fun k => by
      simpa only [abs_of_nonneg k.1,stepR_zero] using k.2
  have e : hall.aperture = K.of Aperture.slow := by
    change (if lane = .main then _ else _) = _
    rw [ite_eq_right st.1]
    apply congrArg K.of
    funext u
    change (if lane = .main then _ else (letI := world; Aperture.slow)) = _
    rw [ite_eq_right st.1,Scenario.actual st.early]
  rw [e,r.reads.shadows_iff,Metric.tendsto_nhds]
  intro ε a
  exact (w.and (Aperture.Valid.small _ (half_pos a))).mono fun k => by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg k.1]; exact k.2.trans_lt (half_lt_self a)

theorem margin_le : margin ≤ maskWidth :=
  (le_abs_self _).trans (le_add_of_nonneg_right (inv_nonneg.mpr K.logSize_pos.le))

theorem Start.thin (st : Start) : Pitch.Thin maskWidth := by
  have h : Shadows margin 0 := by
    rw [margin,st.X]
    have a := ((Price.ofNat 3).div (ExactPrice.mon (-(s 570 : ℝ))).low).high
      (show 0 < _ by eprice [])
    simpa using st.aperture.add a.shadows
  have l : Shadows K.logSize⁻¹ 0 := by
    rw [shadows_iff]
    intro ε a
    rw [map_zero,sub_zero,abs_of_pos (inv_pos.mpr K.logSize_pos),
      inv_lt_comm₀ K.logSize_pos ((Shadows.real _).pos a),← map_inv₀]
    exact K.real_lt_logSize _
  have p := inv_pos.mpr K.logSize_pos
  have m : Shadows maskWidth 0 := by simpa using! h.abs.add l
  refine ⟨add_pos_of_nonneg_of_pos (abs_nonneg _) p,m,m.price,?_⟩
  have k := ExactPrice.logSize.inv.low
  rw [neg_zero] at k
  apply k.of_abs_le
  rw [abs_of_pos p]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)

structure Entry (f : Tone) : Prop where
  start : Start
  disk : lane = .disk f.center
  good : f.Good

namespace Entry
variable {f} (e : Entry f)
include e

theorem band : belt = f.belt := by rw [e.start.base,e.disk]

theorem lamp {z : E} (w : Wanted z) {t y Z} (x : z.1 = f.point Z t y)
    (p : Price 0 Z) : Pitch.mask maskWidth z = 1 := by
  have b := f.coord_small p
  have k := (braces e.start.1 t y (length_bound b)).1
  rw [e.band] at k
  have l : clearance hall < hall.level z.1 := by
    rw [x]
    exact e.start.clearance_le.trans_lt ((lt_add_of_pos_right _
      (div_pos Echo.holds.regular.wide.pos (by norm_num))).trans_le k)
  have s : hall.s = sZ := by rw [hall_s,mag_eq e.start.early]; rfl
  have u := e.start.thin
  refine Pitch.covers u (w.2.resolve_right (not_le.mpr l)) ?_ margin_le
    (by rw [s]; exact Tone.s_pos)
    (by rw [s]; exact (Tone.s_sh.lt .one zero_lt_one).le)
  rw [x,Hall.R,s]
  exact ((f.ridge (b.trans (by norm_num)) t y).abs_lt u.exact.low).le.trans_eq
    (abs_of_pos u.pos)

theorem through {z} (w : Wanted z) :
    ∃ Z t y, Cart.size (f.coord Z) ≤ 2 ∧ z.1 = f.point Z t y := by
  have c := e.start.clearance_le
  change _ ≤ ann.wide at c
  have l : -ann.wide ≤ ann.level z.1 := (neg_le_neg c).trans w.1
  rw [Ann.level,Ann.x,disk_depth e.start.1,one_mul] at l
  have m : -(1.25 * ann.wide) ≤ ann.orient * (ann.pitch z.1 - ann.p₀) := by
    rw [disk_orient e.start.1,one_mul]
    have h := Echo.holds.regular
    linarith only [l,(abs_le.mp h.pdag).1,h.wide.pos,h.near_small,h.quiet_small]
  obtain ⟨r,⟨t,y,p⟩,_⟩ := Echo.holds.position.exterior m
  have b : Cart.size (belt.find z.1) ≤ 2 := by
    generalize belt.find z.1 = x at r ⊢
    rw [Paper.Active.bounds]
    refine ⟨by norm_num,fun j => ?_⟩
    have h : x j ^ 2 ≤ x ⬝ᵥ x := by
      rw [sq]
      exact Finset.single_le_sum (f := fun i => x i * x i) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    apply le_trans _ (r.le.trans (by norm_num))
    rw [length2]
    apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
    rwa [sq_abs,K.sq_sqrt ((sq_nonneg _).trans h)]
  refine ⟨f.rad⁻¹ • belt.find z.1,t,y,?_⟩
  rw [Tone.point,Tone.coord,smul_inv_smul₀ f.rad_pos.ne', ← e.band]
  exact ⟨b,p.symm⟩

theorem live {z : E} (w : Wanted z) {Z t y} (p : z.1 = f.point Z t y) (r : Luma.Ring Z) :
    Hot f.hub z := by
  have b := f.coord_small r.price
  obtain ⟨c,k⟩ := Pitch.warm e.start.thin (z := z) (by rw [e.lamp w p r.price]; exact one_ne_zero)
  obtain ⟨u,i,n,a⟩ := k.choose
  have h := k.zoom n
  have l := h.bounded (by rw [a,sign_abs])
    (show Shadows (Hall.radius z.1) 3 by
      rw [p]
      exact f.point_radius (b.trans (by norm_num)) ..)
  obtain ⟨x,m,px,q,j⟩ := e.good.hit (z := Plate.zoom u z) p r a l
  have t := f.room i m (f.thermal i m (q.symm ▸ h) j)
  have v := e.good.found (i := i) m.2.1
  rw [q] at v
  have d := f.zoom i v u⁻¹
  have eq : Plate.zoom u⁻¹ (Plate.zoom u z) = z :=
    Prod.ext rfl (inv_smul_smul₀ n.ne' z.2)
  rw [eq] at d
  refine ⟨i,_,by rw [e.band]; exact d,?_,?_⟩
  · rw [P_zoom,px,mul_one]; exact inv_pos.mpr n
  · rw [Rig.table_zoom _ (inv_ne_zero n.ne')]
    exact (e.good.clean i).bd.table_mono t (by norm_num)

theorem coat {T} (h : f.Gentle T (year.x * c 87)) :
    Coat T f.hub (fun i => f.blend i maskWidth T) where
  regular := h.regular
  cold z m w d := by
    obtain ⟨_,_,_,b,p⟩ := e.through w
    exact h.quiet b (fun r => d (e.live w p r)) m p
  agrees z _ w i x a n b := by
    have y : pos x ∈ Tone.scope := by
      have p : P (Plate.zoom (P x)⁻¹ x) = 1 := by rw [P_zoom,inv_mul_cancel₀ n.ne']
      have m := f.table_domain i (z := Plate.zoom (P x)⁻¹ x)
        ⟨p.symm ▸ zero_lt_one,p.symm ▸ ExactPrice.one⟩
        ((Rig.table_zoom _ (inv_ne_zero n.ne') _ _).mpr b)
      exact m.2.1
    rw [e.band] at a
    have q := e.good.lab_eq a
    subst z
    rw [Tone.paint _ _ _ _ y,Tone.spot,e.lamp w (f.lab_fst i x)
      (f.place_limited i y).price,one_mul,add_sub_cancel,Tone.raw]
    exact sub_add_cancel _ _

theorem reduce [Rule] [RuleForm] [FilterTheory] [RenderIntegrationTheory]
    [FourierTheory] [ReductionTheory] {T} (h : f.Gentle T (year.x * c 87))
    (a : ∀ i, (f.model i).Admits (f.blend i maskWidth T)) :
    ∃ H, Shiny date hall year H T :=
  Morning.reduce e.start (e.coat h) f.model
    (fun i => by rw [e.start.level_exact]; exact e.good.snug i)
    (fun i => by rw [e.start.mz_hall]; exact e.good.winding i)
    (fun i => e.good.clean i)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun i => e.good.sound i) a

end Entry
end Morning
end

/-! ## Phase class on the meridian cylinder

Arcs on ribbons, periodicity in three angles, trig in two angles:
inherit all of these from the shell down to the perturbed root.
-/

section
namespace Tone
open ZoomCalc Luma Glide Vortex
variable [Request] [Design] [Block]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]

/-- Composition principle when trig is given at fixed parameter. -/
theorem duet {φ : KV 2 → K → K} (h : ∀ a, Hol (φ a) (disc 0 0))
    (t : ∀ x ∈ disc 0 0, Trig (fun a => φ a x)) {u} (k : Trig u)
    (m : ∀ a, u a ∈ disc 0 0) : Trig (fun a => φ a (u a)) := by
  have atZ (a) : HolAt (φ a) 0 := ⟨_,h a⟩
  have j n (x : K) (b : x ∈ disc 0 0) : Trig (fun a => iterZ n (φ a) x (fun _ => 1)) := by
    induction n generalizing x with
    | zero => simpa only [iterZ_zero] using t x b
    | succ n ih =>
      simp only [iterZ_succ]
      have d (a) : HolAt (fun y => iterZ n (φ a) y (fun _ => 1)) x :=
        ⟨0,by rw [disc_eq b]; exact (h a).hol_iterZ_const (.disc ..) _ _⟩
      refine trig_of_limZ ?_ (fun a => ((d a).hasDifZ 1).limZ)
      rw [eventually_puncturedZ_zero_iff]
      refine ⟨1,fun y p _ => ((ih _ ?_).sub (ih x b)).const_smul _⟩
      rw [← disc_eq b]
      unfold disc
      simpa using p.high zero_lt_one
  refine trig_of_convs (fun _ => .sum fun n _ => .const_smul ?_ _)
    (fun a => (h a).convs_taylor_disc (m a))
  have r (a) := ((atZ a).iterZMultilinear n).map_smul_univ
    (fun _ => u a - 0) (fun _ => 1)
  simp only [smul_eq_mul,mul_one] at r
  change Trig (fun a => ((atZ a).iterZMultilinear n) _)
  simp_rw [r]
  exact Trig.mul (.prod (fun _ _ => k.sub (.const _))) (j _ _ (by simp))

/-- Lift two-phase increments (in cycles) to three-angle increments. -/
def silk (i : Hand) (a : KV 2) := triple (sign i * a i) 0 (sign i * a i.rev)

def pull (i : Hand) (n : Triple K) : KV 2 :=
  fun j => sign i * if i = j then n 0 else n 2

theorem pair_pull (i : Hand) (n : Triple K) (a) :
    waveZ n (silk i a) = waveZ (pull i n) a := by
  simp only [silk,waveZ,pairZ_pi,pairZ_k,Fin.sum_univ_two,Fin.sum_univ_three,
    triple_0,triple_1,triple_2,pull]
  congr 1
  fin_cases i
  · change n 0 * (_ * a 0) + _ + n 2 * (_ * a 1) = _ * n 0 * _ + _ * n 2 * _
    ring
  · change n 0 * (_ * a 1) + _ + n 2 * (_ * a 0) = _ * n 2 * _ + _ * n 0 * _
    ring

theorem pull_int (i : Hand) {n : Triple K} (h : CartInt n) : CartInt (pull i n) := by
  have s : IntK (sign i) := by unfold sign; split; exact .one; exact IntK.one.neg
  rw [cartInt_pi]
  intro j; rw [cartInt_k]
  unfold pull
  exact s.mul (by split <;> exact cartInt_k.mp (cartInt_pi.mp h _))

theorem unpull {i : Hand} {n : Triple K} (h : Limited (pull i n)) :
    Limited (n 0) ∧ Limited (n 2) := by
  rw [limited_pi_iff] at h
  have a := h i
  have b := h i.rev
  rw [pull,ite_eq_left rfl] at a
  rw [pull,ite_eq_right (by fin_cases i <;> decide)] at b
  unfold sign at a b
  split at a
  · rw [ite_eq_left ‹_›] at b
    simpa using And.intro a b
  · rw [ite_eq_right ‹_›] at b
    simpa using And.intro a.neg b.neg

variable [GenericTheory]

private theorem liftsSilk (i : Hand) : Lifts (silk i) := by
  apply LiftsOn.pi
  intro j; fin_cases j
  · exact (LiftsOn.const _).mul (LiftsOn.id.apply _)
  · exact .const _
  · exact (LiftsOn.const _).mul (LiftsOn.id.apply _)

private theorem interchange (g : KV 2 → Triple K → KC) (l : Lifts (Function.uncurry g)) (m n) :
    fourierCoeffZ (fun a => fourierCoeffZ (g a) n) m =
      fourierCoeffZ (fun b => fourierCoeffZ (fun a => g a b) m) n := by
  simp only [fourierCoeffZ_apply,smul_eq_mul, ← integralZ_const_mul_c]
  rw [integralZ_swap_finite]
  · simp_rw [mul_left_comm (waveZ (-m) _)]
  · exact (((LiftsOn.const _).pairZ LiftsOn.id.fst).wave).mul
      ((((LiftsOn.const _).pairZ LiftsOn.id.snd).wave).mul (l.mono (Set.subset_univ _)))

theorem spectrumPull (i : Hand) {g : Triple K → KC} (l : Lifts g) (p : PeriodicZ g)
    (w : ∀ x, Hol g (disc 0 x)) (t : ∀ x, Trig (fun a => g (x + silk i a)))
    {n} (h : CartInt n) (mode : fourierCoeffZ g n ≠ 0) :
    Limited (n 0) ∧ Price 0 (n 1) ∧ Limited (n 2) := by
  have b := (hol_iff_fourierCoeffZ l p).mp w n h mode
  rw [neg_zero] at b
  suffices Limited (pull i n) from ⟨(unpull this).1,b.apply _, (unpull this).2⟩
  by_contra k
  have m := pull_int i h
  have e x : fourierCoeffZ (fun a => g (x + silk i a)) (pull i n) = 0 :=
    by_contra fun h => k ((t x).limited m h)
  have a := interchange (fun a b => g (b + silk i a))
    (l.comp (LiftsOn.id.snd.add ((liftsSilk i).comp LiftsOn.id.fst
      (fun _ _ => trivial))) (fun _ _ => trivial)) (pull i n) n
  simp only [e,fourierCoeffZ_translate l p _ h,pair_pull] at a
  rw [fourierCoeffZ_waveZ_smul _ m m,ite_eq_left rfl,fourierCoeffZ_const _ h] at a
  exact mode (by simpa using a)

variable [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [AxK.Theory] [Belt.Geometry]
variable (f : Tone) (i : Hand)

structure Harmonic (H : E → K) : Prop where
  arc {z} : f.Ribbon i z → Arc (fun t => H (z t))
  deck {z} : z ∈ f.domain i → ∀ a, CartInt a → H (f.act i a z) = H z
  part {z} : z ∈ f.domain i → Trig (fun a => H (f.act i (silk i a) z))

namespace Harmonic
variable {f i}
variable {H G : E → K}

private theorem liftsAct (z) : Lifts (fun a => f.act i a z) := by
  have v : Lifts (fun a : Triple K => circle • a) := (LiftsOn.const _).smul .id
  have p := (LiftsOn.const (f.rig i).L).mul (v.apply 1)
  have q := (v.apply 0).sub p
  refine LiftsOn.pair ((LiftsOn.const z.1).add (LiftsOn.pi ?_)) (.const _)
  intro j; fin_cases j
  · have div {m : Triple K → K} (b : Lifts m) (k : K) : Lifts (fun a => m a / k) := by
      simp only [div_eq_mul_inv]
      exact b.mul (.const _)
    exact div (((v.apply 2).sub ((LiftsOn.const _).mul q)).sub
      ((LiftsOn.const _).mul p)) _
  · exact q
  · exact p
  · exact .const _

theorem hol (h : f.Harmonic i H) (g : f.Good) {z} (m : z ∈ f.domain i) :
    Hol H (disc 0 z) :=
  fun _ a d => h.arc (g.ribbon m a d)

theorem spectrum (h : f.Harmonic i H) (l : LiftsOn H (f.domain i))
    (g : f.Good) {z} (m : z ∈ f.domain i) {n} (k : CartInt n)
    (a : mode (f.act i) H n z ≠ 0) :
    Limited (n 0) ∧ Price 0 (n 1) ∧ Limited (n 2) := by
  refine spectrumPull i (l.ofK.comp (liftsAct z) (fun _ _ => f.domain_act i _ m)) ?_
    (fun _ _ e d => (h.arc (g.sweep m e d)).ofK) ?_ k a
  · intro x y k; dsimp only; rw [add_comm,act,Rig.act_add]
    exact congrArg _ (h.deck (f.domain_act i _ m) y k)
  · intro x; simp_rw [add_comm x,act,Rig.act_add]
    exact (h.part (f.domain_act i x m)).ofK

theorem fixed (h : f.Shine i H) (eq : ∀ z ∈ f.domain i, ∀ a, IntK (a 1) →
    H (f.act i a z) = H z) : f.Harmonic i H := by
  refine ⟨h.arc,fun m a k => eq _ m a (cartInt_k.mp (cartInt_pi.mp k 1)),?_⟩
  intro z m
  have b a := eq z m (silk i a) IntK.zero
  simp only [b]
  exact .const _

theorem const (x : K) : f.Harmonic i (fun _ => x) :=
  fixed (.const _) (fun _ _ _ _ => rfl)

theorem add (h : f.Harmonic i H) (g : f.Harmonic i G) : f.Harmonic i (fun z => H z + G z) :=
  ⟨fun r => (h.arc r).add (g.arc r),
   fun m a k => congrArg₂ _ (h.deck m a k) (g.deck m a k),fun m => (h.part m).add (g.part m)⟩

theorem mul (h : f.Harmonic i H) (g : f.Harmonic i G) : f.Harmonic i (fun z => H z * G z) :=
  ⟨fun r => (h.arc r).mul (g.arc r),
   fun m a k => congrArg₂ _ (h.deck m a k) (g.deck m a k),fun m => (h.part m).mul (g.part m)⟩

theorem congr (h : f.Harmonic i H) (e : Set.EqOn H G (f.domain i)) : f.Harmonic i G := by
  refine ⟨fun r => (h.arc r).congr (fun _ d => e (r.mem d)),
    fun m a k => (e (f.domain_act i a m)).symm.trans ((h.deck m a k).trans (e m)),?_⟩
  intro z m
  simp only [← e (f.domain_act i _ m)]
  exact h.part m

theorem limit {g : ℕ → E → K} (h : ∀ n, f.Harmonic i (g n))
    (c : ∀ z ∈ f.domain i, Convs (fun n => g n z) (H z)) : f.Harmonic i H := by
  refine ⟨fun r => arc_of_convs (fun n => (h n).arc r) (fun _ d => c _ (r.mem d)),?_,
    fun m => trig_of_convs (fun n => (h n).part m) (fun _ => c _ (f.domain_act i _ m))⟩
  intro z m a k
  exact ((c _ (f.domain_act i a m)).limZ.congr
    (.of_forall fun n => (h n).deck m a k)).uniq (c z m).limZ

end Harmonic

theorem harmonicSlope : f.Harmonic i (fun z => 1 / f.slope i z) := by
  have a : f.Shine i (f.slope i) := (Shine.const _).add ((Shine.const _).mul (f.shineY i))
  refine .fixed ((Shine.const _).div a (fun _ m => f.slope_exact i m)) ?_
  intro z _ b _
  rw [slope,act,Rig.act,Rig.translate,y_move]
  rfl

structure Spell (ψ : E → K → K) (ex : E → K) : Prop where
  good : f.Good
  test : ∀ z ∈ f.domain i, ∀ e, Price 0 e → ∃ δ g X, f.Test i z δ e (ψ z e) g X
  root : ∀ z ∈ f.domain i, Price 0 (ex z) ∧ ψ z (ex z) = 0 ∧
    0 ≤ f.V i + f.c * (f.y i z + ex z)
  arc {z e} : f.Ribbon i z → Arc e → Set.MapsTo e delta (disc 0 0) →
    Arc (fun t => ψ (z t) (e t))
  deck {z} : z ∈ f.domain i → ∀ a, CartInt a →
    ∀ e ∈ disc 0 0, ψ (f.act i a z) e = ψ z e
  part {z} : z ∈ f.domain i → ∀ e ∈ disc 0 0,
    Trig (fun a => ψ (f.act i (silk i a) z) e)

namespace Spell
variable {f i} {ψ ex} (h : f.Spell i ψ ex)
include h

theorem shell : f.Shell i ψ ex :=
  ⟨h.good,h.test,
   fun _ m _ a d => h.arc (h.good.ribbon m a.fst (fun _ k => (d k).1)) a.snd
     (fun _ k => (d k).2),h.root⟩

theorem hol {z} (m : z ∈ f.domain i) : Hol (ψ z) (disc 0 0) :=
  (h.shell.hol _ m).comp ((Hol.const _).pair .id) (fun _ d => ⟨by simp,d⟩)

theorem input {g} (a : f.Harmonic i g) (b : ∀ z ∈ f.domain i, g z ∈ disc 0 0) :
    f.Harmonic i (fun z => ψ z (g z)) := by
  refine ⟨fun r => h.arc r (a.arc r) (fun _ d => b _ (r.mem d)), ?_,
    fun m => duet (fun _ => h.hol (f.domain_act i _ m)) (h.part m)
      (a.part m) (fun _ => b _ (f.domain_act i _ m))⟩
  intro z m x k
  rw [a.deck m x k,h.deck m x k _ (b _ m)]

theorem song (n) : f.Harmonic i (f.iterate i ψ n) := by
  induction n with
  | zero =>
    exact (Harmonic.const 0).congr (fun _ _ => by rw [iterate])
  | succ n ih =>
    have p z (m : z ∈ f.domain i) : f.iterate i ψ n z ∈ disc 0 0 := by
      simpa [disc] using (h.shell.iterate_price m n).high gain_pos
    exact (ih.add ((h.input ih p).mul (f.harmonicSlope i))).congr
      (fun _ _ => by rw [iterate,step]; simp only [mul_one_div])

theorem rhythm : f.Harmonic i ex :=
  .limit h.song (fun _ m => h.shell.converges m)

end Spell

variable {f i}

theorem Spell.admits {T ψ w u} (h : f.Spell i ψ (f.excess i T)) (n : Pitch.Thin u)
    (g : f.Gentle T w) : (f.model i).Admits (f.blend i u T) := by
  have l := (h.good.shine i n ⟨h.good.lifts i g,h.rhythm.arc⟩).lifts
  have r : f.Harmonic i (f.blend i u T) :=
    let p := Harmonic.fixed (f.shineP i) (fun _ _ _ _ => rfl)
    let b := Harmonic.fixed (f.shineH i) (fun _ _ _ _ => f.H_move i ..)
    let t := Harmonic.fixed (h.good.shineMask i n)
      (fun _ m a k => f.spot_pair i m.2.1 (h.good.pair_act i a _ k) u)
    (b.add (t.mul ((p.mul (.const f.c)).mul h.rhythm))).congr
      (fun _ m => (h.good.owed i u T m).symm)
  exact ⟨h.good.conic i g u,fun _ m _ => r.deck m _,l,fun _ m => r.hol h.good m,
    fun _ m => h.good.paid i u T m (h.shell.price m),
    fun _ => Good.cold i g n, fun _ m _ => r.spectrum l h.good m⟩

variable (f i)

/-! ## Bring in the ring-class shell -/

abbrev wind := Round.wind

/-- Model-angle total phase (cycles). -/
def both (z : E) := fun j => pull i (f.angles i z) j / circle

def pre (z : E) := f.both i z - Luma.turn wind (f.place i z)

/-- Fiber phase contribution in the lab. -/
def song (z : E) := fun j =>
  f.time i z * (f.ν j / circle) + f.lon i z * (f.m j / circle)

private theorem cycleLow : Low 0 circle :=
  ((Shadows.ofNat 2).mul (Shadows.real Real.pi)).low (by positivity)

theorem hands (j) : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide

theorem phases (z) : f.both i z = f.song i z + twist wind (f.θ i z) := by
  have m (j) : f.m j ≠ 0 := (Round.axial_pos _ _).ne'
  have m₁ := m i; have m₂ := m i.rev
  have w : wind i ≠ 0 := (Round.wind_exact _).low.ne_zero
  have c := cycleLow.ne_zero
  have s : (sign i : K)^2 = 1 := by rw [← sq_abs,sign_abs,one_pow]
  have n : (sign i : K) ≠ 0 := abs_ne_zero.mp (by rw [sign_abs]; exact one_ne_zero)
  funext j
  change pull _ _ _ / _ = _ + _ + (z.1 2 / (sign i * wind i)) / circle * wind j
  unfold pull time lon V
  obtain rfl|rfl := hands i j
  · rw [ite_eq_left rfl]
    change sign _ * (z.1 1 + z.1 2) / _ = _
    field_simp
    clear * - s
    grind
  · rw [ite_eq_right (by fin_cases i <;> decide)]
    change sign _ * ((f.rig i).u * z.1 0 + _ * z.1 1 + _ * z.1 2) / _ = _
    dsimp only [rig,V]
    rw [sign_rev]
    field_simp
    clear * - s
    grind

theorem offset {z} (m : z ∈ f.domain i) : CartInt (f.song i z - f.pre i z) := by
  have p := (R_sh i m.2.1).pos zero_lt_one
  have r : Luma.radius (f.place i z) = R i (pos z) := by
    rw [Luma.radius,place_sq,K.sqrt_sq_eq_abs,abs_of_pos p]
  have w : CartInt wind := cartInt_pi.mpr fun _ => cartInt_k.mpr (Round.wind_int _)
  rw [pre,phases,add_sub_assoc,sub_add_eq_sub_sub,sub_self,zero_sub,neg_sub]
  exact turn_int w (by rw [r]; exact p.ne') (by rw [r]; rfl)

theorem curve_both {z} (r : f.Ribbon i z) : Arc (fun t => f.both i (z t)) := by
  have a := (f.shineAngles i).arc r
  intro j
  by_cases h : i = j
  · simp only [both,pull,ite_eq_left h]
    exact up ((Arc.const _).mul (a.apply _)) _
  · simp only [both,pull,ite_eq_right h]
    exact up ((Arc.const _).mul (a.apply _)) _

theorem high_both {z} (r : f.Ribbon i z) {t} (k : t ∈ delta) :
    High 0 (f.both i (z t) - f.both i (z 0)) := by
  rw [high_pi_iff]; intro j
  simp only [Pi.sub_apply,both,pull, ← sub_div,← mul_sub]
  split <;> exact (((sign_price _).mul_high ((r.angl k).apply _)).div cycleLow).mono (by simp)

theorem pull_silk (a) : pull i (silk i a) = a := by
  have s : sign i * sign i = (1:K) := by rw [← sq,← sq_abs,sign_abs,one_pow]
  funext j
  simp only [pull,silk,triple_0,triple_2]
  split <;> rw [← mul_assoc,s,one_mul]
  · subst j; rfl
  · rw [(hands i j).resolve_left (Ne.symm ‹_›)]

theorem Good.pre_act {f : Tone} (g : f.Good) (a : Triple K) (z) (k : IntK (a 1)) :
    f.pre i (f.act i a z) = f.pre i z + pull i a := by
  rw [pre,pre,(g.pair_act i a z k).place,sub_add_eq_add_sub]
  congr 1
  funext j
  simp only [both,g.angles_act,pull,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have c := cycleLow.ne_zero
  split <;> field_simp

theorem Good.covector_act {f : Tone} (g : f.Good) (a : Triple K) (z) (k : IntK (a 1)) (δ e) :
    f.covector i δ (f.act i a z) e = f.covector i δ z e := by
  rw [covector,covector,(g.pair_act i a z k).meridian,drop,act,Rig.act,Rig.translate,y_move]
  rfl

theorem covector_arc (δ) {z e} (r : f.Ribbon i z) (a : Arc e) :
    Arc (fun t => f.covector i δ (z t) (e t)) := by
  have b : Arc (fun t => f.drop i δ (z t) (e t)) :=
    ((Arc.const _).add ((f.shineY i).arc r)).add a
  have d : Arc (fun t => fiber i (f.drop i δ (z t) (e t))) := by
    intro j
    by_cases h : i = j
    · simp only [fiber,ite_eq_left h]
      exact ((Arc.const _).mul b).neg
    · simp only [fiber,ite_eq_right h]
      exact (Arc.const _).mul ((Arc.const _).add b)
  intro j; fin_cases j
  · exact d 0
  · exact d 1
  · exact (f.shineMer i).arc r 0
  · exact (f.shineMer i).arc r 1

abbrev Leaf := KV 4 → KV 2 → KV 2 → K

/-- Normalized residual. -/
def line (δ : KV 2) (l : Leaf) (z : E) (e : K) :=
  l (f.covector i δ z e) (f.place i z) (f.pre i z)

structure Hymn (δ : KV 2) (D : Set (KV 2)) (l : Leaf) : Prop where
  good : f.Good
  detune : Price 0 (δ i)
  wide : ∀ z ∈ f.domain i, f.place i z ∈ D
  reg {p} : ExactPrice 0 p → Luma.Reg wind D (l p)
  hol {Z p} : Z ∈ D → ExactPrice 0 p → ∀ φ, Hol (fun x => l x Z φ) (disc 0 p)

namespace Hymn
variable {f i} {δ D l} (h : f.Hymn i δ D l)
include h

theorem exact_p {z e} (m : z ∈ f.domain i) (a : e ∈ disc 0 0) :
    ExactPrice 0 (f.covector i δ z e) :=
  f.covector_exact i m h.detune (by simpa using High.price a)

theorem plays {z e} (m : z ∈ f.domain i) (a : Price 0 e) :
    f.line i δ l z e = l (f.covector i δ z e) (f.place i z) (f.song i z) := by
  have t := (h.reg (f.covector_exact i m h.detune a)).trig (h.wide z m)
  have k := t.periodic (f.pre i z) _ (f.offset i m)
  rw [add_sub_cancel] at k
  exact k.symm

theorem arc {z e} (r : f.Ribbon i z) (a : Arc e) (d : Set.MapsTo e delta (disc 0 0)) :
    Arc (fun t => f.line i δ l (z t) (e t)) := by
  have p {t} (k : t ∈ delta) := h.exact_p (r.mem k) (d k)
  have c := f.covector_arc i δ r a
  have b {t} (k : t ∈ delta) := h.wide _ (r.mem k)
  refine arc_diag (fun t u =>
    l (f.covector i δ (z u) (e u)) (f.place i (z t)) (f.pre i (z t)))
    (fun _ k => (h.hol (b k) (p zero_mem_delta) _) c
      (fun _ j => c.high_sub (fun _ q => (p q).price) j zero_mem_delta))
    (fun _ k => (h.reg (p k)).arc_joint (f.curve i r) (fun _ => b)
      (f.curve_both i r) (fun _ => f.high_both i r))

theorem act (a z) (k : IntK ((a : Triple K) 1)) (e) :
    f.line i δ l (f.act i a z) e =
      l (f.covector i δ z e) (f.place i z) (f.pre i z + pull i a) := by
  rw [line,h.good.pre_act i a z k,(h.good.pair_act i a z k).place,
    h.good.covector_act i a z k]

theorem deck {z} (m : z ∈ f.domain i) (a) (k : CartInt a) (e) (b : e ∈ disc 0 0) :
    f.line i δ l (f.act i a z) e = f.line i δ l z e := by
  rw [h.act a z (cartInt_k.mp (cartInt_pi.mp k 1))]
  exact ((h.reg (h.exact_p m b)).trig (h.wide z m)).periodic _ _ (pull_int i k)

theorem part {z} (m : z ∈ f.domain i) (e) (b : e ∈ disc 0 0) :
    Trig (fun a => f.line i δ l (f.act i (silk i a) z) e) := by
  simp only [h.act (silk i _) z IntK.zero,pull_silk,add_comm (f.pre i z)]
  exact ((h.reg (h.exact_p m b)).trig (h.wide z m)).translate _

end Hymn

end Tone
end

/-!
# The actual shell and gear conditions
-/

section
open ZoomCalc
open scoped Matrix

section Future
variable [Zoom]

private theorem split_null (g : KMat 4 4) (p : KV 3) (x y : K) :
    y * quadForm g (ktx (-x) p) - x * quadForm g (ktx (-y) p) =
      (y-x) * (quadForm g (ktx 0 p) - x*y*g⁻¹ 0 0) := by
  let a : KV 4 := Pi.single 0 1
  have e (x) : ktx (-x) p = ktx 0 p - x • a := by
    funext j
    cases j using Fin.cases <;> simp [a]
  have aa : a ⬝ᵥ (g⁻¹ *ᵥ a) = g⁻¹ 0 0 := by simp [a]
  simp only [quadForm,e,Matrix.mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_dotProduct,aa,smul_eq_mul]
  ring

variable [ArcTheory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
variable {w r : ℝ} {g : Prize.BedFn K} {H : Plate.FullFn K} (h : Prize.Frame w r g H)
include h

theorem branch {z} (b : z ∈ Plate.band) : 0 < Prize.read g H z := by
  have p : 0 < Prize.N g z := (h.healthy _).root_pos (Plate.mem_band.mp b).low.ne_zero
  have a := (h.high_read b).abs_lt (h.exact_N b).low
  rw [abs_of_pos p,abs_lt] at a
  linarith only [a.1]

theorem positive_root {z} (b : z ∈ Plate.band) {x} (k : Price 0 x) (p : 0 ≤ x)
    (eq : H (Plate.hang z (-x)) = 0) : Prize.read g H z = x := by
  let y := Prize.N g z
  have m := Plate.mem_band.mp b
  have a := h.healthy z.1
  have u : 0 < y := a.root_pos m.low.ne_zero
  have q := (h.price _ (Prize.hang_band b k.neg)).high h.reserve
  rw [eq,zero_sub] at q
  have t := (h.exact_N b).price.mul_high q.neg
  rw [neg_neg,add_zero] at t
  have e := split_null (g z.1) z.2 x y
  have f : quadForm (g z.1) (ktx (-y) z.2) = 0 := a.root_quad _
  rw [f,mul_zero,sub_zero] at e
  change High 0 (y * quadForm (g z.1) (ktx (-x) z.2)) at t
  rw [e] at t
  have l : Low 0 (quadForm (g z.1) (ktx 0 z.2) - x*y*(g z.1)⁻¹ 0 0) := by
    apply (a.spatial_low z.2 m.low).of_abs_le
    rw [abs_of_pos (a.spatial_pos z.2 m.low.ne_zero)]
    exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p u.le) a.time_neg.le))).trans (le_abs_self _)
  have d := t.div l
  rw [sub_zero,mul_div_cancel_right₀ _ l.ne_zero,sub_eq_neg_add] at d
  apply eq_of_price
  intro s
  rw [sub_eq_neg_add,h.price_iff b d,eq]
  exact Price.zero

end Future
open D Glide Vortex

variable [Request] [Design] [Block] [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [AxK.Theory] [Belt.Geometry] [Atlas.Geometry]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

structure Tide where
  f : Tone
  site : Patch.Site
  A : KMat 2 2
  δ : KV 2
  g : Prize.BedFn K

namespace Tide
variable (d : Tide) (i : Hand)

def J := Ward.pane d.site.lamp d.A

abbrev place := d.f.place i
abbrev time := d.f.time i
abbrev lon := d.f.lon i
abbrev lab := d.f.lab i
abbrev dom := d.f.domain i
abbrev cov := d.f.covector i d.δ
def pane (z) := d.J (d.place i z) (d.lon i z)

def money (z : E) (e : K) :=
  d.f.V i * P z + P z * d.f.c * (d.f.y i z + e)

structure Geometry : Prop where
  good : d.f.Good
  dex : Price 0 d.δ
  site : d.site.Good
  frame : Ward.Frame d.A
  point (Z t u) : d.site.lamp.X Z t u = d.f.point Z t u
  wide {Z} : Cart.size (d.f.coord Z) ≤ 2 → Z ∈ d.site.D
  wind : d.site.lamp.wind = Tone.wind
  phase (i z) : d.site.lamp.phase (d.time i z) (d.lon i z) = d.f.song i z
  momentum (i : Hand) : ∀ z ∈ d.dom i, ∀ e,
    (d.pane i z)ᵀ *ᵥ ktx (-d.money i z e) (d.lab i z).2 =
      (P z / Tone.factor) • d.cov i z e
  metric (i : Hand) : ∀ z ∈ d.dom i,
    RawVac.Shoal d.f.center d.δ (d.place i z)
      ((d.pane i z)ᵀ * d.g (d.lab i z).1 * d.pane i z)

/-- The real Cartesian shell at phase zero. -/
def labShell (G : Sky → OH) : Plate.FullFn K := fun z => (G 0 z).re

def leaf (G : Sky → OH) : Tone.Leaf :=
  fun p Z φ => (d.site.shell d.A G p Z φ).re / 2

def energy (G : Sky → OH) := Prize.read d.g (labShell G)

structure Inlet (w r : ℝ) (G : Sky → OH) : Prop extends d.Geometry where
  glint : d.site.Glint G
  test : Prize.Frame w r d.g (labShell G)
  central : Plate.Central (labShell G)
  margin : s 410 ≤ r

private theorem Xrigid {l : Lamp} {Z t u} {z : E} (x : z.1 = l.X Z t u) (a b) :
    (Plate.rigid a b z).1 = l.X Z (t+a) (u+b) := by
  rw [Plate.rigid_eq]
  change AxK.rot b z.1 + _ = _
  rw [x,← Lamp.X_yaw]
  funext j; fin_cases j
  · change t + a = t+a
    rfl
  all_goals exact add_zero _

private theorem pRigid (z : E) (a b τ) :
    AxK.rotM b *ᵥ ktx τ z.2 = ktx τ (Plate.rigid a b z).2 := by
  rw [AxK.rotM_mulVec]
  funext j; fin_cases j <;> rfl

namespace Inlet
variable {d} {w r G} (h : d.Inlet w r G)
include h

theorem conic : Plate.Conic (d.energy G) :=
  h.test.shell.laws.conic h.central

theorem regular {v} (k : 10*w ≤ v) : Plate.Regular v (d.energy G) := by
  have n : 0 ≤ v := (mul_nonneg (by norm_num) h.test.width_pos.le).trans k
  have l := h.test.shell.laws
  exact ⟨n,h.conic,fun _ m => (l.hol m).mono (disc_anti k),l.lifts,
    l.paid.mono (neg_nonpos.mpr n)⟩

theorem whisper {Z} (q : Z ∈ d.site.D) (mild : ¬Luma.Ring Z)
    {z : E} (m : z ∈ Plate.band) {t u} (x : z.1 = d.site.lamp.X Z t u) (a b) :
    d.energy G (Plate.rigid a b z) = d.energy G z := by
  refine positive_root h.test (Plate.rigid_mem_band a b m)
    (h.test.exact_read m).price (branch h.test m).le ?_
  have e := h.glint.soft h.site h.frame q mild 0 0 t u a b
    (p := ktx (-(d.energy G z)) z.2) (h.test.band_read m)
  rw [← Xrigid x a b,← x,pRigid z a b] at e
  exact (congrArg KC.re e.symm).trans (h.test.zero m)

theorem gentle {v} (k : 10*w ≤ v) : d.f.Gentle (d.energy G) v := by
  refine ⟨h.regular k,?_⟩
  intro Z b mild z m t u x a j
  rw [← h.point] at x
  have m' := Plate.rigid_mem_slit a j m
  have n := inv_pos.mpr (Plate.len_pos m)
  apply mul_left_cancel₀ n.ne'
  rw [← h.conic m' n, ← h.conic m n,← Plate.rigid_zoom]
  exact h.whisper (h.wide b) mild (Plate.snapUnit_mem_band m) x a j

theorem hymn : d.f.Hymn i d.δ d.site.D (d.leaf G) := by
  refine ⟨h.good,h.dex.apply _,fun _ m => h.wide (d.f.on_disk _ m.2.1),?_,?_⟩
  · intro p hp
    have r := ((h.glint.lit h.site h.frame hp).reg 0).linear KC.reₗ
    simp only [Patch.Site.dial_zero,h.wind] at r
    unfold leaf
    simp only [div_eq_mul_inv]
    exact r.mul (.const _)
  · intro Z p m hp φ
    have a := h.glint.toLucid.hol_shell h.site h.frame m hp φ
    unfold leaf
    simp only [div_eq_mul_inv]
    exact (a.linear KC.reₗ).mul (.const _)

variable {i}
variable {z} (m : z ∈ d.dom i)
include m

theorem page {p} (a : ExactPrice 0 p) :
    d.leaf G p (d.place i z) (d.f.song i z) =
      labShell G ((d.lab i z).1,(d.pane i z)⁻¹ᵀ *ᵥ p) / 2 := by
  have e := h.glint.at_X h.site h.frame ((h.hymn i).wide _ m) a
    (d.time i z) (d.lon i z) 0
  have hue : Lamp.hue 0 = 0 := by funext j; fin_cases j <;> rfl
  rw [hue,zero_add,h.phase,h.point] at e
  rw [leaf]
  change _ = labShell G ((d.f.lab i z).1,_) / 2
  rw [Tone.lab_fst]
  exact congrArg (fun x : KC => x.re / 2) e

theorem pane : Ward.Frame (d.pane i z) :=
  h.frame.pane_frame (h.site.lamp.mer ((h.hymn i).wide _ m)) _

theorem raises {p} (a : ExactPrice 0 p) :
    let M := d.g (d.lab i z).1
    let J := d.pane i z
    let r := J⁻¹ᵀ *ᵥ p
    ∃ X, Price 0 X ∧ (Jᵀ * M * J) *ᵥ X = p ∧ quadForm M r = p ⬝ᵥ X := by
  intro M J r
  have j : Ward.Frame J := h.pane m
  have b : Healthy M := h.test.healthy _
  refine ⟨J⁻¹ *ᵥ (M⁻¹ *ᵥ r),j.inv.mv ?_,?_,?_⟩
  · have s := b.inv_price.mulVec (j.inv.transpose.mv a.price)
    rwa [zero_add] at s
  · rw [← Matrix.mulVec_mulVec,j.right,← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ M,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr b.det_low.ne_zero),
      Matrix.one_mulVec]
    unfold r
    rw [Matrix.transpose_nonsing_inv,j.transpose.right]
  · rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]; rfl

theorem trials (e : K) (k : Price 0 e) :
    ∃ δ g X, d.f.Test i z δ e (d.f.line i d.δ (d.leaf G) z e) g X := by
  have p := d.f.covector_exact i m (h.hymn i).detune k
  obtain ⟨X,c,b,q⟩ := h.raises m p
  refine ⟨_,_,X,h.dex.apply _,h.metric i z m,?_,c,b,?_⟩
  · rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      (h.test.healthy _).symm.eq,Matrix.mul_assoc]
  · rw [(h.hymn i).plays m k]
    have a := h.page m p
    change d.leaf G _ (d.f.place i z) _ = _ at a
    rw [a,← q,← sub_div]
    have t := (h.test.price ((d.lab i z).1,(d.pane i z)⁻¹ᵀ *ᵥ d.f.covector i d.δ z e)
      ((h.pane m).inv.transpose.mv_exact p)).mono h.margin
    simpa only [sub_zero] using t.div ((Shadows.ofNat 2).low (by norm_num))

open Tone

theorem at_root {e} (v : d.money i z e = d.energy G (d.lab i z)) :
    d.leaf G (d.cov i z e) (d.place i z) (d.f.song i z) = 0 := by
  let u := (P z / factor)⁻¹
  have n : 0 < P z / factor := div_pos m.1.1 (factor_sh.pos factor_pos)
  have b := d.f.band i m
  have a : ExactPrice 0 u := by
    simpa only [sub_zero,neg_zero] using (m.1.2.div (factor_sh.exactPrice factor_pos.ne')).inv
  have y := Plate.zoom_mem_band b a
  let p := ktx (-d.energy G (Plate.zoom u (d.lab i z))) (u • (d.lab i z).2)
  have c : (d.pane i z)ᵀ *ᵥ p = d.cov i z e := by
    have eq : d.energy G (Plate.zoom u (d.lab i z)) = u * _ :=
      h.conic (Plate.band_subset_slit b) (inv_pos.mpr n)
    unfold p
    rw [eq,← v,← mul_neg, ktx_smul,Matrix.mulVec_smul,h.momentum i z m]
    exact inv_smul_smul₀ n.ne' _
  have j := h.pane m
  have k : ExactPrice 0 p := h.test.band_read y
  rw [← c,h.page m (j.transpose.mv_exact k),Matrix.transpose_nonsing_inv,j.transpose.left]
  exact div_eq_zero_iff.mpr (.inl (h.test.zero y))

omit m in
theorem spell (i) :
    d.f.Spell i (d.f.line i d.δ (d.leaf G)) (d.f.excess i (d.energy G)) := by
  have b := h.hymn i
  refine ⟨h.good,fun _ q => h.trials q,?_,b.arc,b.deck,b.part⟩
  intro z a
  have s := d.f.band i a
  obtain ⟨_,_,y⟩ := d.f.y_shadow i a
  have j : Low 0 (P z * d.f.c) :=
    zero_add (0:ℝ) ▸ a.1.2.low.mul
      (h.good.c.low (mul_pos (by norm_num) speed_pos).ne')
  have p : Price 0 (d.f.excess i (d.energy G) z) :=
    ((sub_zero (0:ℝ) ▸ ((h.test.exact_read s).price.sub (zero_add (0:ℝ) ▸
      (h.good.V i).price.mul a.1.2.price)).div j) : Price 0 _).sub y.price
  have q : d.money i z (d.f.excess i (d.energy G) z) = d.energy G (d.lab i z) := by
    rw [money,excess,add_sub_cancel,mul_div_cancel₀ _ j.ne_zero,raw,add_sub_cancel]
  refine ⟨p,(b.plays a p).trans (h.at_root a q),?_⟩
  apply nonneg_of_mul_nonneg_left _ a.1.1
  have n : 0 ≤ d.money i z (d.f.excess i (d.energy G) z) :=
    q.symm ▸ (branch h.test s).le
  unfold money at n
  convert! n using 1
  ring

omit m in
theorem admits {u} (n : Pitch.Thin u) (i) :
    (d.f.model i).Admits (d.f.blend i u (d.energy G)) :=
  (h.spell i).admits n (h.gentle le_rfl)

end Inlet
end Tide
/-! ## Momentum check -/
namespace Tone
variable (f : Tone) (i : Hand)

def spherical (z : E) := f.belt.polar (f.time i z) (f.lon i z) (f.coord (f.place i z))
def sprocket (z : E) := Atlas.merJac (f.belt.x (f.coord (f.place i z)))
def sheetMap (z : E) (A : KMat 2 2) :=
  AxK.polarJac (f.spherical i z) * diag2 A (f.sprocket i z)

def gauge : KMat 2 2 := Matrix.diagonal (vec2 (K.real (√3)) (1/3))

theorem sheetPane {l : Lamp} (lx : ∀ Z, l.mer Z = f.belt.x (f.coord Z))
    {A : KMat 2 2} (a : Ward.Frame A) (z) :
    Ward.pane l A (f.place i z) (f.lon i z) = f.sheetMap i z A := by
  rw [← a.jac_focus _ _ (f.time i z),Ward.jac,Ward.focus,Ward.polar,
    top2_stack2,bot2_stack2,a.right,lx]
  rfl

theorem sheetBelt (z) :
    f.belt.frame4 (f.flat i z).1 = f.sheetMap i z gauge := by
  rw [Belt.frame4,f.bot_flat,f.flat_fst]
  rfl

def hang (z : E) (τ : K) := ktx τ (f.lab i z).2

def Sph (z : E) (τ : K) :=
  (AxK.polarJac (f.spherical i z))ᵀ *ᵥ f.hang i z τ

theorem pass (A z τ) :
    (f.sheetMap i z A)ᵀ *ᵥ f.hang i z τ =
      stack2 (Aᵀ *ᵥ top2 (f.Sph i z τ)) ((f.sprocket i z)ᵀ *ᵥ bot2 (f.Sph i z τ)) := by
  rw [sheetMap,Matrix.transpose_mul,← Matrix.mulVec_mulVec,diag2_transpose,diag2_mulVec]; rfl

theorem sph_time (z τ) : f.Sph i z τ 0 = τ := by
  rw [Sph,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  change 1*τ + 0*_ + 0*_ + 0*_ = _
  ring

theorem sph_add (z τ) : f.Sph i z τ = f.Sph i z 0 + Pi.single 0 τ := by
  have e : f.hang i z τ = f.hang i z 0 + Pi.single 0 τ := by
    funext j; cases j using Fin.cases <;> simp [hang]
  rw [Sph,e,Matrix.mulVec_add,Sph]
  congr 1
  funext j
  rw [Matrix.mulVec,dotProduct_single]
  fin_cases j
  · exact one_mul τ
  all_goals exact zero_mul τ

theorem coordinates {z} (m : z ∈ f.domain i) (τ) :
    (top2 (f.Sph i z τ) = vec2 τ (sign i * P z)) ∧
    ((f.sprocket i z)ᵀ *ᵥ bot2 (f.Sph i z τ) = (P z / factor) • f.meridian i z) := by
  have h := (f.active i m.2.1).mom
  have e : Paper.bare (f.lab i z).2 = f.hang i z 0 := by
    funext j; fin_cases j <;> rfl
  rw [e,f.sheetBelt,pass,f.inflate _ m.1.1.ne'] at h
  constructor
  · funext j; fin_cases j
    · exact f.sph_time ..
    · have k := congrArg (fun v => top2 v 1) h
      simp [gauge] at k
      rw [Matrix.mulVec_diagonal] at k
      change (3:K)⁻¹ * f.Sph i z 0 1 = _ at k
      rw [sph_add]
      change f.Sph i z 0 1 + 0 = sign i * P z
      linarith only [k]
  · rw [sph_add]
    have k := congrArg bot2 h
    rw [bot2_stack2,bot2_stack2] at k
    rw [← k]
    congr 1
    funext j; fin_cases j <;> exact add_zero _

def interval := Atlas.omega 0 - Atlas.omega 1

theorem vertical (p D : K) :
    Atlas.frameᵀ *ᵥ vec2 (-p * (sign i * Atlas.omega i + interval * D)) (sign i * p) =
      (p / factor) • fiber i D := by
  funext j
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp only [factor,Atlas.phaseFactor,div_inv_eq_mul,Pi.smul_apply,smul_eq_mul]
  unfold interval
  fin_cases i <;> fin_cases j <;> simp [sign,fiber,Atlas.frame] <;> ring

theorem shift_down (anchor p D : K) (s : Screw K) (a : s.a ≠ 0)
    (e : anchor = s.a * (sign i * Atlas.omega i + interval * D) - sign i * s.b) :
    (Ward.spin s)ᵀ *ᵥ vec2 (-p * anchor) (sign i * p) = (p / factor) • fiber i D := by
  rw [← vertical,Ward.spin,Matrix.transpose_mul, ← Matrix.mulVec_mulVec,e]
  congr 1
  funext j
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  fin_cases j
  · simp only [Ward.dial,Screw.unwind]
    change s.a⁻¹ * (-p * _) + -(s.b*s.a⁻¹) * (sign i * p) = -p * _
    field_simp
    ring
  · change 0 * _ + 1 * (sign i * p) = sign i * p
    ring

end Tone

namespace Tide
variable (d : Tide)
open Tone

structure Locked (s : Screw K) : Prop where
  frame : Ward.Frame d.A
  mer (Z) : d.site.lamp.mer Z = d.f.belt.x (d.f.coord Z)
  ne : s.a ≠ 0
  spin : d.A = Ward.spin s
  rate : d.f.c = s.a * interval
  depth (i) : d.f.V i =
    s.a * (sign i * Atlas.omega i + interval * (hZ^2 * d.δ i)) - sign i * s.b

theorem Locked.momentum {d : Tide} {s} (l : d.Locked s)
    (i z) (m : z ∈ d.dom i) (e) :
    (d.pane i z)ᵀ *ᵥ ktx (-d.money i z e) (d.lab i z).2 =
      (P z / factor) • d.cov i z e := by
  change (Ward.pane _ _ (d.f.place i z) (d.f.lon i z))ᵀ *ᵥ d.f.hang i z _ = _
  let c := d.f.coordinates i m (-d.money i z e)
  rw [d.f.sheetPane i l.mer l.frame,pass,c.1,c.2,l.spin]
  let v := d.f.V i + d.f.c * (d.f.y i z + e)
  have w : -d.money i z e = -P z * v := by unfold money v; ring
  have b : v = s.a * (sign i * Atlas.omega i + interval * d.f.drop i d.δ z e)
      - sign i * s.b := by unfold v drop; rw [l.depth,l.rate]; ring
  rw [w,shift_down _ _ _ _ _ l.ne b]
  funext j; fin_cases j <;> rfl

end Tide
end

section
open ZoomCalc D Glide Vortex Stage Stage.Scenario Bridge Ell RawVac
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Rule] [Script]
  [Aperture] [Silo.Vista] [Ext.Bell] [AlmanacTables]
  [Radii.Spec] [Ridge] [Loop]

variable [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [AxK.Theory] [Belt.Geometry] [Atlas.Geometry]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

variable [Fill.Table] [Fleet] [RawFamily] [KRespond] [Gear]
namespace Rise
variable [Desk] [Desk.Compact] [Scenario]

open Tone
variable (j : Center)

def pitch : Tone := ⟨j, Round.target j, (Gear.screw j).a * interval⟩

abbrev δ := Gear.fire.δ j

def tide : Tide where
  f := pitch j
  site := Fill.Birth.site j (Gear.lamp j)
  A := Gear.frame j
  δ := δ j
  g := Scenario.venue

theorem paid : Price 0 (δ j) := Gear.quality.detune j

theorem turns : Shadows (Gear.screw j).a 1 := by
  rw [Gear.lock]
  exact (Round.cog_sh _ (paid j)).1

theorem tuned : (pitch j).Good where
  V i := by
    have a : High 0 (Round.endRate j i - -Atlas.omega i) :=
      (Round.endRate_error j i).high (by eprice [])
    rw [Tone.V,mul_div_assoc]
    change Shadows (-(sign i * Round.endRate j i)) speed
    fin_cases i
    · have c := a.shadows.add Atlas.omega_zero_sh.neg
      simpa [speed,sign] using c.neg
    · have c := a.shadows.add Atlas.omega_one_sh.neg
      simpa [speed,sign,neg_div] using c
  c := by
    have a := (turns j).mul (Atlas.omega_zero_sh.sub Atlas.omega_one_sh)
    change Shadows (pitch j).c _ at a
    convert! a using 1
    unfold speed
    ring
  ν i := Round.target_int j i

theorem locked : (tide j).Locked (Gear.screw j) where
  frame := (Gear.fits j Set.univ).frame
  mer Z := by
    rw [Belt.x,coord,smul_smul,len]
    rfl
  ne := ((turns j).pos zero_lt_one).ne'
  spin := rfl
  rate := rfl
  depth i := by
    change -(sign i * Round.target j i / Round.axial j i) =
      (Gear.screw j).a * (sign i * Atlas.omega i + interval * (hZ^2 * δ j i))
        - sign i * (Gear.screw j).b
    rw [Gear.lock, ← Round.cog_freq _ (paid j), Screw.freq]
    have n := (Round.axial_pos j i).ne'
    have r : interval = sign i * (Atlas.omega i - Atlas.omega i.rev) := by
      fin_cases i <;>
        simp [interval,sign,show Fin.rev (0 : Fin 2) = 1 from rfl,
          show Fin.rev (1 : Fin 2) = 0 from rfl]
    rw [Round.rate,r]
    field_simp
    ring

open Fill.Birth

theorem internal {Z} (sz : Cart.size ((pitch j).coord Z) ≤ 2) : Z ∈ Fill.Birth.field j := by
  change Cart.size (Y j Z) ≤ _ at sz
  have a (i : Fin 2) : |Y j Z i| ≤ 2 := (Cart.size_le_iff.mp sz).2 ⟨i, ()⟩
  refine ⟨3, by norm_num, ?_⟩
  rw [map_ofNat]
  have b := krad_sq (Y j Z)
  rw [dotProduct,Fin.sum_univ_two] at b
  nlinarith only [b,sq_abs (Y j Z 0),sq_abs (Y j Z 1),
    pow_le_pow_left₀ (abs_nonneg _) (a 0) 2,pow_le_pow_left₀ (abs_nonneg _) (a 1) 2]

variable [Island] {j} (h : Home j)
include h

theorem check_venue {Z} (p : Price 0 Z) (a : Z ∈ Fill.Birth.field j) (t u) :
    let l := Gear.lamp j
    let J := Ward.pane l (Gear.frame j) Z u
    Shoal j (δ j) Z (Jᵀ * Scenario.venue (l.X Z t u) * J) := by
  dsimp only
  let f := Gear.fits j broad
  have v : Scenario.venue = Bridge.venue (.disk j) := h.venue_eq
  rw [v,← f.frame.cart_focus,
    ← f.frame.jac_focus _ _ t,← Gear.realizes j (by rw [f.ring_focus]; exact field_broad a),
    f.view_focus]
  exact Island.shoal Gear.valid j p _

theorem geometry (g : Chalice j (Gear.lamp j) (Gear.key j)) :
    (tide j).Geometry where
  good := tuned _
  dex := paid _
  site := g.good
  frame := (locked _).frame
  point := Gear.X _
  wide := internal _
  wind := rfl
  phase _ _ := rfl
  momentum := (locked _).momentum
  metric i z m := by
    have x : ((tide j).lab i z).1 =
        (Gear.lamp j).X ((pitch j).place i z) ((pitch j).time i z) ((pitch j).lon i z) := by
      rw [Gear.X]
      exact (pitch j).lab_fst i z
    rw [x]
    exact check_venue h ((pitch j).place_limited i m.2.1).price
      (internal j ((pitch j).on_disk i m.2.1)) _ _

theorem entry : Morning.Entry (pitch j) :=
  ⟨⟨by rw [h.lane]; nofun, h.age⟩, h.lane, tuned _⟩

theorem margin : s 410 ≤ 1e6 * w := by
  rw [w,h.x]
  eprice []

theorem fee : 10 * w ≤ today.x * c 87 := by
  rw [w,h.x]
  eprice []

end Rise

variable [Island] [RuleForm] [FilterTheory] [RenderIntegrationTheory]
  [TransferTheory] [ReductionTheory] [Cap] [Echo] [Aperture.Valid]

theorem makeDawn : Dawn where
  dawn := by
    intro _ _ _ j h g G glint frame central
    let i : (Rise.tide j).Inlet Rise.w (1e6 * Rise.w) G :=
      ⟨Rise.geometry h g, glint, frame, central, Rise.margin h⟩
    let e := Rise.entry h
    exact e.reduce (i.gentle (Rise.fee h)) (i.admits e.start.thin)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Ray.makeDawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
