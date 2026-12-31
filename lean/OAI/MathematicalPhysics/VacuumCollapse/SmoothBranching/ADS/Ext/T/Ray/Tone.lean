module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Register
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.RayWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVacWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The meridian cylinder

Resonant optics (end of ADS ttorus).

Parameters for using the optical normal form:

1. Cylinder uses scaled radius rather than log radius;
   we translate the window law.
2. Optical comparison and solving the energy equation.
3. Phase coordinates and sharp tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false -- work in fixed context per section; helpers internal

@[expose] public section

noncomputable section
section
open ZoomCalc Glide Vortex

variable [Request] [Design] [Block] [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]

structure Tone where
  center : Center
  ν : Hand → K
  c : K

namespace Tone
variable (f : Tone) (i : Hand)

/-! ## Model -/

abbrev α := τVal / 100
abbrev t := mon α
abbrev m := Round.axial f.center i
abbrev S₀ := Ridge.power 0 f.center i
abbrev a₀ := Radii.Spec.a i
abbrev q₀ := Radii.Spec.q i
abbrev S := Round.S f.center i
abbrev a := K.real (a₀ i)

def shift := (WindowLaw.window i).choose
def U := (WindowLaw.window i).choose_spec.choose
def well := (WindowLaw.window i).choose_spec.choose_spec.choose

def mid := windowRadius (shift i) 0

def R (x : K) := mid i + τZ^2 * x
def χ (x : K) := (R i x).log / τZ^2 - shift i
def W (x : K) := U i (χ i x)

def rad := εZ / K.real (Loop.L (.disk f.center))
def V := -(sign i * f.ν i / f.m i)

def edge₀ := 10^6 * (1 + (f.S₀ i)⁻¹) * (1 + (a₀ i)⁻¹)

def rig : Rig K where
  t := t
  q := Round.kap i / ℓZ
  L := sign i * Round.wind i
  r := f.m i.rev / f.m i
  u := (f.m i.rev / f.m i) * (f.V i + f.V i.rev)
  v := Round.wind i.rev / Round.wind i
  edge := K.real (f.edge₀ i) / hZ

def model : Model :=
  ⟨f.rig i,α,hVal,hZ,W i,mid i,f.c,a i,f.S i⟩

def hub : Hub K :=
  ⟨f.rig i,mid i,f.rad,f.m i,f.V i⟩

def scope : Set K := {x | Price (-(70*α)) x}

def B (z : E) := (f.rig i).τ * (f.rig i).k z
def mer (z : E) := hZ^2 * f.S i * ((f.B i z)^2 + a i * (j z / R i (pos z))^2)
def pot (x : K) := τZ^2 * W i x - a i / (2 * R i x ^ 2)

abbrev speed : ℝ := √3/9

structure Good (f : Tone) : Prop where
  V (i : Hand) : Shadows (f.V i) speed
  c : Shadows f.c (2 * speed)
  ν (i : Hand) : IntK (f.ν i)

variable [Ridge.Valid] [Loop.Layout]

theorem α_pos : 0 < α := by eprice []
theorem speed_pos : 0 < speed := by unfold speed; positivity
theorem S_pos : 0 < f.S₀ i := Ridge.Valid.power_pos _ _
theorem a_pos : 0 < a₀ i := Radii.Spec.a_pos _
theorem edge_pos : 0 < f.edge₀ i := by
  have := f.S_pos i; have := a_pos i
  unfold edge₀; positivity

theorem τ_pos : 0 < τZ := mon_pos _
theorem τ_sh : Shadows τZ 0 := ((Price.mon _).high (by eprice [])).shadows
theorem h_sh : Shadows hZ 0 := ((Price.mon _).high (by eprice [])).shadows

private theorem mon_pow (p : ℝ) (n : ℕ) : mon p ^ n = mon (n*p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih, Nat.cast_succ, add_mul,one_mul,mon_add]

theorem tau : (f.rig i).τ = τZ := by
  change mon α ^ 100 = _
  rw [mon_pow]
  exact congrArg mon (by norm_num; unfold α; ring)

theorem radius (x : K) : (f.model i).R x = R i x := by
  rw [Model.R,show (f.model i).rig.τ = τZ from f.tau i]
  rfl

theorem window : Window i (shift i) (U i) (well i) :=
  (WindowLaw.window i).choose_spec.choose_spec.choose_spec

theorem exponent : High 0 (τZ ^ 2 * (0 + shift i)) :=
  (((Price.mon _).pow _).mul (Price.zero.add (window i).shift)).high (by eprice [])

theorem mid_sh : Shadows (mid i) 1 := (Real.exp_zero ▸ (exponent i).shadows.exp)

theorem R_sh {x} (h : x ∈ scope) : Shadows (R i x) 1 := by
  simpa only [R,add_zero] using (mid_sh i).add ((((Price.mon _).pow _).mul h).high
    (by eprice [])).shadows

theorem R_pos {x} (h : x ∈ scope) : 0 < R i x := (R_sh i h).pos zero_lt_one

theorem scope_price {x : K} (h : Price 0 x) : x ∈ scope := h.mono (by eprice [])

theorem χ_radius {x} (h : x ∈ scope) : windowRadius (shift i) (χ i x) = R i x := by
  rw [windowRadius,χ,sub_add_cancel,mul_div_cancel₀ _ (pow_ne_zero _ τ_pos.ne'),K.exp_log (R_pos _ h)]

variable [ArcTheory] [ElemTheory] [GenericTheory]

/-! ### Radius change -/

theorem χ_zero : χ i 0 = 0 := by
  rw [χ,R,mul_zero,add_zero,mid,windowRadius,
    K.log_exp (exponent i).expOK ((mid_sh i).pos zero_lt_one),
    mul_div_cancel_left₀ _ (pow_ne_zero _ τ_pos.ne'), zero_add,sub_self]

theorem χ_lifts : LiftsOn (χ i) scope := by
  unfold χ
  simp only [div_eq_mul_inv]
  have r : LiftsOn (R i) scope := (LiftsOn.const _).add ((LiftsOn.const _).mul .id)
  exact ((r.log (fun x h => (R_pos _ h).ne')).mul (.const _)).sub (.const _)

theorem χ_hol : Hol (χ i) scope := by
  intro u a m
  have r : Arc (fun t => R i (u t)) := (Arc.const _).add ((Arc.const _).mul a)
  have z := R_sh i (m zero_mem_delta)
  unfold χ
  simp only [div_eq_mul_inv]
  exact ((r.log (z.low one_ne_zero)
    (fun t h => (R_sh i (m h)).price.sub z.price)).mul (.const _)).sub (.const _)

theorem R_dif (x) : HasDifZ (R i) x 1 (τZ^2) := by
  convert! (HasDifZ.const (mid i)).add ((HasDifZ.const (τZ^2)).mul (HasDifZ.id (x := x) (v := (1:K)))) using 1
  ring

theorem χ_dif {x} (h : x ∈ scope) : HasDifZ (χ i) x 1 (R i x)⁻¹ := by
  unfold χ
  simp only [div_eq_mul_inv]
  convert! (((R_dif i x).log (R_pos i h).ne').mul (.const (τZ^2)⁻¹)).sub (.const (shift i)) using 1
  have := τ_pos.ne'; have := (R_pos i h).ne'
  field_simp
  ring

variable [IntegrationTheory]

theorem scope_disc {x} (h : x ∈ scope) : disc 0 x ⊆ scope := by
  intro y d
  have p := scope_price (show Price 0 (y-x) from High.price d)
  change Price (-(70*α)) (y-x) at p
  have k := Price.add p h
  rwa [sub_add_cancel] at k

private theorem mvt {g d : K → K} (l : LiftsOn g scope)
    (k : ∀ x ∈ scope, HasDifZ g x 1 (d x))
    {x y} (a : x ∈ scope) (b : y ∈ scope) :
    ∃ u ∈ scope, g y - g x = d u * (y - x) := by
  have step {x y} (a : x ∈ scope) (b : y ∈ scope) (c : x < y) :
      ∃ u ∈ scope, g y - g x = d u * (y - x) := by
    have s : Set.Icc x y ⊆ scope := by
      rintro z ⟨e,f⟩
      rcases le_total 0 z with p|p
      · exact Price.of_le b p f
      exact Price.of_abs_le a (by rw [abs_of_nonpos p,abs_of_nonpos (e.trans p)]; exact neg_le_neg e)
    obtain ⟨u,h,e⟩ := mean_valueZ c (l.mono s) (fun x m => k _ (s (Set.Ioo_subset_Icc_self m)))
    exact ⟨u,s (Set.Ioo_subset_Icc_self h),e⟩
  rcases lt_trichotomy x y with h|rfl|h
  · exact step a b h
  · exact ⟨_,a,by simp⟩
  obtain ⟨_,u,e⟩ := step b a h
  exact ⟨_,u,by linear_combination - e⟩

theorem χ_sub {x y} (a : x ∈ scope) (b : y ∈ scope) :
    ∃ k, Shadows k 1 ∧ χ i y - χ i x = k * (y - x) := by
  obtain ⟨_,h,e⟩ := mvt (χ_lifts i) (fun x => χ_dif i) a b
  exact ⟨_,by simpa using (R_sh i h).inv one_ne_zero,e⟩

theorem χ_slope {x} (a : x ∈ scope) : ∃ k, Shadows k 1 ∧ χ i x = k * x := by
  simpa [χ_zero] using χ_sub i (scope_price Price.zero) a

theorem χ_sh {x t} (a : Shadows x t) : Shadows (χ i x) t := by
  obtain ⟨_,k,e⟩ := χ_slope i (scope_price a.price)
  rw [e]
  simpa using k.mul a

theorem χ_maps {x} (a : x ∈ scope) : χ i x ∈ windowSet := by
  obtain ⟨_,k,e⟩ := χ_slope i a
  rw [e]
  exact (k.price.mul a).mono (by eprice [])

theorem χ_disc {x} (a : x ∈ scope) :
    Set.MapsTo (χ i) (disc 0 x) (disc 0 (χ i x)) := by
  intro y d
  obtain ⟨_,k,e⟩ := χ_sub i a (scope_disc a d)
  change High 0 _
  rw [e]
  simpa using k.price.mul_high (show High 0 (y-x) from d)

theorem W_hol {x} (a : x ∈ scope) : Hol (W i) (disc 0 x) :=
  ((window i).hol _ (χ_maps i a)).comp ((χ_hol i).mono (scope_disc a)) (χ_disc i a)

theorem W_lifts : LiftsOn (W i) scope :=
  (window i).lifts.comp (χ_lifts i) (fun _ => χ_maps i)

def D (w : K → K) (x : K) := difZ w x 1

theorem U_open {x} (a : x ∈ scope) : HolAt (U i) (χ i x) :=
  ⟨_,(window i).hol _ (χ_maps i a)⟩

theorem through {x} (a : x ∈ scope) {w} (h : HolAt w (χ i x)) :
    HasDifZ (fun y => w (χ i y)) x 1 ((R i x)⁻¹ * D w (χ i x)) := by
  have d := (χ_dif i a).comp h
  rw [h.difZ_eq_smul] at d
  exact d

theorem W_der {x} (a : x ∈ scope) :
    D (W i) x = (R i x)⁻¹ * D (U i) (χ i x) :=
  (through i a (U_open i a)).difZ

theorem W_second {x} (a : x ∈ scope) :
    D (D (W i)) x =
      (-(τZ^2)/(R i x)^2) * D (U i) (χ i x) +
      (R i x)⁻¹ * ((R i x)⁻¹ * D (D (U i)) (χ i x)) := by
  have h : HolAt (D (U i)) (χ i x) := (U_open i a).holAt_difZ_const _
  apply HasDifZ.difZ
  apply (((R_dif i x).inv (R_pos i a).ne').mul (through i a h)).congr
  filter_upwards [disc_mem_nhdsZ 0] with y d
  exact (W_der i (scope_disc a d)).symm

theorem limits : (f.model i).Limits (q₀ i) (well i) where
  q_pos := Radii.Spec.q_pos i
  q := Round.kap_sh i
  smooth := (window i).smooth
  convex := (window i).convex
  gap := (window i).gap
  reads := by
    intro x u a
    obtain ⟨v,d,e⟩ := (window i).limit (χ_sh i a)
    have h := scope_price a.price
    have r := R_sh i h
    refine ⟨v,?_,?_⟩
    · change Shadows (D (W i) x) _
      rw [W_der i h]
      have k := (r.inv one_ne_zero).mul d
      rw [inv_one,one_mul] at k
      exact k
    · change Shadows (D (D (W i)) x) _
      rw [W_second i h]
      have y := r.inv one_ne_zero
      have k := ((((τ_sh.pow 2).neg.div (r.pow 2) (by norm_num)).mul d).add
        (y.mul (y.mul e)))
      simp only [inv_one,one_mul] at k
      norm_num at k
      exact k

private theorem half {x : K} (h : Shadows x 1) : (2:K)⁻¹ ≤ x :=
  (((Shadows.ofNat 2).inv (by norm_num)).lt h (by norm_num)).le

theorem tails : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ scope,
    |D (W i) x| ≤ K.real B ∧
    (K.real B ≤ x → (K.real B)⁻¹ ≤ D (W i) x) ∧
    (x ≤ -K.real B → D (W i) x ≤ -(K.real B)⁻¹) := by
  obtain ⟨b,t,H⟩ := (window i).tails
  refine ⟨2*b,by positivity,?_⟩
  intro x a
  rw [W_der i a,map_mul,map_ofNat,mul_inv]
  obtain ⟨k,j,e⟩ := χ_slope i a
  obtain ⟨hi,r,l⟩ := H _ (χ_maps i a)
  have w : Shadows (R i x)⁻¹ 1 := by simpa using (R_sh i a).inv one_ne_zero
  have p := (w.pos zero_lt_one).le
  have g := ((Shadows.real b).pos t).le
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul (w.lt (.ofNat 2) (by norm_num)).le hi (abs_nonneg _) (by norm_num)
  · intro z
    have h : K.real b ≤ χ i x := by
      rw [e]
      have u := mul_le_mul_of_nonneg_right (half j) (show 0 ≤ x by linarith only [g,z])
      linarith only [z,u]
    exact mul_le_mul (half w) (r h) (inv_nonneg.mpr g) p
  · intro z
    have h : χ i x ≤ -K.real b := by
      rw [e]
      have u := mul_le_mul_of_nonpos_right (half j) (show x ≤ 0 by linarith only [g,z])
      linarith only [z,u]
    rw [le_neg, ← mul_neg]
    exact mul_le_mul (half w) (le_neg.mpr (l h)) (inv_nonneg.mpr g) p

theorem W_price {x} (a : x ∈ scope) : Price (-(70*α)) (W i x) := by
  have z := ((window i).limit (χ_sh i .zero)).1
  obtain ⟨_,h,e⟩ := mvt (W_lifts i) (d := D (W i))
    (fun x h => (show HolAt (W i) x from ⟨_,W_hol i h⟩).hasDifZ 1) (scope_price .zero) a
  rw [sub_zero] at e
  rw [sub_eq_iff_eq_add.mp e]
  obtain ⟨b,_,r⟩ := tails i
  have d := (Price.real b).of_abs_le ((r _ h).1.trans (le_abs_self _))
  exact ((d.mul a).mono (by simp)).add (z.price.mono (by eprice []))

theorem pot_sh {x} (h : x ∈ scope) : Shadows (pot i x) (-(a₀ i / 2)) := by
  have z := ((((Price.mon _).pow _).mul (W_price i h)).high
    (show 0 < (2:ℕ)*τVal + -(70*α) by eprice [])).shadows
  have k := z.sub ((Shadows.real (a₀ i)).div
    ((Shadows.ofNat 2).mul ((R_sh i h).pow 2)) (by norm_num))
  rw [one_pow,mul_one,zero_sub] at k
  exact k

theorem potential {x} (h : x ∈ scope) {Z : KV 2} (e : Z ⬝ᵥ Z = R i x ^ 2) :
    Vortex.V Book.f i Z - Book.E i = pot i x := by
  have a := (window i).potential _ (χ_maps i h) Z (by rw [χ_radius i h,e])
  rw [e] at a
  exact eq_sub_of_add_eq a

/-! ## Energy limits -/

abbrev domain := (f.model i).domain
abbrev y := (f.model i).y

def energy (z : E) := hZ^2 * f.S i * (f.model i).e z

theorem mer_alt (z : E) :
    f.mer i z = f.S i * ((hZ * f.B i z)^2 + a i * (hZ * j z / R i (pos z))^2) := by
  unfold mer
  ring

theorem energy_eq (z : E) :
    f.energy i z = hZ^2 * f.S i * pot i (pos z) + f.mer i z / 2 := by
  unfold energy Model.e
  rw [radius]
  dsimp only [model,pot,mer,B]
  rw [tau]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

structure Image (z : E) (j' b' : ℝ) : Prop where
  angular : Shadows (hZ * j z) j'
  radial : Shadows (hZ * f.B i z) b'
  pos : pos z ∈ scope

def square (j' b' : ℝ) := f.S₀ i * (b'^2 + a₀ i * j'^2)

theorem sq_nn (u v) : 0 ≤ f.square i u v := by
  have := a_pos i; have := f.S_pos i
  unfold square; positivity

theorem image {z} (a : z ∈ f.domain i) : ∃ j' b', f.Image i z j' b' := by
  obtain ⟨_,p,⟨_,u⟩,⟨_,v⟩⟩ := a
  exact ⟨_,_,u,v,p⟩

namespace Image
variable {f i} {z : E} {u v : ℝ} (a : f.Image i z u v)
include a

theorem mer : Shadows (f.mer i z) (f.square i u v) := by
  rw [mer_alt]
  have d := a.angular.div (R_sh i a.pos) one_ne_zero
  rw [div_one] at d
  exact (Shadows.real _).mul ((a.radial.pow _).add ((Shadows.real _).mul (d.pow _)))

theorem energy : Shadows (f.energy i z) (f.square i u v / 2) := by
  rw [energy_eq]
  have h := ((h_sh.pow 2).mul (Shadows.real (f.S₀ i))).mul (pot_sh i a.pos)
  rw [zero_pow (by decide),zero_mul,zero_mul] at h
  exact (zero_add (f.square i u v / 2) ▸ h.add (a.mer.div (.ofNat 2) (by norm_num)))

theorem radicand : Shadows (1 + 4*f.energy i z) (1 + 2*f.square i u v) :=
  (show (4:ℝ) * (f.square i u v / 2) = 2 * f.square i u v by ring) ▸
    Shadows.one.add ((Shadows.ofNat 4).mul a.energy)

theorem y : Shadows (f.y i z) ((√(1 + 2*f.square i u v) - 1)/2) :=
  (a.radicand.sqrt.sub .one).div (.ofNat 2) (by norm_num)

end Image

theorem radicand_strong {z} (a : z ∈ f.domain i) :
    Model.Strong (1 + 4*f.energy i z) := by
  obtain ⟨_,_,h⟩ := f.image i a
  exact ⟨_,add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (f.sq_nn i _ _)),h.radicand⟩

theorem y_shadow {z} (a : z ∈ f.domain i) : ∃ u, 0 ≤ u ∧ Shadows (f.y i z) u := by
  obtain ⟨j',b',h⟩ := f.image i a
  have k := f.sq_nn i j' b'
  have r : 1 ≤ √(1 + 2*f.square i j' b') := by
    apply Real.le_sqrt_of_sq_le
    linarith only [k]
  exact ⟨_,div_nonneg (sub_nonneg.mpr r) (by norm_num),h.y⟩

theorem y_eq {z} (a : z ∈ f.domain i) :
    f.y i z * (1 + f.y i z) = f.energy i z := by
  obtain ⟨_,b,h⟩ := f.radicand_strong i a
  have e := K.sq_sqrt (h.pos b).le
  rw [show f.y i z = ((1+4*f.energy i z).sqrt-1)/2 from rfl]
  linear_combination e / 4

private theorem edge_sq {u v} (k : f.square i u v ≤ 20000) :
    |u| < f.edge₀ i / 4 ∧ |v| < f.edge₀ i / 4 := by
  have a := a_pos i
  have s := f.S_pos i
  unfold square at k
  rw [mul_comm, ← le_div_iff₀ s, div_eq_mul_inv] at k
  have b : v^2 ≤ 20000 * (f.S₀ i)⁻¹ :=
    (le_add_of_nonneg_right (by positivity)).trans k
  have c : u^2 ≤ 20000 * (f.S₀ i)⁻¹ * (a₀ i)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ a,mul_comm]
    exact (le_add_of_nonneg_left (by positivity)).trans k
  have d (x : ℝ) : |x| ≤ 1 + x^2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (x-1/2),sq_nonneg (x+1/2)]
  have pa := (inv_pos.mpr a)
  have ps := (inv_pos.mpr s)
  unfold edge₀
  constructor <;> apply (d _).trans_lt <;> linarith only [b,c,pa,ps,mul_pos pa ps]

theorem room {z} (a : z ∈ f.domain i) (k : (f.model i).Hot z) :
    (f.rig i).Table (1/4) z := by
  obtain ⟨u,v,h⟩ := f.image i a
  have w : f.square i u v ≤ 20000 := by
    have sq := Real.sq_sqrt (show 0 ≤ 1 + 2*f.square i u v from
      add_nonneg (by norm_num) (mul_nonneg (by norm_num) (f.sq_nn i _ _)))
    rcases k.2 with p|p
    · have l := h.y.uniq p
      have r : √(1 + 2*f.square i u v) = 1 := by linarith only [l]
      rw [r] at sq; linarith only [sq]
    · have l := h.y.uniq p
      have r : √(1 + 2*f.square i u v) = 200 := by linarith only [l]
      rw [r] at sq; linarith only [sq]
  have s := Shadows.one (A := K) |>.div (.ofNat 4) (by norm_num)
  have m {x y} (e : Shadows (hZ*x) y) (r : |y| < f.edge₀ i / 4) :
      |x| ≤ 1/4 * (f.rig i).edge := by
    change _ ≤ 1/4 * (K.real (f.edge₀ i) / hZ)
    rw [← mul_div_assoc, le_div_iff₀ (mon_pos _), mul_comm,
      ← abs_of_pos (mon_pos _), ← abs_mul]
    exact (e.abs.lt (s.mul (.real _)) (by linarith only [r])).le
  obtain ⟨c,d⟩ := f.edge_sq i w
  exact ⟨(((((Price.mon _).pow _).mul k.1).high (by eprice [])).shadows.abs.lt s
    (by norm_num)).le,m h.angular c,m h.radial d⟩

/-! ## Cylinder and hub -/

def ratio₀ := (q₀ i.rev / √(f.S₀ i.rev)) / (q₀ i / √(f.S₀ i))

theorem ratio_pos : 0 < f.ratio₀ i :=
  div_pos (div_pos (Radii.Spec.q_pos _) (Real.sqrt_pos.mpr (f.S_pos _)))
    (div_pos (Radii.Spec.q_pos _) (Real.sqrt_pos.mpr (f.S_pos _)))

theorem ratio_sh : Shadows (f.rig i).r (f.ratio₀ i) := by
  have n := (div_pos (Radii.Spec.q_pos i) (Real.sqrt_pos.mpr (f.S_pos i))).ne'
  have h := (Round.nAct_sh f.center i.rev).div (Round.nAct_sh f.center i) n
  have p : Atlas.phaseFactor ≠ 0 := by
    apply (Atlas.phaseFactor_sh.pos _).ne'
    rw [neg_div,sub_neg_eq_add]
    positivity
  rw [div_div_div_cancel_right₀ (mon_pos _).ne', Round.nAct,Round.nAct,
    div_div_div_cancel_right₀ p] at h
  exact h

theorem v_limited : Limited (f.rig i).v := by
  have h := (Round.wind_sh i.rev).div (Round.wind_sh i)
    (mul_ne_zero (Radii.Spec.q_pos _).ne' (Real.sqrt_pos.mpr (a_pos i)).ne')
  rw [div_div_div_cancel_right₀ (mon_pos _).ne'] at h
  exact ⟨_,h⟩

theorem sign_int : IntK (sign i) := by
  unfold sign
  split
  · exact .one
  · exact IntK.one.neg

theorem sign_rev : (sign i.rev : K) = -(sign i) := by
  fin_cases i <;> simp [Fin.rev,sign]

theorem t_pos : 0 < t := mon_pos _

theorem m_pos : 0 < f.m i := Round.axial_pos ..

theorem rad_pos : 0 < f.rad :=
  div_pos (mon_pos _) ((Shadows.real _).pos (Loop.Layout.L_pos _))

theorem rad_exact : ExactPrice εVal f.rad := by
  have h := (ExactPrice.mon εVal).div
    (ExactPrice.real (Loop.Layout.L_pos (.disk f.center)).ne')
  rw [sub_zero] at h
  exact h

theorem edge_exact : ExactPrice (-hVal) (f.rig i).edge := by
  have h := (ExactPrice.real (f.edge_pos i).ne').div (ExactPrice.mon hVal)
  rw [zero_sub] at h
  exact h

theorem h_edge : hZ * (f.rig i).edge = K.real (f.edge₀ i) :=
  mul_div_cancel₀ _ (mon_pos _).ne'

theorem L : |(f.rig i).L| = Round.wind i := by
  change |sign i * _| = _
  rw [abs_mul,sign_abs,one_mul,abs_of_pos (Round.wind_pos _)]

theorem vL : (f.rig i).v * (f.rig i).L = sign i * Round.wind i.rev := by
  dsimp only [rig]
  rw [mul_left_comm, div_mul_cancel₀ _ (Round.wind_pos _).ne']

theorem rm : (f.rig i).r * f.m i = f.m i.rev :=
  div_mul_cancel₀ _ (f.m_pos i).ne'

theorem rate : -(f.m i * f.V i) = sign i * f.ν i := by
  rw [V,mul_neg,neg_neg,mul_div_cancel₀ _ (f.m_pos i).ne']

theorem beat :
    (f.rig i).u*f.m i + (f.rig i).r*(-(f.m i * f.V i)) = sign i * f.ν i.rev := by
  change (f.rig i).r*(f.V i + f.V i.rev)*_ + _ = _
  have e := f.rate i.rev
  rw [sign_rev, ← f.rm] at e
  linear_combination -e

theorem table_domain {z} (s : z ∈ strip) (k : (f.rig i).Table 5 z) : z ∈ f.domain i := by
  have a := (Price.ofNat 5).of_abs_le (k.1.trans (le_abs_self _))
  have b := a.div ((ExactPrice.mon α).pow 60).low
  change Price _ (t^60 * pos z / t^60) at b
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ t_pos.ne')] at b
  have m {x} (h : |x| ≤ 5 * (f.rig i).edge) : Limited (hZ*x) := by
    apply ((Shadows.ofNat 5).mul (Shadows.real (f.edge₀ i))).limited.of_abs_le
    rw [abs_mul,abs_of_pos (mon_pos _), ← f.h_edge,mul_left_comm 5]
    exact (mul_le_mul_of_nonneg_left h (mon_pos _).le).trans (le_abs_self _)
  exact ⟨s,b.mono (show -(70*α) ≤ _ by eprice []),m k.2.1,m k.2.2⟩

theorem pay_le : (f.model i).pay ≤ s 258 := by
  change 10^200 * α ≤ _
  eprice []

theorem cheap {x y : K} {p q} (a : Price p x) (b : Low q y)
    (k : 0 < y) (d : q < p) : x < y :=
  (le_abs_self _).trans_lt (((a.high d).abs_lt b).trans_eq (abs_of_pos k))

namespace Good
variable {f} (h : f.Good)
include h

theorem winding : (f.hub i).Winding IntK Round.mzZ := by
  unfold hub
  constructor
  · exact (sign_int i).mul (Round.wind_int i)
  · exact (f.vL i).symm ▸ (sign_int i).mul (Round.wind_int _)
  · exact Round.axial_grid ..
  · dsimp only
    rw [← mul_div_assoc,rm]
    exact Round.axial_grid ..
  · exact (f.rate i).symm ▸ (sign_int i).mul (h.ν i)
  · exact (f.beat i).symm ▸ (sign_int i).mul (h.ν _)

theorem u : Shadows (f.rig i).u (f.ratio₀ i * (2*speed)) :=
  (two_mul speed).symm ▸ (f.ratio_sh i).mul ((h.V i).add (h.V _))

theorem snug : (f.hub i).Snug Morning.q (mon (s 350)) := by
  have qq := Round.kap_sh i
  have rr := f.ratio_sh i
  have uu := h.u i
  have vv := (f.v_limited i).price
  have un := mul_pos (f.ratio_pos i) (mul_pos (by norm_num : (0:ℝ)<2) speed_pos)
  have qn := Radii.Spec.q_pos i
  have mm := Round.axial_exact f.center i
  have tt := ExactPrice.mon α
  have wage := ExactPrice.mon (-Morning.wage)
  have cp {x : K} {p} (k : Price p x) (d : -Morning.wage < p) : x < Morning.q :=
    cheap k wage.low (mon_pos _) d
  have cp0 {x : K} (k : Price 0 x) : x < Morning.q := cp k (by eprice [])
  have rp := Price.one.div wage.low
  have ti {x : K} (k : Price 0 x) : x < t⁻¹ :=
    cheap k tt.inv.low (inv_pos.mpr t_pos) (neg_lt_zero.mpr α_pos)
  have ten : Shadows (10:K) 10 := .ofNat _
  have mid := mid_sh i
  have l := Round.wind_exact i
  have ln := Round.wind_pos i
  unfold Hub.Snug Hub.Test hub
  dsimp only
  rw [f.L]
  refine ⟨cp tt.price.abs (by eprice []), cp0 qq.price.abs, cp l.price (by eprice []),
    cp0 uu.price.abs, cp0 rr.price.abs, cp0 vv.abs, cp (f.edge_exact i).price.abs (by eprice []),
    cp0 mid.price.abs, cp f.rad_exact.price.abs (by eprice []), cp mm.price.abs (by eprice []),
    cp0 (h.V i).price.abs, cheap rp tt.low t_pos (by eprice []),
    ((tt.price.high α_pos).shadows.lt (Shadows.one.div (.ofNat _) (by norm_num)) (by norm_num)),
    cheap tt.price (qq.low qn.ne') (qq.pos qn) α_pos, ti qq.price,
    cheap (tt.pow _).inv.price l.low ln (by eprice []),
    cheap l.price (tt.pow _).inv.low (inv_pos.mpr (pow_pos t_pos _)) (by eprice []),
    cheap tt.price (uu.low un.ne') (uu.pos un) α_pos, ti uu.price,ti rr.price.abs,ti vv.abs,
    cheap tt.inv.price (f.edge_exact i).low
      (div_pos ((Shadows.real _).pos (f.edge_pos i)) (mon_pos _)) (by eprice []),
    ((Shadows.ofNat _).div ten (by norm_num)).lt mid (by norm_num),
    mid.lt ((Shadows.ofNat _).div ten (by norm_num)) (by norm_num),
    cheap rp f.rad_exact.low f.rad_pos (by eprice []),
    (f.rad_exact.price.high (by eprice [])).shadows.lt
      (Shadows.one.div (.ofNat _) (by norm_num)) (by norm_num),
    cheap rp mm.low (f.m_pos i) (by eprice []),
    cheap (Price.mon _) (tt.pow _).low (pow_pos t_pos _) (by eprice [])⟩

theorem strong : (f.hub i).Strong Round.mzZ (mon (s 350)) Morning.wage :=
  Hub.strong (h.snug i).weak (h.winding i) (by eprice []) (mon_pos _) (.mon _)

theorem clean : (f.rig i).Clean hVal :=
  ⟨(h.strong i).nice.clean.bd,by eprice [],(ExactPrice.mon _).low.mono (by eprice []),
   (f.edge_exact i).price⟩

theorem sound : (f.model i).Sound where
  bounds := (h.clean i).bd
  α := α_pos
  t := .mon _
  cost := (f.pay_le i).trans (show _ ≤ hVal by eprice [])
  h_pos := mon_pos _
  h := .mon _
  a := ⟨_,a_pos i,.real _⟩
  S := ⟨_,f.S_pos i,.real _⟩
  c := ⟨_,mul_pos (by norm_num : (0:ℝ)<2) speed_pos,h.c⟩
  v := f.v_limited i
  u := by
    have a := (h.u i).sub (h.c.mul (f.ratio_sh i))
    rw [mul_comm (f.ratio₀ i), sub_self] at a
    exact a
  r := ⟨_,f.ratio_pos i,f.ratio_sh i,WindowLaw.doppler _ _⟩
  mid := mid_sh i
  lifts := W_lifts i
  hol _ := W_hol i
  tails := Tone.tails i
  limits := ⟨_,_,f.limits i⟩
  edge := by
    change Model.Strong (hZ * (f.rig i).edge)
    rw [h_edge]
    exact ⟨_,f.edge_pos i,.real _⟩
  room _ := f.room i

end Good

/-! ## Sharp widths -/

theorem q_exact : ExactPrice 0 (f.rig i).q :=
  (Round.kap_sh i).exactPrice (Radii.Spec.q_pos _).ne'

private theorem ratio {a x y u v : K} (p : Price 0 a) (d : High 0 (y-x)) (e : High 0 (v-u))
    (n : ExactPrice 0 u) (m : Limited (a*(x/u))) : Limited (a*(y/v)) := by
  have l : ExactPrice 0 v := add_sub_cancel u v ▸ n.add e
  have h := ((p.mul_high d).sub (m.price.mul_high e)).div l.low
  rw [add_zero,sub_zero] at h
  have k : High 0 (a*(y/v) - a*(x/u)) := by
    convert! h using 1
    have := n.low.ne_zero; have := l.low.ne_zero
    field_simp
    ring
  simpa using k.shadows.limited.add m

theorem disc_in {z} (a : z ∈ f.domain i) : disc 0 z ⊆ f.domain i := by
  obtain ⟨⟨s,n⟩,p,j,k⟩ := a
  intro y d
  change High 0 _ at d
  have e : High 0 (P y-P z) := d.snd.apply 0
  have l := (abs_lt.mp (e.abs_lt n.low)).1
  rw [abs_of_pos s] at l
  have h := h_sh.limited.price
  refine ⟨⟨by linarith only [l], ?_⟩,scope_disc p (d.fst.apply 3),
    ratio h (show High 0 (J y-J z) from d.snd.apply 1) e n j,?_⟩
  · simpa using n.add e
  change Limited (hZ * ((f.rig i).τ * (b z / _))) at k
  change Limited (hZ * ((f.rig i).τ * (b y / _)))
  rw [tau, ← mul_assoc] at k ⊢
  have q : ExactPrice 0 (f.model i).rig.q := f.q_exact i
  apply ratio _ (show High 0 (b y-b z) from d.snd.apply 2) _ _ k
  · simpa using h.mul τ_sh.price
  · rw [← mul_sub]; simpa using q.price.mul_high e
  · simpa using q.mul n

/-- Function with lifts and width zero on the model domain. -/
structure Glaze {A R : Type} [Reps A R] [Arcs A] (g : E → A) : Prop where
  lifts : LiftsOn g (f.domain i)
  hol {z} : z ∈ f.domain i → Hol g (disc 0 z)

namespace Glaze
variable {f i} {g j : E → K}

theorem mul (a : f.Glaze i g) (b : f.Glaze i j) : f.Glaze i (fun z => g z * j z) :=
  ⟨a.lifts.mul b.lifts,fun m => (a.hol m).mul (b.hol m)⟩

theorem add (a : f.Glaze i g) (b : f.Glaze i j) : f.Glaze i (fun z => g z + j z) :=
  ⟨a.lifts.add b.lifts,fun m => (a.hol m).add (b.hol m)⟩

theorem sub (a : f.Glaze i g) (b : f.Glaze i j) : f.Glaze i (fun z => g z - j z) :=
  ⟨a.lifts.sub b.lifts,fun m => (a.hol m).sub (b.hol m)⟩

theorem pow (a : f.Glaze i g) (n : ℕ) : f.Glaze i (fun z => g z ^ n) :=
  ⟨a.lifts.pow n,fun m => (a.hol m).pow n⟩

theorem div (a : f.Glaze i g) (b : f.Glaze i j) {p}
    (d : ∀ z ∈ f.domain i, ExactPrice p (j z)) :
    f.Glaze i (fun z => g z / j z) :=
  ⟨a.lifts.div b.lifts (fun z m => (d z m).low.ne_zero),
    fun m => (a.hol m).div (b.hol m) (fun _ v => d _ (f.disc_in i m v))⟩

theorem const (k : K) : f.Glaze i (fun _ => k) :=
  ⟨.const _,fun _ => .const _⟩

theorem div_const (a : f.Glaze i g) (k : K) : f.Glaze i (fun z => g z / k) := by
  simp only [div_eq_mul_inv]
  exact a.mul (.const _)

theorem sqrt (a : f.Glaze i g) {p} (d : ∀ z ∈ f.domain i, ExactPrice p (g z)) :
    f.Glaze i (fun z => (g z).sqrt) := by
  refine ⟨a.lifts.sqrt, ?_⟩
  intro z m u b e
  have k t h := d _ (f.disc_in i m (e (x := t) h))
  have l := k _ zero_mem_delta
  exact (a.hol m b e).sqrt l.low (fun t h => (k t h).price.sub l.price)

end Glaze

theorem zg1 (k) : f.Glaze i (fun z => z.1 k) :=
  ⟨.apply (.fst .id) _,fun _ => .apply (.fst .id) _⟩

theorem zg2 (k) : f.Glaze i (fun z => z.2 k) :=
  ⟨.apply (.snd .id) _,fun _ => .apply (.snd .id) _⟩

theorem zgP : f.Glaze i P := f.zg2 i _

theorem zgj : f.Glaze i j :=
  (f.zg2 i _).div (f.zgP i) (fun _ m => m.1.2)

theorem zgk : f.Glaze i (f.rig i).k :=
  (f.zg2 i _).div ((Glaze.const _).mul (f.zgP i))
    (fun _ m => (f.q_exact i).mul m.1.2)

theorem zgB : f.Glaze i (f.B i) := (Glaze.const _).mul (f.zgk i)

theorem zgpos : f.Glaze i pos := f.zg1 i _

theorem zgW : f.Glaze i (fun z => W i (pos z)) :=
  ⟨(W_lifts i).comp (f.zgpos i).lifts (fun _ m => m.2.1),
    fun m => (W_hol i m.2.1).comp ((f.zgpos i).hol m) (fun _ d => (High.fst d).apply 3)⟩

theorem zgR : f.Glaze i (fun z => R i (pos z)) :=
  (Glaze.const _).add ((Glaze.const _).mul (f.zgpos i))

theorem zge : f.Glaze i (f.model i).e := by
  unfold Model.e
  simp only [radius]
  exact ((Glaze.const _).mul ((f.zgW i).add (((f.zgk i).pow _).div_const _))).add
    (((((f.zgj i).pow _).sub (.const _)).mul (.const _)).div
      ((Glaze.const _).mul ((f.zgR i).pow _)) (fun z m =>
        ((Shadows.ofNat 2).exactPrice (by norm_num)).mul (((R_sh i m.2.1).exactPrice one_ne_zero).pow _)))

theorem zgy : f.Glaze i (f.y i) := by
  have k z (m : z ∈ f.domain i) : ExactPrice 0 (1 + 4*f.energy i z) := by
    obtain ⟨_,b,h⟩ := f.radicand_strong i m
    exact h.exactPrice b.ne'
  have g : f.Glaze i (fun z => 1 + 4*f.energy i z) :=
    (Glaze.const _).add ((Glaze.const _).mul ((Glaze.const _).mul (f.zge i)))
  exact ((g.sqrt k).sub (.const _)).div_const _

theorem zgH : f.Glaze i (f.model i).H₀ :=
  ((f.zgP i).mul (.const _)).mul (f.zgy i)

end Tone
end

/-!
# Comparison at the ring with the optical model

Expand the shell equation in the Atlas. We need a finer estimate for
the residual at the model solution: it gains the "weight", the squared
inclination scale floored at h².
-/

section
namespace Tone
open ZoomCalc Glide Vortex
open scoped Matrix

variable [Request] [Design] [Block] [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable (f : Tone) (i : Hand)

/-- Dot in radial-tangential components placed in the standard meridian plane. -/
def arrow (θ a b : K) := vec2 (a*θ.cos-b*θ.sin) (a*θ.sin+b*θ.cos)

abbrev θ (z : E) := (f.hub i).angle z

def place (z : E) := Luma.polar (R i (pos z)) (f.θ i z)

/-- Meridian normalization using the *actual* axial frequency. -/
def scale := Round.kap i / Round.kAct f.center i
def turn := (f.rig i).L / Round.kap i
def correction := Round.k f.center i / Round.kAct f.center i

def radial (z : E) := f.scale i * (hZ * f.B i z)
def tangent (z : E) := f.scale i * f.turn i * (hZ * j z / R i (pos z))
def meridian (z : E) := arrow (f.θ i z) (f.radial i z) (f.tangent i z)

/-- Fiber displacement at perturbed energy. -/
def drop (δ : KV 2) (z : E) (e : K) := hZ^2*δ i + f.y i z + e

def fiber (d : K) : KV 2 :=
  fun j => if i=j then -(sign i * d) else sign i * (1+d)

/-- Momentum in the Atlas frame (in units P / phaseFactor).
Parameter `e` is excess energy, in units cP. -/
def covector (δ : KV 2) (z : E) (e : K) :=
  stack2 (fiber i (f.drop i δ z e)) (f.meridian i z)

def error (z : E) (e ψ : K) := ψ + e * (1 + 2*f.y i z + e)

abbrev weight (z : E) := (f.model i).weight z
abbrev gain : ℝ := s 260

theorem arrow_sq (x a b) :
    arrow x a b ⬝ᵥ arrow x a b = a^2 + b^2 := by
  simp only [arrow,dotProduct,Fin.sum_univ_two]
  change (_*x.cos-_*x.sin)*(_*x.cos-_*x.sin) + (_*x.sin+_*x.cos)*(_*x.sin+_*x.cos) = _
  linear_combination (a^2 + b^2) * x.sin_sq_add_cos_sq

theorem place_sq (z) : f.place i z ⬝ᵥ f.place i z = R i (pos z) ^ 2 := by
  simpa [arrow,place,Luma.polar] using arrow_sq (f.θ i z) (R i (pos z)) 0

theorem scale_sq : f.scale i ^ 2 = f.S i * f.correction i ^ 2 := by
  rw [scale,correction,div_pow,div_pow,← Round.k_sq f.center]
  unfold S
  ring

theorem turn_sq : f.turn i ^ 2 = a i := by
  rw [turn,div_pow,← sq_abs (f.rig i).L,f.L, ← div_pow]
  exact Round.radius_square i

theorem meridian_sq (z) :
    f.meridian i z ⬝ᵥ f.meridian i z = f.correction i ^ 2 * f.mer i z := by
  rw [meridian,arrow_sq,radial,tangent,f.mer_alt]
  simp only [mul_pow,scale_sq,turn_sq]
  ring

theorem gain_pos : 0 < gain := by eprice []

theorem corr_sub : Price gain (f.correction i - 1) := by
  have h := (Round.kAct_error f.center i).div (Round.kAct_exact f.center i).low
  rw [sub_div,div_self (Round.kAct_pos f.center i).ne'] at h
  rw [← neg_sub]
  exact (h.mono (by eprice [])).neg

theorem correction_sh : Shadows (f.correction i) 1 := by
  simpa using ((f.corr_sub i).high gain_pos).shadows.add .one

theorem corr_sq : Price gain (f.correction i ^ 2 - 1) := by
  rw [show f.correction i ^ 2 - 1 = (f.correction i - 1) * (f.correction i + 1) by ring]
  simpa using (f.corr_sub i).mul ((f.correction_sh i).price.add .one)

theorem scale_sh : Shadows (f.scale i) √(f.S₀ i) := by
  have h := (Shadows.real (f.S₀ i)).mul ((f.correction_sh i).pow 2)
  have n : 0 < f.scale i := div_pos (Round.kap_pos i) (Round.kAct_pos ..)
  have l : Shadows (f.scale i ^ 2) (f.S₀ i) := by
    rw [one_pow, mul_one] at h
    rw [scale_sq]
    exact h
  simpa [K.sqrt_sq_eq_abs,abs_of_pos n] using l.sqrt

theorem turn_limited : Limited (f.turn i) := by
  have h := (Shadows.real (a₀ i)).sqrt
  change Shadows (a i).sqrt _ at h
  rw [← f.turn_sq,K.sqrt_sq_eq_abs] at h
  exact h.limited.of_abs_le (abs_abs _).symm.le

theorem turn_inv : Limited (f.turn i)⁻¹ := by
  rw [show (f.turn i)⁻¹ = f.turn i * (f.turn i ^ 2)⁻¹ by
        by_cases h : f.turn i = 0
        · simp [h]
        field_simp,
    f.turn_sq]
  exact (f.turn_limited i).mul ((Shadows.real _).inv (a_pos i).ne').limited

theorem weight_eq (z) :
    f.weight i z = hZ^2 + (hZ * j z)^2 + (hZ * f.B i z)^2 := by
  dsimp only [weight, Model.weight,model,B]
  ring

theorem weight_pos (z) : 0 < f.weight i z := by
  rw [weight_eq]
  have h : 0 < hZ := mon_pos _
  positivity

/-- Weight has price twice β here. -/
structure Scale (z : E) (β : ℝ) : Prop where
  domain : z ∈ f.domain i
  weight : ExactPrice (2*β) (f.weight i z)

theorem hasScale {z} (k : z ∈ f.domain i) : ∃ β, f.Scale i z β := by
  obtain ⟨p,a⟩ := exists_exact (f.weight_pos i z).ne'
  exact ⟨p/2,k, (show p = 2*(p/2) by ring) ▸ a⟩

namespace Scale
variable {f i} {z : E} {β : ℝ} (h : f.Scale i z β)
include h

theorem nonneg : 0 ≤ β := by
  obtain ⟨_,_,a⟩ := f.image i h.domain
  have p : Price 0 (f.weight i z) := by
    rw [weight_eq]
    exact (((h_sh.pow 2).add (a.angular.pow 2)).add (a.radial.pow 2)).price
  linarith only [p.le h.weight.low]

private theorem small {x} (k : x^2 ≤ f.weight i z) : Price β x := by
  have g := (h.weight.price.of_le (sq_nonneg _) k).sqrt
  rw [K.sqrt_sq_eq_abs, show 2*β/2=β by ring] at g
  exact g.of_abs_le (abs_abs _).symm.le

theorem le : β ≤ hVal := by
  apply Price.le (h.small _) (ExactPrice.mon _).low
  rw [weight_eq]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem angular : Price β (hZ * j z) := by
  apply h.small
  rw [weight_eq]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem radial : Price β (hZ * f.B i z) := by
  apply h.small
  rw [weight_eq]
  exact le_add_of_nonneg_left (by positivity)

theorem position : pos z ∈ scope := h.domain.2.1

theorem mer : Price (2*β) (f.mer i z) := by
  rw [f.mer_alt]
  have j : Price β (hZ * j z / R i (pos z)) := by
    simpa using h.angular.div ((R_sh i h.position).low one_ne_zero)
  have a := (Price.real (a₀ i)).mul (j.pow 2)
  rw [zero_add] at a
  have g := (Price.real (f.S₀ i)).mul ((h.radial.pow 2).add a)
  rw [zero_add,Nat.cast_ofNat] at g
  exact g

theorem meridian (k : Fin 2) : Price β (f.meridian i z k) := by
  have p := ((f.correction_sh i).pow 2).price.mul h.mer
  rw [zero_add, ← meridian_sq] at p
  have r : (f.meridian i z k)^2 ≤ f.meridian i z ⬝ᵥ f.meridian i z := by
    rw [sq]
    exact Finset.single_le_sum (fun x _ => mul_self_nonneg (f.meridian i z x)) (Finset.mem_univ k)
  have g := (p.of_le (sq_nonneg _) r).sqrt
  rw [K.sqrt_sq_eq_abs, show 2*β/2=β by ring] at g
  exact g.of_abs_le (abs_abs _).symm.le

end Scale

private theorem low_two : Low 0 (2:K) := (Shadows.ofNat _).low (by norm_num)

private theorem mul0 {x y : K} {p} (a : Price p x) (b : Price 0 y) :
    Price p (x*y) := by simpa using a.mul b

private theorem twice {x : K} {p} (a : Price p x) : Price p (2*x) := by
  simpa using (Price.ofNat 2).mul a

private theorem halfK {x : K} {p} (a : Price p x) : Price p (x/2) := by
  simpa using a.div low_two

private theorem h2 : Price (2*hVal) (hZ^2) := by
  simpa using (Price.mon hVal).pow 2

theorem Scale.y {f : Tone} {i z β} (h : f.Scale i z β) : Price (2*β) (f.y i z) := by
  obtain ⟨v,n,a⟩ := f.y_shadow i h.domain
  have k := (Shadows.one.add a).exactPrice (show 1+v ≠ 0 by linarith only [n])
  have p : Price (2*β) (f.energy i z) := by
    rw [energy_eq]
    exact (mul0 (mul0 (h2.mono (by linarith only [h.le])) (Price.real _))
      (pot_sh i h.position).price).add (halfK h.mer)
  rw [← f.y_eq i h.domain] at p
  have g := p.div k.low
  rwa [sub_zero, mul_div_cancel_right₀ _ k.low.ne_zero] at g

/-! ## Optical estimates

At any energy in the size range we get small error.
If the excess is already on a finer scale through the full weight scale,
we gain this same additional price for error.
-/

abbrev F := Soft.fiber
abbrev M := Soft.mer

private theorem total (u : Fin 4 → K) :
    ∑ j, u j = u (F i) + u (F i.rev) + ∑ a, u (M a) := by
  rw [Fin.sum_univ_four,Fin.sum_univ_two]
  fin_cases i
  · exact add_assoc _ _ _
  · exact (add_assoc _ _ _).trans (congrArg (· + _) (add_comm _ _))

private theorem cases4 {p : Fin 4 → Prop} (a : p (F i)) (b : p (F i.rev))
    (m : ∀ t, p (M t)) (j) : p j := by
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact m 0 | exact m 1

private theorem etaF (v : KV 4) : (Soft.eta *ᵥ v) (F i) = v (F i.rev) := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  fin_cases i
  · change 0*_ + 1*_ + 0*_ + 0*_ = v 1; simp
  · change 1*_ + 0*_ + 0*_ + 0*_ = v 0; simp

private theorem etaM (v : KV 4) (a) : (Soft.eta *ᵥ v) (M a) = v (M a) := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  fin_cases a
  · change 0*_ + 0*_ + 1*_ + 0*_ = v 2; simp
  · change 0*_ + 0*_ + 0*_ + 1*_ = v 3; simp

theorem covector_i (δ z e) : f.covector i δ z e (F i) = -(sign i * f.drop i δ z e) := by
  fin_cases i <;> rfl

theorem covector_rev (δ z e) :
    f.covector i δ z e (F i.rev) = sign i * (1 + f.drop i δ z e) := by
  fin_cases i <;> rfl

theorem covector_mer (δ z e a) : f.covector i δ z e (M a) = f.meridian i z a := by
  fin_cases a <;> rfl

theorem axial (δ z e) :
    f.covector i δ z e (F i) + f.covector i δ z e (F i.rev) = sign i := by
  rw [covector_i,covector_rev]
  ring

theorem covector_exact {z} (h : z ∈ f.domain i) {δ e}
    (d : Price 0 (δ i)) (k : Price 0 e) :
    ExactPrice 0 (f.covector i δ z e) := by
  obtain ⟨β,s⟩ := f.hasScale i h
  have x : Price 0 (f.drop i δ z e) :=
    ((mul0 (h2.mono (by eprice [])) d).add (s.y.mono (by linarith only [s.nonneg]))).add k
  refine ⟨?_,?_⟩
  · intro j
    induction j using cases4 i with
    | a => rw [covector_i]; exact (mul0 (sign_price _) x).neg
    | b => rw [covector_rev]; exact mul0 (sign_price _) (Price.one.add x)
    | m t => rw [covector_mer]; exact (s.meridian t).mono s.nonneg
  · intro g
    have z := (High.apply g (F i)).add (High.apply g (F i.rev))
    rw [axial] at z
    unfold sign at z
    split at z
    · exact (ExactPrice.one.low z)
    · exact (ExactPrice.one.neg.low z)

def mismatch (g : KMat 4 4) := g - Soft.eta

structure Test (z : E) (δ : KV 2) (e ψ : K) (g : KMat 4 4) (X : KV 4) : Prop where
  detune : Price 0 (δ i)
  shoal : RawVac.Shoal f.center δ (f.place i z) g
  symmetric : g.IsSymm
  cost : Price 0 X
  lower : g *ᵥ X = f.covector i δ z e
  residual : Price (s 410) (ψ - (f.covector i δ z e ⬝ᵥ X)/2)

structure Probe (z : E) (δ : KV 2) (e ψ : K) (g : KMat 4 4) (X : KV 4)
    (β γ : ℝ) : Prop extends f.Test i z δ e ψ g X, f.Scale i z β where
  n : 0 ≤ γ
  l : γ ≤ β
  fine : Price (2*γ) e

namespace Probe
variable {f i} {z δ e ψ g X β γ} (h : f.Probe i z δ e ψ g X β γ)
include h

theorem le : γ ≤ hVal := h.l.trans h.toScale.le

theorem mer (a) : Price γ (f.meridian i z a) :=
  (h.toScale.meridian a).mono h.l

theorem y : Price (2*γ) (f.y i z) :=
  h.toScale.y.mono (by linarith only [h.l])

theorem gap : Price (2*γ) (f.drop i δ z e) :=
  (((mul0 h2 h.detune).mono (by linarith only [h.le])).add h.y).add h.fine

theorem thin (a b) : Price hVal (mismatch g a b) := h.shoal.thin a b

theorem core : mismatch g (F i) (F i) = g (F i) (F i) := by
  fin_cases i <;> exact sub_zero _

theorem off (j a) : Price (2*hVal) (mismatch g (F j) (M a)) := by
  rw [show mismatch g (F j) (M a) = g (F j) (M a) by
        fin_cases j <;> fin_cases a <;> exact sub_zero _]
  exact h.shoal.shift j a

theorem alt (j a) : Price (2*hVal) (mismatch g (M a) (F j)) := by
  rw [show mismatch g (M a) (F j) = g (M a) (F j) by
        fin_cases j <;> fin_cases a <;> exact sub_zero _, h.symmetric.apply]
  exact h.shoal.shift j a

theorem lead : Price gain
    (Soft.potential i g - δ i - f.S i * pot i (Ray.pos z)) := by
  rw [← potential _ h.toScale.position (f.place_sq i z)]
  exact h.shoal.potential i

theorem factor : mismatch g (F i) (F i) = -(2*hZ^2 * Soft.potential i g) := by
  have p : 0 < hZ := mon_pos _
  rw [Soft.potential,mul_div_cancel₀ _ (by positivity),neg_neg,h.core]

theorem axis : Price (2*hVal) (mismatch g (F i) (F i)) := by
  have p := ((h.lead.mono gain_pos.le).add
    (mul0 (Price.real (f.S₀ i)) (pot_sh i h.toScale.position).price)).add h.detune
  change Price 0 (Soft.potential i g - _ - _ + f.S i * _ + _) at p
  rw [sub_add_cancel, sub_add_cancel] at p
  rw [h.factor]
  exact (mul0 (twice h2) p).neg

theorem force (a) : Price hVal ((mismatch g *ᵥ X) a) :=
  (h.shoal.thin.mulVec h.cost).apply a |>.mono (by simp)

theorem flat :
    Soft.eta *ᵥ X = f.covector i δ z e - mismatch g *ᵥ X := by
  rw [mismatch,Matrix.sub_mulVec,h.lower]
  abel

theorem Xi :
    X (F i) = sign i * (1 + f.drop i δ z e) - (mismatch g *ᵥ X) (F i.rev) := by
  have q := congrFun h.flat (F i.rev)
  rwa [etaF,Fin.rev_rev,Pi.sub_apply,covector_rev] at q

theorem Xrev :
    X (F i.rev) = -(sign i * f.drop i δ z e) - (mismatch g *ᵥ X) (F i) := by
  have q := congrFun h.flat (F i)
  rwa [etaF,Pi.sub_apply,covector_i] at q

theorem Xm (a) :
    X (M a) = f.meridian i z a - (mismatch g *ᵥ X) (M a) := by
  have q := congrFun h.flat (M a)
  rwa [etaM,Pi.sub_apply,covector_mer] at q

theorem dim : Price γ (X (F i.rev)) := by
  rw [h.Xrev]
  exact (((sign_price _).mul h.gap).neg.mono (by linarith only [h.n])).sub
    ((h.force _).mono h.le)

theorem improve : Price (hVal+γ) ((mismatch g *ᵥ X) (F i)) := by
  rw [Matrix.mulVec,dotProduct,total i]
  exact (((mul0 h.axis (h.cost.apply _)).mono (by linarith only [h.le])).add
    ((h.thin _ _).mul h.dim)).add
      (.sum (fun a _ => (mul0 (h.off _ a) (h.cost.apply _)).mono (by linarith only [h.le])))

theorem dimmer : Price (2*γ) (X (F i.rev)) := by
  rw [h.Xrev]
  exact (((sign_price _).mul h.gap).neg.mono (by simp)).sub
    (h.improve.mono (by linarith only [h.le]))

theorem merX (a) : Price γ (X (M a)) :=
  (h.Xm a).symm ▸ (h.mer a).sub ((h.force _).mono h.le)

theorem force_mer (a) : Price (hVal+γ) ((mismatch g *ᵥ X) (M a)) := by
  rw [Matrix.mulVec,dotProduct,total i]
  exact (((mul0 (h.alt _ _) (h.cost.apply _)).mono (by linarith only [h.le])).add
    ((h.thin _ _).mul h.dim)).add
      (.sum (fun b _ => (h.thin _ _).mul (h.merX b)))

theorem principal :
    Price (hVal+2*γ) ((mismatch g *ᵥ X) (F i) - mismatch g (F i) (F i) * sign i) := by
  have p : Price γ (X (F i) - sign i) := by
    rw [h.Xi,mul_add,mul_one,sub_right_comm,add_sub_cancel_left]
    exact (((sign_price _).mul h.gap).mono (by linarith only [h.n])).sub
      ((h.force _).mono h.le)
  rw [Matrix.mulVec,dotProduct,total i,add_sub_right_comm,
    add_sub_right_comm (_ * X (F i)),← mul_sub]
  exact (((h.axis.mul p).mono (by linarith only [h.le])).add
    ((h.thin _ _).mul h.dimmer)).add
      (.sum (fun b _ => ((h.off _ _).mul (h.merX b)).mono (by linarith only [h.le])))

theorem expansion :
    Price (hVal+2*γ)
      (f.covector i δ z e ⬝ᵥ X -
       (-2 * f.drop i δ z e * (1 + f.drop i δ z e)
         + f.meridian i z ⬝ᵥ f.meridian i z - mismatch g (F i) (F i))) := by
  have a := (mul0 h.principal (sign_price i)).add
    (mul0 ((h.force (F i)).mul h.gap) (sign_price i))
  have b := a.sub (mul0 ((h.force (F i.rev)).mul h.gap) (sign_price i))
  have m : Price (hVal+2*γ)
      (∑ t, (mismatch g *ᵥ X) (M t) * f.meridian i z t) :=
    .sum fun t _ => ((h.force_mer t).mul (h.mer t)).mono (by linarith)
  rw [dotProduct,total i,covector_i,covector_rev,h.Xi,h.Xrev, dotProduct,
    Fin.sum_univ_two,Fin.sum_univ_two,covector_mer,covector_mer,h.Xm,h.Xm]
  rw [Fin.sum_univ_two] at m
  convert! (b.add m).neg using 1
  have k : (sign i : K)^2 = 1 := by rw [← sq_abs, sign_abs, one_pow]
  linear_combination (-(2*f.drop i δ z e*(1+f.drop i δ z e)+mismatch g (F i) (F i))) * k

theorem done : Price (gain+2*γ) (f.error i z e ψ) := by
  have c : gain ≤ hVal := by eprice []
  have d : gain + 2*hVal ≤ s 410 := by eprice []
  have a := h.residual.mono (show gain+2*γ ≤ _ by linarith only [d,h.le])
  have b := halfK h.expansion
  rw [h.factor, meridian_sq] at b
  have k := a.add (b.mono (by linarith only [c]))
  have l := k.add ((h2.mul h.lead).mono (by linarith only [h.le]))
  have m := l.add (halfK (((f.corr_sq i).mul h.toScale.mer).mono (by linarith only [h.l])))
  have t := (mul0 h2 h.detune).mul (h.gap.add (h.y.add h.fine))
  have r := m.sub (t.mono (by linarith only [c,gain_pos]))
  convert! r using 1
  unfold error drop
  linear_combination - f.y_eq i h.domain - f.energy_eq i z

end Probe

theorem Test.estimate {f : Tone} {i z δ e ψ g X β}
    (h : f.Test i z δ e ψ g X) (s : f.Scale i z β) {γ}
    (n : 0 ≤ γ) (l : γ ≤ β) (p : Price (2*γ) e) :
    Price (gain+2*γ) (f.error i z e ψ) :=
  Probe.done (show f.Probe i z δ e ψ g X β γ from ⟨h,s,n,l,p⟩)

/-! ## Bootstrapping the energy regularity

Suppose lab energy has selected the right root (only a positivity
test is required) and we have the metric estimate and a sharp
width for the *shell*. We get a uniform Picard
approximation, which later gives sharp width for the root. The weighted gain estimate applies to the root.
-/

def slope (z : E) := 1 + 2*f.y i z

/-- Correction step from the shell residual. -/
def step (ψ : E → K → K) (z : E) (e : K) := e + ψ z e / f.slope i z

def iterate (ψ : E → K → K) : ℕ → E → K
  | 0, _ => 0
  | n+1,z => f.step i ψ z (iterate ψ n z)

structure Shell (ψ : E → K → K) (ex : E → K) : Prop where
  good : f.Good
  test : ∀ z ∈ f.domain i, ∀ e, Price 0 e → ∃ δ g X, f.Test i z δ e (ψ z e) g X
  hol : ∀ z ∈ f.domain i, Hol (Function.uncurry ψ) (disc 0 z ×ˢ disc 0 0)
  root : ∀ z ∈ f.domain i, Price 0 (ex z) ∧ ψ z (ex z) = 0 ∧
    0 ≤ f.V i + f.c * (f.y i z + ex z)

theorem slope_exact {z} (m : z ∈ f.domain i) : ExactPrice 0 (f.slope i z) := by
  obtain ⟨u,n,h⟩ := f.y_shadow i m
  exact (Shadows.one.add ((Shadows.ofNat 2).mul h)).exactPrice (by linarith only [n])

namespace Shell
variable {f i} {ψ ex} (h : f.Shell i ψ ex) {z} (m : z ∈ f.domain i)
include h m

theorem low : Low 0 (f.slope i z + ex z) := by
  obtain ⟨u,n,a⟩ := f.y_shadow i m
  have b := (Shadows.one.add a).sub ((h.good.V i).div h.good.c
    (mul_pos (by norm_num) speed_pos).ne')
  rw [show speed/(2*speed) = 1/2 by have := speed_pos; field_simp] at b
  have k : 0 < 1+u-1/2 := by linarith only [n]
  apply (b.low k.ne').of_abs_le
  rw [abs_of_pos (b.pos k),slope]
  apply le_trans _ (le_abs_self _)
  have r : -(f.y i z + ex z) ≤ f.V i / f.c :=
    (le_div_iff₀ (h.good.c.pos (mul_pos (by norm_num) speed_pos))).mpr
      (by linarith only [(h.root z m).2.2])
  linarith only [r]

theorem weighted {β} (s : f.Scale i z β) : Price (gain+2*β) (ex z) := by
  by_cases e : ex z = 0
  · rw [e]; exact Price.zero
  obtain ⟨p,a⟩ := exists_exact e
  obtain ⟨_,_,_,t⟩ := h.test z m _ (h.root z m).1
  have k := (h.root z m).1.le a.low
  have step' {γ} (n : 0 ≤ γ) (l : γ ≤ β) (d : 2*γ ≤ p) : Price (gain+2*γ) (ex z) := by
    have b := t.estimate s n l (a.price.mono d)
    rw [(h.root z m).2.1,error,zero_add] at b
    change Price _ (ex z * (f.slope i z + ex z)) at b
    have c := b.div (h.low m)
    rwa [sub_zero,mul_div_cancel_right₀ _ (h.low m).ne_zero] at c
  apply step' s.nonneg le_rfl
  by_contra! l
  have g := (step' (γ := p/2) (by linarith only [k]) (by linarith only [l])
    (by linarith only)).le a.low
  linarith only [g,gain_pos]

theorem price : Price gain (ex z / f.weight i z) := by
  obtain ⟨β,s⟩ := f.hasScale i m
  simpa using (h.weighted m s).div s.weight.low

theorem plain : Price gain (ex z) := by
  obtain ⟨β,s⟩ := f.hasScale i m
  exact (h.weighted m s).mono (by linarith only [s.nonneg])

theorem hol_error : Hol (fun e => f.error i z e (ψ z e)) (disc 0 0) :=
  ((h.hol _ m).comp ((Hol.const _).pair .id) (fun _ d => ⟨by simp,d⟩)).add
    (Hol.id.mul ((Hol.const _).add .id))

theorem gain_error (e : K) (d : e ∈ disc 0 0) :
    Price gain (f.error i z e (ψ z e)) := by
  have b : Price 0 e := by simpa using High.price d
  obtain ⟨_,_,_,t⟩ := h.test _ m _ b
  obtain ⟨_,s⟩ := f.hasScale i m
  simpa using t.estimate s le_rfl s.nonneg (by simpa using b)

omit h m in
private theorem ball {x : K} (a : Price gain x) : x ∈ disc 0 0 := by
  simpa [disc] using a.high gain_pos

theorem contract {p : ℝ} {e} (a : Price gain e) (d : Price p (e - ex z)) :
    Price (gain+p) (f.step i ψ z e - ex z) := by
  have k := (h.hol_error m).price_sub_disc (h.gain_error m)
    (ball a) (ball (h.plain m)) d
  rw [sub_zero,(h.root _ m).2.1] at k
  have s := (f.slope_exact i m).low
  have r := (k.sub ((a.add (h.plain m)).mul d)).div s
  rw [sub_zero] at r
  convert! r using 1
  have n := s.ne_zero
  unfold step error
  change _ = (ψ z e + e * (f.slope i z + e) -
    (0 + ex z * (f.slope i z + ex z)) - _) / _
  field_simp
  ring

theorem residual (n : ℕ) :
    Price ((n+1:ℝ)*gain) (f.iterate i ψ n z - ex z) := by
  induction n with
  | zero => simpa [iterate] using (h.plain m).neg
  | succ n ih =>
    have k := (ih.mono (show gain ≤ _ from le_mul_of_one_le_left gain_pos.le
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))).add (h.plain m)
    rw [sub_add_cancel] at k
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ gain, iterate]
    exact h.contract m k ih

theorem iterate_price (n : ℕ) : Price gain (f.iterate i ψ n z) := by
  have k := ((h.residual m n).mono (show gain ≤ _ from le_mul_of_one_le_left gain_pos.le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))).add (h.plain m)
  rwa [sub_add_cancel] at k

theorem converges : Convs (fun n => f.iterate i ψ n z) (ex z) := by
  intro p
  obtain ⟨n,k⟩ := exists_nat_gt (p/gain)
  filter_upwards [Filter.eventually_ge_atTop n] with l d
  exact (h.residual m l).mono ((div_le_iff₀ gain_pos).mp
    (k.le.trans ((Nat.cast_le.mpr d).trans (le_add_of_nonneg_right zero_le_one))))

end Shell

end Tone
end

/-!
# Comparing phase points

Here we go from the model coordinates to computational ones. The
map also matches the port used to place the encoded patches.
-/

namespace Tone
open ZoomCalc Glide Vortex
open scoped Matrix

variable [Request] [Design] [Block] [Radii.Spec] [Ridge] [Loop] [Book] [WindowLaw]
variable [Ridge.Valid] [Loop.Layout] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [Belt.Geometry] [AxK.Theory]
variable (f : Tone) (i : Hand)

abbrev belt := Belt.base (.disk f.center)
abbrev factor := Atlas.phaseFactor
abbrev factor₀ := (√(3/2)*(speed+speed))⁻¹

def coord (Z : KV 2) := f.rad • Z

def point (Z : KV 2) (t u : K) := f.belt.send t u (f.coord Z)

def time (z : E) := z.1 0 / f.m i
def lon (z : E) := sign i * ((z.1 1 + f.V i*z.1 0) / f.m i)

abbrev flat := (f.hub i).flat i

def lab (z : E) := Paper.printPt f.belt (f.flat i z)

theorem regular : f.belt.Regular DVal := Belt.Geometry.base _

theorem len : f.belt.len * f.rad = rZ := by
  have k := (Shadows.real _).pos (Loop.Layout.L_pos (.disk f.center))
  rw [rZ_eq]
  change DZ * K.real (Loop.L (.disk f.center)) * _ = _
  rw [rad,mul_assoc,mul_div_cancel₀ _ k.ne']

theorem factor_sh : Shadows factor factor₀ := by
  simpa [factor₀,speed,neg_div] using Atlas.phaseFactor_sh

theorem factor_pos : 0 < factor₀ := by
  unfold factor₀ speed; positivity

theorem ff_sq : factor₀ ^ 2 = 9/2 := by
  rw [factor₀,← two_mul,speed, inv_pow,mul_pow,mul_pow,div_pow,Real.sq_sqrt,
    Real.sq_sqrt] <;> norm_num

theorem ff_ne : factor ≠ 0 := (factor_sh.pos factor_pos).ne'

theorem hub_R (z) : (f.hub i).R z = R i (pos z) := f.radius i _

theorem flat_fst (z) : (f.flat i z).1 =
    Paper.station (f.time i z) (f.lon i z) (f.coord (f.place i z)) := by
  rw [flat,Hub.flat]
  simp only [Hub.lay,Paper.station,f.hub_R,mul_assoc]
  rfl

theorem bot_flat (z) : bot2 (f.flat i z).1 = f.coord (f.place i z) := by
  rw [flat_fst]; funext k; fin_cases k <;> rfl

theorem lab_fst (z) : (f.lab i z).1 = f.point (f.place i z) (f.time i z) (f.lon i z) := by
  change f.belt.send _ _ _ = _
  rw [bot_flat,flat_fst]; rfl

theorem scale_name :
    f.scale i * hZ = Round.kap i * factor / (f.m i * rZ) := by
  rw [scale,Round.kAct,Round.nAct]
  have nz : hZ ≠ 0 := (mon_pos _).ne'
  change Round.kap i / (f.m i / factor * _) * _ = _
  field_simp (disch := assumption)

theorem q_name : (f.rig i).q = Round.kap i * τZ^3 := by
  change Round.kap i / ℓZ = _
  rw [ℓZ_eq,div_inv_eq_mul]

theorem inflate {z} (n : P z ≠ 0) :
    Paper.inflate f.belt.len (f.flat i z).2 =
      stack2 (vec2 0 (sign i * P z / 3)) ((P z / factor) • f.meridian i z) := by
  have κ := (Round.kap_pos i).ne'
  have t := τ_pos.ne'
  have k := ff_ne
  have r : (f.hub i).u z / f.belt.len = P z / factor * f.radial i z := by
    rw [radial,← mul_assoc _ hZ,scale_name,B,Rig.k,q_name,tau]
    change b z / (f.m i * f.rad * (f.rig i).τ^2) / _ = _
    rw [tau, ← f.len]
    field_simp (disch := assumption)
  have a : (f.hub i).v z / f.belt.len = P z / factor * f.tangent i z := by
    rw [tangent,turn,j,Hub.v,hub_R]
    rw [show ∀ a b c d e : K, a*b*(c*d/e) = (a*c)*(b*d/e) by intros; ring, scale_name]
    change (f.rig i).L * _ / (f.m i * f.rad * _) / _ = _
    rw [← f.len]
    field_simp (disch := assumption)
  funext j
  fin_cases j
  · rfl
  · rfl
  · change ((f.hub i).u z * (f.θ i z).cos - (f.hub i).v z * (f.θ i z).sin) / _ =
      P z / factor * (f.radial i z * (f.θ i z).cos - f.tangent i z * (f.θ i z).sin)
    linear_combination (f.θ i z).cos * r - (f.θ i z).sin * a
  · change ((f.hub i).u z * (f.θ i z).sin + (f.hub i).v z * (f.θ i z).cos) / _ =
      P z / factor * (f.radial i z * (f.θ i z).sin + f.tangent i z * (f.θ i z).cos)
    linear_combination (f.θ i z).sin * r + (f.θ i z).cos * a

theorem cos_bdd (x : K) : Limited x.cos :=
  Limited.one.of_abs_le (by rw [abs_one]; exact x.abs_cos_le_one)
theorem sin_bdd (x : K) : Limited x.sin :=
  Limited.one.of_abs_le (by rw [abs_one]; exact x.abs_sin_le_one)

theorem place_limited {z} (h : pos z ∈ scope) : Limited (f.place i z) := by
  have r := (R_sh i h).limited
  rw [limited_pi_iff]
  intro j; fin_cases j
  · exact r.mul (cos_bdd _)
  · exact r.mul (sin_bdd _)

theorem coord_high {Z} (h : Price 0 Z) : High 0 (f.coord Z) := by
  exact (f.rad_exact.price.smul h).high (by eprice [])

theorem coord_small {Z} (h : Price 0 Z) : Cart.size (f.coord Z) ≤ 1/50 := by
  rw [Paper.Active.bounds]
  refine ⟨by norm_num,fun k => ?_⟩
  exact (((f.coord_high h).apply k).shadows.abs.lt
    (Shadows.one.div (.ofNat _) (by norm_num)) (by norm_num)).le

theorem patch {z} (h : pos z ∈ scope) : (f.flat i z).1 ∈ Belt.patch := by
  change Cart.size _ ≤ _
  rw [bot_flat]
  exact (f.coord_small (f.place_limited i h).price).trans (by norm_num)

theorem active {z} (h : pos z ∈ scope) :
    Paper.Active f.belt (f.lab i z) (f.flat i z) :=
  Paper.Active.printed f.regular (f.patch i h)

theorem pphi {z} (h : pos z ∈ scope) :
    Plate.pPhi (f.lab i z) = sign i * P z :=
  ((f.active i h).axial f.regular).symm

theorem components_bdd {z} (a : z ∈ f.domain i) :
    Limited (f.radial i z) ∧ Limited (f.tangent i z) :=
  ⟨(f.scale_sh i).limited.mul a.2.2.2,
   ((f.scale_sh i).limited.mul (f.turn_limited i)).mul (by
     rw [div_eq_mul_inv]
     exact a.2.2.1.mul ((R_sh i a.2.1).inv one_ne_zero).limited)⟩

theorem arrow_bdd {x y : K} (a : Limited x) (b : Limited y) (θ) :
    Limited (arrow θ x y) := by
  rw [limited_pi_iff]
  intro k; fin_cases k
  · exact (a.mul (cos_bdd _)).sub (b.mul (sin_bdd _))
  · exact (a.mul (sin_bdd _)).add (b.mul (cos_bdd _))

theorem meridian_bdd {z} (a : z ∈ f.domain i) : Limited (f.meridian i z) :=
  arrow_bdd (f.components_bdd i a).1 (f.components_bdd i a).2 _

def oar (z : E) :=
  stack2 (vec2 0 (sign i / 3)) (factor⁻¹ • f.meridian i z)

theorem oar_eq {z} (n : P z ≠ 0) :
    Paper.inflate f.belt.len (f.flat i z).2 = P z • f.oar i z := by
  rw [f.inflate i n,div_eq_mul_inv (P z) factor,mul_smul]
  ext k; fin_cases k
  · exact (mul_zero _).symm
  · change sign i * P z / 3 = P z * (sign i / 3)
    ring
  · rfl
  · rfl

theorem mat_bdd {A : KMat 4 4} {x} (a : Limited A) (b : Limited x) :
    Limited (Aᵀ *ᵥ x) := by
  rw [limited_pi_iff]
  intro j
  have h t := (limited_matrix_iff.mp a t j).mul (limited_pi_iff.mp b t)
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem sign_sh : Shadows (sign i : K) (sign i) := by
  unfold sign; split
  · exact .one
  · exact Shadows.one.neg

theorem sign_ne : (sign i : ℝ) ≠ 0 := by unfold sign; split <;> norm_num

theorem oar_bdd {z} (a : z ∈ f.domain i) : Limited (f.oar i z) := by
  have j := (factor_sh.inv factor_pos.ne').limited.smul (f.meridian_bdd i a)
  rw [limited_pi_iff]
  intro k; fin_cases k
  · exact Limited.zero
  · exact ((sign_sh i).div (.ofNat _) (by norm_num)).limited
  · exact limited_pi_iff.mp j 0
  · exact limited_pi_iff.mp j 1

theorem ratio_print {z} (n : P z ≠ 0) :
    (P z)⁻¹ • (f.lab i z).2 =
      Paper.spatial (((f.belt.frame4 (f.flat i z).1)⁻¹)ᵀ *ᵥ f.oar i z) := by
  unfold lab Paper.printPt Paper.toCart
  rw [oar_eq f i n,Matrix.mulVec_smul,Matrix.transpose_nonsing_inv]
  exact inv_smul_smul₀ n (Paper.spatial (((f.belt.frame4 (f.flat i z).1)ᵀ)⁻¹ *ᵥ f.oar i z))

theorem ratio_bdd {z} (a : z ∈ f.domain i) : Limited ((P z)⁻¹ • (f.lab i z).2) := by
  rw [ratio_print f i a.1.1.ne',limited_pi_iff]
  intro k
  have m := f.patch i a.2.1
  exact limited_pi_iff.mp
    (mat_bdd (f.regular.frame_inv _ _ m) (f.oar_bdd i a)) k.succ

theorem frame_bdd {u} (m : u ∈ Belt.patch) : Limited (f.belt.frame4 u) := by
  have g : Cart.size (f.belt.frame4 u) ≤ 2 := f.regular.frame_bound _ _ m
  rw [limited_matrix_iff]
  intro j k
  apply (Shadows.ofNat 2).limited.of_abs_le
  exact ((Cart.size_le_iff.mp g).2 ⟨j,k,()⟩).trans (le_abs_self _)

theorem band {z} (a : z ∈ f.domain i) : f.lab i z ∈ Plate.band := by
  have n := a.1.1.ne'
  rw [Plate.mem_band]
  constructor
  · simpa [n,smul_smul] using a.1.2.price.smul (f.ratio_bdd i a).price
  rintro ⟨p,l,g⟩
  have bp : Price p (Paper.bare (f.lab i z).2) := by
    intro k; fin_cases k
    · exact Price.zero
    · exact g.apply 0
    · exact g.apply 1
    · exact g.apply 2
  have fp := (f.frame_bdd (f.patch i a.2.1)).price
  have tp : Price 0 (f.belt.frame4 (f.flat i z).1)ᵀ := fun j k => fp k j
  have h := tp.mulVec bp
  rw [(f.active i a.2.1).mom,f.oar_eq i n] at h
  have r : Price (0+p) (P z * (sign i/3)) := h.apply 1
  have s := ((sign_sh i).div (.ofNat 3) (by norm_num)).low
    (div_ne_zero (sign_ne i) (by norm_num))
  exact (a.1.2.low.mul s) (r.high (by simpa using l))

theorem arrow_back (θ a b) :
    arrow (-θ) (arrow θ a b 0) (arrow θ a b 1) = vec2 a b := by
  rw [arrow,K.cos_neg,K.sin_neg]
  change vec2 ((a*θ.cos-b*θ.sin)*_ - (a*θ.sin+b*θ.cos)*_)
    ((a*θ.cos-b*θ.sin)*_ + (a*θ.sin+b*θ.cos)*_) = _
  congr 1
  · linear_combination a * θ.sin_sq_add_cos_sq
  · linear_combination b * θ.sin_sq_add_cos_sq

theorem in_domain {z} (n : P z = 1) (x : pos z ∈ scope)
    (b : Limited (f.lab i z).2) : z ∈ f.domain i := by
  have p : Limited (Paper.bare (f.lab i z).2) := by
    rw [limited_pi_iff] at b ⊢
    intro k; fin_cases k
    · exact Limited.zero
    · exact b 0
    · exact b 1
    · exact b 2
  have g := mat_bdd (f.frame_bdd (f.patch i x)) p
  rw [(f.active i x).mom, oar_eq _ _ (n.symm ▸ one_ne_zero), n, one_smul] at g
  have m : Limited (factor⁻¹ • f.meridian i z) := by
    rw [limited_pi_iff] at g ⊢
    intro k; fin_cases k
    · exact g 2
    · exact g 3
  have k := factor_sh.limited.smul m
  rw [smul_inv_smul₀ ff_ne,limited_pi_iff] at k
  have a := arrow_bdd (k 0) (k 1) (-f.θ i z)
  rw [meridian,arrow_back,limited_pi_iff] at a
  have r : Limited (f.radial i z) := a 0
  have t : Limited (f.tangent i z) := a 1
  have s := Real.sqrt_pos.mpr (f.S_pos i)
  have sn := ((f.scale_sh i).pos s).ne'
  have tn : f.turn i ≠ 0 := by
    have a : 0 < Tone.a i := (Shadows.real _).pos (a_pos i)
    rw [← f.turn_sq] at a
    intro h; rw [h] at a; norm_num at a
  have sinv := ((f.scale_sh i).inv s.ne').limited
  refine ⟨⟨n.symm ▸ zero_lt_one,n.symm ▸ ExactPrice.one⟩,x,?_,?_⟩
  · have p := ((sinv.mul (f.turn_inv i)).mul t).mul (R_sh i x).limited
    rw [tangent,← mul_inv,inv_mul_cancel_left₀ (mul_ne_zero sn tn),
      div_mul_cancel₀ _ (R_pos i x).ne'] at p
    exact p
  · have p := sinv.mul r
    rw [radial, inv_mul_cancel_left₀ sn] at p
    exact p

/-! ## Coverage -/

theorem midPrice : Price (2*τVal) (mid i - 1) := by
  change Price _ ((τZ^2 * (0 + shift i)).exp - 1)
  exact Luma.price_level (Price.zero.add (window i).shift)

theorem at_ring {x} (r : Price (2*τVal) (R i x - 1)) : Price 0 x := by
  have k := (r.sub (midPrice i)).div (((ExactPrice.mon τVal).pow 2).low)
  rw [sub_sub_sub_cancel_right,R,add_sub_cancel_left,mul_div_cancel_left₀ _
    (pow_ne_zero _ τ_pos.ne')] at k
  exact k.mono (by norm_num)

theorem place_ring {z} (a : pos z ∈ scope) (r : Luma.Ring (f.place i z)) :
    Price 0 (pos z) := by
  rw [Luma.ring_radius,Luma.radius,place_sq,K.sqrt_sq (R_pos i a).le] at r
  exact at_ring i r

def moored (z x : E) := Port f.belt (f.hub i) i z x

theorem zoom {z x} (a : f.moored i z x) (r) : f.moored i (Plate.zoom r z) (Plate.zoom r x) :=
  let ⟨_,b,c⟩ := a; ⟨_,b.zoom r,c.zoom r⟩

namespace Good
variable {f i} (g : f.Good)
include g

theorem lab_eq {z x} (a : f.moored i z x) : f.lab i x = z := by
  obtain ⟨_,b,c⟩ := a
  rw [lab,flat,(g.strong i).nice.flat_eq c]
  exact b.print_eq f.regular

theorem boundary {x} (a : Shadows x 1) : (1/2:K) ≤ x ∧ x ≤ 2 :=
  ⟨((Shadows.one.div (.ofNat _) (by norm_num)).lt a (by norm_num)).le,
   (a.lt (.ofNat _) (by norm_num)).le⟩

theorem found {x} (a : pos x ∈ scope) : f.moored i (f.lab i x) x :=
  ⟨_, f.active i a,(g.strong i).nice.focus_flat i
    (by rw [hub_R]; exact g.boundary (R_sh i a))⟩

theorem lab_zoom {x} (a : pos x ∈ scope) (r) :
    f.lab i (Plate.zoom r x) = Plate.zoom r (f.lab i x) :=
  g.lab_eq (f.zoom i (g.found a) r)

/-- The normalized axial shell over the wavetrain is reached by the
cylinder. -/
theorem hit {z : E} {Z t u} (a : z.1 = f.point Z t u) (r : Luma.Ring Z)
    (k : Plate.pPhi z = sign i) (b : Limited z.2) :
    ∃ x ∈ f.domain i, P x = 1 ∧ f.lab i x = z ∧ Price 0 (pos x) := by
  let q := Paper.station t u (f.coord Z)
  have bot : bot2 q = f.coord Z := by ext j; fin_cases j <;> rfl
  let y := Paper.atCoord f.belt z q
  have A : Paper.Active f.belt z y := by
    apply Paper.Active.at_coord f.regular
    · change Cart.size _ ≤ _
      rw [bot]
      exact (f.coord_small r.price).trans (by norm_num)
    change f.belt.send _ _ (bot2 q) = _
    rw [bot,a]; rfl
  have R : (f.hub i).radius y = Luma.radius Z := by
    rw [Luma.radius,dotProduct,Fin.sum_univ_two]
    change ((f.rad*Z 0/f.rad)^2 + (f.rad*Z 1/f.rad)^2).sqrt = _
    simp only [mul_div_cancel_left₀ _ f.rad_pos.ne',sq]
  obtain ⟨_,θ⟩ := Rose.some ((f.hub i).plane y)
  have B := (g.strong i).nice.focus (by
    unfold Hub.Ring
    rw [R]
    exact g.boundary r.shadows_radius) θ i
  generalize hx : Hub.castAt .. = x at B
  have l : f.lab i x = z := g.lab_eq ⟨_,A,B⟩
  have n : P x = 1 := by
    rw [B.axial,A.axial f.regular,k]
    simpa using sign_inv i 1
  have p : Price 0 (pos x) := by
    apply at_ring i
    rw [← f.hub_R,(g.strong i).nice.R_eq B,R]
    exact Luma.ring_radius.mp r
  exact ⟨x,f.in_domain i n (scope_price p) (l.symm ▸ b),n,l,p⟩

end Good

/-! ## Translations -/

theorem domain_move (t a b) {z} (h : z ∈ f.domain i) :
    move t a b z ∈ f.domain i :=
  ⟨h.1,(pos_move t a b z).symm ▸ h.2.1,h.2.2⟩

theorem y_move (t a b z) : f.y i (move t a b z) = f.y i z := by
  unfold y Model.y Model.e
  rw [pos_move]; rfl

theorem H_move (t a b z) : (f.model i).H₀ (move t a b z) = (f.model i).H₀ z :=
  congrArg (P z * (f.model i).c * ·) (f.y_move i t a b z)

theorem H_zoom {r} (n : r ≠ 0) (z) :
    (f.model i).H₀ (Plate.zoom r z) = r * (f.model i).H₀ z := by
  unfold Model.H₀ Model.y Model.e
  rw [P_zoom,j_zoom n,Rig.k_zoom _ n,mul_assoc r,mul_assoc r]
  rfl

/-- Same point in meridian phase space, differing in time and longitude. -/
structure Pair (z w : E) : Prop where
  radial : pos w = pos z
  mom : w.2 = z.2
  cos : (f.θ i w).cos = (f.θ i z).cos
  sin : (f.θ i w).sin = (f.θ i z).sin

namespace Pair
variable {f i} {z w} (p : f.Pair i z w)
include p

theorem place : f.place i w = f.place i z := by
  unfold Tone.place Luma.polar
  rw [p.radial,p.cos,p.sin]

theorem meridian : f.meridian i w = f.meridian i z := by
  unfold Tone.meridian arrow Tone.radial tangent B Rig.k j P J b
  rw [p.radial,p.mom,p.cos,p.sin]

theorem fly :
    f.flat i w = Ray.fly (f.time i w - f.time i z) (f.lon i w - f.lon i z) (f.flat i z) := by
  refine Prod.ext ?_ ?_
  · rw [Ray.fly,move,flat_fst,flat_fst,p.place]
    ext k
    fin_cases k <;> simp [Paper.station]
  · have c : ((f.hub i).angle w).cos = _ := p.cos
    have s : ((f.hub i).angle w).sin = _ := p.sin
    change _ = (f.flat i z).2
    dsimp only [flat,Hub.flat,Hub.lay,Hub.u,Hub.v,P,J,b]
    rw [c,s,hub_R,hub_R,p.radial,p.mom]

theorem lab (a : pos z ∈ scope) : f.lab i w =
    Plate.rigid (f.time i w - f.time i z) (f.lon i w - f.lon i z) (f.lab i z) := by
  rw [Tone.lab,p.fly]
  exact ((f.active i a).fly_shift f.regular ..).print_eq f.regular

end Pair

theorem pair_move (t a z) : f.Pair i z (move t a 0 z) := by
  have e : f.θ i (move t a 0 z) = f.θ i z := by
    simp [θ,Hub.angle,move]
  exact ⟨pos_move ..,rfl,congrArg _ e,congrArg _ e⟩

abbrev angles := (f.rig i).angles
abbrev act := (f.rig i).act

theorem domain_act (a) {z} (m : z ∈ f.domain i) :
    f.act i a z ∈ f.domain i :=
  f.domain_move i _ _ _ m

namespace Good
variable {f} (g : f.Good)
include g

theorem angles_act (a z) : f.angles i (f.act i a z) = f.angles i z + circle • a :=
  (g.clean i).bd.angles_translate ..

theorem pair_act (a z) (h : IntK (a 1)) : f.Pair i z (f.act i a z) := by
  have e : f.θ i (f.act i a z) = f.θ i z + a 1 * circle := by
    rw [mul_comm]
    exact congrFun (g.angles_act i a z) 1
  obtain ⟨_,u⟩ := exists_reads (f.θ i z)
  obtain ⟨n,r⟩ := h
  have v := u.add (r.mul (show Reads circle (2*Real.pi) from (Reads.ofNat _).mul (Reads.real _)))
  refine ⟨pos_move ..,rfl,?_,?_⟩
  · rw [e]; exact v.cos.eq u.cos (.of_forall (Real.cos_add_int_mul_two_pi ..))
  · rw [e]; exact v.sin.eq u.sin (.of_forall (Real.sin_add_int_mul_two_pi ..))

end Good

/-! ## Sharp angular testing -/

/-- A sharp arc: through disc zero in momentum, position, and angles.
The angles here are the *model phases* and the honest meridian angle.
We allow a wider angular sweep than through disc zero in
deck coordinates. -/
structure Ribbon (z : K → E) : Prop where
  arc : Arc z
  mem : Set.MapsTo z delta (f.domain i)
  x {t} : t ∈ delta → High 0 (pos (z t) - pos (z 0))
  mom {t} : t ∈ delta → High 0 ((z t).2 - (z 0).2)
  angl {t} : t ∈ delta → High 0 (f.angles i (z t) - f.angles i (z 0))

theorem L_exact : ExactPrice ℓVal (f.rig i).L := by
  have s := (sign_sh i).exactPrice (sign_ne i)
  have h := s.mul (Round.wind_exact i)
  rwa [zero_add] at h

private theorem hi {x y : K} (p : Price 0 x) (a : High 0 y) : High 0 (x*y) :=
  zero_add (0:ℝ) ▸ p.mul_high a

theorem up {g : K → K} (a : Arc g) (k : K) : Arc (fun t => g t / k) := by
  simp only [div_eq_mul_inv]
  exact a.mul (.const _)

namespace Good
variable {f i} (g : f.Good)
include g

theorem ribbon {x} (m : x ∈ f.domain i) {z} (a : Arc z)
    (d : Set.MapsTo z delta (disc 0 x)) : f.Ribbon i z := by
  have h {t} (k : t ∈ delta) : High 0 (z t - z 0) := by
    change _ ∈ disc 0 (z 0)
    rw [disc_eq (d zero_mem_delta)]
    exact d k
  refine ⟨a,fun _ k => f.disc_in i m (d k),fun k => (h k).fst.apply 3,fun k => (h k).snd,?_⟩
  intro t k
  have w j : High 0 ((z t).1 j - (z 0).1 j) := (h k).fst.apply j
  rw [high_pi_iff]
  intro j; dsimp only [angles,Rig.angles,Pi.sub_apply]
  obtain rfl|rfl|rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  · rw [triple_0,triple_0,add_sub_add_comm]
    exact (w _).add (w _)
  · rw [triple_1,triple_1, ← sub_div]
    exact ((w _).div (f.L_exact i).low).mono (by eprice [])
  · rw [triple_2,triple_2,add_sub_add_comm,add_sub_add_comm
        ((f.rig i).u * _), ← mul_sub,← mul_sub,← mul_sub]
    exact ((hi (g.u i).price (w _)).add (hi (f.ratio_sh i).price (w _))).add
      (hi (f.v_limited i).price (w _))

theorem sweep {x} (m : x ∈ f.domain i) {k} {u} (a : Arc u)
    (d : Set.MapsTo u delta (disc 0 k)) : f.Ribbon i (fun t => f.act i (u t) x) := by
  refine ⟨?_,fun _ _ => f.domain_act i _ m,?_,fun _ => ?_,?_⟩
  · have v := (Arc.const circle).smul a
    have p := (Arc.const (f.rig i).L).mul (v.apply 1)
    have q := (v.apply 0).sub p
    refine Arc.pair ((Arc.const x.1).add ?_) (.const _)
    intro j; fin_cases j
    · exact up (((v.apply 2).sub ((Arc.const _).mul q)).sub ((Arc.const _).mul p)) _
    · exact q
    · exact p
    · exact .const _
  · intro t _
    simp only [act,Rig.act,Rig.translate,pos_move,sub_self]
    exact High.zero
  · change High 0 (x.2 - x.2)
    rw [sub_self]; exact High.zero
  · intro t h
    rw [g.angles_act,g.angles_act,add_sub_add_left_eq_sub,← smul_sub]
    have k' : u t ∈ disc 0 (u 0) := (disc_eq (d zero_mem_delta)).symm ▸ d h
    rw [high_pi_iff]
    intro j
    exact hi (((Shadows.ofNat 2).mul (Shadows.real Real.pi)).price)
      ((high_pi_iff.mp k') j)

end Good

structure Shine {A R : Type} [Reps A R] [Arcs A] (g : E → A) : Prop where
  lifts : LiftsOn g (f.domain i)
  arc {z} : f.Ribbon i z → Arc (fun t => g (z t))

namespace Shine
variable {f i} {g h : E → K}

theorem const (x : K) : f.Shine i (fun _ => x) :=
  ⟨.const _,fun _ => .const _⟩

theorem add (a : f.Shine i g) (b : f.Shine i h) : f.Shine i (fun z => g z + h z) :=
  ⟨a.lifts.add b.lifts,fun r => (a.arc r).add (b.arc r)⟩

theorem sub (a : f.Shine i g) (b : f.Shine i h) : f.Shine i (fun z => g z - h z) :=
  ⟨a.lifts.sub b.lifts,fun r => (a.arc r).sub (b.arc r)⟩

theorem mul (a : f.Shine i g) (b : f.Shine i h) : f.Shine i (fun z => g z * h z) :=
  ⟨a.lifts.mul b.lifts,fun r => (a.arc r).mul (b.arc r)⟩

theorem div (a : f.Shine i g) (b : f.Shine i h) {p}
    (k : ∀ z ∈ f.domain i, ExactPrice p (h z)) :
    f.Shine i (fun z => g z / h z) :=
  ⟨a.lifts.div b.lifts (fun _ m => (k _ m).low.ne_zero),
   fun r => (a.arc r).div (b.arc r) (fun _ d => (k _ (r.mem d)).price)
     (k _ (r.mem zero_mem_delta)).low⟩

theorem divc (a : f.Shine i g) (x : K) : f.Shine i (fun z => g z / x) := by
  simp only [div_eq_mul_inv]
  exact a.mul (.const _)

theorem pi {n : ℕ} {u : E → KV n} (a : ∀ j, f.Shine i (fun z => u z j)) :
    f.Shine i u :=
  ⟨.pi (fun _ => (a _).lifts),fun r j => (a j).arc r⟩

theorem ap {n : ℕ} {u : E → KV n} (a : f.Shine i u) (j) :
    f.Shine i (fun z => u z j) :=
  ⟨a.lifts.apply _,fun r => (a.arc r).apply j⟩

end Shine

private def peg (z : E) : E := (basept 0 0 0 (pos z),z.2)

private theorem pegged {g : E → K} (a : f.Glaze i g) (e : ∀ z, g (peg z) = g z) :
    f.Shine i g := by
  refine ⟨a.lifts,?_⟩
  intro z r
  have k : Arc (fun t => peg (z t)) := by
    refine Arc.pair ?_ r.arc.snd
    intro j; fin_cases j
    · exact .const _
    · exact .const _
    · exact .const _
    · exact r.arc.fst.apply _
  have m : peg (z 0) ∈ f.domain i := r.mem zero_mem_delta
  have d : Set.MapsTo (fun t => peg (z t)) delta (disc 0 (peg (z 0))) := by
    intro t h
    change High 0 _
    rw [high_prod_iff,high_pi_iff]
    refine ⟨?_,r.mom h⟩
    intro j
    have b : High 0 (0 - (0 : K)) := by rw [sub_self]; exact High.zero
    fin_cases j
    · exact b
    · exact b
    · exact b
    · exact r.x h
  simpa only [e] using a.hol m k d

theorem shine1 (j) : f.Shine i (fun z => z.1 j) :=
  ⟨(f.zg1 i j).lifts,fun r => r.arc.fst.apply _⟩

theorem shineP : f.Shine i P := f.pegged i (f.zgP i) (fun _ => rfl)
theorem shineY : f.Shine i (f.y i) := f.pegged i (f.zgy i) (fun _ => rfl)
theorem shineH : f.Shine i (f.model i).H₀ := f.pegged i (f.zgH i) (fun _ => rfl)
theorem shineR : f.Shine i (fun z => R i (pos z)) := f.pegged i (f.zgR i) (fun _ => rfl)

theorem shineθ : f.Shine i (f.θ i) := (f.shine1 i _).divc _

theorem shineAngles : f.Shine i (f.angles i) := by
  apply Shine.pi
  intro j; fin_cases j
  · exact (f.shine1 i _).add (f.shine1 i _)
  · exact f.shineθ i
  · exact (((Shine.const _).mul (f.shine1 i _)).add ((Shine.const _).mul
      (f.shine1 i _))).add ((Shine.const _).mul (f.shine1 i _))

theorem shineCos : f.Shine i (fun z => (f.θ i z).cos) :=
  ⟨(f.shineθ i).lifts.cos,fun r => ((f.shineθ i).arc r).cos
    (fun _ h => (r.angl h).price.apply 1)⟩

theorem shineSin : f.Shine i (fun z => (f.θ i z).sin) :=
  ⟨(f.shineθ i).lifts.sin,fun r => ((f.shineθ i).arc r).sin
    (fun _ h => (r.angl h).price.apply 1)⟩

theorem shinePlace : f.Shine i (f.place i) := by
  apply Shine.pi
  intro j; fin_cases j
  · exact (f.shineR i).mul (f.shineCos i)
  · exact (f.shineR i).mul (f.shineSin i)

theorem shineMer : f.Shine i (f.meridian i) := by
  have r : f.Shine i (f.radial i) :=
    (Shine.const _).mul ((Shine.const _).mul (f.pegged i (f.zgB i) (fun _ => rfl)))
  have t : f.Shine i (f.tangent i) :=
    (Shine.const _).mul (((Shine.const _).mul (f.pegged i (f.zgj i) (fun _ => rfl))).div
      (f.shineR i) (fun _ m => (R_sh i m.2.1).exactPrice one_ne_zero))
  apply Shine.pi
  intro j; fin_cases j
  · exact (r.mul (f.shineCos i)).sub (t.mul (f.shineSin i))
  · exact (r.mul (f.shineSin i)).add (t.mul (f.shineCos i))

theorem core {z} (m : pos z ∈ scope) : Luma.Core (f.place i z) := by
  unfold Luma.Core
  rw [place_sq]
  exact ⟨_,(R_sh i m).pow _,by norm_num⟩

theorem curve {z} (r : f.Ribbon i z) : Luma.Curve (fun t => f.place i (z t)) := by
  have a := (f.shinePlace i).arc r
  have k {t} (h : t ∈ delta) := (r.mem h).2.1
  refine ⟨a,f.core i (k zero_mem_delta),?_,?_⟩
  · intro _ h
    exact a.high_sub (fun _ d => (f.place_limited i (k d)).price) h zero_mem_delta
  · intro t h
    unfold Luma.gap
    rw [place_sq,place_sq,sub_sub_sub_cancel_right,sq_sub_sq]
    have d : Low (2*τVal) (Luma.depth (f.place i (z 0))) := by
      have p := ((ExactPrice.mon τVal).pow 2).low
      norm_num at p
      exact p.of_abs_le (by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
    have e : High (2*τVal) (R i (pos (z t)) - R i (pos (z 0))) := by
      rw [R,R,add_sub_add_left_eq_sub,← mul_sub]
      exact (((Price.mon _).pow _).mul_high (r.x h)).mono (by norm_num)
    exact ((((R_sh i (k h)).price.add (R_sh i (k zero_mem_delta)).price).mul_high e).div
      d).mono (by simp)

theorem shineStation : f.Shine i (fun z => (f.flat i z).1) := by
  simp only [flat_fst]
  apply Shine.pi
  intro j; fin_cases j
  · exact (f.shine1 i _).divc _
  · exact (Shine.const _).mul (((f.shine1 i _).add ((Shine.const _).mul
      (f.shine1 i _))).divc _)
  · exact (Shine.const _).mul ((f.shinePlace i).ap 0)
  · exact (Shine.const _).mul ((f.shinePlace i).ap 1)

theorem shineOar : f.Shine i (f.oar i) := by
  apply Shine.pi
  intro j; fin_cases j
  · exact Shine.const _
  · exact Shine.const _
  · exact (Shine.const _).mul ((f.shineMer i).ap 0)
  · exact (Shine.const _).mul ((f.shineMer i).ap 1)

namespace Good
variable {f i} (g : f.Good)
include g

theorem nearStation {w z} (x : pos w ∈ scope) (y : pos z ∈ scope)
    (a : High 0 (f.angles i w - f.angles i z)) :
    High 0 ((f.flat i w).1 - (f.flat i z).1) := by
  have b0 : High 0 ((w.1 1 + w.1 2) - (z.1 1 + z.1 2)) := a.apply 0
  have b1 : High 0 (w.1 2 / (f.rig i).L - z.1 2 / (f.rig i).L) := a.apply 1
  have b2 : High 0
      (((f.rig i).u*w.1 0 + (f.rig i).r*w.1 1 + (f.rig i).v*w.1 2)
        - ((f.rig i).u*z.1 0 + (f.rig i).r*z.1 1 + (f.rig i).v*z.1 2)) := a.apply 2
  have cheap : ℓVal ≤ 0 := by eprice []
  have s2 : High ℓVal (w.1 2 - z.1 2) := by
    rw [← sub_div] at b1
    simpa only [add_zero,mul_div_cancel₀ _ (f.L_exact i).low.ne_zero] using
      (f.L_exact i).price.mul_high b1
  have s1 : High ℓVal (w.1 1 - z.1 1) := by
    rw [add_sub_add_comm] at b0
    simpa using (b0.mono cheap).sub s2
  have s0 : High ℓVal (w.1 0 - z.1 0) := by
    have u := (g.u i).low (mul_ne_zero (f.ratio_pos i).ne'
      (mul_ne_zero (by norm_num) speed_pos.ne'))
    have r := (f.ratio_sh i).price.mul_high s1
    have v := (f.v_limited i).price.mul_high s2
    rw [zero_add] at r v
    have k := (((b2.mono cheap).sub v).sub r).div u
    rw [sub_zero] at k
    convert! k using 1
    exact (eq_div_iff u.ne_zero).mpr (by ring)
  have m : Low ℓVal (f.m i) := (Round.axial_exact _ _).low.mono (by eprice [])
  have dt : High 0 (f.time i w - f.time i z) := by
    rw [time,time, ← sub_div]
    simpa using s0.div m
  have dl : High 0 (f.lon i w - f.lon i z) := by
    rw [lon,lon,← mul_sub, ← sub_div,add_sub_add_comm,← mul_sub]
    have v := (g.V i).price.mul_high s0
    rw [zero_add] at v
    simpa using (sign_price i).mul_high ((s1.add v).div m)
  have p := (f.coord_high (f.place_limited i x).price).sub
    (f.coord_high (f.place_limited i y).price)
  rw [flat_fst,flat_fst,high_pi_iff]
  intro j; fin_cases j
  · exact dt
  · exact dl
  · exact p.apply 0
  · exact p.apply 1

theorem shineLab : f.Shine i (f.lab i) := by
  have s := f.shineStation i
  have p := f.shineP i
  have o := f.shineOar i
  have q {z} (m : z ∈ f.domain i) := f.patch i m.2.1
  have e {z} (m : z ∈ f.domain i) := (f.oar_eq i m.1.1.ne').symm
  constructor
  · have l : LiftsOn (fun u => ((f.belt.frame4 u)ᵀ)⁻¹) Belt.patch := by
      obtain ⟨r,w⟩ := f.regular.frame_rate.lifts
      refine ⟨fun u => ((r u)ᵀ)⁻¹,?_⟩
      intro u m v h
      open scoped Matrix.Norms.Elementwise in
      exact (DrawsAt.id.matrix_inv (Paper.Active.unit f.regular m).ne_zero).reads
        (fun j k => w m h k j)
    have v := (l.comp s.lifts (fun _ => q)).mulVec
      ((p.lifts.smul o.lifts).congr (fun _ => e))
    exact (f.regular.send_rate.lifts.comp s.lifts (fun _ => q)).pair
      (.pi (fun j => v.apply j.succ))
  · intro z r
    have m := r.mem zero_mem_delta
    have d {t} (h : t ∈ delta) := g.nearStation (r.mem h).2.1 m.2.1 (r.angl h)
    have a := (Paper.Active.invFrame f.regular (q m)).hol (s.arc r) (fun _ => d)
    have v := a.mulVecZ (((p.arc r).smul (o.arc r)).congr (fun _ h => e (r.mem h)))
    exact ((Paper.Active.send_moves f.regular (q m)).hol (s.arc r) (fun _ => d)).pair
      (fun j => v.apply j.succ)

end Good
end Tone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
