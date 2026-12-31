module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryWallLauncherGearing

/-!
# Motion on a wall stave

First-order estimates for the errors from the round approximation,
also differentiated once in ruling time. The function `course`
gives actual positions as a function of wall parameters. `Journey.tempo`
is the estimate comparing it to the free orbit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Cloud.RGrow

open scoped Ext.Relay.Wall.Launcher.Grease

section
namespace Ext.Relay.Wall.Launcher

open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter

/-! ## Time derivatives and partial variations -/

section
variable [Zoom] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] {f : Data → B}
  {z : Phase K} {t : K}

def dot (f : Data → B) (b : Data) : B := difZ f b (0,1)

def changeBy (f : Data → B) (z w : Phase K) (t : K) : B :=
  var (fun y u => f (y,u)) z w t

theorem dot_eq (f : Data → B) (z t) :
    dot f (z,t) = difZ (fun u => f (z,u)) t 1 :=
  difZ_congr_line (.of_forall fun _ => by simp)

theorem changeBy_eq (f : Data → B) (z w t) :
    changeBy f z w t = difZ f (z,t) (w,0) :=
  difZ_congr_line (.of_forall fun _ => by simp)

theorem dot_dot (f : Data → B) (z t) :
    dot (dot f) (z,t) = sec (fun u => f (z,u)) t := by
  simp only [dot_eq]
  rfl

variable [ArcTheory]

theorem dif_data (h : HolAt f (z,t)) (w s) :
    difZ f (z,t) (w,s) = changeBy f z w t + s • dot f (z,t) := by
  rw [changeBy_eq, dot, ← h.difZ_dir_smul, ← h.difZ_dir_add]
  simp

theorem changeBy_dot (h : HolAt f (z,t)) (w) :
    changeBy (dot f) z w t = difZ (changeBy f z w) t 1 := by
  rw [changeBy_eq]
  unfold dot
  rw [h.difZ_comm]
  exact difZ_congr_line (.of_forall fun _ => by simp [changeBy_eq])

end

end Ext.Relay.Wall.Launcher
end

section
namespace ZoomCalc.Cloud

variable [Overcast] [GenericAPI.SizeTheory]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
open Cart

theorem FareCut.Fits.bound {I : FareCut} {u : HK} {x : [Drop] → B}
    (h : I.Fits u) (k : Fell (size x ≤ u)) : I.Fits x :=
  fits_size.mp (h.down (by rgrow [k,show Fell (0 ≤ size x) from .of_forall (size_nonneg _)]))

theorem Fare.Bill.dust {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    {R : Fare} {x : [Drop] → A} {f : [Drop] → A → B}
    (h : Fell (HolAt f x)) (s : R.Small (f x))
    (k : ∀ {v : [Drop] → A}, R.Good v → R.Small (difZ f x v)) :
    R.Bill x x f (fun _ => 0) where
  hol := h
  hol' := .of_forall (.const _)
  val := .of_small s .zero
  dif g := by simpa only [difZ_const] using Fare.Pair.of_small (k g.left) .zero

end ZoomCalc.Cloud
end

section
namespace Ext.Relay.Wall.Launcher

open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter

section
variable [Overcast]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
variable {f : FactoryLine} {x : Labels} {R : Fare} {t : HK}
local notation "z" => f.phase x

def Mold.prime [Zoom] (f : Mold K) (u : Param K) : Data :=
  (f.phase u.1,u.2)

abbrev WriteOff (R : Fare) (f : FactoryLine) (x : Labels) (t : HK)
    (e : [Drop] → Data → B) :=
  R.Bill (x,t) (x,t) (fun u => e (f.prime u)) (fun _ => 0)

variable [ArcTheory] [GenericAPI.SizeTheory] {e : [Drop] → Data → B}

theorem writeOff
    (p : Fell (HolAt f.phase x))
    (h : Fell (HolAt e (z,t))) (b : R.Small (e (z,t))) (d : R.Small (dot e (z,t)))
    (k : ∀ {v : Labels}, R.Good v → R.Small (changeBy e z (difZ f.phase x v) t)) :
    WriteOff R f x t e := by
  apply Bill.dust (x:=(x,t)) (f:=fun u => e (f.prime u)) _ b
  · intro v g
    exact ((k g.fst).add (g.snd.smul_small d)).congr ((p.and h).mono fun ⟨g₁,g₂⟩ => by
      rw [← dif_data g₂]
      have q := HasDifZ.id (x:=(x,t)) (v:=v)
      exact (g₂.hasDifZ_comp (f:=f.prime) (x:=(x,t))
        ((g₁.hasDifZ_comp (f:=Prod.fst) (x:=(x,t)) q.fst).pair q.snd)).difZ.symm)
  · exact (p.and h).mono fun ⟨g₁,g₂⟩ => g₂.comp (f:=f.prime) (x:=(x,t))
      ((g₁.comp (f:=Prod.fst) (x:=(x,t)) (.fst .id)).pair (.snd .id))

theorem writeOff_pair {S : HK}
    (p : Fell (HolAt f.phase x))
    (h : Fell (HolAt e (z,t))) (s : R.Small S)
    (b : Fell (C1 (fun u => e (z,u)) t S))
    (d : Fell (size (sec (fun u => e (z,u)) t) ≤ S))
    (k : ∀ {v : Labels}, R.Good v →
      ∃ l : HK, R.Small l ∧ Fell (C1 (changeBy e z (difZ f.phase x v)) t l)) :
    WriteOff R f x t e ∧ WriteOff R f x t (dot e) := by
  have h₁ : R.Small (dot e (z,t)) := s.bound <| b.mono fun g => by rw [dot_eq]; exact g.2
  refine ⟨writeOff p h (s.bound (b.mono fun g => g.1)) h₁ ?_,
    writeOff p (h.mono fun g => g.holAt_difZ_const _) h₁ ?_ ?_⟩
  · intro v g
    obtain ⟨_,a,b⟩ := k g
    exact a.bound (b.mono fun g => g.1)
  · exact s.bound <| d.mono fun g => by rw [dot_dot]; exact g
  · intro v g
    obtain ⟨_,a,b⟩ := k g
    exact a.bound <| (h.and b).mono fun g => by rw [changeBy_dot g.1]; exact g.2.2

end

/-! ## Polar portion -/

open AxK (srad sdir dr)

def short [Zoom] (t : K) : Prop := |t| ≤ 1.21

section
variable [Zoom]

theorem short.four {t : K} (h : short t) : |t| ≤ 4 :=
  le_trans h (by norm_num)

theorem short.before {t u : K} (h : short t) (g : u ∈ Set.uIcc 0 t) : short u :=
  abs_le.mpr (Set.uIcc_subset_Icc (by constructor <;> norm_num) (abs_le.mp h) g)

theorem bessel (x y : Vec K) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : x ⬝ᵥ y = 0) : x 2^2 + y 2^2 ≤ 1 := by
  have k := self_nonneg (Pi.single 2 (1:K) - (x 2) • x - (y 2) • y)
  simp [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    dotProduct_comm y x,hx,hy,h] at k
  linear_combination k

theorem front_last {x y : K} (h : x^2 + y^2 ≤ 1) (k : 0.999 ≤ |x|) :
    |y| ≤ 0.05 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have m := pow_le_pow_left₀ (by norm_num) k 2
  rw [sq_abs] at m ⊢
  linear_combination h + m

theorem zenith_last {x y b z u : K}
    (h : x^2 + y^2 ≤ 1) (k : 0.999 ≤ b*x) (l : |b| = 1) (p : |u| ≤ 1.25)
    (m : |z - (u.cos * x + u.sin * y)| ≤ 0.01) : 0.13 ≤ b*z := by
  have c : 0.2 ≤ u.cos := by
    have a := K.cos_add (u/2) (u/2)
    rw [add_halves] at a
    have s := K.abs_sin_sub_sin_le (u/2) 0
    rw [K.sin_zero,sub_zero,sub_zero,abs_div, abs_of_pos (show (0:K) < 2 by norm_num)] at s
    have r := pow_le_pow_left₀ (abs_nonneg _) (s.trans
      (div_le_div_of_nonneg_right p (by norm_num))) 2
    rw [sq_abs] at r
    linear_combination -a - (u/2).sin_sq_add_cos_sq + 2*r
  have s := front_last h (by simpa [abs_mul,l] using k.trans (le_abs_self _))
  have a := mul_le_mul k c (by norm_num) (le_trans (by norm_num) k)
  have e : |b * u.sin * y| ≤ 1 * 0.05 := by
    rw [abs_mul,abs_mul,l,one_mul]
    exact mul_le_mul (K.abs_sin_le_one _) s (abs_nonneg _) zero_le_one
  have r : |b * (z - (u.cos*x + u.sin*y))| ≤ 0.01 := by rwa [abs_mul,l,one_mul]
  linear_combination a + (abs_le.mp e).1 + (abs_le.mp r).1

theorem two_rad {s g z} (h : Round.Frame s g z) : 2 ≤ srad z.1 := by
  linear_combination (abs_le.mp h.band).1

theorem height_polar {s g z} (h : Round.Frame s g z) {b}
    (k : 0.13 ≤ b * n s z.1 2) : 0.2 ≤ b * z.1 3 := by
  change 0.13 ≤ b * ((srad z.1)⁻¹ * z.1 3) at k
  rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (lt_of_lt_of_le (by norm_num) (two_rad h))] at k
  linear_combination k + 0.13 * two_rad h

theorem reading_height [GenericAPI.SizeTheory] {C m s E g z t}
    (f : Round.Frame s g z) (r : Reading C m s E g z t)
    (l : short t) (a : C*s ≤ 0.01) (e : m^1990 ≤ 0.01)
    {b} (c : |b| = 1) (d : 0.999 ≤ b * n s z.1 2) :
    0.2 ≤ b * (sail g z t).1 3 := by
  have u : |tau g z t| ≤ 1.25 := by
    have k := r.tau_err.1.trans a
    rw [size_k] at k
    exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (tau g z t) t)).trans
      ((add_le_add k l).trans (by norm_num))
  refine height_polar r.frame (zenith_last (bessel _ _ f.nn f.ff f.nf) d c u ?_)
  have i := abs_coord_le_size (errN s g z t) (⟨2,⟨⟩⟩ : Index (Vec K))
  exact i.trans (r.ang.1.trans e)

end

section
variable [Overcast]

structure Boiler (f : FactoryLine) where
  C : ℝ
  m : HK
  E : HK
  lower : 1 ≤ C
  tiny_m : m ➝ᶜ 0
  profile : Fell (Round.Profile m f.r.s E f.g)
  serve : Fell (Service (K.real C) m f.r.s E f.g)

/-- Ambient hypotheses for short voyages. -/
structure Press (f : FactoryLine) (x : Labels) extends Motor f x, Boiler f where
  area : Fell (∀ᶠ u in nhdsZ x, f.Ground u)

end

namespace Press
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Press f x)

include c
local notation "s" => f.r.s
local notation "z" => f.phase x
local notation "g" => f.g
local notation "S" => (K.real c.C * f.r.s)

variable {t : HK}

theorem read (l : Fell (short t)) : Fell (Reading (K.real c.C) c.m s c.E g z t) :=
  ((c.serve.and c.seed).and l).mono fun ⟨⟨h,k⟩,d⟩ => h.read k d.four

theorem frame : Fell (Round.Frame s g z) := by
  have i := c.read (t:=0) (.of_forall (by unfold short; norm_num))
  exact i.mono fun h => by simpa only [sail_zero] using h.frame

omit [ArcTheory] [ElemTheory] in
theorem n_last : f.β * n s (z).1 2 ➝ᶜ 1 := by
  refine ((c.cos_lim.mul c.start_cos).change (one_mul _)).congr ?_
  exact c.rad_pos.mono fun h => by
    change _ = f.β * sdir (f.q x) 2
    rw [f.dir_q x h]
    unfold tail Mold.β Mold.pos
    split <;> simp [unit_last]

theorem height :
    Fell (∀ u, short u → 0.2 ≤ f.β * (sail g z u).1 3) := by
  have a : Fell (S ≤ 0.01) := by rlim [c.spin_lim]; norm_num
  have e : Fell (c.m^1990 ≤ 0.01) := by rlim [c.tiny_m]; norm_num
  have d : Fell (0.999 ≤ f.β * n s (z).1 2) := by rlim [c.n_last]; norm_num
  filter_upwards [c.serve,c.frame,c.seed,a,e,d] with _ h j k b q r u l
  exact reading_height j (h.read k l.four) l b q (by unfold Mold.β; split <;> simp) r

theorem polar (l : Fell (short t)) : Fell (polarRun g z t) := by
  filter_upwards [c.height,l] with _ h k u d
  have e := (h u (k.before d)).trans (le_abs_self _)
  rw [abs_mul, show |f.β| = 1 by unfold Mold.β; split <;> simp, one_mul] at e
  exact le_trans (by norm_num) e

theorem fuel (l : Fell (short t)) :
    Fell (Fuel g z t (K.real c.C) 1e-5) := by
  filter_upwards [c.serve,c.seed,l,c.polar l] with _ h k d e
  exact (h.fuel k d.four).2 e

end Press

end Ext.Relay.Wall.Launcher
end

section
namespace ZoomCalc.HolAt
variable [Zoom] [ArcTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] {x : A}

theorem post {C : Type} [Arcs C] {f : A → B} {g : B → C}
    (h : HolAt f x) (k : HolAt g (f x)) : HolAt (fun y => g (f y)) x := k.comp h

omit [ArcTheory] [Module K A] [Cart A] in
theorem div_fixed {f : A → K} (h : HolAt f x) (c : K) :
    HolAt (fun y => f y / c) x := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

variable [ElemTheory] {f : A → K} (h : HolAt f x)
include h

theorem sqrt_pos (p : 0 < f x) : HolAt (fun y => (f y).sqrt) x := by
  obtain ⟨_,k⟩ := exists_low p.ne'
  exact h.post ⟨_,hol_sqrt k⟩

theorem sinZ : HolAt (fun y => (f y).sin) x := h.post ⟨_,hol_sin _⟩
theorem cosZ : HolAt (fun y => (f y).cos) x := h.post ⟨_,hol_cos _⟩
theorem expZ (k : ExpOK (f x)) : HolAt (fun y => (f y).exp) x := h.post ⟨_,hol_exp k⟩

end ZoomCalc.HolAt
end

section
namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter
open AxK (srad sdir dr)

section
variable [Zoom]

def snagsT (g : Background K) (b : Data) := tau g b.1 b.2 - b.2

def snagsR (s : K) (g : Background K) (b : Data) := errFixedR s g b.1 b.2

def snagsN (g : Background K) (b : Data) := errFixedN g b.1 b.2

theorem hol_T (x : Pt K) : HolAt T x :=
  (HolAt.id.apply 0).div_fixed _

variable {s : K} {g : Background K} {z : Phase K} {t : K}

theorem short.expOk (h : short t) : ExpOK t ∧ ExpOK (-t) := by
  have q := ExpOK.real (4:ℝ)
  rw [show K.real 4 = 4 from map_ofNat ..] at q
  exact ⟨q.of_le (abs_le.mp h.four).2,q.of_le (neg_le.mp (abs_le.mp h.four).1)⟩

theorem n_zero_spin (x : Pt K) : n 0 x = sdir x := by simp [n,turn_zero]

theorem axial_hol (n : Vec K) : HolAt axial n :=
  holAt_pi_iff.mpr fun i => by
    fin_cases i
    · exact (HolAt.id.apply 1).neg
    · exact HolAt.id.apply 0
    · exact .const _

theorem frame_rad (h : Round.Frame s g z) : 0 < srad z.1 :=
  lt_of_lt_of_le (by norm_num) (two_rad h)

variable [ArcTheory]

theorem hol_tau (h : HolAt (endpoint g) (z,t)) :
    HolAt (fun b : Data => tau g b.1 b.2) (z,t) :=
  (h.fst.post (hol_T _)).sub (HolAt.id.fst.fst.post (hol_T _))

theorem sec_sub_time {f : K → K} (h : HolAt f t) :
    sec (fun u => f u - u) t = sec f t := by
  have k : (fun u => difZ (fun r => f r - r) u 1) =ᶠ[nhdsZ t] (fun u => difZ f u 1 - 1) :=
    h.eventually.mono fun _ j => by dsimp only; rw [j.difZ_sub HolAt.id, difZ_id]
  rw [sec,difZ_congr k,(h.holAt_difZ_const 1).difZ_sub (.const _),difZ_const,sub_zero]
  rfl

theorem sec_tau (h : HolAt (endpoint g) (z,t)) :
    sec (fun u => snagsT g (z,u)) t = sec (tau g z) t :=
  sec_sub_time (((HolAt.const z).pair .id).post (hol_tau h))

theorem var_tau (h : HolAt (endpoint g) (z,t)) {w : Phase K} {b}
    (k : C1 (var (tau g) z w) t b) :
    C1 (changeBy (snagsT g) z w) t b := by
  have i : HolAt (fun u => (z,u)) t := (HolAt.const _).pair .id
  have e : changeBy (snagsT g) z w =ᶠ[nhdsZ t] var (tau g) z w := by
    refine (i.contAtZ.tendsto.eventually (hol_tau h).eventually).mono fun u r => ?_
    have a : HolAt (fun y => tau g y u) z := (HolAt.id.pair (.const u)).post r
    simpa only [difZ_const,sub_zero] using! a.difZ_sub (.const u) w
  rw [C1,(mem_nhdsZ.mp e).mem,difZ_congr e]
  exact k

variable [ElemTheory]

theorem hol_R {s : K} {x : Pt K} (h : 0 < srad x) : HolAt (Round.R s) x :=
  ((hol_rad h).sub (.const 3)).div_fixed _

theorem hol_front (h : Round.Frame s g z)
    (d : 0 < W 0 g z ⬝ᵥ W 0 g z) : HolAt (front 0 g) z := by
  have p : HolAt Prod.fst z := HolAt.id.fst
  have a := frame_rad h
  have k : HolAt (W 0 g) z := by
    unfold W dn
    simp only [neg_zero,zero_div,zero_mul,zero_smul,sub_zero,n_zero_spin,turn_zero]
    exact ((p.post (hol_rad a)).inv a.ne').smul ((h.hol.1.post hol_sp).sub
      (((p.post (hol_dr a)).dotZ h.hol.1).smul (p.post (hol_dir a))))
  exact (((k.dotZ k).sqrt_pos d).inv (K.sqrt_pos.mpr d).ne').smul k

theorem hol_snags {C m E} (h : Round.Frame s g z) (r : Reading C m s E g z t)
    (d : 0 < W 0 g z ⬝ᵥ W 0 g z) (l : short t) :
    HolAt (snagsN g) (z,t) ∧ HolAt (snagsR s g) (z,t) := by
  have p : HolAt Prod.fst (z,t) := HolAt.id.fst
  have b : HolAt Prod.snd (z,t) := HolAt.id.snd
  have a : HolAt (fun u : Data => n 0 u.1.1) (z,t) := by
    simp only [n_zero_spin]
    exact p.fst.post (hol_dir (frame_rad h))
  have f := p.post (hol_front h d)
  have e := frame_rad r.frame
  refine ⟨(r.wide.fst.post (hol_dir e)).sub ((b.cosZ.smul a).add (b.sinZ.smul f)), ?_⟩
  have q := ((a.post (axial_hol _)).dotZ f).neg
  have u := b.expZ l.expOk.1
  have v := b.neg.expZ l.expOk.2
  have k := p.fst.post (hol_R (s:=s) (frame_rad h))
  exact (r.wide.fst.post (hol_R (s:=s) e)).sub ((q.add
    ((k.sub q).mul ((u.add v).div_fixed 2))).add
    ((p.post h.hol.2.1).mul ((u.sub v).div_fixed 2)))

end

/-! ## Differentiating the errors on phase families -/

section
variable [Zoom]

def Mold.rad (f : Mold K) (x : Vec K) := Round.R f.r.s (f.phase x).1
def Mold.impulse (f : Mold K) (x : Vec K) := Round.V f.r.s f.g (f.phase x)

variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]

theorem varies {f : Mold K} {x} (g : ∀ᶠ u in nhdsZ x, f.Ground u)
    (p : HolAt f.phase x) (j : Round.Frame f.r.s f.g (f.phase x)) (v : Vec K) :
    let w := difZ f.phase x v
    let d := size w + size (difZ f.rad x v) + size (difZ f.impulse x v)
    Varies f.r.s f.g (f.phase x) w d ∧ size w ≤ d := by
  intro w d
  have k (h : Phase K → K) (a : K) (i : HolAt h (f.phase x))
      (e : (fun u => h (f.phase u)) =ᶠ[nhdsZ x] fun _ => a) :
      difZ h (f.phase x) w = 0 :=
    (i.difZ_comp (f:=f.phase) (x:=x) p v).symm.trans ((difZ_congr e v).trans (difZ_const ..))
  refine ⟨⟨k _ 1 (j.hol.1.post (hol_T _)) (g.mono fun _ b => b.pace),
    k _ 0 ((HolAt.id.snd.dotZ j.hol.1).div_fixed _) (g.mono fun _ b => b.energy),?_,?_⟩,
    (le_add_of_nonneg_right (size_nonneg _)).trans (le_add_of_nonneg_right (size_nonneg _))⟩
  · have b := (p.hasDifZ v).fst.comp (hol_rad (frame_rad j))
    rw [(dif_rad (frame_rad j) _).difZ] at b
    have a := (b.sub (.const 3)).mul (.const f.r.s⁻¹)
    simp only [sub_zero,mul_zero,add_zero,← div_eq_mul_inv] at a
    have h : difZ f.rad x v = (dr (f.phase x).1 ⬝ᵥ w.1) / f.r.s := a.difZ
    rw [←h,←size_k]
    exact (le_add_of_nonneg_left (size_nonneg _)).trans (le_add_of_nonneg_right (size_nonneg _))
  · have h : difZ f.impulse x v = difZ (Round.V f.r.s f.g) (f.phase x) w :=
      j.hol.2.1.difZ_comp (f:=f.phase) (x:=x) p v
    rw [←h,←size_k]
    exact le_add_of_nonneg_left (add_nonneg (size_nonneg _) (size_nonneg _))

end

namespace Press
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Press f x)

local notation "p" => f.r.p
local notation "R" => c.fare
include c
local notation "s" => f.r.s
local notation "z" => f.phase x
local notation "g" => f.g
local notation "S" => (K.real c.C * f.r.s)

theorem rad_bill : (R).Bill x x f.rad
    (fun u => Wall.radial p f.r.copy (u 1) (f.r.start (u 1))) :=
  c.radial_bill.congr (c.area.mono fun h => h.mono fun _ j => j.rad.symm)
    (.of_forall EventuallyEq.rfl)

theorem impulse_bill : (R).Bill x x f.impulse
    (fun u => f.β * f.v (u 1)) :=
  ((Bill.fixed c.south_lim.good).mul c.v_bill).congr
    (c.area.mono fun h => h.mono fun _ j => j.v.symm) (.of_forall EventuallyEq.rfl)

theorem var_limit {v : Labels} (k : (R).Good v) :
    ∃ d : HK, (R).Good d ∧ Fell (let w := difZ f.phase x v; Varies s g z w d ∧ size w ≤ d) := by
  refine ⟨_, ((c.phase_tab.dif k.pair).left.sz.add
    (c.rad_bill.dif k.pair).left.sz).add (c.impulse_bill.dif k.pair).left.sz, ?_⟩
  filter_upwards [c.area,c.phase_tab.hol,c.frame] with _ h i j
  exact varies h i j v

omit [ArcTheory] [ElemTheory] in
theorem small : (R).Small S := (Good.real _).mul_small c.thin

theorem front_pos : Fell (0 < W 0 g z ⬝ᵥ W 0 g z) := by
  have k := c.w_fixed c.area
  have i := k.dotProduct k
  simp only [Mold.look_unit] at i
  exact i.val.pos (CLim.one.base one_ne_zero) (.of_forall zero_le_one)

variable {t : HK} (l : Fell (short t))
include l

theorem var_snags {v : Labels} (k : (R).Good v) :
    ∃ d : HK, (R).Small d ∧ Fell (
      C1 (changeBy (snagsT g) z (difZ f.phase x v)) t d ∧
      C1 (changeBy (snagsR s g) z (difZ f.phase x v)) t d ∧
      C1 (changeBy (snagsN g) z (difZ f.phase x v)) t d) := by
  obtain ⟨d,a,b⟩ := c.var_limit k
  refine ⟨_, c.small.mul_good a, ?_⟩
  filter_upwards [c.read l,c.polar l,b,c.serve,c.seed,l] with _ i j m h q r
  have e := h.respond q r.four m.1
  exact ⟨var_tau i.wide (e.polar j m.2).1, e.fixed j m.2⟩

theorem hol_fixed :
    Fell (HolAt (snagsN g) (z,t)) ∧ Fell (HolAt (snagsR s g) (z,t)) := by
  apply Filter.eventually_and.mp
  filter_upwards [c.frame,c.read l,c.front_pos,l] with _ h i j k
  exact hol_snags h i j k

theorem error_time :
    WriteOff R f x t (snagsT g) ∧ WriteOff R f x t (dot (snagsT g)) := by
  let i := c.read l
  refine writeOff_pair c.phase_tab.hol (i.mono fun h => (hol_tau h.wide).sub (.snd .id))
    c.small (i.mono fun h => h.tau_err) ((i.and (c.polar l)).mono fun ⟨h,j⟩ => by
      rw [sec_tau h.wide,size_k]
      exact (h.polar j).2.2.1) ?_
  intro v k
  obtain ⟨d,a,b⟩ := c.var_snags l k
  exact ⟨d,a,b.mono fun h => h.1⟩

theorem error_dir :
    WriteOff R f x t (snagsN g) ∧ WriteOff R f x t (dot (snagsN g)) := by
  have i := (c.read l).and (c.polar l)
  refine writeOff_pair c.phase_tab.hol (c.hol_fixed l).1 c.small
    (i.mono fun j => (j.1.fixed j.2).2) (i.mono fun j => (j.1.fixed2 j.2).2) ?_
  intro v k
  obtain ⟨d,a,b⟩ := c.var_snags l k
  exact ⟨d,a,b.mono fun h => h.2.2⟩

theorem error_rad :
    WriteOff R f x t (snagsR s g) ∧ WriteOff R f x t (dot (snagsR s g)) := by
  have i := (c.read l).and (c.polar l)
  refine writeOff_pair c.phase_tab.hol (c.hol_fixed l).2 c.small
    (i.mono fun j => (j.1.fixed j.2).1)
    (i.mono fun j => by rw [size_k]; exact (j.1.fixed2 j.2).1) ?_
  intro v k
  obtain ⟨d,a,b⟩ := c.var_snags l k
  exact ⟨d,a,b.mono fun h => h.2.1⟩

end Press

/-! ## From the metric conditions to press hypotheses -/

namespace Boiler
variable [Overcast] {f : FactoryLine} (j : Boiler f)
include j

theorem hol {y : [Drop] → Pt K} (h : Fell (y ∈ Round.band)) : Fell (HolAt f.g y) := by
  filter_upwards [h,j.profile] with _ a b
  obtain ⟨_,_,k⟩ := b.breathes
  exact ⟨_,k y a⟩

variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]

theorem bill {y : [Drop] → Pt K} {r : Fare}
    (k : r.Small f.r.s) (h : Fell (y ∈ Round.band)) (d : Fell (0.09 ≤ |y 3|)) :
    r.Bill y y f.g schwarz := by
  have i : Fell (Slate (K.real j.C) j.m f.r.s f.g y) :=
    (j.serve.and h).mono fun p => p.1.slate _ p.2
  have l : r.Good (A:=fun [_]=>K) 5 := (show 5 ➝ᶜ 5 by rlim []).good
  have a : r.Good (A:=fun [_]=>K) 100 := (show 100 ➝ᶜ 100 by rlim []).good
  refine Tab.bill (Tab.make (j.hol h) (h.mono fun b => hol_model ?_)
    ((a.mul_small k).bound (i.mono fun b => b.close)) ?_)
    (l.bound (i.mono fun b => b.norm))
  · linarith [(abs_le.mp b).1]
  intro v t
  exact ⟨(Good.real j.C).bound ((i.and t).mono fun b => b.1.diff _ b.2),
    ((Good.real j.C).mul_small k).bound (((i.and t).and d).mono fun b =>
      b.1.1.polar b.2 _ b.1.2)⟩

end Boiler

end Ext.Relay.Wall.Launcher
end

section
namespace ZoomCalc.Cloud

variable [Overcast]

theorem CLim.nearby {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
    [ArcTheory] {x : [Drop] → B} {f : [Drop] → B → K}
    {a : ℝ} {p : HK} (l : f x ➝ᶜ a) (h : Fell (HolAt f x))
    (s : p ➝ᶜ 0) (t : Fell (0 < p)) :
    ∃ P : [Drop] → B → Prop, Fell (∀ᶠ y in nhdsZ x, P y) ∧
      ∀ y : [Drop] → B, Fell (P y) → f y ➝ᶜ a := by
  refine ⟨fun y => |f y - f x| < p, ?_, ?_⟩
  · filter_upwards [t,h] with _ d j
    exact ((j.sub (.const (f x))).contAtZ.tendsto.eventually
      (stable_interval (abs_lt.mp (show |f x - f x| < p by simpa)))).mono fun _ k => abs_lt.mpr k
  intro y g
  have k : Fell (|f y - f x| < p) := g
  have e : f y - f x ➝ᶜ 0 := lim_zero.mpr (by rgrow [lim_zero.mp s,k])
  simpa only [sub_add_cancel, zero_add] using e.add l

omit [Overcast] in
theorem fell_germ {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Prices B]
    {x : [Drop] → B} {P Q : [Drop] → B → Prop}
    (j : Fell (∀ᶠ y in nhdsZ x, P y))
    (k : ∀ y : [Drop] → B, Fell (P y) → Fell (Q y)) :
    Fell (∀ᶠ y in nhdsZ x, Q y) :=
  (j.and (show Fell (∀ y, P y → Q y) from fell_forall.mpr fun y =>
    fell_imp.mpr (k y))).mono fun ⟨a,b⟩ => a.mono b

end ZoomCalc.Cloud
end

section
namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter
open AxK (srad sdir dr)

namespace Climate
variable [Overcast] [GenericAPI.SizeTheory]
variable {f : FactoryLine} {x : Labels} (c : Climate f x)

local notation "p" => f.r.p
include c

theorem at_band : Fell (f.q x ∈ Round.band) := by
  change Fell (|srad (f.q x) - 3| ≤ 0.01)
  rlim [c.srad_lim]
  norm_num

variable [ArcTheory] [ElemTheory]

def motor (j : Boiler f) : Motor f x where
  toClimate := c
  metric := j.bill c.thin c.at_band (by rlim [c.zenith]; norm_num)
  symm := (j.profile.and c.at_band).mono fun k => k.1.symm _ k.2

def adjust {u : Labels} (l : u 1 / p ➝ᶜ c.α) : Climate f u :=
  { c with a_scaled := l }

def press (j : Boiler f) : Press f x where
  toMotor := c.motor j
  toBoiler := j
  area := by
    obtain ⟨_,b,k⟩ := c.a_scaled.nearby (f:=fun u => u 1 / p) (x:=x)
      (.of_forall ((HolAt.id.apply 1).div_fixed p)) c.p_lim c.p_pos
    exact fell_germ b fun y h => ((c.adjust (k y h)).motor j).ground

end Climate

/-! ## Tempo

Calculate simultaneously in launch derivatives and affine derivatives.
-/

def rate [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (f : Param K → A) (b : Param K) : A :=
  difZ f b (0,1)

section
variable [Overcast]

abbrev Point := [Drop] → Param K

variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

structure Tempo (r : Fare) (x y : Point) (f g : [Drop] → Param K → B) : Prop where
  tab : r.Tab x y f g
  tick : r.Bill x y (rate f) (rate g)

namespace Tempo

variable {r : Fare} {x y : Point} {f g f' g' : [Drop] → Param K → B}

theorem congr (h : Tempo r x y f g) (l : Fell (f =ᶠ[nhdsZ x] f'))
    (k : Fell (g =ᶠ[nhdsZ y] g')) :
    Tempo r x y f' g' :=
  ⟨h.tab.congr l k, h.tick.congr
    (l.mono fun a => (eventually_eventually_nhdsZ a).mono fun _ b => difZ_congr b _)
    (k.mono fun a => (eventually_eventually_nhdsZ a).mono fun _ b => difZ_congr b _)⟩

theorem via {v w : [Drop] → Param K → B} (t : r.Tab x y f g) (b : r.Bill x y v w)
    (l : Fell (rate f =ᶠ[nhdsZ x] v))
    (k : Fell (rate g =ᶠ[nhdsZ y] w)) :
    Tempo r x y f g :=
  ⟨t,b.congr (l.mono fun i => i.symm) (k.mono fun i => i.symm)⟩

variable [ArcTheory] [GenericAPI.SizeTheory]

theorem add (h : Tempo r x y f g) (k : Tempo r x y f' g') :
    Tempo r x y (fun u => f u + f' u) (fun u => g u + g' u) :=
  via (h.tab.add k.tab) (h.tick.add k.tick)
    ((h.tab.hol.and k.tab.hol).mono fun ⟨a,b⟩ =>
      (a.eventually.and b.eventually).mono fun _ ⟨c,d⟩ => c.difZ_add d _)
    ((h.tab.hol'.and k.tab.hol').mono fun ⟨a,b⟩ =>
      (a.eventually.and b.eventually).mono fun _ ⟨c,d⟩ => c.difZ_add d _)

theorem prodMk {C : [Drop] → Type} [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
  [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]
    {f' g' : [Drop] → Param K → C}
    (h : Tempo r x y f g) (k : Tempo r x y f' g') :
    Tempo r x y (fun u => (f u, f' u)) (fun u => (g u, g' u)) :=
  via (h.tab.prodMk k.tab) (h.tick.prodMk k.tick)
    ((h.tab.hol.and k.tab.hol).mono fun ⟨a,b⟩ =>
      (a.eventually.and b.eventually).mono fun _ ⟨c,d⟩ => c.difZ_pair d _)
    ((h.tab.hol'.and k.tab.hol').mono fun ⟨a,b⟩ =>
      (a.eventually.and b.eventually).mono fun _ ⟨c,d⟩ => c.difZ_pair d _)

theorem cmul {f g : [Drop] → Param K → K} (h : Tempo r x y f g) {c : HK} (k : r.Good c) :
    Tempo r x y (fun u => c * f u) (fun u => c * g u) :=
  via (h.tab.cmul k) ((Bill.fixed k).mul h.tick)
    (h.tab.hol.mono fun i => i.eventually.mono fun _ j =>
      ((j.hasDifZ _).const_smul c).difZ)
    (h.tab.hol'.mono fun i => i.eventually.mono fun _ j =>
      ((j.hasDifZ _).const_smul c).difZ)

theorem retime {b c : [Drop] → Param K → Param K} {u v : [Drop] → Param K → K}
    (h : Tempo r (b x) (c y) f g) (k : r.Tab x y b c) (t : r.Bill x y u v)
    (l : Fell (rate b =ᶠ[nhdsZ x] fun z => (0,u z)))
    (s : Fell (rate c =ᶠ[nhdsZ y] fun z => (0,v z))) :
    Tempo r x y (fun z => f (b z)) (fun z => g (c z)) := by
  have aux [Drop] {b : Param K → Param K} {u : Param K → K} {w : Param K} {a : Param K → B}
      (hb : HolAt b w) (ha : HolAt a (b w)) (e : rate b =ᶠ[nhdsZ w] fun z => (0,u z)) :
      rate (fun z => a (b z)) =ᶠ[nhdsZ w] fun z => u z • rate a (b z) := by
    filter_upwards [hb.eventually,hb.contAtZ.tendsto.eventually ha.eventually,e] with z i j d
    dsimp only [rate] at d ⊢
    rw [j.difZ_comp i,d,← j.difZ_dir_smul]
    simp
  exact via (h.tab.comp k) (t.smul (h.tick.pullTab k))
    (((k.hol.and h.tab.hol).and l).mono fun i => aux i.1.1 i.1.2 i.2)
    (((k.hol'.and h.tab.hol').and s).mono fun i => aux i.1.1 i.1.2 i.2)

theorem turn_tail {f g : [Drop] → Param K → Vec K} (h : Tempo r x y f g)
    (s : [Drop] → Bool) :
    Tempo r x y (fun u => tail s (f u)) (fun u => tail s (g u)) := by
  have e [Drop] {a : Param K → Vec K} {w} (i : HolAt a w) :
      rate (fun u => tail s (a u)) =ᶠ[nhdsZ w] fun u => tail s (rate a u) := by
    refine i.eventually.mono fun z j => ?_
    apply HasDifZ.difZ
    have k := j.hasDifZ (0,1)
    unfold tail
    split
    · apply hasDifZ_pi_iff.mpr
      intro n; fin_cases n
      · exact k.apply 0
      · exact (k.apply 1).neg
      · exact (k.apply 2).neg
    · exact k
  refine via ?_ (h.tick.flip_tail s) (h.tab.hol.mono e) (h.tab.hol'.mono e)
  have k := (Bill.zero.tab.cons h.tab).flip s
  have d [Drop] (v : Vec K) : tail s v = ksp (flip s (Matrix.vecCons 0 v)) := by
    rw [flip_space,sp_cons]
  simp only [d]
  exact Tab.pi fun i => k.apply i.succ

end Tempo

structure Span (r : Fare) (x : Labels) (t u : HK) : Prop where
  pair : r.Pair t u
  bound : ∃ l : ℝ, |l| ≤ 1.2 ∧ u ➝ᶜ l

namespace Span
variable [ArcTheory] [GenericAPI.SizeTheory]
variable {r : Fare} {x : Labels} {t u : HK} (s : Span r x t u)
variable {f g : [Drop] → Vec K → B}

include s

omit [ArcTheory] in
theorem id : r.Tab (x,t) (x,u) (fun b => b) (fun b => b) :=
  Tab.id (show r.Small (x-x,t-u) from
    FareCut.Fits.prodMk (by simp only [sub_self]; exact .zero) s.pair.sub_small)

theorem hold (h : r.Tab x x f g) :
    Tempo r (x,t) (x,u) (fun b => f b.1) (fun b => g b.1) := by
  have e [Drop] (a : Vec K → B) : rate (fun b => a b.1) = fun _ => 0 := by
    funext b
    exact (difZ_congr_line (.of_forall fun _ => rfl)).trans (difZ_dir_zero a b.1)
  exact ⟨h.comp s.id.fst,by simp only [e]; exact .zero⟩

omit [ArcTheory] in
theorem short : Fell (|t| < 1.21) ∧ Fell (|u| < 1.21) := by
  obtain ⟨_,d,l⟩ := s.bound
  constructor
  · rlim [s.pair.lim l]; exact lt_of_le_of_lt d (by norm_num)
  · rlim [l]; exact lt_of_le_of_lt d (by norm_num)

theorem wave {a v : [Drop] → K → K}
    (p : r.Bill t u a a) (q : r.Bill t u v v)
    (d : ∀ [Drop] (z : K), Launcher.short z → HasDifZ a z 1 (v z))
    (h : r.Bill x x f g) :
    Tempo r (x,t) (x,u) (fun b => a b.2 • f b.1) (fun b => a b.2 • g b.1) := by
  have i [Drop] {z : Param K} {j : Vec K → B} (k : |z.2| < 1.21) :
      rate (fun b => a b.2 • j b.1) =ᶠ[nhdsZ z] fun b => v b.2 • j b.1 := by
    have c := (HolAt.id (x:=z)).snd.contAtZ.tendsto
    refine (c.eventually (stable_interval (abs_lt.mp k))).mono fun b w => ?_
    have m := ((d _ (abs_lt.mpr w).le).smul (.const (j b.1))).difZ
    rw [smul_zero, add_zero] at m
    exact Eq.trans (difZ_congr_line (.of_forall fun _ => by simp)) m
  have j := h.pullTab s.id.fst
  exact Tempo.via ((p.pullTab s.id.snd).smul j).tab ((q.pullTab s.id.snd).smul j)
    (s.short.1.mono fun k => i k) (s.short.2.mono fun k => i k)

theorem time :
    Tempo r (x,t) (x,u) Prod.snd Prod.snd := by
  refine ⟨s.id.snd,?_⟩
  have e [Drop] : rate (Prod.snd : Param K → K) = fun _ => 1 :=
    funext fun b => (HasDifZ.id («x»:=b) (v:=(0,1))).snd.difZ
  simp only [e]
  exact Bill.one

variable [ElemTheory]

theorem cos_wave (h : r.Bill x x f g) :
    Tempo r (x,t) (x,u) (fun b => cos b.2 • f b.1) (fun b => cos b.2 • g b.1) := by
  have k := Bill.id s.pair
  refine s.wave k.cos k.sin.neg ?_ h
  intro _ z _
  simpa only [mul_one] using! (HasDifZ.id (x:=z) (v:=1)).cos

theorem sin_wave (h : r.Bill x x f g) :
    Tempo r (x,t) (x,u) (fun b => sin b.2 • f b.1) (fun b => sin b.2 • g b.1) := by
  have k := Bill.id s.pair
  refine s.wave k.sin k.cos ?_ h
  intro _ z _
  simpa only [mul_one] using! (HasDifZ.id (x:=z) (v:=1)).sin

theorem ch_wave (h : r.Bill x x f g) :
    Tempo r (x,t) (x,u) (fun b => ch b.2 • f b.1) (fun b => ch b.2 • g b.1) := by
  have k := Bill.id s.pair
  obtain ⟨_,_,l⟩ := s.bound
  refine s.wave (k.ch l) (k.sh l) ?_ h
  intro _ z m
  simpa only [mul_one] using dif_ch (HasDifZ.id (x:=z) (v:=1)) m.expOk.1 m.expOk.2

theorem sh_wave (h : r.Bill x x f g) :
    Tempo r (x,t) (x,u) (fun b => sh b.2 • f b.1) (fun b => sh b.2 • g b.1) := by
  have k := Bill.id s.pair
  obtain ⟨_,_,l⟩ := s.bound
  refine s.wave (k.sh l) (k.ch l) ?_ h
  intro _ z m
  simpa only [mul_one] using dif_sh (HasDifZ.id (x:=z) (v:=1)) m.expOk.1 m.expOk.2

end Span

variable [GenericAPI.SizeTheory]
variable {f : FactoryLine} {x : Labels} {t u : HK} {r : Fare}

theorem WriteOff.tempo {e : [Drop] → Data → B}
    (h : WriteOff r f x t e ∧ WriteOff r f x t (dot e)) :
    Tempo r (x,t) (x,u) (fun b => e (f.prime b)) (fun _ => 0) where
  tab := (h.1.trans Bill.zero).tab
  tick := by
    have a [Drop] : rate (fun b => e (f.prime b)) = fun b => dot e (f.prime b) := by
      funext b
      exact difZ_congr_line (.of_forall fun _ => by simp [Mold.prime])
    have j [Drop] : rate (fun _ => (0:B)) = fun _ => 0 := funext fun _ => difZ_const ..
    simp only [a,j]
    exact h.2.trans Bill.zero

end

/-! ## The normalized shot and its comparison orbit -/

section
variable [Zoom]

theorem tail_tail (s : Bool) (v : Vec K) : tail s (tail s v) = v := by
  cases s
  · rfl
  · funext i; fin_cases i <;> simp [tail]

namespace Mold
variable (f : Mold K)

def observe (q : Pt K) : State K :=
  (f.β * q 0, tail f.r.south (sdir q), Round.R f.r.s q)

def voyage (b : Param K) : Pt K := (endpoint f.g (f.prime b)).1

def scene (b : Param K) := f.observe (f.voyage b)

/-- Comparison: free date evolution and linear oscillators. -/
def reel (b : Param K) : State K :=
  let a := b.1 1
  let c := center f.r.copy a
  let r := radial f.r.p f.r.copy a (f.r.start a)
  (f.β * (f.q b.1 0 + sqrt 27 * b.2),
    cos b.2 • f.pos b.1 + sin b.2 • f.β • f.front b.1,
    c + ch b.2 * (r-c) + sh b.2 * (f.β * f.v a))

theorem scene_date (b : Param K) :
    f.β * (f.q b.1 0 + sqrt 27 * (b.2 + snagsT f.g (f.prime b))) = (f.scene b).1 := by
  have e : sqrt 27 ≠ (0:K) := (K.sqrt_pos.mpr (by norm_num)).ne'
  change f.β * (_ + sqrt 27 * (_ + ((f.voyage b 0 / sqrt 27 - f.q b.1 0 / sqrt 27) - b.2))) =
    f.β * f.voyage b 0
  rw [add_sub_cancel,mul_sub,mul_div_cancel₀ _ e,mul_div_cancel₀ _ e,add_sub_cancel]

end Mold
end

namespace Press
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Press f x)

local notation "R" => c.fare
include c

variable {t u : HK} (e : Span c.fare x t u)
include e

theorem dateTempo : Tempo R (x,t) (x,u)
    (fun b => (f.scene b).1) (fun b => (f.reel b).1) := by
  have i := e.time.add (WriteOff.tempo (c.error_time (e.short.1.mono fun h => h.le)))
  simp only [add_zero] at i
  have j := (e.hold (c.q_tab.apply 0)).add (i.cmul sqrt27_lim.good)
  have k := j.cmul c.south_lim.good
  simp only [Mold.scene_date] at k
  exact k

theorem dirTempo : Tempo R (x,t) (x,u)
    (fun b => (f.scene b).2.1) (fun b => (f.reel b).2.1) := by
  have i := (e.cos_wave (c.n_fixed c.area)).add (e.sin_wave (c.front_fixed c.area))
  have j := i.add (WriteOff.tempo (c.error_dir (e.short.1.mono fun h => h.le)))
  simp only [add_zero] at j
  refine (j.turn_tail f.r.south).congr (.of_forall (.of_forall fun b => ?_))
    (.of_forall (.of_forall fun b => ?_))
  · exact congrArg _ (add_sub_cancel _ _)
  · dsimp only [Mold.reel, Mold.look]
    rw [tail_add, tail_smul, tail_smul _ (sin _), tail_smul _ f.β, tail_tail, tail_tail]

theorem radTempo : Tempo R (x,t) (x,u)
    (fun b => (f.scene b).2.2) (fun b => (f.reel b).2.2) := by
  have k := c.pitch_fixed c.area
  have i := ((e.hold k.tab).add (e.ch_wave (c.rad_bill.sub k))).add (e.sh_wave c.impulse_bill)
  have j := i.add (WriteOff.tempo (c.error_rad (e.short.1.mono fun h => h.le)))
  simp only [add_zero,smul_eq_mul] at j
  refine j.congr (.of_forall (.of_forall fun b => ?_)) (.of_forall EventuallyEq.rfl)
  dsimp only
  rw [mul_comm (ch _),mul_comm (sh _)]
  exact add_sub_cancel _ _

theorem motion : Tempo R (x,t) (x,u) f.scene f.reel :=
  (c.dateTempo e).prodMk ((c.dirTempo e).prodMk (c.radTempo e))

end Press

/-! ## Reading the shot in wall parameters -/

section
variable [Zoom]

theorem ch_eq (t : K) : ch t = (t.exp + (-t).exp) / 2 := rfl
theorem sh_eq (t : K) : sh t = (t.exp - (-t).exp) / 2 := rfl

theorem radial_add (p : K) (w : Copy) (a : K) {t u : K} (h : short t) (k : short u) :
    center w a + ch u * (radial p w a t - center w a) + sh u * radialDot p w a t =
      radial p w a (t+u) := by
  have aux : ch (t+u) = ch t * ch u + sh t * sh u ∧
      sh (t+u) = sh t * ch u + ch t * sh u := by
    simp only [ch_eq, sh_eq]
    rw [K.exp_add h.expOk.1 k.expOk.1, neg_add, K.exp_add h.expOk.2 k.expOk.2]
    constructor <;> ring
  obtain ⟨c,s⟩ := aux
  simp only [radial,radialDot,c,s]
  ring

theorem trig (t : K) : sin t = t.sin ∧ cos t = t.cos := ⟨rfl,rfl⟩

theorem unit_add (w : Copy) (ϕ a t u : K) :
    cos u • unit w ϕ a t + sin u • unitDot w ϕ a t = unit w ϕ a (t+u) := by
  simp only [unit, unitDot, trig, K.cos_add, K.sin_add]
  module

namespace Mold
variable (f : Mold K)

def input (x : Vec K) : Vec K := ![x 0,x 1,f.r.form x]

def beat (x : Vec K) := f.factor x / f.r.pace (x 1)

def stepWith (c : Vec K → K) (b : Param K) : Param K :=
  (f.input b.1, c (f.input b.1) * (b.2 - f.r.start (b.1 1)))

def steps := f.stepWith f.beat

def ideal := f.stepWith (fun _ => f.β)

def course : Course K := fun b => f.scene (f.steps b)

theorem step_rate (c : Vec K → K) (b) :
    rate (f.stepWith c) b = (0,c (f.input b.1)) := by
  let h := HasDifZ.id (x:=b.2) (v:=1)
  let d := c (f.input b.1)
  have i := ((HasDifZ.const (f.input b.1)).pair
    ((HasDifZ.const d).mul (h.sub (.const (f.r.start (b.1 1)))))).difZ
  simp only [zero_mul,zero_add,sub_zero,mul_one] at i
  exact Eq.trans (difZ_congr_line (.of_forall fun _ => by simp [stepWith,d])) i

theorem step_tick (b : Param K) :
    (f.steps b).2 = f.factor (f.input b.1) * (f.r.encode b).2 := by
  simp [steps,stepWith,beat,input,Rig.encode,Rig.tick,div_eq_mul_inv]
  ring

theorem abs_β : |f.β| = 1 := by unfold β; split <;> simp

theorem double (t : K) : f.β * (f.β*t) = t := by rw [←mul_assoc, ←sq, β_sq,one_mul]

theorem trig_sign (t : K) :
    sin t * f.β = sin (f.β*t) ∧ cos t = cos (f.β*t) ∧
    sh t * f.β = sh (f.β*t) ∧ ch t = ch (f.β*t) := by
  unfold β
  split
  · simp [trig,ch_eq,sh_eq,add_comm]
    ring
  · simp

theorem aperture_input (x : Vec K) : f.aperture (f.input x) = x := by
  have e : sqrt 27 ≠ (0:K) := (K.sqrt_pos.mpr (by norm_num)).ne'
  funext i; fin_cases i <;> simp [aperture,input,Rig.form,skew,mul_div_cancel₀ _ e]

theorem reel_time (b : Param K) (h : short (f.r.start (b.1 1))) (k : short b.2) :
    f.reel b = orbit f.r.p f.r.copy (f.aperture b.1, f.r.start (b.1 1) + f.β*b.2) := by
  obtain ⟨i,j,l,m⟩ := f.trig_sign b.2
  have s : short (f.β*b.2) := by rwa [short,abs_mul,f.abs_β,one_mul]
  dsimp only [reel,orbit]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [q,flip_date,mul_add]
    rw [show (if f.r.south then (-1:K) else 1) = f.β from rfl, double]
    dsimp only [predict,hoisted,orbit,Matrix.cons_val]
    ring
  · rw [smul_smul,i,j,pos,front,unit_add]
    rfl
  · rw [m, ←mul_assoc (sh _), l, v, radial_add _ _ _ h s]
    rfl

theorem exact_reel (b : Param K) (h : short (f.r.start (b.1 1))) (k : short (f.ideal b).2) :
    f.reel (f.ideal b) = orbit f.r.p f.r.copy b := by
  rw [f.reel_time (f.ideal b) h k]
  simp [ideal,stepWith,double,aperture_input,show f.input b.1 1 = b.1 1 from rfl]

end Mold
end

end Ext.Relay.Wall.Launcher
end

section
namespace ZoomCalc.Cloud.Fare.Tab
variable [Overcast] [ArcTheory]
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
variable {C : [Drop] → Type} [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
  [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]

variable {r : Fare} {x y : [Drop] → A} {f g : [Drop] → A → B} {j k : [Drop] → B → C}

theorem post (h : r.Tab x y f g) (a : r.Tab (f x) (g y) j k) :
    r.Tab x y (fun u => j (f u)) (fun u => k (g u)) :=
  a.comp h

theorem charge (h : r.Tab x y f g) (a : r.Bill (f x) (g y) j k) :
    r.Bill x y (fun u => j (f u)) (fun u => k (g u)) :=
  a.pullTab h

end ZoomCalc.Cloud.Fare.Tab
end

section
namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter
open AxK (srad sdir dr)

namespace Press
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Press f x)

local notation "R" => c.fare
include c

theorem beat : (R).Bill x x f.beat (fun _ => f.β) := by
  have i := ((Bill.fixed c.south_lim.good).mul c.gain_bill).div
    (c.a_bill.tab.charge c.pace_bill) (c.pace_lim.base c.freq_pos.ne')
  exact i.congr (.of_forall EventuallyEq.rfl)
    (.of_forall (.of_forall fun u => mul_div_cancel_right₀ _ (f.r.pace_pos _).ne'))

end Press

section
variable [Overcast]

structure Journey (f : FactoryLine) (b : Point) extends Press f (f.input b.1) where
  target : ℝ
  window : |target| ≤ 1.2
  time : b.2 ➝ᶜ target

end

namespace Journey
variable [Overcast] [GenericAPI.SizeTheory]
variable {f : FactoryLine} {b : Point} (c : Journey f b)

local notation "p" => f.r.p
local notation "R" => c.fare
local notation "x" => f.input (Prod.fst b)
include c

theorem id : (R).Tab b b (fun u => u) (fun u => u) := Tab.refl _

variable [ArcTheory]

theorem input : (R).Tab b b (fun u => f.input u.1) (fun u => f.input u.1) := by
  have i := c.id.fst
  have j : (R).Good f.skew := (c.sign_lim.mul c.ℓ_lim).good
  have k : (R).Good (A:=fun [_] => K) (sqrt 27)⁻¹ :=
    (sqrt27_lim.inv (by positivity)).good
  apply Tab.pi
  intro n
  fin_cases n
  · exact i.apply 0
  · exact i.apply 1
  · have h := ((i.apply 2).cmul k).add ((i.apply 0).cmul j)
    simp only [inv_mul_eq_div] at h
    exact h

variable [ElemTheory]

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem β_abs : |c.B| = 1 := by unfold Climate.B; split <;> simp

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem idealTime : (f.ideal b).2 ➝ᶜ c.B * c.target :=
  c.south_lim.mul ((c.time.sub c.start_lim).change (sub_zero _))

theorem beat_at : (R).Bill b b (fun u => f.beat (f.input u.1)) (fun _ => f.β) :=
  c.input.charge c.beat

theorem hoist : (R).Bill b b
    (fun u => f.r.start (u.1 1)) (fun u => f.r.start (u.1 1)) :=
  c.input.charge c.start_bill

theorem elapsed : (R).Bill b b (fun u => (f.steps u).2) (fun u => (f.ideal u).2) :=
  c.beat_at.mul ((c.id.snd.bill c.time.good).sub c.hoist)

theorem steps : (R).Tab b b f.steps f.ideal := c.input.prodMk c.elapsed.tab

theorem span : Span R x (f.steps b).2 (f.ideal b).2 :=
  ⟨c.elapsed.val, _, by simpa [abs_mul,c.β_abs] using c.window, c.idealTime⟩

theorem short : Fell (short (f.steps b).2) :=
  c.span.short.1.mono fun i => i.le

theorem idealOrbit :
    Fell ((fun u => f.reel (f.ideal u)) =ᶠ[nhdsZ b] orbit p f.r.copy) := by
  have i : f.r.start (b.1 1) ➝ᶜ 0 := c.start_lim
  have j : Fell (|f.r.start (b.1 1)| < 1.21) := by rlim [i]; norm_num
  filter_upwards [c.hoist.hol,j,c.elapsed.hol',c.span.short.2] with _ k l m n
  filter_upwards [k.contAtZ.tendsto.eventually (stable_interval (abs_lt.mp l)),
    m.contAtZ.tendsto.eventually (stable_interval (abs_lt.mp n))] with u a d
  exact f.exact_reel u (abs_lt.mpr a).le (abs_lt.mpr d).le

theorem tempo : Tempo R b b f.course (orbit p f.r.copy) :=
  ((c.motion c.span).retime (b:=f.steps) (c:=f.ideal) c.steps c.beat_at
    (.of_forall (.of_forall fun u => f.step_rate _ u))
    (.of_forall (.of_forall fun u => f.step_rate _ u))).congr
  (.of_forall EventuallyEq.rfl) c.idealOrbit

theorem speed : (R).Bill b b f.course.speed (orbitDot p f.r.copy) := by
  refine c.tempo.tick.congr (.of_forall EventuallyEq.rfl) ?_
  have i : Fell (|b.2| < 1.21) := by rlim [c.time]; exact lt_of_le_of_lt c.window (by norm_num)
  refine i.mono fun k => ?_
  filter_upwards [(HolAt.id («x»:=b)).snd.contAtZ.tendsto.eventually
    (stable_interval (abs_lt.mp k))] with u h
  obtain ⟨j,l⟩ := Launcher.short.expOk (abs_lt.mpr h).le
  exact (Wall.dif_orbit_time p f.r.copy u j l).difZ

end Journey

/-! ## Consequences at a parameter -/

section
variable [Zoom]

theorem point_ext {x y : Pt K} (d : x 0 = y 0) (s : ksp x = ksp y) : x = y := by
  funext i
  cases i using Fin.cases
  · exact d
  · exact congrFun s _

theorem dir_unit {q : Pt K} (h : 0 < srad q) : sdir q ⬝ᵥ sdir q = 1 := by
  have i : srad q ^ 2 = ksp q ⬝ᵥ ksp q := K.sq_sqrt (self_nonneg _)
  rw [sdir,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←i,sq,
    inv_mul_cancel_left₀ h.ne',inv_mul_cancel₀ h.ne']

namespace Mold

theorem cart_observe (f : Mold K) {q : Pt K} (h : 0 < srad q) (s : f.r.s ≠ 0) :
    flip f.r.south (cart f.r.s (f.observe q)) = q := by
  refine point_ext ?_ ?_
  · rw [flip_date]
    exact f.double _
  · rw [flip_space,cart,sp_cons,tail_smul]
    dsimp only [observe,Round.R]
    rw [tail_tail,mul_div_cancel₀ _ s,add_sub_cancel,sdir,smul_inv_smul₀ h.ne']

variable (f : Mold K)

def place := f.course.place f.r.s f.r.south
def label (b : Param K) := f.input b.1
def elapsed (b : Param K) := (f.steps b).2
def setOut (b : Param K) := f.prime (f.steps b)
def arrive (b : Param K) := endpoint f.g (f.setOut b)

structure Passport (b : Param K) : Prop where
  ground : f.Ground (f.label b)
  seed : Seed f.r.s f.g (f.phase (f.label b))
  length : short (f.elapsed b)
  frame : Round.Frame f.r.s f.g (f.arrive b)
  height : 0.2 ≤ f.β * (f.arrive b).1 3
  polar : polarRun f.g (f.phase (f.label b)) (f.elapsed b)
  range : ∃ C : ℝ, Fuel f.g (f.phase (f.label b)) (f.elapsed b) (K.real C) 1e-5

namespace Passport
variable {f} {b : Param K} (p : f.Passport b)
include p

theorem rad : 0 < srad (f.arrive b).1 := frame_rad p.frame

theorem at_place : f.place b = (f.arrive b).1 :=
  f.cart_observe p.rad p.ground.spin

theorem unit : (f.course b).2.1 ⬝ᵥ (f.course b).2.1 = 1 :=
  (tail_dot ..).trans (dir_unit p.rad)

theorem at_start (h : b.2 = f.r.start (b.1 1)) :
    f.course b = orbit f.r.p f.r.copy b := by
  have i : f.elapsed b = 0 := by simp [elapsed,steps,stepWith,h]
  have j : (f.arrive b).1 = f.q (f.label b) := by
    change (sail _ _ (f.elapsed b)).1 = _
    rw [i,sail_zero]
    rfl
  change f.observe (f.arrive b).1 = _
  rw [j,observe,f.dir_q _ p.ground.radius,tail_tail]
  have k : Round.R f.r.s (f.q (f.label b)) = _ := p.ground.rad
  rw [k,q,flip_date]
  dsimp only [predict,hoisted,orbit,pos,label,Matrix.cons_val]
  rw [f.aperture_input,h]
  exact Prod.ext (f.double _) rfl

theorem ride (h : f.Lit (f.r.encode b).1 (f.label b)) :
    f.guide.ride (f.r.encode b) = rescale (f.factor (f.label b)) (f.arrive b) := by
  obtain ⟨_,e⟩ := p.range
  have j : (f.r.encode b).2 = f.elapsed b / f.factor (f.label b) := by
    rw [elapsed,f.step_tick]
    exact (mul_div_cancel_left₀ _ p.ground.factor_ne).symm
  rw [Guide.ride,Guide.run,h.initial,j]
  exact e.scale _ p.ground.factor_ne

theorem match_place (h : f.Lit (f.r.encode b).1 (f.label b)) :
    f.guide.Z (f.r.encode b) = f.place b := by
  rw [Guide.Z,p.ride h,p.at_place]
  rfl

end Passport
end Mold
end

theorem Journey.passport [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
    {f : FactoryLine} {b : Point} (c : Journey f b) : Fell (f.Passport b) := by
  filter_upwards [c.ground,c.seed,c.short,c.read c.short,c.height,c.polar c.short,c.fuel c.short]
    with _ i j k l m d e
  exact ⟨i,j,k,l.frame,m _ k,d,c.C,e⟩

end Ext.Relay.Wall.Launcher
end

/-!
# Changing the nomination

Very small year-to-year and spectator changes of trajectories are
needed. Here we give the estimate in terms of the cost of changing
metric. We work in several tiers: we pay a specific power of `m`
to go through the trajectory comparison, and pay again to go from
physical radii to angular-scale state.
-/

section
namespace Ext.Relay.Wall.Launcher

open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter
open AxK (srad sdir dr)

def Mold.over [Zoom] (f : Mold K) (g : Background K) : Mold K := { f with g }

/-- Parameters irrelevant to the course itself may change too. -/
theorem Mold.course_over [Zoom] (f : Mold K) (g : Background K) (k w ν : K) :
    ({ f with g, r := { f.r with k, w, ν } } : Mold K).course = (f.over g).course := rfl

private theorem crank_over [Zoom] (f : Mold K) (g : Background K) :
    (f.over g).crank = fun x =>
      { f.crank x with m := (f.axes x)ᵀ * g (f.q x) * f.axes x } := rfl

/-! ## Through the crank -/

variable [Overcast]

abbrev Met := [Drop] → Background K

structure Duplex (r : Fare) (f : FactoryLine) (x : Labels) (g : Met)
    extends Press f x where
  grows : Grows fare r
  cost : HK
  cheap : r.Small cost
  nonneg : Fell (0 ≤ cost)
  other : Fell (Round.Profile toPress.m f.r.s toPress.E g)
  close : Fell (jetClose f.g g cost)

namespace Duplex
variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {r : Fare} {f : FactoryLine} {x : Labels} {g : Met} (c : Duplex r f x g)

local notation "h" => f.over g
include c

omit [ElemTheory] in
theorem metricPair : r.Bill (f.q x) (f.q x) f.g g := by
  have j := c.metric.left c.grows
  have d : Fell (HolAt g (f.q x)) := by
    filter_upwards [c.other,c.at_band] with _ i k
    obtain ⟨_,_,a⟩ := i.breathes
    exact ⟨_,a _ k⟩
  refine Tab.bill (Tab.make j.hol d ?_ ?_) j.val.left
  · apply c.cheap.bound
    filter_upwards [c.close,c.at_band] with _ i k
    exact i _ k 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  intro v p
  refine ⟨(j.dif (Good.of_unit p).pair).left, c.cheap.bound ?_⟩
  filter_upwards [c.close,c.at_band,p,j.hol,d] with _ i k a b m
  rw [← b.difZ_sub m]
  exact i _ k 1 (by decide) (fun _ => v)
    (size_le_iff.mpr ⟨zero_le_one,fun n => (abs_coord_le_size v n.2).trans a⟩)

theorem slot : r.Bill x x (fun u => f.g (f.q u)) (fun u => g (f.q u)) :=
  (c.q_tab.left c.grows).charge c.metricPair

theorem mesh : Ratchet r x (h).crank f.crank := by
  have k := c.axes_bill.left c.grows
  have j := c.turns.left c.grows
  simp only [crank_over]
  exact ⟨j.firm, (k.transpose.mat_mul c.slot.symm).mat_mul k, j.y,j.z,j.v,j.C⟩

theorem factor : r.Bill x x f.factor (h).factor :=
  (Bill.fixed c.south_lim.good).mul c.mesh.gain.symm

theorem beat : r.Bill x x f.beat (h).beat :=
  c.factor.div ((c.a_bill.tab.charge c.pace_bill).left c.grows)
    (c.pace_lim.base c.freq_pos.ne')

theorem phase : r.Tab x x f.phase (h).phase :=
  have i : r.Bill x x f.startVel (h).startVel :=
    (Bill.fixed c.south_lim.good).smul ((c.axes_bill.left c.grows).mulVec c.mesh.N.symm)
  (c.q_tab.left c.grows).prodMk (c.slot.mulVec i).neg.tab

theorem lead : r.Bill x x f.lead (h).lead :=
  (c.axes_bill.left c.grows).mulVec c.mesh.L.symm

end Duplex

end Ext.Relay.Wall.Launcher
end

section
namespace ZoomCalc.Cloud.Fare
variable [Overcast] [GenericAPI.SizeTheory] {r : Fare}

theorem Base.pow {x : HK} (k : r.Base x) (n : ℕ) : r.Base (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact CLim.one.base one_ne_zero
  | succ n ih => simpa only [pow_succ] using ih.mul k

/-- Moving up an error tier. One can divide the error by
a specified scalar (before doing so, one would typically
normalize the quantity). -/
structure Climb (r s : Fare) (a : HK) : Prop where
  grows : Grows r s
  relax : Looser r s
  divide {x : HK} : r.Small x → s.Small (x/a)

section
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]

/-- To divide a tab we already require one normalized bound. -/
theorem Tab.divide [ArcTheory] {r s : Fare} {a : HK}
    {f g : [Drop] → A → K} {x : [Drop] → A} (h : r.Tab x x f g)
    (cl : Climb r s a)
    (k : s.Tab x x (fun y => f y / a) (fun y => f y / a)) :
    s.Tab x x (fun y => f y / a) (fun y => g y / a) := by
  have m : Fell (HolAt (fun y => g y / a) x) := by
    simp only [div_eq_mul_inv]
    exact h.hol'.mono fun i => i.mul (.const _)
  refine Tab.make k.hol m ?_ ?_
  · simp only [←sub_div]
    exact cl.divide h.val
  intro v p
  refine ⟨(k.dif (Good.of_unit p).pair).left,
    (cl.divide (h.dif (Good.of_unit p).pair).sub_small).congr ?_⟩
  filter_upwards [h.hol,h.hol'] with _ i j
  simp only [div_eq_mul_inv]
  rw [i.difZ_mul (.const _),j.difZ_mul (.const _)]
  simp [sub_mul]

end

end ZoomCalc.Cloud.Fare
end

namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
open ZoomCalc.Cart Ext.Round Geod.Round Filter
open AxK (srad sdir dr)

variable [Overcast]

structure Dual (r : Fare) (f : FactoryLine) (b : Point) (g : Met)
    extends Duplex r f (f.label b) g where
  target : ℝ
  window : |target| ≤ 1.2
  time : b.2 ➝ᶜ target

namespace Dual
variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {r : Fare} {f : FactoryLine} {b : Point} {g : Met} (c : Dual r f b g)
include c
local notation "h" => f.over g

def journey : Journey f b := ⟨c.toPress,c.target,c.window,c.time⟩

theorem depart : r.Tab b b f.setOut (h).setOut :=
  have i := c.journey.input.left c.grows
  have q := (c.journey.id.snd.bill c.time.good).sub c.journey.hoist
  (i.post c.phase).prodMk ((i.charge c.toDuplex.beat).mul (q.left c.grows)).tab

def toll : HK := c.cost + size (f.setOut b - (h).setOut b)

theorem low : r.Small c.toll := c.cheap.add c.depart.val.sz

variable {u : Fare} (cl : Climb r u (c.m^2000))
include cl

theorem near :
    Fell (Halo (K.real c.C) c.m f.g (f.setOut b) ∧
      Round.Near (K.real c.C) c.m f.g g (f.setOut b) ((h).setOut b) c.toll ∧
      Halo (K.real c.C) c.m g ((h).setOut b)) := by
  have v : Fell (c.toll ≤ c.m ^ 2000) := by
    have k := (cl.divide c.low).tiny
    simp only [size_k] at k
    rgrow [k,c.profile.mono fun a => pow_pos a.m_pos 2000]
  filter_upwards [v,c.profile,c.other,c.close,c.nonneg,c.serve,c.seed,c.journey.short]
    with _ d i j k a l m q
  have s : size (f.setOut b - f.setOut b) ≤ c.m ^ 2000 := by
    rw [sub_self,size_zero]; exact pow_nonneg i.m_pos.le _
  have e : jetClose f.g g c.toll := fun _ y _ n _ w =>
    (k _ y _ n _ w).trans (le_add_of_nonneg_right (size_nonneg _))
  exact ⟨l.halo m q.four s, l.near j d e m q.four s (le_add_of_nonneg_left a)⟩

theorem endpoints : u.Tab (f.setOut b) ((h).setOut b) (record f.g) (record g) := by
  have i := c.near cl
  refine Tab.make (i.mono fun t => t.1.hol) (i.mono fun t => t.2.2.hol)
    (cl.relax (((Good.real c.C).mul_small c.low).bound (i.mono fun t => t.2.1.traj))) ?_
  intro v q
  have w := (Good.of_unit (R:=r) q).sz
  exact ⟨cl.grows (((Good.real c.C).mul w).bound (i.mono fun t => t.1.diff _)),
    (cl.divide (c.low.mul_good w)).bound
      (i.mono fun t => t.2.1.diff _)⟩

theorem arrive : u.Tab b b f.arrive (h).arrive :=
  ((c.depart.relax cl.grows cl.relax).post (c.endpoints cl)).fst

end Dual

omit [Overcast] in
theorem bounded_coord [Zoom] {y : Pt K} (i : Fin 3) :
    |ksp y i| ≤ srad y := by
  apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
  rw [sq_abs,K.sq_sqrt (self_nonneg _),sq]
  exact Finset.single_le_sum (f:=fun j => ksp y j * ksp y j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ _)

variable [GenericAPI.SizeTheory]

theorem spatial_good {r : Fare} {y : [Drop] → Pt K} (k : r.Good (srad y)) :
    r.Good (ksp y) :=
  .pi fun i => k.bound (.of_forall (by intro; rw [size_k]; exact bounded_coord i))

namespace Dual
variable [ArcTheory] [ElemTheory]
variable {r : Fare} {f : FactoryLine} {b : Point} {g : Met} (c : Dual r f b g)
include c
local notation "h" => f.over g

theorem course_tab {u v : Fare} (cl : Climb r u (c.m^2000)) (step : Climb u v f.r.s) :
    v.Tab b b f.course (h).course := by
  have p : Fell (1 ≤ srad (f.arrive b).1 ∧ srad (f.arrive b).1 ≤ 4) :=
    c.journey.passport.mono fun j => by
      obtain ⟨u,v⟩ := abs_le.mp j.frame.band
      constructor
      · linear_combination u
      · linear_combination v
  have l : u.Base (srad (f.arrive b).1) := .of_bound (by rgrow [p])
  have i := (c.arrive cl).fst
  have k : u.Bill b b (fun u => ksp ((h).arrive u).1) (fun u => ksp (f.arrive u).1) :=
    Bill.symm (Tab.bill (.pi fun j => i.apply j.succ) (spatial_good (.of_bound (by rgrow [p]))))
  have e : u.Base (ksp (f.arrive b).1 ⬝ᵥ ksp (f.arrive b).1) := by
    have v [Drop] (y : Pt K) : srad y ^ 2 = ksp y ⬝ᵥ ksp y := K.sq_sqrt (self_nonneg _)
    simpa only [v] using l.pow 2
  have m := (k.dotProduct k).sqrt e (.of_forall (self_nonneg _))
  have n := ((m.inv l).smul k).flip_tail f.r.south
  have k' : v.Tab b b f.course f.course := c.journey.tempo.tab.left
    fun e => step.grows (cl.grows (c.grows e))
  have j := (m.sub (Bill.num 3)).symm.tab.divide step k'.snd.snd
  exact (((i.apply 0).cmul c.south_lim.good).relax step.grows step.relax).prodMk
    ((n.symm.tab.relax step.grows step.relax).prodMk j)

end Dual

end Ext.Relay.Wall.Launcher

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
