module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseCloudFare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Crank

/-!
# Calculating through the crank

First-order asymptotic calculus, additional tools including for fields
such as dates (possibly huge values over unbounded spans). Preservation
of first-order proximity by the launch formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! Cache some of the more expensive instances used in applying
these estimates repeatedly. Scoped; just abbreviations. -/

section
namespace Ext.Relay.Wall.Launcher
open ZoomCalc Geod DSL

namespace Grease
variable [Zoom]

@[reducible] scoped instance : AddCommGroup (Param K) := inferInstance
@[reducible] scoped instance : Module K (Param K) := inferInstance
@[reducible] scoped instance : Prices (Param K) := inferInstance
@[reducible] scoped instance : Arcs (Param K) := inferInstance
@[reducible] scoped instance : Cart (Param K) := inferInstance

@[reducible] scoped instance : AddCommGroup (Vec K) := inferInstance
@[reducible] scoped instance : Module K (Vec K) := inferInstance
@[reducible] scoped instance : Prices (Vec K) := inferInstance
@[reducible] scoped instance : Arcs (Vec K) := inferInstance
@[reducible] scoped instance : Cart (Vec K) := inferInstance

@[reducible] scoped instance : AddCommGroup (Pt K) := inferInstance
@[reducible] scoped instance : Module K (Pt K) := inferInstance
@[reducible] scoped instance : Prices (Pt K) := inferInstance
@[reducible] scoped instance : Arcs (Pt K) := inferInstance
@[reducible] scoped instance : Cart (Pt K) := inferInstance

@[reducible] scoped instance : AddCommGroup (Phase K) := inferInstance
@[reducible] scoped instance : Module K (Phase K) := inferInstance
@[reducible] scoped instance : Prices (Phase K) := inferInstance
@[reducible] scoped instance : Arcs (Phase K) := inferInstance
@[reducible] scoped instance : Cart (Phase K) := inferInstance

@[reducible] scoped instance : AddCommGroup Data := inferInstance
@[reducible] scoped instance : Module K Data := inferInstance
@[reducible] scoped instance : Prices Data := inferInstance
@[reducible] scoped instance : Arcs Data := inferInstance
@[reducible] scoped instance : Cart Data := inferInstance

@[reducible] scoped instance : AddCommGroup (State K) := inferInstance
@[reducible] scoped instance : Module K (State K) := inferInstance
@[reducible] scoped instance : Prices (State K) := inferInstance
@[reducible] scoped instance : Arcs (State K) := inferInstance
@[reducible] scoped instance : Cart (State K) := inferInstance

@[reducible] scoped instance : AddCommGroup (Mat4 K) := inferInstance
@[reducible] scoped instance : Module K (Mat4 K) := inferInstance
@[reducible] scoped instance : Prices (Mat4 K) := inferInstance
@[reducible] scoped instance : Arcs (Mat4 K) := inferInstance
@[reducible] scoped instance : Cart (Mat4 K) := inferInstance

end Grease

end Ext.Relay.Wall.Launcher
end

open scoped Ext.Relay.Wall.Launcher.Grease

open scoped ZoomCalc.Cloud.RGrow

/-! ## Accounting for unbounded offsets -/

namespace ZoomCalc.Cloud.Fare
open Cart

variable [Overcast]
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
variable {C : [Drop] → Type} [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
  [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]

variable {R S : Fare} {x y x' : [Drop] → A} {f g f' g' : [Drop] → A → B}

structure Tab (R : Fare) (x y : [Drop] → A) (f g : [Drop] → A → B) : Prop where
  hol : Fell (HolAt f x)
  hol' : Fell (HolAt g y)
  val : R.Small (f x - g y)
  dif {u v : [Drop] → A} : R.Pair u v → R.Pair (difZ f x u) (difZ g y v)

theorem Bill.tab (h : R.Bill x y f g) : R.Tab x y f g :=
  ⟨h.hol,h.hol',h.val.sub_small,h.dif⟩

theorem Tab.bill (h : R.Tab x y f g) (k : R.Good (f x)) : R.Bill x y f g :=
  ⟨h.hol,h.hol',⟨k,h.val⟩,h.dif⟩

theorem Bill.pullTab {j k : [Drop] → B → C} [ArcTheory]
    (h : R.Bill (f x) (g y) j k) (l : R.Tab x y f g) :
    R.Bill x y (fun u => j (f u)) (fun u => k (g u)) :=
  h.pull l.hol l.hol' l.dif

namespace Tab

theorem comp {j k : [Drop] → B → C} [ArcTheory]
    (h : R.Tab (f x) (g y) j k) (l : R.Tab x y f g) :
    R.Tab x y (fun u => j (f u)) (fun u => k (g u)) where
  hol := (h.hol.and l.hol).mono fun p => p.1.comp p.2
  hol' := (h.hol'.and l.hol').mono fun p => p.1.comp p.2
  val := h.val
  dif d := (h.dif (l.dif d)).congr
    ((h.hol.and l.hol).mono fun p => (p.1.difZ_comp p.2 _).symm)
    ((h.hol'.and l.hol').mono fun p => (p.1.difZ_comp p.2 _).symm)

theorem id (h : R.Small (x-y)) : R.Tab x y (fun u => u) (fun u => u) where
  hol := .of_forall .id
  hol' := .of_forall .id
  val := h
  dif k := by simpa only [difZ_id] using k

open Filter

theorem congr (h : R.Tab x y f g) (l : Fell (f =ᶠ[nhdsZ x] f')) (r : Fell (g =ᶠ[nhdsZ y] g')) :
    R.Tab x y f' g' where
  hol := (h.hol.and l).mono fun p => p.1.congr p.2
  hol' := (h.hol'.and r).mono fun p => p.1.congr p.2
  val := h.val.congr <| (l.and r).mono fun p => congrArg₂ (· - ·)
    (mem_nhdsZ.mp p.1).mem (mem_nhdsZ.mp p.2).mem
  dif k := (h.dif k).congr (l.mono fun p => difZ_congr p _) (r.mono fun p => difZ_congr p _)

variable [GenericAPI.SizeTheory]

theorem symm (h : R.Tab x y f g) : R.Tab y x g f :=
  ⟨h.hol',h.hol,by simpa only [neg_sub] using h.val.neg,fun k => (h.dif k.symm).symm⟩

theorem trans (h : R.Tab x y f g) (k : R.Tab y x' g f') : R.Tab x x' f f' where
  hol := h.hol
  hol' := k.hol'
  val := by simpa only [sub_add_sub_cancel] using h.val.add k.val
  dif d := (h.dif d).trans (k.dif d.right.pair)

theorem refl (x : [Drop] → A) : R.Tab x x (fun u => u) (fun u => u) :=
  id (by simp only [sub_self]; exact .zero)

variable [ArcTheory]

theorem neg (h : R.Tab x y f g) :
    R.Tab x y (fun u => -f u) (fun u => -g u) where
  hol := h.hol.mono fun p => p.neg
  hol' := h.hol'.mono fun p => p.neg
  val := (h.val.neg).congr (.of_forall (by intro; abel))
  dif d := (h.dif d).neg.congr
    (h.hol.mono fun p => (p.difZ_neg _).symm)
    (h.hol'.mono fun p => (p.difZ_neg _).symm)

theorem add (h : R.Tab x y f g) (k : R.Tab x y f' g') :
    R.Tab x y (fun u => f u + f' u) (fun u => g u + g' u) where
  hol := (h.hol.and k.hol).mono fun p => p.1.add p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.add p.2
  val := (h.val.add k.val).congr (.of_forall (by intro; abel))
  dif d := ((h.dif d).add (k.dif d)).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_add p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_add p.2 _).symm)

theorem sub (h : R.Tab x y f g) (k : R.Tab x y f' g') :
    R.Tab x y (fun u => f u - f' u) (fun u => g u - g' u) where
  hol := (h.hol.and k.hol).mono fun p => p.1.sub p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.sub p.2
  val := (h.val.sub k.val).congr (.of_forall (by intro; abel))
  dif d := ((h.dif d).sub (k.dif d)).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_sub p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_sub p.2 _).symm)

theorem prodMk {f' g' : [Drop] → A → C}
    (h : R.Tab x y f g) (k : R.Tab x y f' g') :
    R.Tab x y (fun u => (f u, f' u)) (fun u => (g u, g' u)) where
  hol := (h.hol.and k.hol).mono fun p => p.1.pair p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.pair p.2
  val := h.val.prodMk k.val
  dif d := ((h.dif d).prodMk (k.dif d)).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_pair p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_pair p.2 _).symm)

theorem fst {f g : [Drop] → A → B × C} (h : R.Tab x y f g) :
    R.Tab x y (fun u => (f u).1) (fun u => (g u).1) where
  hol := h.hol.mono fun p => p.fst
  hol' := h.hol'.mono fun p => p.fst
  val := h.val.fst
  dif d := (h.dif d).fst.congr
    (h.hol.mono fun p => (p.difZ_fst _).symm)
    (h.hol'.mono fun p => (p.difZ_fst _).symm)

theorem snd {f g : [Drop] → A → B × C} (h : R.Tab x y f g) :
    R.Tab x y (fun u => (f u).2) (fun u => (g u).2) where
  hol := h.hol.mono fun p => p.snd
  hol' := h.hol'.mono fun p => p.snd
  val := h.val.snd
  dif d := (h.dif d).snd.congr
    (h.hol.mono fun p => (p.difZ_snd _).symm)
    (h.hol'.mono fun p => (p.difZ_snd _).symm)

variable {ι : Type} [Finite ι] {F G : [Drop] → A → ι → B}

theorem apply (h : R.Tab x y F G) (i : ι) :
    R.Tab x y (fun u => F u i) (fun u => G u i) where
  hol := h.hol.mono fun p => p.apply i
  hol' := h.hol'.mono fun p => p.apply i
  val := h.val.apply i
  dif d := ((h.dif d).apply i).congr
    (h.hol.mono fun p => (p.difZ_apply i _).symm)
    (h.hol'.mono fun p => (p.difZ_apply i _).symm)

theorem pi (h : ∀ i, R.Tab x y (fun u => F u i) (fun u => G u i)) :
    R.Tab x y F G := by
  have hol {F : [Drop] → A → ι → B} {x : [Drop] → A}
      (g : ∀ i, Fell (HolAt (fun u => F u i) x)) : Fell (HolAt F x) := by
    have w : Fell (∀ i, HolAt (fun u => F u i) x) := eventually_all.mpr g
    exact w.mono holAt_pi_iff.mpr
  have l := hol (fun i => (h i).hol)
  have r := hol (fun i => (h i).hol')
  refine ⟨l,r,.pi (fun i => (h i).val),?_⟩
  intro u v d
  exact .pi fun i => ((h i).dif d).congr (l.mono fun p => p.difZ_apply i _)
    (r.mono fun p => p.difZ_apply i _)

variable {a : HK} {s t : [Drop] → A → K}

theorem cmul (h : R.Tab x y s t) (k : R.Good a) :
    R.Tab x y (fun u => a * s u) (fun u => a * t u) where
  hol := h.hol.mono fun p => (HolAt.const _).mul p
  hol' := h.hol'.mono fun p => (HolAt.const _).mul p
  val := by simpa only [mul_sub] using k.mul_small h.val
  dif d := (k.pair.mul (h.dif d)).congr
    (h.hol.mono fun p => by rw [(HolAt.const _).difZ_mul p, difZ_const,zero_mul,zero_add])
    (h.hol'.mono fun p => by rw [(HolAt.const _).difZ_mul p, difZ_const,zero_mul,zero_add])

variable [ElemTheory]

theorem sin (h : R.Tab x y s t) :
    R.Bill x y (fun u => K.sin (s u)) (fun u => K.sin (t u)) :=
  (Bill.sin_map h.val).pullTab h

theorem cos (h : R.Tab x y s t) :
    R.Bill x y (fun u => K.cos (s u)) (fun u => K.cos (t u)) :=
  (Bill.cos_map h.val).pullTab h

end Tab

/-! ## Changing precision -/

variable [GenericAPI.SizeTheory]

theorem factor (x : [Drop] → A) :
    ∃ n : [Drop] → A, Fell (size n ≤ 1) ∧ Fell (size x • n = x) := by
  refine ⟨(size x)⁻¹ • x, .of_forall ?_, .of_forall ?_⟩
  · intro
    rw [size_smul,abs_inv,abs_of_nonneg (size_nonneg x)]
    by_cases e : size x = 0
    · simp [e]
    · rw [inv_mul_cancel₀ e]
  · intro
    by_cases e : size x = 0
    · simp [size_eq_zero.mp e]
    · exact smul_inv_smul₀ e x

theorem Good.of_unit (h : Fell (size x ≤ 1)) : R.Good x :=
  FareCut.fits_size.mp (Good.of_bound (.of_le (h.mono fun p => by rwa [abs_one,abs_of_nonneg
    (size_nonneg _)])))

variable [ArcTheory]

theorem Tab.make (a : Fell (HolAt f x)) (b : Fell (HolAt g y)) (c : R.Small (f x - g y))
    (d : ∀ {v : [Drop] → A}, Fell (size v ≤ 1) → R.Pair (difZ f x v) (difZ g y v)) :
    R.Tab x y f g := by
  refine ⟨a,b,c,fun {u v} h => ?_⟩
  have w : R.Pair (difZ f x v) (difZ g y v) := by
    obtain ⟨n,l,e⟩ := factor v
    exact ((Good.pair h.right.sz).smul (d l)).congr
      ((a.and e).mono fun p => by rw [← p.1.difZ_dir_smul,p.2])
      ((b.and e).mono fun p => by rw [← p.1.difZ_dir_smul,p.2])
  obtain ⟨n,l,e⟩ := factor (u-v)
  have t : R.Small (difZ f x v - difZ f x u) :=
    (Small.smul_good h.sub_small.sz (d l).left).neg.congr ((a.and e).mono fun p => by
      rw [← p.1.difZ_dir_smul,p.2,p.1.difZ_dir_sub,neg_sub])
  exact (Pair.symm ⟨w.left,t⟩).trans w

theorem Tab.make_self (a : Fell (HolAt f x))
    (d : ∀ {v : [Drop] → A}, Fell (size v ≤ 1) → R.Good (difZ f x v)) :
    R.Tab x x f f :=
  make a a (by simp only [sub_self]; exact .zero) (fun h => (d h).pair)

def Grows (R S : Fare) := ∀ {x : HK}, R.ring.raw x → S.ring.raw x
def Looser (R S : Fare) := ∀ {x : HK}, R.ideal.raw x → S.ideal.raw x

theorem Tab.left (h : R.Tab x y f g) (k : Grows R S) : S.Tab x x f f :=
  make_self h.hol fun v => k (h.dif (Good.of_unit v).pair).left

theorem Bill.left (h : R.Bill x y f g) (k : Grows R S) : S.Bill x x f f :=
  (h.tab.left k).bill (k h.val.left)

theorem Tab.relax (h : R.Tab x y f g) (k : Grows R S) (j : Looser R S) :
    S.Tab x y f g :=
  make h.hol h.hol' (j h.val) fun v =>
    let w := h.dif (Good.of_unit v).pair
    ⟨k w.left, j w.sub_small⟩

theorem Bill.relax (h : R.Bill x y f g) (k : Grows R S) (j : Looser R S) :
    S.Bill x y f g :=
  (h.tab.relax k j).bill (k h.val.left)

end ZoomCalc.Cloud.Fare

namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod
open scoped Matrix

/-! ## Comparing cranks -/

section
variable [Overcast] {R S : Fare}

/-- Denominators. -/
structure Firm (R : Fare) (b : [Drop] → Crank K) : Prop where
  pivot : R.Base b.pivot
  gap : R.Base b.disc
  pos : Fell (0 < b.disc)
  top : R.Base b.top
  bottom : R.Base b.bottom
  C : R.Base b.C
  square : R.Base b.square

theorem Firm.good {b : [Drop] → Crank K} (h : Firm R b) (m : Fell b.m.IsSymm) : Fell b.Good := by
  filter_upwards [m,h.pivot.ne,h.pos,h.top.ne,h.bottom.ne,h.C.ne,h.square.ne] with _ u v w l p q r
  exact ⟨u,v,w,l,p,q,r⟩

theorem Firm.relax {b : [Drop] → Crank K} (h : Firm R b) (k : Grows R S) : Firm S b :=
  have t {x : HK} (j : R.Base x) : S.Base x := ⟨j.ne,k j.inv⟩
  ⟨t h.pivot,t h.gap,h.pos,t h.top,t h.bottom,t h.C,t h.square⟩

abbrev Panel := [Drop] → Vec K → Crank K

structure Ratchet (R : Fare) (x : [Drop] → Vec K) (a b : Panel) : Prop where
  firm : Firm R (b x)
  m : R.Bill x x (fun u => (a u).m) (fun u => (b u).m)
  y : R.Bill x x (fun u => (a u).y) (fun u => (b u).y)
  z : R.Bill x x (fun u => (a u).z) (fun u => (b u).z)
  v : R.Bill x x (fun u => (a u).v) (fun u => (b u).v)
  C : R.Bill x x (fun u => (a u).C) (fun u => (b u).C)

namespace Ratchet
variable [GenericAPI.SizeTheory] [ArcTheory] {x : [Drop] → Vec K}

theorem constS : R.Bill x x (fun _ => (Crank.S : Pt K)) (fun _ => (Crank.S : Pt K)) := by
  apply Bill.pi
  intro i; fin_cases i <;> first | exact .one | exact .zero

theorem constT : R.Bill x x (fun _ => (Crank.T : Pt K)) (fun _ => (Crank.T : Pt K)) := by
  apply Bill.pi
  intro i; fin_cases i <;> first | exact .one | exact .zero

theorem constF : R.Bill x x (fun _ => (Crank.F : Pt K)) (fun _ => (Crank.F : Pt K)) := by
  apply Bill.pi
  intro i; fin_cases i <;> first | exact .one | exact .zero

variable {a b : Panel} (h : Ratchet R x a b)
include h

theorem aim : R.Bill x x (fun u => (a u).aim) (fun u => (b u).aim) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact .one
  · exact h.v
  · exact .zero
  · exact .one

theorem pivot : R.Bill x x (fun u => (a u).pivot) (fun u => (b u).pivot) :=
  constS.dotProduct (h.m.mulVec h.z)

theorem clear {v w : [Drop] → Vec K → Pt K} (d : R.Bill x x v w) :
    R.Bill x x (fun u => (a u).clear (v u)) (fun u => (b u).clear (w u)) :=
  d.sub (((d.dotProduct (h.m.mulVec h.z)).div h.pivot h.firm.pivot).smul constS)

theorem i : R.Bill x x (fun u => (a u).i) (fun u => (b u).i) :=
  h.clear h.aim

theorem j : R.Bill x x (fun u => (a u).j) (fun u => (b u).j) :=
  h.clear constF

theorem ii : R.Bill x x (fun u => (a u).ii) (fun u => (b u).ii) :=
  h.i.dotProduct (h.m.mulVec h.i)

theorem ij : R.Bill x x (fun u => (a u).ij) (fun u => (b u).ij) :=
  h.i.dotProduct (h.m.mulVec h.j)

theorem jj : R.Bill x x (fun u => (a u).jj) (fun u => (b u).jj) :=
  h.j.dotProduct (h.m.mulVec h.j)

theorem disc : R.Bill x x (fun u => (a u).disc) (fun u => (b u).disc) :=
  (h.ij.pow 2).sub (h.ii.mul h.jj)

theorem square : R.Bill x x (fun u => (a u).square) (fun u => (b u).square) :=
  h.z.dotProduct (h.m.mulVec h.z)

variable [ElemTheory]

theorem top : R.Bill x x (fun u => (a u).top) (fun u => (b u).top) :=
  h.ij.add (h.disc.sqrt h.firm.gap (h.firm.pos.mono fun e => e.le))

theorem N : R.Bill x x (fun u => (a u).N) (fun u => (b u).N) :=
  h.i.sub ((h.ii.div h.top h.firm.top).smul h.j)

theorem bottom : R.Bill x x (fun u => (a u).bottom) (fun u => (b u).bottom) :=
  (h.N.dotProduct (h.m.mulVec h.y)).neg

theorem gain : R.Bill x x (fun u => (a u).gain) (fun u => (b u).gain) :=
  h.C.div h.bottom h.firm.bottom

theorem L : R.Bill x x (fun u => (a u).L) (fun u => (b u).L) :=
  h.gain.smul h.N

theorem χ : R.Bill x x (fun u => (a u).χ) (fun u => (b u).χ) :=
  (h.L.dotProduct (h.m.mulVec constT)).neg

theorem al : R.Bill x x (fun u => (a u).al) (fun u => (b u).al) :=
  (h.χ.div h.C h.firm.C).neg

theorem offset : R.Bill x x (fun u => (a u).offset) (fun u => (b u).offset) :=
  ((h.z.dotProduct (h.m.mulVec ((h.al.smul h.y).add constT))).div h.square h.firm.square).neg

theorem step : R.Bill x x (fun u => (a u).step) (fun u => (b u).step) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact h.al
  · exact h.offset
  · exact .one

theorem firm_left : Firm R (a x) where
  pivot := h.pivot.val.base h.firm.pivot
  gap := h.disc.val.base h.firm.gap
  pos := h.disc.val.pos h.firm.gap (h.firm.pos.mono fun e => e.le)
  top := h.top.val.base h.firm.top
  bottom := h.bottom.val.base h.firm.bottom
  C := h.C.val.base h.firm.C
  square := h.square.val.base h.firm.square

theorem left (k : Grows R S) : Ratchet S x a a :=
  ⟨h.firm_left.relax k,h.m.left k,h.y.left k,h.z.left k,h.v.left k,h.C.left k⟩

end Ratchet
end

/-! ## Reference algebra -/

def diagonal {A : Type} [Field A] : Mat4 A :=
  Matrix.diagonal ![-9,3,9,9]

open DSL Ops
local notation "bil" => Geod.bil

namespace Mold
variable [Zoom] (f : Mold K) (x : Vec K)

def refCrank : Crank K :=
  { f.crank x with m := diagonal, v := 0 }

def width (a : K) := sin a - f.r.ℓ

def trill (a : K) := f.r.p / f.width a

local notation "b" => f.refCrank x

theorem dia (v w : Pt K) :
    bil diagonal v w = 9*(-v 0*w 0 + v 2*w 2 + v 3*w 3) + 3*v 1*w 1 := by
  simp [Geod.bil,diagonal, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  ring

theorem ref_pivot : (b).pivot = 9 * cos (f.r.start (x 1)) := by
  simp [Crank.pivot,refCrank,crank,dia,z,Crank.S]

theorem ref_i : (b).i = ![1,0,0,1] := by
  simp [Crank.i,Crank.clear,refCrank,crank,dia,z,Crank.aim]

theorem ref_ii : (b).ii = 0 := by
  rw [Crank.ii,ref_i]
  simp [refCrank,dia]

theorem ref_ij : (b).ij = 9 := by
  rw [Crank.ij,ref_i,Crank.j,Crank.clear,bil_sub',bil_smul']
  simp [refCrank,dia,Crank.S,Crank.F]

theorem ref_disc : (b).disc = 81 := by norm_num [Crank.disc,ref_ii,ref_ij]

theorem ref_top : (b).top = 18 := by
  rw [Crank.top,ref_ij,ref_disc,show (81:K)=9^2 by norm_num]
  change 9 + K.sqrt _ = _
  rw [K.sqrt_sq (by norm_num)]
  norm_num

theorem ref_N : (b).N = ![1,0,0,1] := by simp [Crank.N,ref_i,ref_ii]

theorem ref_bottom : (b).bottom = (9 * f.r.copy.sign) * f.width (x 1) := by
  rw [Crank.bottom,ref_N]
  simp [refCrank,crank,dia,width,y,skew]
  ring

theorem ref_gain : (b).gain = f.trill (x 1)/9 := by
  rw [Crank.gain,ref_bottom,mul_comm 9,mul_assoc]
  change (_ * _) / _ = _
  rw [mul_div_mul_left _ _ f.r.copy.sign_ne,mul_comm 9,trill,div_div]

theorem ref_χ : (b).χ = f.trill (x 1) := by
  rw [Crank.χ,Crank.L,ref_gain,ref_N,bil_smul]
  simp [refCrank,dia,Crank.T]

theorem ref_square : (b).square = 9 * cos (f.r.start (x 1))^2 +
    3 * (f.r.s * f.radialSlope (x 1))^2 := by
  simp [Crank.square,refCrank,crank,dia,z]
  ring

theorem trill_rate [ElemTheory] (v : Vec K) (e : f.width (x 1) ≠ 0) :
    difZ (fun u => f.trill (u 1)) x v = -(f.r.p * (cos (x 1)*v 1)) / f.width (x 1)^2 := by
  have d : HasDifZ (fun u => f.width (u 1)) x v (K.cos (x 1)*v 1 - 0) :=
    let t := ((HasDifZ.id (x:=x) (v:=v)).apply 1).sin.sub (.const f.r.ℓ)
    t
  have j := ((HasDifZ.const f.r.p).div d e).difZ
  simp only [zero_mul, sub_zero, zero_sub] at j
  exact j

end Mold

/-! ## Control of two rise derivatives

To bound the first two derivatives of a rise in K it is enough to
bound first and second differences over ℝ.
-/

namespace Rise
open Set Filter
open scoped ContDiff Topology

local notation "F" => Real.smoothTransition

theorem bounds : ∃ C : ℝ, 0 ≤ C ∧
    (∀ x y, |F x - F y| ≤ C*|x-y|) ∧
    ∀ x y t, |(F (x+t)-F x)-(F (y+t)-F y)| ≤ (C*|x-y|)*|t| := by
  have h : ContDiff ℝ ∞ F := Real.smoothTransition.contDiff
  have h' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp h).2
  obtain ⟨C,k⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.bddAbove_image
    ((h'.continuous.abs.max (h'.continuous_deriv (by simp)).abs).continuousOn)
  have nn : 0 ≤ C := (le_trans (abs_nonneg _) (le_max_left ..)).trans
    (k ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩)
  have b x : |deriv F x| ≤ C ∧ |deriv (deriv F) x| ≤ C := by
    by_cases e : x ∈ Icc (0:ℝ) 1
    · exact max_le_iff.mp (k ⟨x,e,rfl⟩)
    obtain ⟨a,d⟩ : ∃ a, F =ᶠ[𝓝 x] fun _ => a := by
      rcases lt_or_ge x 0 with j|j
      · exact ⟨0,(gt_mem_nhds j).mono fun _ i => Real.smoothTransition.zero_of_nonpos i.le⟩
      have l : 1 < x := not_le.mp fun t => e ⟨j,t⟩
      exact ⟨1,(lt_mem_nhds l).mono fun _ i => Real.smoothTransition.one_of_one_le i.le⟩
    rw [d.deriv_eq,d.deriv.deriv_eq]
    simp [nn]
  have cv := convex_univ (𝕜:=ℝ) (E:=ℝ)
  have df := h.differentiable (by simp)
  refine ⟨C,nn,fun x y => cv.norm_image_sub_le_of_norm_deriv_le (fun z _ => df z)
    (fun z _ => (b z).1) (mem_univ y) (mem_univ x),?_⟩
  intro x y t
  have z (v : ℝ) : HasDerivAt (fun u => F (x+u)-F (y+u))
      (deriv F (x+v)-deriv F (y+v)) v :=
    ((df _).hasDerivAt.comp_const_add x).sub ((df _).hasDerivAt.comp_const_add y)
  have g := cv.norm_image_sub_le_of_norm_deriv_le (fun v _ => (z v).differentiableAt)
    (C:=C*|x-y|) ?_ (mem_univ 0) (mem_univ t)
  · rw [sub_sub_sub_comm]
    simpa using g
  · intro v _
    rw [(z v).deriv]
    simpa using cv.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => h'.differentiable (by simp) u) (fun u _ => (b u).2)
      (mem_univ (y+v)) (mem_univ (x+v))

section
variable [Zoom]

theorem bound {f : K → K} {x d c : K} (h : HasDifZ f x 1 d)
    (k : ∀ t, |f (x+t)-f x| ≤ c*|t|) : |d| ≤ c := by
  by_contra! bad
  refine (sub_pos.mpr bad).ne' (zero_of_price fun p => ?_)
  have k' (t : K) (ne : t ≠ 0) : |t⁻¹*(f (x+t)-f x)| ≤ c := by
    rw [abs_mul, abs_inv,inv_mul_le_iff₀ (abs_pos.mpr ne),mul_comm]; exact k t
  have u : ∀ᶠ t in puncturedZ (0:K), t ≠ 0 := mem_inf_of_right (by simp)
  obtain ⟨t,ne,e⟩ := (u.and (h.limZ p)).exists
  simp only [smul_eq_mul, mul_one] at e
  apply e.of_abs_le
  rw [abs_of_pos (sub_pos.mpr bad), abs_sub_comm]
  exact (sub_le_sub_left (k' t ne) _).trans (abs_sub_abs_le_abs_sub ..)

def dw (x : K) := difZ K.smoothTransition x 1
def cap : ℝ := bounds.choose

theorem cap_lip (x y : K) : |x.smoothTransition - y.smoothTransition| ≤ K.real cap * |x-y| :=
  ((Reads.rep x).smoothTransition.sub (Reads.rep y).smoothTransition).abs.le
    ((Reads.real cap).mul ((Reads.rep x).sub (Reads.rep y)).abs)
    (.of_forall <| bounds.choose_spec.2.1 ..)

theorem lip_deriv {f : K → K} {c : K} (lip : ∀ x y, |f x - f y| ≤ c*|x-y|)
    {x d : K} (h : HasDifZ f x 1 d) : |d| ≤ c :=
  bound h fun t => by simpa using lip (x+t) x

variable [ElemTheory]

theorem hol (x : K) : HolAt K.smoothTransition x := ⟨_,hol_smoothTransition _⟩

variable [ArcTheory]

theorem dw_le (x : K) : |dw x| ≤ K.real cap :=
  lip_deriv cap_lip ((hol x).hasDifZ _)

theorem translate (x : K) :
    HasDifZ (fun u => K.smoothTransition (x+u)) 0 1 (dw x) := by
  have d : HasDifZ (fun u : K => x+u) 0 1 1 := ((HasDifZ.const x).add .id).congr_value (zero_add _)
  exact ((hol _).hasDifZ_comp d).congr_value (by rw [add_zero]; rfl)

theorem dw_lip (x y : K) : |dw x - dw y| ≤ K.real cap * |x-y| := by
  apply bound ((translate x).sub (translate y))
  intro t
  rw [zero_add,add_zero,add_zero,sub_sub_sub_comm]
  have i := Reads.rep x
  have j := Reads.rep y
  have k := Reads.rep t
  exact (((i.add k).smoothTransition.sub i.smoothTransition).sub
    ((j.add k).smoothTransition.sub j.smoothTransition)).abs.le
    (((Reads.real cap).mul (i.sub j).abs).mul k.abs)
    (.of_forall <| bounds.choose_spec.2.2 ..)

theorem hol_dw (x : K) : HolAt dw x := (hol x).holAt_difZ_const _

theorem dd_le (x : K) : |difZ dw x 1| ≤ K.real cap :=
  lip_deriv dw_lip ((hol_dw x).hasDifZ _)
end
end Rise
end Ext.Relay.Wall.Launcher

/-! ## More bill rules -/

namespace ZoomCalc.Cloud

variable [Overcast] {R : Fare}

theorem cap_bound {x : HK} {c : ℝ} (h : Fell (|x| ≤ K.real c)) : x ≲ᶜ 1 :=
  (CBound.of_le (h.mono fun i => i.trans (le_abs_self _))).trans (CLim.real _).bound

open Ext.Relay.Wall

variable {a b : HK} {L : ℝ}

/-- First-order linearization on an arbitrary small scale. -/
theorem tangent_unit {v : HK} {f : ℝ → ℝ} (h : a ➝ᶜ 0) (l : Fell (b ≠ 0))
    (k : a/b ➝ᶜ L) (j : Fell (Reads v (f (rep a)))) (e : f 0 = 0) (d : HasDerivAt f 1 0) :
    v/b ➝ᶜ L := by
  apply (lim_iff ((j.and l).mono fun p => p.1.div (.rep b) p.2)).mpr
  have r := (lim_iff (l.mono fun p => (Reads.rep a).div (.rep b) p)).mp k
  have t := (continuousAt_dslope_same.mpr d.differentiableAt).tendsto.comp
    ((lim_iff (.of_forall (.rep a))).mp h)
  rw [dslope_same,d.deriv] at t
  have u (x y : ℝ) : x/y * dslope f 0 x = f x / y := by
    have s := sub_smul_dslope f 0 x
    rw [smul_eq_mul,sub_zero,e,sub_zero] at s
    rw [div_mul_eq_mul_div,s]
  simpa only [Function.comp_apply,mul_one,u] using r.mul t

theorem scaled_sin (h : a ➝ᶜ 0) (l : Fell (b ≠ 0)) (k : a/b ➝ᶜ L) :
    Ops.sin a / b ➝ᶜ L :=
  tangent_unit h l k (.of_forall (Reads.rep a).sin) Real.sin_zero
    (by simpa using Real.hasDerivAt_sin 0)

theorem scaled_sh (h : a ➝ᶜ 0) (l : Fell (b ≠ 0)) (k : a/b ➝ᶜ L) :
    Ops.sh a / b ➝ᶜ L :=
  tangent_unit (f:=Real.sinh) h l k
    ((h.expOK.and h.neg.expOK).mono fun p => sh_read (.rep a) p.1 p.2)
    Real.sinh_zero (by simpa using Real.hasDerivAt_sinh 0)

theorem CLim.sh_wall (h : a ➝ᶜ L) : Ops.sh a ➝ᶜ Real.sinh L :=
  (h.exp.sub h.neg.exp |>.div (by rlim [] : 2 ➝ᶜ 2) (by norm_num)).change (Real.sinh_eq _).symm

theorem CLim.ch_wall (h : a ➝ᶜ L) : Ops.ch a ➝ᶜ Real.cosh L :=
  (h.exp.add h.neg.exp |>.div (by rlim [] : 2 ➝ᶜ 2) (by norm_num)).change (Real.cosh_eq _).symm

variable [GenericAPI.SizeTheory]

theorem CLim.base (h : a ➝ᶜ L) (n : L ≠ 0) : R.Base a :=
  ⟨h.fell_ne_zero n, .of_bound (h.inv n).bound⟩

theorem CLim.good (h : a ➝ᶜ L) : R.Good a :=
  .of_bound h.bound

namespace Fare

theorem Pair.lim (h : R.Pair a b) (l : b ➝ᶜ L) : a ➝ᶜ L := by
  simpa only [sub_add_cancel,zero_add] using (lim_zero.mpr h.sub_small.strict).add l

theorem Pair.exp (h : R.Pair a b) (l : b ➝ᶜ L) : R.Pair (K.exp a) (K.exp b) := by
  have e := lim_zero.mpr h.sub_small.strict
  have v : Fell (|K.exp (a-b) - 1| ≤ 2 * |a-b|) := by
    filter_upwards [e.abs.fell_lt .one (by norm_num),e.expOK] with _ t u
    have r := Reads.rep (a-b)
    exact ((r.exp u).sub .one).abs.le ((Reads.ofNat 2).mul r.abs)
      ((r.abs.ev_lt .one t).mono fun p => Real.abs_exp_sub_one_le p.le)
  have g : R.Small (K.exp (a-b)-1) := by
    apply h.sub_small.down
    exact ⟨2,by norm_num,by simpa only [map_ofNat] using v⟩
  refine ⟨(h.lim l).exp.good, (g.mul_good l.exp.good).congr ?_⟩
  filter_upwards [e.expOK,l.expOK] with _ p q
  rw [sub_mul,one_mul,←K.exp_add p q,sub_add_cancel]

section
variable [ElemTheory]

theorem Bill.exp_map (h : R.Pair a b) (l : b ➝ᶜ L) : R.Bill a b K.exp K.exp where
  hol := (h.lim l).expOK.mono fun p => ⟨_,hol_exp p⟩
  hol' := l.expOK.mono fun p => ⟨_,hol_exp p⟩
  val := h.exp l
  dif d := ((h.exp l).mul d).congr
    ((h.lim l).expOK.mono fun p => (hasDifZ_exp p _).difZ.symm)
    (l.expOK.mono fun p => (hasDifZ_exp p _).difZ.symm)
end

namespace Bill

variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {x y : [Drop] → A}

theorem fixed (h : R.Good a) : R.Bill x y (fun _ => a) (fun _ => a) :=
  const h.pair

theorem num (n : ℕ) [Nat.AtLeastTwo n] :
    R.Bill x y (fun _ => (OfNat.ofNat n : K)) (fun _ => OfNat.ofNat n) :=
  fixed (CLim.nat n).good

open OfScientific in
theorem sci (n : ℕ) (s : Bool) (e : ℕ) :
    R.Bill x y (fun _ => (ofScientific n s e : K)) (fun _ => ofScientific n s e) :=
  fixed (CLim.scientific n s e).good

variable [ArcTheory] {f g : [Drop] → A → K}

theorem map {u : [Drop] → K → K} (h : Fell (HolAt u a))
    (v : R.Good (u a)) (d : R.Good (difZ u a 1)) : R.Bill a a u u := by
  refine (Tab.make_self h fun {w} p => ?_).bill v
  exact ((Good.of_unit p).mul d).congr (h.mono fun j => by
    simpa using (j.difZ_dir_smul w 1).symm)

variable [ElemTheory]

theorem exp (h : R.Bill x y f g) (k : g y ➝ᶜ L) :
    R.Bill x y (fun u => K.exp (f u)) (fun u => K.exp (g u)) :=
  (exp_map h.val k).comp h

theorem sh (h : R.Bill x y f g) (k : g y ➝ᶜ L) :
    R.Bill x y (fun u => Ops.sh (f u)) (fun u => Ops.sh (g u)) :=
  ((h.exp k).sub (h.neg.exp k.neg)).div (num 2)
    ((by rlim [] : 2 ➝ᶜ 2).base (by norm_num))

theorem ch (h : R.Bill x y f g) (k : g y ➝ᶜ L) :
    R.Bill x y (fun u => Ops.ch (f u)) (fun u => Ops.ch (g u)) :=
  ((h.exp k).add (h.neg.exp k.neg)).div (num 2)
    ((by rlim [] : 2 ➝ᶜ 2).base (by norm_num))

open Ext.Relay.Wall.Launcher.Rise

theorem rise (h : R.Bill x x f f) :
    R.Bill x x (fun u => Ops.rise (f u)) (fun u => Ops.rise (f u)) :=
  (map (.of_forall (Launcher.Rise.hol (f x)))
    (.of_bound (.of_le (.of_forall (by
      intro; rw [abs_one, abs_of_nonneg (K.smoothTransition.nonneg _)]
      exact K.smoothTransition.le_one _))))
    (.of_bound (cap_bound (.of_forall (dw_le _))))).comp h

theorem riseDer (h : R.Bill x x f f) :
    R.Bill x x (fun u => dw (f u)) (fun u => dw (f u)) :=
  (map (.of_forall (hol_dw (f x)))
    (.of_bound (cap_bound (.of_forall (dw_le _))))
    (.of_bound (cap_bound (.of_forall (dd_le _))))).comp h

end Bill
end Fare
end ZoomCalc.Cloud

namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
local notation "bil" => Geod.bil

/-! ## The hoist profile -/

section
variable [Zoom]

def head (t : K) := 10 * (t-0.75)
def foot (t : K) := 50 * (0.38-t)

def brush (t : K) := rise (head t) - rise (foot t)
def dab (t : K) := Rise.dw (head t)*10 + Rise.dw (foot t)*50

theorem height [ArcTheory] [ElemTheory] (f : Mold K)
    (hp : f.r.p ≠ 0) (hd : f.d = Dials.zoom) (a) :
    f.h a = f.r.copy.sign * 6600 * sqrt f.r.p * dab (a/f.r.p) := by
  have h : HasDifZ (fun u => u/f.r.p) a 1 (1/f.r.p) := by
    simp only [div_eq_mul_inv]
    have j := (HasDifZ.id (x:=a) (v:=1)).mul (.const (f.r.p)⁻¹)
    simpa only [mul_zero,add_zero] using j
  have g {u : K → K} {v} (e : HasDifZ u a 1 v) :
      HasDifZ (fun t => rise (u t)) a 1 (v * Rise.dw (u a)) :=
    ((Rise.hol _).hasDifZ_comp e).congr_value (by
      simpa [Rise.dw] using (Rise.hol (u a)).difZ_dir_smul v 1)
  rw [Mold.h,hd]
  have i := g ((HasDifZ.const (10:K)).mul (h.sub (.const 0.75)))
  have j := g ((HasDifZ.const (50:K)).mul ((HasDifZ.const 0.38).sub h))
  have k := ((HasDifZ.const (f.r.copy.sign * 6600 * (sqrt f.r.p*f.r.p))).mul (i.sub j)).difZ
  refine k.trans ?_
  simp [dab,head,foot]
  field_simp

end

/-! ## Aperture-scale asymptotics -/

variable [Overcast]

abbrev FactoryLine := [Drop] → Mold K
abbrev Labels := [Drop] → Vec K

structure Climate (f : FactoryLine) (x : Labels) where
  fare : Fare
  α : ℝ
  band : α ∈ Set.Icc 0.039 1.161
  w : Copy
  sign : Fell (f.r.copy = w)
  south : Bool
  surface : Fell (f.r.south = south)
  p_pos : Fell (0 < f.r.p)
  s_pos : Fell (0 < f.r.s)
  d : Fell (f.d = Dials.zoom)
  thin : fare.Small f.r.s
  base : fare.Base f.r.p
  p_lim : f.r.p ➝ᶜ 0
  a_scaled : x 1 / f.r.p ➝ᶜ α
  pitch : f.r.ℓ / f.r.p ➝ᶜ 0.01

namespace Climate
variable {f : FactoryLine} {x : Labels} (c : Climate f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

def B : ℝ := if c.south then -1 else 1
def freq := 1 / (9 * (c.α - 0.01))

theorem sign_lim : σ ➝ᶜ c.w.sign := by
  have q : c.w.sign ➝ᶜ c.w.sign := by
    unfold Copy.sign
    split
    · exact .one
    · exact CLim.one.neg
  exact q.congr (c.sign.mono fun e => by rw [e])

theorem south_lim : f.β ➝ᶜ c.B := by
  have q : (if c.south then -1 else 1) ➝ᶜ c.B := by
    unfold B; split
    · exact CLim.one.neg
    · exact .one
  exact q.congr (c.surface.mono fun e => by rw [Mold.β,e])

theorem delta : 0.02 < c.α - 0.01 := by linarith [c.band.1]
theorem gap : 0 < c.α - 0.01 := (by norm_num : (0:ℝ)<0.02).trans c.delta
theorem freq_pos : 0 < c.freq := one_div_pos.mpr (mul_pos (by norm_num) c.gap)
theorem α_pos : 0 < c.α := by linarith [c.band.1]

theorem sqrt_lim : sqrt p ➝ᶜ 0 := c.p_lim.sqrt.change Real.sqrt_zero

theorem tiny {t : HK} {L : ℝ} (h : t / p ➝ᶜ L) : t ➝ᶜ 0 :=
  ((h.mul c.p_lim).change (mul_zero _)).congr (c.base.ne.mono fun e => div_mul_cancel₀ _ e)

theorem tiny_sqrt {t : HK} {L : ℝ} (h : t / p ➝ᶜ L) : t / sqrt p ➝ᶜ 0 :=
  ((h.mul c.sqrt_lim).change (mul_zero _)).congr (c.p_pos.mono fun e => by
    change (_ / _)*K.sqrt _ = _ / K.sqrt _
    field_simp [e.ne',(K.sqrt_pos.mpr e).ne']
    rw [K.sq_sqrt e.le])

theorem colat : a ➝ᶜ 0 := c.tiny c.a_scaled
theorem ℓ_lim : f.r.ℓ ➝ᶜ 0 := c.tiny c.pitch

theorem sin_scaled : sin a / p ➝ᶜ c.α := scaled_sin c.colat c.base.ne c.a_scaled
theorem cos_lim : cos a ➝ᶜ 1 := c.colat.cos.change Real.cos_zero

theorem width_scaled : f.width a / p ➝ᶜ c.α - 0.01 :=
  (c.sin_scaled.sub c.pitch).congr (.of_forall (sub_div _ _ _).symm)

theorem trill_lim : f.trill a ➝ᶜ (c.α - 0.01)⁻¹ :=
  (c.width_scaled.inv c.gap.ne').congr (.of_forall (inv_div ..))

theorem start_scaled : f.r.start a / p ➝ᶜ 0 := by
  have g (t : HK) : rise t ≲ᶜ 1 :=
    .of_le (.of_forall (by
      intro
      change |K.smoothTransition _| ≤ _
      rw [abs_one,abs_of_nonneg (K.smoothTransition.nonneg _)]
      exact K.smoothTransition.le_one _))
  obtain ⟨_,u⟩ := (g (head (a/p))).limit
  obtain ⟨_,v⟩ := (g (foot (a/p))).limit
  refine (((((c.sign_lim.mul (by rlim [] : 6600 ➝ᶜ 6600)).mul c.sqrt_lim).mul
    (u.sub v)).change (by simp))).congr (c.base.ne.mono fun e => ?_)
  rw [Rig.start,hoist,←head,←foot]
  field_simp

theorem start_lim : f.r.start a ➝ᶜ 0 := c.tiny c.start_scaled

theorem start_cos : cos (f.r.start a) ➝ᶜ 1 := c.start_lim.cos.change Real.cos_zero

theorem vel_lim : Wall.vel p a ➝ᶜ 0.0001 :=
  ((by rlim [] : 0.0001 ➝ᶜ 0.0001).sub (c.tiny_sqrt c.a_scaled)).change (sub_zero _)

theorem tip_lim : tip p f.r.copy ➝ᶜ 0.116 := by
  have g : tip p c.w ➝ᶜ 0.116 := by
    unfold tip; split
    · rlim [c.p_lim]; norm_num
    · rlim []; norm_num
  exact g.congr (c.sign.mono fun e => by rw [e])

theorem center_lim : center f.r.copy a ➝ᶜ 0 :=
  (c.sign_lim.mul (c.tiny c.sin_scaled)).change (mul_zero _)

theorem radial_lim : radial p f.r.copy a (f.r.start a) ➝ᶜ 0.116 := by
  unfold radial
  rlim [c.center_lim,c.tip_lim,c.start_lim.ch_wall,c.vel_lim,c.start_lim.sh_wall]
  simp

theorem v_lim : f.v a ➝ᶜ 0.0001 := by
  unfold Mold.v radialDot
  rlim [c.center_lim,c.tip_lim,c.start_lim.ch_wall,c.vel_lim,c.start_lim.sh_wall]
  simp

theorem h_lim [ArcTheory] [ElemTheory] : f.h a ➝ᶜ 0 := by
  have g (t : HK) : Rise.dw t ≲ᶜ 1 := cap_bound (.of_forall (Rise.dw_le _))
  obtain ⟨_,u⟩ := (g (head (a/p))).limit
  obtain ⟨_,v⟩ := (g (foot (a/p))).limit
  refine CLim.congr ?_ ((c.base.ne.and c.d).mono fun q => (height _ q.1 q.2 _).symm)
  unfold dab
  rlim [c.sign_lim,c.sqrt_lim,u,v]
  simp

theorem slope_lim [ArcTheory] [ElemTheory] : f.radialSlope a ➝ᶜ 0 := by
  unfold Mold.radialSlope Wall.slope
  rlim [c.sign_lim,c.cos_lim,c.start_lim.ch_wall,c.v_lim,c.h_lim,
    c.tiny_sqrt (scaled_sh c.start_lim c.base.ne c.start_scaled)]
  simp

variable [GenericAPI.SizeTheory]

theorem spin_lim : f.r.s ➝ᶜ 0 := lim_zero.mpr c.thin.strict

theorem radius_lim : f.radius x ➝ᶜ 3 := by
  unfold Mold.radius
  rlim [c.spin_lim,c.radial_lim]; simp

theorem base_scaled {t : HK} {L : ℝ} (h : t/p ➝ᶜ L) (n : L ≠ 0) : (R).Base t :=
  ((h.base n).mul c.base).up (.of_le (c.base.ne.mono fun e => by rw [div_mul_cancel₀ _ e]))

theorem base_width : (R).Base (f.width a) := c.base_scaled c.width_scaled c.gap.ne'

theorem firm [ArcTheory] [ElemTheory] : Firm R (f.refCrank x) := by
  constructor
  · simp only [Mold.ref_pivot]
    exact (by rlim [c.start_cos]; norm_num : 9 * cos (f.r.start a) ➝ᶜ 9).base (by norm_num)
  · simp only [Mold.ref_disc]
    exact (by rlim [] : 81 ➝ᶜ 81).base (by norm_num)
  · simp only [Mold.ref_disc]; exact .of_forall (by intro; norm_num)
  · simp only [Mold.ref_top]
    exact (by rlim [] : 18 ➝ᶜ 18).base (by norm_num)
  · simp only [Mold.ref_bottom]
    exact (((by rlim [] : 9 ➝ᶜ 9).base (by norm_num)).mul
      (c.sign_lim.base c.w.sign_ne)).mul c.base_width
  · exact (c.sign_lim.base c.w.sign_ne).mul c.base
  · simp only [Mold.ref_square]
    apply CLim.base (L:=9) _ (by norm_num)
    rlim [c.start_cos,c.slope_lim,c.spin_lim]
    norm_num

/-! ## Entering the kinematics on the books -/

section
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
omit c [GenericAPI.SizeTheory] in
abbrev BillAt (c : Climate f x) (F : [Drop] → Vec K → A) :=
  c.fare.Bill x x F F
end

theorem σ_bill : c.BillAt (fun _ => (σ : K)) := Bill.fixed c.sign_lim.good

theorem p_bill : c.BillAt (fun _ => p) := Bill.fixed c.p_lim.good

theorem sqrt_bill : c.BillAt (fun _ => sqrt p) := Bill.fixed c.sqrt_lim.good

theorem spin_bill : c.BillAt (fun _ => f.r.s) := Bill.fixed c.spin_lim.good

theorem ℓ_bill : c.BillAt (fun _ => f.r.ℓ) := Bill.fixed c.ℓ_lim.good

variable [ArcTheory]

theorem skew_bill : c.BillAt (fun _ => f.skew) := c.σ_bill.mul c.ℓ_bill

omit [ArcTheory] in
theorem id_tab : (R).Tab x x (fun u => u) (fun u => u) := Tab.refl _

theorem a_bill : c.BillAt (fun u => u 1) := (c.id_tab.apply 1).bill c.colat.good

theorem head_bill : c.BillAt (fun u => head (u 1/p)) :=
  (Bill.num 10).mul ((c.a_bill.div c.p_bill c.base).sub (.sci ..))

theorem foot_bill : c.BillAt (fun u => foot (u 1/p)) :=
  (Bill.num 50).mul ((Bill.sci _ _ _).sub (c.a_bill.div c.p_bill c.base))

theorem vel_bill : c.BillAt (fun u => Wall.vel p (u 1)) :=
  (Bill.sci _ _ _).sub (c.a_bill.div c.sqrt_bill (c.base.sqrt (c.p_pos.mono fun e => e.le)))

variable [ElemTheory]

theorem start_bill : c.BillAt (fun u => f.r.start (u 1)) :=
  ((c.σ_bill.mul (.num 6600)).mul (c.sqrt_bill.mul c.p_bill)).mul
    (c.head_bill.rise.sub c.foot_bill.rise)

theorem h_bill : c.BillAt (fun u => f.h (u 1)) := by
  refine (((c.σ_bill.mul (.num 6600)).mul c.sqrt_bill).mul
    ((c.head_bill.riseDer.mul (.num 10)).add (c.foot_bill.riseDer.mul (.num 50)))).congr ?_ ?_ <;>
    exact (c.base.ne.and c.d).mono fun e => .of_forall fun _ => (height f e.1 e.2 _).symm

theorem center_bill : c.BillAt (fun u => center f.r.copy (u 1)) :=
  c.σ_bill.mul c.a_bill.sin

theorem radial_bill : c.BillAt (fun u => radial p f.r.copy (u 1) (f.r.start (u 1))) :=
  (c.center_bill.add (((Bill.fixed c.tip_lim.good).sub c.center_bill).mul
    (c.start_bill.ch c.start_lim))).add (c.vel_bill.mul (c.start_bill.sh c.start_lim))

theorem radius_bill : c.BillAt f.radius :=
  (Bill.num 3).add (c.spin_bill.mul c.radial_bill)

theorem v_bill : c.BillAt (fun u => f.v (u 1)) :=
  (((Bill.fixed c.tip_lim.good).sub c.center_bill).mul (c.start_bill.sh c.start_lim)).add
    (c.vel_bill.mul (c.start_bill.ch c.start_lim))

theorem slope_bill : c.BillAt (fun u => f.radialSlope (u 1)) :=
  (((c.σ_bill.mul c.a_bill.cos).mul (Bill.one.sub (c.start_bill.ch c.start_lim))).sub
    ((c.start_bill.sh c.start_lim).div c.sqrt_bill (c.base.sqrt
      (c.p_pos.mono fun e => e.le)))).add (c.v_bill.mul c.h_bill)

theorem y_bill : c.BillAt (fun u => f.y (u 1)) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact c.skew_bill.neg
  · exact .zero
  · exact (c.σ_bill.mul c.start_bill.sin).mul c.a_bill.cos
  · exact (c.σ_bill.mul c.a_bill.sin).neg

theorem z_bill : c.BillAt (fun u => f.z (u 1)) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact c.h_bill
  · exact c.spin_bill.mul c.slope_bill
  · exact c.start_bill.cos
  · exact c.h_bill

omit [ElemTheory] in
theorem thin_bill {u : [Drop] → Vec K → K} (h : c.BillAt u) :
    (R).Bill x x (fun y => f.r.s * u y) (fun _ => 0) := by
  simpa only [zero_mul] using (Bill.const (.of_small c.thin .zero)).mul h

theorem v_match : (R).Bill x x (fun u => f.r.s * f.v (u 1)) (fun _ => 0) :=
  c.thin_bill c.v_bill

theorem radius_match : (R).Bill x x f.radius (fun _ => 3) := by
  have w := (Bill.num 3).add (c.thin_bill c.radial_bill)
  simp only [add_zero] at w
  exact w

theorem polar_bill : c.BillAt (fun u => polar (u 0) (u 1)) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact c.a_bill.sin.mul (c.id_tab.apply 0).cos
  · exact c.a_bill.sin.mul (c.id_tab.apply 0).sin
  · exact c.a_bill.cos

theorem east_bill : c.BillAt (fun u => east (u 0)) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact (c.id_tab.apply 0).sin.neg
  · exact (c.id_tab.apply 0).cos
  · exact .zero

theorem south_bill : c.BillAt (fun u => Wall.south (u 0) (u 1)) := by
  apply Bill.pi
  intro i; fin_cases i
  · exact c.a_bill.cos.mul (c.id_tab.apply 0).cos
  · exact c.a_bill.cos.mul (c.id_tab.apply 0).sin
  · exact c.a_bill.sin.neg

theorem unit_bill : c.BillAt (fun u => unit f.r.copy (u 0) (u 1) (f.r.start (u 1))) :=
  (c.start_bill.cos.smul c.polar_bill).sub ((c.σ_bill.mul c.start_bill.sin).smul c.east_bill)

theorem dot_bill : c.BillAt (fun u => unitDot f.r.copy (u 0) (u 1) (f.r.start (u 1))) :=
  (c.start_bill.sin.neg.smul c.polar_bill).sub ((c.σ_bill.mul c.start_bill.cos).smul c.east_bill)

end Climate
end Ext.Relay.Wall.Launcher

namespace ZoomCalc.Cloud.Fare
open Ext Ext.Relay Ext.Relay.Wall

variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory]
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {R : Fare} {x y : [Drop] → A}

theorem Tab.cons {n : ℕ} {t u : [Drop] → A → K} {f g : [Drop] → A → Fin n → K}
    (h : R.Tab x y t u) (k : R.Tab x y f g) :
    R.Tab x y (fun z => Matrix.vecCons (t z) (f z)) (fun z => Matrix.vecCons (u z) (g z)) :=
  .pi (by
    intro i
    cases i using Fin.cases
    · exact h
    · simpa using k.apply _)

theorem Tab.flip {f g : [Drop] → A → Pt K} (h : R.Tab x y f g) (s : [Drop] → Bool) :
    R.Tab x y (fun z => flip s (f z)) (fun z => flip s (g z)) := by
  by_cases a : Fell (s = true)
  · have e : R.Tab x y (fun z => Wall.flip true (f z)) (fun z => Wall.flip true (g z)) := by
      apply Tab.pi
      intro i; fin_cases i
      · exact (h.apply 0).neg
      · exact h.apply 1
      · exact (h.apply 2).neg
      · exact (h.apply 3).neg
    apply e.congr <;> exact a.mono fun p => by rw [p]
  · apply h.congr <;> exact (fell_not.mpr a).mono fun p => by rw [Bool.eq_false_iff.mpr p]; rfl

theorem Bill.cons {n : ℕ} {t u : [Drop] → A → K} {f g : [Drop] → A → Fin n → K}
    (h : R.Bill x y t u) (k : R.Bill x y f g) :
    R.Bill x y (fun z => Matrix.vecCons (t z) (f z)) (fun z => Matrix.vecCons (u z) (g z)) :=
  .pi (by
    intro i
    cases i using Fin.cases
    · exact h
    · simpa using k.apply _)

theorem Bill.flip {f g : [Drop] → A → Pt K} (h : R.Bill x y f g) (s : [Drop] → Bool) :
    R.Bill x y (fun z => flip s (f z)) (fun z => flip s (g z)) := by
  by_cases a : Fell (s = true)
  · have e : R.Bill x y (fun z => Wall.flip true (f z)) (fun z => Wall.flip true (g z)) := by
      apply Bill.pi
      intro i; fin_cases i
      · exact (h.apply 0).neg
      · exact h.apply 1
      · exact (h.apply 2).neg
      · exact (h.apply 3).neg
    apply e.congr <;> exact a.mono fun p => by rw [p]
  · apply h.congr <;> exact (fell_not.mpr a).mono fun p => by rw [Bool.eq_false_iff.mpr p]; rfl

end ZoomCalc.Cloud.Fare

namespace Ext.Relay.Wall.Launcher
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
local notation "bil" => Geod.bil

variable [Overcast]

theorem sqrt27_lim : sqrt 27 ➝ᶜ Real.sqrt 27 :=
  (by rlim [] : 27 ➝ᶜ 27).sqrt

namespace Climate
variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Climate f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

theorem axes_bill : c.BillAt f.axes := by
  apply Bill.matrix
  intro i j; fin_cases j
  · exact (((Bill.fixed sqrt27_lim.good).cons .zero).flip f.r.south).apply i
  · exact ((Bill.zero.cons c.unit_bill).flip _).apply i
  · exact ((Bill.zero.cons (c.radius_bill.smul c.south_bill)).flip _).apply i
  · exact ((Bill.zero.cons (c.radius_bill.smul c.dot_bill)).flip _).apply i

omit [ElemTheory] in
theorem aperture_tab : (R).Tab x x f.aperture f.aperture := by
  apply Tab.pi
  intro i; fin_cases i
  · exact c.id_tab.apply 0
  · exact c.id_tab.apply 1
  · exact ((c.id_tab.apply 2).sub ((c.id_tab.apply 0).cmul
      c.skew_bill.val.left)).cmul sqrt27_lim.good

theorem q_tab : (R).Tab x x f.q f.q :=
  (((c.aperture_tab.apply 2).add (c.start_bill.tab.cmul sqrt27_lim.good)).cons
    (c.radius_bill.smul c.unit_bill).tab).flip _

end Climate
end Ext.Relay.Wall.Launcher

namespace ZoomCalc
open Filter Set

section
variable [Zoom]

theorem stable_order {x y : K} (h : x < y) :
    (∀ᶠ z in nhdsZ x, z < y) ∧ (∀ᶠ z in nhdsZ y, x < z) := by
  obtain ⟨p,r⟩ : ∃ p, ¬ Price p (y-x) :=
    not_forall.mp fun g => (sub_pos.mpr h).ne' (zero_of_price g)
  have q (w : K) : ∀ᶠ z in nhdsZ w, |z-w| < y-x := by
    have d := LimZ.id (x:=w)
    refine (d p).mono fun z j => lt_of_not_ge fun e => r (j.of_abs_le ?_)
    rwa [abs_of_pos (sub_pos.mpr h)]
  exact ⟨(q x).mono fun z g => sub_lt_sub_iff_right x |>.mp ((le_abs_self _).trans_lt g),
    (q y).mono fun z g => sub_lt_sub_iff_left y |>.mp
      ((le_abs_self _).trans_lt (by rwa [abs_sub_comm]))⟩

theorem stable_interval {x a b : K} (h : x ∈ Ioo a b) : ∀ᶠ z in nhdsZ x, z ∈ Ioo a b :=
  (stable_order h.1).2.and (stable_order h.2).1
end

namespace Cloud.Fare.Tab

variable [Overcast] [GenericAPI.SizeTheory]
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

theorem fixed {R : Fare} {x y : [Drop] → A} (v : [Drop] → B) :
    R.Tab x y (fun _ => v) (fun _ => v) where
  hol := .of_forall (.const _)
  hol' := .of_forall (.const _)
  val := by simp only [sub_self]; exact .zero
  dif _ := by simp only [difZ_const]; exact .zero

end Cloud.Fare.Tab
end ZoomCalc

namespace Ext.Relay.Wall.Launcher.Climate
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
local notation "bil" => Geod.bil
open Filter

/-! ## Contact with the pace and clock -/

variable [Overcast] [ArcTheory] [GenericAPI.SizeTheory]
variable {f : FactoryLine} {x : Labels} (c : Climate f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

theorem peel {w : [Drop] → K → K} (h : c.BillAt (fun u => w (u 1))) : (R).Bill a a w w := by
  have j : (R).Tab a a (fun u => ![x 0,u,x 2]) (fun u => ![x 0,u,x 2]) := by
    apply Tab.pi
    intro i; fin_cases i
    · exact Tab.fixed (x 0)
    · exact Tab.refl _
    · exact Tab.fixed (x 2)
  have k : (R).Bill ![x 0,a,x 2] ![x 0,a,x 2] (fun u => w (u 1)) (fun u => w (u 1)) := by
    have e : (fun [Drop] => ![x 0,a,x 2]) = (fun [Drop] => x) := by
      funext _ i; fin_cases i <;> rfl
    rw [e]
    exact h
  exact Bill.pullTab (x:=a) (y:=a) (f:=fun u => ![x 0,u,x 2]) (g:=fun u => ![x 0,u,x 2]) k j

variable [ElemTheory]

theorem start_single : (R).Bill a a f.r.start f.r.start := c.peel c.start_bill

omit [GenericAPI.SizeTheory] in
theorem pace_ref : Fell (f.r.pace =ᶠ[nhdsZ a] fun t => f.trill t / 9) := by
  filter_upwards [c.base.ne,(by rlim [] : 0.02 ➝ᶜ 0.02).fell_lt c.width_scaled c.delta,
    c.width_scaled.fell_lt (by rlim [] : 1.99 ➝ᶜ 1.99) (by linarith [c.band.2])] with _ q l u
  have t : HolAt (fun t => f.width t/p) a :=
    (HolAt.sub ⟨_,hol_sin _⟩ (.const _)).div (.const _) q
  filter_upwards [t.contAtZ.tendsto.eventually (stable_interval ⟨l,u⟩)] with v h
  change 1 / (9 * Rig.clamp (f.width v/p)) = _
  rw [Rig.clamp_eq (Set.Ioo_subset_Icc_self h),Mold.trill]
  rw [mul_comm 9,←div_div,one_div,inv_div]

omit [GenericAPI.SizeTheory] in
theorem pace_lim : f.r.pace a ➝ᶜ c.freq :=
  ((c.trill_lim.div (by rlim [] : 9 ➝ᶜ 9) (by norm_num)).change
    (by rw [freq,one_div,mul_inv_rev,div_eq_mul_inv])).congr
      (c.pace_ref.mono fun e => (mem_nhdsZ.mp e.symm).mem)

theorem trill_bill : c.BillAt (fun u => f.trill (u 1)) :=
  c.p_bill.div (c.a_bill.sin.sub c.ℓ_bill) c.base_width

theorem pace_bill : (R).Bill a a f.r.pace f.r.pace := by
  refine (((c.peel (w:=f.trill) c.trill_bill).div (.num 9)
    ((by rlim [] : 9 ➝ᶜ 9).base (by norm_num))).congr ?_ ?_) <;>
      exact c.pace_ref.mono fun h => h.symm

theorem ratchet
    (metric : (R).Bill x x (fun u => (f.crank u).m) (fun _ => diagonal)) :
    Ratchet c.fare x f.crank f.refCrank :=
  ⟨c.firm,metric,c.y_bill,c.z_bill,c.v_match,c.σ_bill.mul c.p_bill⟩

end Ext.Relay.Wall.Launcher.Climate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
