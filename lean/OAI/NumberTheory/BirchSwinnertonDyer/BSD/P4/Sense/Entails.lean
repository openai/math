module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Mat

/-!
# Transfer through extensions

A property closed under extensions holds on the sensor slice if it
holds on lenses of all scalar translates in the bias bounds.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open Limits

section
variable {D : Type*} [Category* D] [Abelian D]

structure ExtStable (P : D → Prop) : Prop where
  zero : ∀ {X}, IsZero X → P X
  step : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, IsSES f g → P X → P Z → P Y

namespace ExtStable
variable {P : D → Prop} (h : ExtStable P)
include h


theorem iso {X Y} (e : X ≅ Y) (hx : P X) : P Y :=
  h.step (.cokernel e.hom) hx (h.zero (isZero_cokernel_of_epi _))

theorem layers {s : Type} {F : s → D} {J X} (f : LayersOn F J X)
    (t : ∀ i, P (F i)) : P X := by
  induction f with
  | empty z => exact h.zero z
  | step _ _ _ _ _ e ih => exact h.step e ih (t _)

theorem map {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ExtStable (fun X => P (F.obj X)) where
  zero z := h.zero (F.map_isZero z)
  step e := h.step (e.map F)

end ExtStable
end


theorem mat_pMat : IsPMat (SBase.rays p I) S.mat :=
  S.fplus.isPMat S.B

variable (x : Wrd I) (l : I → Leg)

theorem flat_slice : FlatValues (S.slice x l) :=
  (S.fixed x l).flatValues (S.built_grid ..) (flatValues_pMat S.mat_pMat)

theorem flat_X : FlatValues (S.X x) :=
  fun e d => S.flat_slice x d.leg e d.twist

theorem sheaf_slice : (SBase.rays p I).IsSheaf (S.slice x l) :=
  (S.fixed x l).sheaf S.mat_pMat.toIsSheaf

/-- Bounds on the rectangle translates. -/
structure Interval (r : I → RefinedPole p) : Prop where
  lo (m : Furl.Margins p) (i) : x.bias m.lo l i ≤ mass (r i)
  hi (m : Furl.Margins p) (i) : mass (r i) ≤ x.bias m.hi l i


namespace Interval
omit [Finite I]

omit [LinearOrder I] in
theorem one : Interval 1 l (fun i => legPole p (l i)) := by
  constructor <;> simp [WW.bias_one]

variable {x l} {r : I → RefinedPole p}

omit [LinearOrder I] in
theorem shape (s : Shape) (h : Interval x l r) : Interval (WW.base s*x) l r := by
  constructor
  · simpa [WW.bias] using h.lo
  · simpa [WW.bias] using h.hi

theorem ins {a c σ} (h : Interval x l r) (s : ShiftMass (p := p) a c σ) (i : I) (t) :
    Interval (Wrd.ins a i c*x) l (Pi.single i (σ t) + r) := by
  constructor
  · intro m j
    rw [Pi.add_apply,map_add, WW.bias_apply, WW.margin_mul, WW.margin_ins, add_assoc]
    apply add_le_add _ (h.lo m j)
    by_cases e : i = j
    · subst j; simpa using s.lo m t
    · simp [e]
  · intro m j
    rw [Pi.add_apply,map_add, WW.bias_apply, WW.margin_mul, WW.margin_ins, add_assoc]
    apply add_le_add _ (h.hi m j)
    by_cases e : i = j
    · subst j; simpa using s.hi m t
    · simp [e]

end Interval


theorem lens_extension {E : Lens S.P} (he : p.val • 𝟙 E = 0)
    (P : Sh I (SBase p I) (Obj S.P) → Prop) (h : ExtStable P)
    (test : ∀ r, Interval x l r → P (Sat.translate (Twist.rectangle r) ⋙ E.view S.mat)) :
    P (E.view (S.slice x l)) := by
  induction x using S.induction generalizing P with
  | iso e ih =>
    refine h.iso ((Sh.push E.pre).mapIso (e.slice l).some) (ih P h (fun r hr => test r ?_))
    constructor
    · intro m; rw [← e.bias]; exact hr.lo m
    · intro m; rw [← e.bias]; exact hr.hi m
  | one =>
    exact h.iso (S.leg_iso he l).some.symm (test _ (.one l))
  | shape s x ih =>
    refine h.layers (S.shape_layers x s l E) (fun _ => ?_)
    rw [tr_zero]
    exact ih P h (fun r hr => test r (hr.shape s))
  | ins a i c x ih =>
    obtain ⟨σ,w,g⟩ := S.letter_layers x he a i c
    refine h.layers (g l) (fun t => ?_)
    let f := Sat.translate (Twist.unary (S := Seam) i (σ t))
    refine ih (fun F => P (f ⋙ F))
      (h.map ((Functor.whiskeringLeft ..).obj f)) (fun r hr => ?_)
    have t' := test _ (hr.ins w i t)
    have e : Twist.rectangle (S := Seam) (Pi.single i (σ t)) = Twist.unary i (σ t) := by
      apply Twist.ext
      · funext j; by_cases hj : j = i <;> simp [hj]
      · simp
    rw [Twist.rectangle_add,e,tr_add] at t'
    exact t'


theorem entails (P : Sh I (SBase p I) (Obj S.P) → Prop) (h : ExtStable P)
    (test : ∀ (E : Lens S.P) r, Interval x l r →
      P (Sat.translate (Twist.rectangle r) ⋙ E.view S.mat)) :
    P (S.slice x l) :=
  Lens.induction _ S.charBoundP (fun E => P (E.view (S.slice x l)))
    (fun E he => S.lens_extension x l he P h (test E))
    (fun e _ _ => h.step (Lens.viewNatSES e (S.flat_slice x l))) (Lens.clear _)


section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D] [Abelian D]
attribute [local instance] Abelian.hasFiniteBiproducts

theorem extStable_slot (ps : List (Cut T)) (d : T) (n : ℤ) :
    ExtStable (fun X : Sh I T D => IsZero (((KSlot (RΓ X) ps).obj d).homology n)) := by
  let F := slotFormal ps
  have a : ExtStable (fun X : CochainComplex D ℤ => IsZero (X.homology n)) :=
    ⟨fun z => (HomologicalComplex.homologyFunctor D _ n).map_isZero z,
      fun e => (e.shortExact.homology_exact₂ n).isZero_of_both_isZero⟩
  have b := (a.map F.cell.totalFunctor).map ((Functor.whiskeringLeft ..).obj (F.shifts.obj d))
  exact ⟨fun z => b.zero (((Functor.whiskeringRight ..).obj (cech I).cochainFunctor).map_isZero z),
    fun e => b.step e.mapRΓ⟩


theorem slot_push {C : Type*} [Category* C] [Abelian C]
    (F : D ⥤ C) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : Sh I T D) (ps : List (Cut T)) (d : T) (n : ℤ) :
    Nonempty (((KSlot (RΓ ((Sh.push F).obj X)) ps).obj d).homology n ≅
      F.obj (((KSlot (RΓ X) ps).obj d).homology n)) :=
  ⟨(cohomIso ((SharedCat.slot ps).mapIso (Sh.RΓpush F X).symm) n).app d ≪≫
    (slotPost F _ ps n).app d⟩

theorem slot_translate (X : Sh I T D) (ps : List (Cut T)) (d e : T) :
    Nonempty ((KSlot (RΓ (Sat.translate e ⋙ X)) ps).obj d ≅
      (KSlot (RΓ X) ps).obj (d+e)) := by
  have h := KSlot.precomp (TMap.translate e) (RΓ X) ps
  rw [show ps.map (TMap.translate e).cut = ps from List.map_id ..] at h
  exact ⟨h.app d⟩

end


theorem entails_slot {ps : List (Cut (SBase p I))} {d} {n}
    (h : ∀ r, Interval x l r →
      IsZero (((KSlot (RΓ S.mat) ps).obj (d + Twist.rectangle r)).homology n)) :
    IsZero (((KSlot (RΓ (S.slice x l)) ps).obj d).homology n) :=
  S.entails x l _ (extStable_slot ps d n) (fun E r hr =>
    (E.pre.map_isZero (h r hr)).of_iso ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (slot_translate (E.view S.mat) ps d (Twist.rectangle r)).some ≪≫
      (slot_push E.pre S.mat ps _ _).some))


section
variable {ps : List (Cut (SBase p I))} {d : SBase p I} {n : ℤ}

theorem slice_exactAt
    (h : ∀ r, Interval x l r →
      ((KSlot (RΓ S.mat) ps).obj (d+Twist.rectangle r)).ExactAt n) :
    ((KSlot (RΓ (S.slice x l)) ps).obj d).ExactAt n :=
  (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr
    (S.entails_slot x l (fun r hr => (h r hr).isZero_homology))

theorem slice_ge
    (h : ∀ r, Interval x l r →
      ((KSlot (RΓ S.mat) ps).obj (d+Twist.rectangle r)).IsGE n) :
    ((KSlot (RΓ (S.slice x l)) ps).obj d).IsGE n := by
  simp only [CochainComplex.isGE_iff] at *
  exact fun _ hm => S.slice_exactAt x l (fun r hr => h r hr _ hm)

theorem slice_le
    (h : ∀ r, Interval x l r →
      ((KSlot (RΓ S.mat) ps).obj (d+Twist.rectangle r)).IsLE n) :
    ((KSlot (RΓ (S.slice x l)) ps).obj d).IsLE n := by
  simp only [CochainComplex.isLE_iff] at *
  exact fun _ hm => S.slice_exactAt x l (fun r hr => h r hr _ hm)

theorem slice_expected (h : Expected (RΓ S.mat) ps) :
    Expected (RΓ (S.slice x l)) ps :=
  ⟨fun _ => S.slice_ge x l (fun _ _ => h.ge _), fun _ => S.slice_le x l (fun _ _ => h.le _)⟩

theorem mat_frame : IsFrame 0 0 FrameRule (RΓ S.mat) :=
  S.fplus.frame S.B

theorem slice_cr : Chinese (RΓ (S.slice x l)) :=
  fun i {_ _} h _ n => S.slice_exactAt x l (fun _ _ => S.mat_frame.cr i h _ n)

theorem slice_nonneg (h : SlotNonneg (RΓ S.mat) ps) :
    SlotNonneg (RΓ (S.slice x l)) ps :=
  fun _ => S.slice_ge x l (fun _ _ => h _)

theorem slice_regular (h : QSlot.Regular S.mat ps) :
    QSlot.Regular (S.slice x l) ps :=
  (S.sheaf_slice x l).regular (fun _ ht => S.slice_nonneg x l (h.clean _ ht))


theorem slice_reg {q} (h : QSlot.Regular S.mat ps) (hq : QSlot.Reg (QSlot S.mat ps) q) :
    QSlot.Reg (QSlot (S.slice x l) ps) q := by
  apply (S.sheaf_slice x l).reg_qslot (S.slice_regular x l h)
  apply S.slice_nonneg
  intro d
  exact ((((DQRel.iso (KSlot.append _ [q] ps)).trans
    (KSlot.dqrel h.slot_rel [q])).app d).isGE 0).mpr
    ((QSlot.regular_singleton.mpr hq).clean.nonneg d)


theorem slice_inertia_margin (m : Furl.Margins p) :
    Inertia (x.bias m.hi l) (-x.bias m.lo l) (RΓ (S.slice x l)) := by
  have h r (hr : Interval x l r) :
      Inertia (x.bias m.hi l) (-x.bias m.lo l)
        (Sat.translate (Twist.rectangle r) ⋙ RΓ S.mat) := by
    apply (S.mat_frame.toInertia.translate_null (.rectangle r)).weaken
    · intro i; simpa using hr.hi m i
    · intro i; simpa using hr.lo m i
  constructor
  · intro d U hw
    refine ((QRel.iso ((KSlot.nil _).app d)).isGE _).mp ?_
    refine S.slice_ge x l (fun r hr =>
      ((QRel.iso ((KSlot.nil _).app _)).isGE _).mpr ?_)
    exact (h r hr).lower hw
  · intro d U hw
    refine ((QRel.iso ((KSlot.nil _).app d)).isLE _).mp ?_
    refine S.slice_le x l (fun r hr =>
      ((QRel.iso ((KSlot.nil _).app _)).isLE _).mpr ?_)
    exact (h r hr).upper hw


theorem slice_inertia :
    Inertia (x.bias Letter.hi l) (-x.bias Letter.lo l) (RΓ (S.slice x l)) :=
  S.slice_inertia_margin x l ⟨Letter.loInt, Letter.hiInt, fun a => a.weights.localRep _⟩

theorem slice_pMat : IsPMat (SBase.rays p I) (S.slice x l) :=
  (S.fixed x l).isPMat (S.built_grid x l) S.mat_pMat
    ((S.slice_inertia x l).concentratedHigh _)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
