import OAI.CategoryTheory.BigradedDG.CoYoneda
import OAI.CategoryTheory.BigradedDG.Subquotient

/-!
Extend module maps and their differential relations to bar words. A sign correction identifies the
bar of a mapping cone with the cone of the induced map.
-/

/-! ## Propagating torsion over induction -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

lemma TensorSum.nil_end {E : Cochain} {ι : Type} {A B : ι → Cochain}
    (s : ∀ i, Pairing (B i) E (B i)) (e : E.coh) (h : ∀ i, LocallyNilpotent ((s i).H.e.flip e)) :
    LocallyNilpotent ((TensorSum.bindLast s (fun i => TensorSum.wrap A B i)).H.e.flip e) :=
      fun y => by
  induction y using TensorSum.H_induction with
  | _zero => exact Killed.zero
  | _add x y hx hy => exact hx.add hy
  | _pack i x y =>
    exact (h i y).transfer ((TensorSum.wrap A B i).H.e x) (fun z => TensorSum.bindLast_coh A B s
        (fun i => TensorSum.wrap A B i) i x z e)

variable {D : Semicategory}
namespace LeftModule.TerminalAction
variable {E : Cochain} {L : LeftModule D} (s : L.TerminalAction L E) (e : E.coh)
  (h : ∀ a, LocallyNilpotent ((s.pairAt a).H.e.flip e))
include h

lemma extend_nil (n b) : LocallyNilpotent ((s.extendT n b).H.e.flip e) := by
  induction n generalizing b with
  | zero => exact h b
  | succ n ih => rw [extendT]; exact TensorSum.nil_end (s.extendT n) e ih

lemma nil (R : RightModule D) : LocallyNilpotent ((s.total R).H.e.flip e) :=
  (s.staged R).nil_end e fun n => TensorSum.nil_end (A := R.C) (s.extendT n) e (s.extend_nil e h n)

end LeftModule.TerminalAction

/-- Right action on total cohomology. -/
abbrev RightModule.cohomologyAction (R : RightModule D) {x} (f : (D.homComplex x x).coh) :=
  (R.act x x).H.e.flip f

variable (D)

variable {D}

namespace RightModule.Morphism
variable {R S : RightModule D}

variable (F : R.Morphism S)

abbrev C (x : D.Obj) := Cochain.bundle (F.hom x).cone

/-- Pointwise cone action. -/
def coneActionLinear (a b) : F.C b →ₗ[ℂ] D.homComplex a b →ₗ[ℂ] F.C a :=
  ((LinearMap.prodMapLinear ℂ _ _ _ _ ℂ
    ).comp ((R.act a b).e.flip.prod (S.act a b).e.flip)).flip

def coneAction (a b) : Pairing (F.C b) (D.homComplex a b) (F.C a) where
  e := F.coneActionLinear a b
  deg i j x _ hx hy := by
    have h := (F.hom b).mem_cone_component.mp hx; refine (F.hom a).mem_cone_component.mpr ⟨?_, (S.act a b).deg h.2 hy⟩
    rw [add_right_comm]; exact (R.act a b).deg h.1 hy
  diff i x hx y := by
    have h := (F.hom b).mem_cone_component.mp hx
    let p : R.C b × S.C b := x
    change (F.hom a).cone.d ((R.act a b).e p.1 y, (S.act a b).e p.2 y) =
      ((R.act a b).e (-((R.C b).d p.1)) y, (S.act a b).e (F.hom b p.1+(S.C b).d p.2) y) +
      sign ℂ i • ((R.act a b).e p.1 ((D.homComplex a b).d y), (S.act a b).e p.2 ((D.homComplex a b).d y))
    have ht : p.1 ∈ (R.C b).G (i+step) := h.1
    have hs : p.2 ∈ (S.C b).G i := h.2
    rw [CochainMap.cone_d_apply]; apply Prod.ext
    · change -(R.C a).d _ = (R.act a b).e _ _ + sign ℂ i • _
      rw [Pairing.diff _ ht, sign_add, sign_step]; simp [add_comm]
    change F.hom a _ + (S.C a).d _ = (S.act a b).e _ _ + sign ℂ i • _
    rw [Pairing.diff _ hs, F.naturality, map_add, LinearMap.add_apply, add_assoc]

abbrev cone : RightModule D where
  C := F.C
  act := F.coneAction
  assoc' := @fun _a _b _c _z y x => Prod.ext (R.assoc' _ y x) (S.assoc' _ y x)

lemma cone_unital {u} (h : R.Unital u) (k : S.Unital u) : F.cone.Unital u := by
  intro a x
  exact Prod.ext (h a _) (k a _)

/-- Commuting projection for the cone operators at homogeneous or nonhomogeneous cycles. -/
private lemma op_pow {x : D.Obj} (f : D.homComplex x x) (h : (D.homComplex x x).d f = 0) (n : ℕ)
    (r : F.C x) : ((CohomologyOperator.rightAction (F.cone.act x x) f h).onC^n) r =
      (((CohomologyOperator.rightAction (R.act x x) f h).onC^n) (Prod.fst r),
      ((CohomologyOperator.rightAction (S.act x x) f h).onC^n) (Prod.snd r)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ',pow_succ' (CohomologyOperator.rightAction (R.act _ _) f h).onC,
      pow_succ' (CohomologyOperator.rightAction (S.act _ _) f h).onC, Module.End.mul_apply, ih]; rfl

lemma nil_cone {x : D.Obj} (F' : (D.homComplex x x).coh)
    (u : LocallyNilpotent (R.cohomologyAction F')) (v : LocallyNilpotent (S.cohomologyAction F')) :
      LocallyNilpotent (F.cone.cohomologyAction F') := by
  obtain ⟨f, h, rfl⟩ := (D.homComplex x x).surj F'
  let p := CohomologyOperator.rightAction (F.cone.act x x) f h
  let a := CohomologyOperator.rightAction (R.act x x) f h
  let b := CohomologyOperator.rightAction (S.act x x) f h
  have pow (n : ℕ) (r : R.C x × S.C x) : (p.onC^n) r = ((a.onC^n) r.1, (b.onC^n) r.2) :=
    F.op_pow f h n r
  refine p.kill_iff.mpr fun r hr => ?_
  let c : R.C x := Prod.fst r
  let y : S.C x := Prod.snd r
  have hx : (R.C x).d c = 0 := neg_eq_zero.mp (congrArg Prod.fst hr)
  obtain ⟨n, t, d⟩ := a.kill_iff.mp u hx
  let r' : F.C x := (p.onC^n) r + (F.C x).d (t, 0)
  have q : r' = ((a.onC^n) c-(R.C x).d t, (b.onC^n) y + F.hom x t) := by
    unfold r'; erw [pow n r]
    apply Prod.ext
    · exact (sub_eq_add_neg ..).symm
    change (b.onC^n) y + (F.hom x t + (S.C x).d 0) = (b.onC^n) y + F.hom x t
    exact congrArg ((b.onC^n) y + ·) (show F.hom x t + (S.C x).d 0 = F.hom x t by simp)
  rw [← d, sub_self] at q
  let y' := (b.onC^n) y + F.hom x t
  have dz : (F.C x).d r' = 0 := by unfold r'; erw [map_add,p.cycle_pow n hr,(F.C x).dd,add_zero]
  have hy : (S.C x).d y' = 0 := by
    rw [q] at dz
    have e : F.hom x 0 + (S.C x).d y' = 0 := congrArg Prod.snd dz
    rwa [CochainMap.map_zero, zero_add] at e
  obtain ⟨m, g, k⟩ := b.kill_iff.mp v hy
  have last : (p.onC^m) r' = (F.C x).d (0, g) := by
    rw [q, pow]; change ((a.onC^m) 0, (b.onC^m) y') = (- (R.C x).d 0, F.hom x 0 + (S.C x).d g)
    rw [k]; simp
  unfold r' at last
  erw [map_add, p.pow_commute] at last
  let cval : F.cone.C x := (0, g)
  refine ⟨m+n, cval - (p.onC^m) (t, 0), ?_⟩
  rw [pow_add, Module.End.mul_apply, map_sub, show (F.cone.C x).d cval = _ from last.symm,
      add_sub_cancel_right]

end RightModule.Morphism

end

end OAI.CategoryTheory.BigradedDG

/-! ## Ungraded chain maps -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

structure UngradedChainMap (X Y : Cochain) where
  f : X →ₗ[ℂ] Y
  chain : ∀ x, Y.d (f x) = f (X.d x)

end

end OAI.CategoryTheory.BigradedDG

/-!
## Ungraded left-module assignments on bars

`UngradedMap` forgets both grading and possibly chain condition but keeps cylinder action.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace LeftModule
variable {D : Semicategory} (L K : LeftModule D)

structure UngradedMap where
  f : ∀ i, L.C i →ₗ[ℂ] K.C i
  naturality : ∀ {a b} x y, f b ((L.act a b).e x y) = (K.act a b).e x (f a y)

variable {L K} (h : L.Morphism K)

def Morphism.toUngradedMap : UngradedMap L K where
  f i := (h.hom i).map
  naturality := @fun a b x y => h.naturality a b x y

namespace UngradedMap
variable {P : LeftModule D} (R : RightModule D)
  (F : UngradedMap L K)

protected def comp (s : UngradedMap P L) : UngradedMap P K where
  f i := (F.f i).comp (s.f i)
  naturality := by simp [s.naturality,F.naturality]

protected def zero (L K : LeftModule D) : UngradedMap L K where
  f _ := 0
  naturality := by simp

def onTail : ∀ n i, L.T n i →ₗ[ℂ] K.T n i
  | 0 => F.f
  | n+1 => fun b => TensorSum.extendL (fun i => (((K.cons n i b).e.flip).comp (onTail n i)).flip)

@[simp] lemma onTail_cons (n b a x y) : F.onTail (n+1) b ((L.cons n a b).e x y) =
    (K.cons n a b).e x (F.onTail n a y) := by rw [onTail]; exact TensorSum.extendL_apply ..

lemma onTail_barWord {n a b} (s : BarWord D n a b) (x) :
    F.onTail n b (s.applyTo L x) = s.applyTo K (F.f a x) := by
  induction s with
  | nil => rfl
  | cons f s h => rw [BarWord.applyTo_cons,BarWord.applyTo_cons,onTail_cons,h]

lemma onTail_act (n a b x y) : F.onTail n b ((L.TailAction n a b).e x y) =
    (K.TailAction n a b).e x (F.onTail n a y) := by
  cases n with
  | zero => exact F.naturality x y
  | succ n =>
    induction y using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [LeftModule.act_cons,F.onTail_cons,F.onTail_cons,LeftModule.act_cons]

lemma onTail_τ (n b x) : F.onTail n b (L.τ n b x) = K.τ n b (F.onTail (n+1) b x) := by
  induction n generalizing b with
  | zero =>
    induction x using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [L.τ_zero,F.onTail_act,F.onTail_cons,K.τ_zero]
  | succ n h =>
    induction x using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [L.τ_cons, F.onTail_cons,K.τ_cons, map_sub,F.onTail_act, F.onTail_cons,h]

local notation "X" => R.barData L
local notation "Y" => R.barData K

def layer (n) : (X).layer n →ₗ[ℂ] (Y).layer n :=
  TensorSum.extendL (fun i => ((((Y).pairLayer n i).e.flip).comp (F.onTail n i)).flip)

lemma layer_box (n b x y) : F.layer R n (((X).pairLayer n b).e x y) =
    ((Y).pairLayer n b).e x (F.onTail n b y) := TensorSum.extendL_apply ..

lemma layer_first (n b x y) : F.layer R n (((X).first n b).e x y) =
    ((Y).first n b).e x (F.onTail (n+1) b y) := by
  induction y using L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [BarData.first_cons,F.layer_box R,F.onTail_cons,BarData.first_cons]

lemma layer_face (n x) : F.layer R n ((X).faceSum n x) = (Y).faceSum n (F.layer R (n+1) x) := by
  induction x using (X).layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box => rw [BarData.face_pairLayer,F.layer_box R,BarData.face_pairLayer,map_sub,F.layer_first R,F.layer_box R,F.onTail_τ]

def total : (X).bar →ₗ[ℂ] (Y).bar :=
  (X).lengthComplex.caseL (fun n => ((Y).inc n).comp (F.layer R n))

lemma total_inc (n x) : F.total R ((X).inc n x) = (Y).inc n (F.layer R n x) :=
  (X).lengthComplex.caseL_inc ..

lemma layer_word {n a b} (s : BarWord D n a b) (z x) : F.layer R n ((X).word s z x) =
    (Y).word s z (F.f a x) := by rw [BarData.word_pairLayer, BarData.word_pairLayer, F.layer_box R,F.onTail_barWord]

lemma total_word {n a b} (s : BarWord D n a b) (z x) : F.total R ((X).inc n ((X).word s z x)) =
    (Y).inc n ((Y).word s z (F.f a x)) := by rw [total_inc,layer_word]

variable (G : UngradedMap L K)

def differentialRel := ∀ i x, (K.C i).d (F.f i x) = F.f i ((L.C i).d x) + G.f i ((L.C i).parity x)

lemma differentialRel_onTail (w : F.differentialRel G) (n i x) : (K.T n i).d (F.onTail n i x) =
    F.onTail n i ((L.T n i).d x) + G.onTail n i ((L.T n i).parity x) := by
  induction n generalizing i with
  | zero => exact w i x
  | succ n ih =>
    induction x using L.cons_induction with
    | _zero => simp
    | _add => simp only [map_add, *]; abel
    | _cons => rw [onTail_cons,Pairing.deriv,Pairing.deriv,Pairing.parity_e,map_add, ih, map_add,onTail_cons,
        onTail_cons, onTail_cons, add_assoc]

lemma differentialRel_layer (w : F.differentialRel G) (n x) : ((Y).layer n).d (F.layer R n x) =
    (F.layer R n) (((X).layer n).d x) + (G.layer R n) (((X).layer n).parity x) := by
  induction x using (X).layer_induction with
  | _zero => simp
  | _add => simp only [map_add, *]; abel
  | _box => rw [layer_box, Pairing.deriv, Pairing.deriv, Pairing.parity_e,map_add,layer_box,layer_box,layer_box,
      F.differentialRel_onTail G w, map_add, add_assoc]

lemma parity_layer (n x) : (X).bar.parity ((X).inc n x) =
    (-1 : ℂ)^n • (X).inc n (((X).layer n).parity x) := (X).lengthComplex.parity_inc ..

lemma differentialRel_total (w : F.differentialRel G) (x) : (Y).bar.d (F.total R x) =
    (F.total R) ((X).bar.d x) + (G.total R) ((X).bar.parity x) := by
  induction x using (X).bar_induction with
  | _zero => simp
  | _add => simp only [map_add, *]; abel
  | _word n a b s z k =>
    rw [total_inc, parity_layer, map_smul, total_inc]
    cases n with
    | zero => rw [BarData.d_inc_zero,BarData.d_inc_zero,total_inc,F.differentialRel_layer R G w, map_add,pow_zero,one_smul]
    | succ n => rw [BarData.d_inc_succ,BarData.d_inc_succ,F.differentialRel_layer R G w,map_add,map_add,map_smul,
        total_inc, total_inc, F.layer_face R, smul_add, add_assoc]

lemma comp_total (s : UngradedMap P L) (x) : (F.comp s).total R x = F.total R (s.total R x) := by
  induction x using (R.barData P).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word => rw [total_word,total_word,total_word]; rfl

lemma zero_total (R : RightModule D) (x) : (UngradedMap.zero L K).total R x = 0 := by
  induction x using (R.barData L).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word => rw [total_word]; simp [UngradedMap.zero]

protected def mapU (c : ∀ i x, (K.C i).d (F.f i x) = F.f i ((L.C i).d x)) :
    UngradedChainMap (X).bar (Y).bar where
  f := F.total R
  chain x := by rw [F.differentialRel_total R (UngradedMap.zero L K) (fun i x => by simp [UngradedMap.zero, c]),
    zero_total, add_zero]

lemma inverse_of (G : UngradedMap K L) (h : ∀ i x, G.f i (F.f i x) = x) (x) :
    G.total R (F.total R x) = x := by
  induction x using (X).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word => rw [total_word,total_word,h]

end UngradedMap
namespace Morphism
variable (R : RightModule D)

lemma barMap_eq_total (x) : h.toUngradedMap.total R x = (h.barMap R).onBar x := by
  induction x using (R.barData L).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word => rw [UngradedMap.total_word,Induced.runWord]; rfl

protected def comp {K P : LeftModule D} (h : K.Morphism P) (f : L.Morphism K) : L.Morphism P where
  hom i := (h.hom i).comp (f.hom i)
  naturality := by simp [h.naturality,f.naturality]

end Morphism
end LeftModule

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

variable {D : Semicategory}

namespace Cochain
variable {A B : Cochain} (p : Hom A B)

def twistedCone : Cochain := Cochain.bundle
 ({p.cone with
   d := (A.d.comp (LinearMap.fst ℂ A B)).prod ((p.map.comp A.parity).coprod B.d)
   d_mem := @fun i x h => by
     have e := p.mem_cone_component.mp h
     exact p.mem_cone_component.mpr ⟨A.cx.d_mem e.1, (B.G _).add_mem (p.preservesDegree (by
       change A.parity (Prod.fst x) ∈ _
       rw [A.parity_G e.1]; exact (A.G _).smul_mem _ e.1)) (B.cx.d_mem e.2)⟩
   d_sq := fun x => by
     change (A.d (A.d x.1), p (A.parity (A.d x.1)) + B.d (p (A.parity x.1)+B.d x.2)) = 0
     rw [A.parity_d, CochainMap.map_neg, map_add, A.dd, B.dd, add_zero, ← CochainMap.commute_d]; simp
  } : Complex ℂ (A × B))

lemma twistedCone_apply (x : A × B) :
    (twistedCone p).d x = (A.d x.1, p (A.parity x.1)+B.d x.2) := rfl

lemma twistedCone_G {i} (x : A × B) : x ∈ (twistedCone p).G i ↔ x.1 ∈ A.G (i+step) ∧ x.2 ∈ B.G i :=
  p.mem_cone_component

def coneSign : (twistedCone p) →ₗ[ℂ] A × B := A.parity.prodMap LinearMap.id

lemma coneSign_apply (x : A × B) : coneSign p x = (A.parity x.1, x.2) := rfl

lemma coneSign_twice (x : A × B) : coneSign p (coneSign p x) = x := by
  rw [coneSign_apply, coneSign_apply]; simp

lemma coneSign_d (x : A × B) : coneSign p ((twistedCone p).d x) = p.cone.d (coneSign p x) := by
  rw [twistedCone_apply, p.cone_d_apply, coneSign_apply, coneSign_apply]; simp [A.parity_d, Cochain.d]

def coneIso : Iso (twistedCone p).cx p.cone where
  hom := {
    map := coneSign p
    preservesDegree i x hx := by
      refine p.mem_cone_component.mpr ⟨?_, (p.mem_cone_component.mp hx).2⟩
      change A.parity (Prod.fst x) ∈ _; rw [A.parity_G (p.mem_cone_component.mp hx).1]; exact (A.G _).smul_mem _ (p.mem_cone_component.mp hx).1
    comm := coneSign_d p }
  inv := {
    map := coneSign p
    preservesDegree i x hx := by
      refine (twistedCone_G p _).mpr ⟨?_, (p.mem_cone_component.mp hx).2⟩
      change A.parity (Prod.fst x) ∈ _; rw [A.parity_G (p.mem_cone_component.mp hx).1]; exact (A.G _).smul_mem _ (p.mem_cone_component.mp hx).1
    comm x := by
      have h : p.cone.d x = coneSign p ((twistedCone p).d (coneSign p x)) := by rw [coneSign_d,coneSign_twice]
      rw [h]; exact coneSign_twice p _ }
  inv_hom_apply := coneSign_twice p
  hom_inv_apply := coneSign_twice p

end Cochain

namespace LeftModule.Morphism
variable {L K : LeftModule D} (f : L.Morphism K)

abbrev TwistedCone := fun i => Cochain.twistedCone (f.hom i)

def pairConeL (a b) : D.homComplex a b →ₗ[ℂ] f.TwistedCone a →ₗ[ℂ] f.TwistedCone b :=
  (LinearMap.prodMapLinear ℂ _ _ _ _ ℂ).comp ((L.act a b).e.prod (K.act a b).e)

open Cochain

def pairCone (a b) : Pairing (D.homComplex a b) (f.TwistedCone a) (f.TwistedCone b) where
  e := f.pairConeL a b
  deg i j x y hx hy := by
    have e := (twistedCone_G (f.hom a) _).mp hy
    refine (twistedCone_G _ _).mpr ⟨?_, (K.act a b).deg hx e.2⟩
    rw [add_assoc]; exact (L.act a b).deg hx e.1
  diff i x hx t := by
    let p : L.C a × K.C a := t
    have h : ∀ w, (K.act a b).e ((D.homComplex a b).parity x) w = sign ℂ i • (K.act a b).e x w := by
      intro w; rw [(D.homComplex a b).parity_G hx, map_smul, LinearMap.smul_apply]
    apply Prod.ext
    · exact (L.act a b).diff hx p.1
    change f.hom b ((L.C b).parity ((L.act a b).e x p.1)) + (K.C b).d ((K.act a b).e x p.2) =
      (K.act a b).e ((D.homComplex a b).d x) p.2 + sign ℂ i • (K.act a b).e x (f.hom a ((L.C a).parity p.1)+(K.C a).d p.2)
    rw [Pairing.deriv, Pairing.parity_e, f.naturality, map_add, smul_add, h, h]; abel

def coneL : LeftModule D where
  C := f.TwistedCone
  act := f.pairCone
  assoc' := @fun _a _b _c y x k => Prod.ext (L.assoc' y x (Prod.fst k)) (K.assoc' y x (Prod.snd k))

lemma cone_unital {u} (h : L.Unital u) (k : K.Unital u) : f.coneL.Unital u :=
  fun a _x => Prod.ext (h a _) (k a _)

/-- Ungraded inclusions and projections. -/
def includeSource : UngradedMap L f.coneL where
  f _ := LinearMap.inl ..
  naturality := @fun a b x _y => Prod.ext rfl (map_zero ((K.act a b).e x)).symm

def includeTarget : UngradedMap K f.coneL where
  f _ := LinearMap.inr ..
  naturality := @fun a b x _y => Prod.ext (map_zero ((L.act a b).e x)).symm rfl

def projectSource : UngradedMap f.coneL L where
  f _ := LinearMap.fst ..
  naturality := @fun _ _ _ _ => rfl

def projectTarget : UngradedMap f.coneL K where
  f _ := LinearMap.snd ..
  naturality := @fun _ _ _ _ => rfl

lemma projectSource_includeSource (i x) : f.projectSource.f i (f.includeSource.f i x) = x := rfl

lemma projectTarget_includeSource (i x) : f.projectTarget.f i (f.includeSource.f i x) = 0 := rfl

lemma projectSource_includeTarget (i x) : f.projectSource.f i (f.includeTarget.f i x) = 0 := rfl

lemma projectTarget_includeTarget (i x) : f.projectTarget.f i (f.includeTarget.f i x) = x := rfl

lemma sum_project (i x) :
    f.includeSource.f i (f.projectSource.f i x) + f.includeTarget.f i (f.projectTarget.f i x) = x :=
  Prod.ext (add_zero _) (zero_add _)

end LeftModule.Morphism

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {D : Semicategory}
namespace LeftModule.Morphism
variable {L K : LeftModule D} (R : RightModule D) (w : L.Morphism K)
local notation "X" => BarData.bar (R.barData L)
local notation "Y" => BarData.bar (R.barData K)
local notation "C" => BarData.bar (R.barData w.coneL)

def assemble : (X × Y) →ₗ[ℂ] C := (w.includeSource.total R).coprod (w.includeTarget.total R)

def parts : C →ₗ[ℂ] X × Y := (w.projectSource.total R).prod (w.projectTarget.total R)

lemma assemble_apply (x : X × Y) :
    w.assemble R x = w.includeSource.total R x.1 + w.includeTarget.total R x.2 := rfl

lemma assemble_parts (x : C) : w.assemble R (w.parts R x) = x := by
  induction x using (R.barData w.coneL).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word =>
    rw [assemble_apply]
    simp only [parts, LinearMap.prod_apply, Function.prod]
    rw [w.projectSource.total_word, w.projectTarget.total_word, w.includeSource.total_word,
        w.includeTarget.total_word]
    rw [← map_add, ← map_add, sum_project]

lemma parts_left (x : X) : w.parts R (w.includeSource.total R x) = (x, 0) := by
  apply Prod.ext
  · exact w.includeSource.inverse_of _ w.projectSource w.projectSource_includeSource x
  change w.projectTarget.total R (w.includeSource.total R x) = 0
  induction x using (R.barData L).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word => rw [UngradedMap.total_word,UngradedMap.total_word,w.projectTarget_includeSource,map_zero,map_zero]

lemma parts_right (x : Y) : w.parts R (w.includeTarget.total R x) = (0, x) := by
  apply Prod.ext
  · change w.projectSource.total R (w.includeTarget.total R x) = 0
    induction x using (R.barData K).bar_induction with
    | _zero => simp
    | _add => simp [*]
    | _word => rw [UngradedMap.total_word,UngradedMap.total_word,w.projectSource_includeTarget,map_zero,map_zero]
  exact w.includeTarget.inverse_of _ w.projectTarget w.projectTarget_includeTarget x

lemma parts_assemble (x : X × Y) : w.parts R (w.assemble R x) = x := by
  rw [assemble_apply, map_add, w.parts_left, w.parts_right]; simp

private lemma includeTarget_commutes (i x) :
    (w.coneL.C i).d (w.includeTarget.f i x) = w.includeTarget.f i ((K.C i).d x) :=
  Prod.ext (map_zero (L.C i).d) (by change w.hom _ ((L.C i).parity 0) + (K.C i).d x = (K.C i).d x; simp)

private lemma d_includeSource :
    w.includeSource.differentialRel (w.includeTarget.comp w.toUngradedMap) :=
  fun i x => by
  apply Prod.ext (add_zero _).symm
  change w.hom i ((L.C i).parity x) + (K.C i).d 0 = 0 + _
  rw [map_zero, add_zero, zero_add]; rfl

lemma assemble_d (x : X × Y) :
    (C).d (w.assemble R x) = w.assemble R ((Cochain.twistedCone (w.barMap R).onBar).d x) := by
  rw [Cochain.twistedCone_apply, assemble_apply, assemble_apply, map_add]
  change _ = w.includeSource.total R ((X).d x.1) +
    w.includeTarget.total R ((w.barMap R).onBar ((X).parity x.1)+(Y).d x.2)
  rw [w.includeSource.differentialRel_total R _ w.d_includeSource, UngradedMap.comp_total,
      Morphism.barMap_eq_total,
    show (C).d (w.includeTarget.total R x.2) = _ from (w.includeTarget.mapU R w.includeTarget_commutes).chain _, map_add]
  exact add_assoc ..

end LeftModule.Morphism

end

end OAI.CategoryTheory.BigradedDG

/-! ## Translate the grading at a terminal leg -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {D : Semicategory}

namespace Cochain
variable (A : Cochain)
/-- Move every vector of degree i to i-p. Keeps d unchanged (sign-adjusted, convenient for
shifting at the right end of a tensor). -/
abbrev shiftDown (p : Degree) : Cochain := Cochain.bundle
 ({A.cx with
   toGrading := A.cx.translate (-p)
   d_mem := by
     intro i x hx; change x ∈ A.G (i- -p) at hx
     have h := A.cx.d_mem hx
     rw [sub_neg_eq_add, add_right_comm, ← sub_neg_eq_add] at h
     exact h } : Complex ℂ A)

lemma shiftDown_G {i p x} : x ∈ (A.shiftDown p).G i ↔ x ∈ A.G (i+p) := by
  change x ∈ A.G (i- -p) ↔ _; rw [sub_neg_eq_add]

end Cochain

namespace LeftModule
variable (L : LeftModule D)

def pairDown (p : Degree) (a b) :
    Pairing (D.homComplex a b) ((L.C a).shiftDown p) ((L.C b).shiftDown p) where
  e := (L.act a b).e
  deg i j _ _ hx hy := (Cochain.shiftDown_G _).mpr (by
    rw [add_assoc]
    exact (L.act a b).deg hx ((Cochain.shiftDown_G _).mp hy))
  diff _ _ hx y := (L.act _ _).diff hx y

abbrev shiftDown (p : Degree) : LeftModule D where
  C i := (L.C i).shiftDown p
  act := L.pairDown p
  assoc' := @fun _ _ _ => L.assoc'

lemma unit_down {u} (h : L.Unital u) (p : Degree) : (L.shiftDown p).Unital u := fun i y => h i y

end LeftModule

end

end OAI.CategoryTheory.BigradedDG
