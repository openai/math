module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UltraRing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.BinaryGlue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import Mathlib.AlgebraicGeometry.PointsPi

/-!
# Reduced products and point-lifting tests

For finitely presented schemes, points over a reduced product of local rings agree with
the corresponding reduced product of points (allowing partial elements to account for
empty sets). We use this to spread out geometric properties detected by the existence
or uniqueness of lifts for a class of local tests closed under ultraproducts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
open Filter

variable {X Y : Sch R} {I : Type}

lemma Sch.pi_injective_qs (X : Sch R) [QuasiSeparated X.scheme.hom]
    {A : I → Type} [∀ i, CommRing (A i)] (a : ∀ i, R →+* A i) :
    Function.Injective (fun (x : X.pt (.pi a)) i =>
      X.map (g := a i) (Pi.evalRingHom A i) rfl x) := by
  have := (quasiSeparated_iff_quasiSeparatedSpace X.scheme.hom).mp inferInstance
  intro x y e
  apply (X.model.equiv _).injective
  ext1
  apply pointsPi_injective (fun i => .of (A i))
  funext i
  have h := congrArg (X.model.equiv (a i)) (congrFun e i)
  dsimp only at h
  rw [X.model.naturality, X.model.naturality] at h
  exact congrArg (·.left) h

namespace Ultra

variable (X) (l : Filter I) {A B : I → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
variable (a : ∀ i, R →+* A i)

/-- A point represented on a large set. -/
structure PtRep where
  dom : Large l
  joint : X.pt (part a dom)
  val : ∀ i, i ∈ dom.s → X.pt (a i)
  eval : ∀ i (h : i ∈ dom.s),
    X.map (g := a i) (Pi.evalRingHom _ (⟨i,h⟩ : dom.s)) rfl joint = val i h

namespace PtRep

variable {X l a} (x : PtRep X l a)

def lim : X.pt (base l a) :=
  X.map _ (incl_part a x.dom) x.joint

lemma surj (hX : X.FP) : Function.Surjective (lim : PtRep X l a → _) := by
  have := hX.lfp
  intro z
  obtain ⟨d,y,rfl⟩ := (netBase l a).exists_pt z
  exact ⟨⟨d,y,_,fun _ _ => rfl⟩, rfl⟩

lemma of_total (hX : X.FP) [∀ i, IsLocalRing (A i)] (z : ∀ i, X.pt (a i)) :
    ∃ x : PtRep X l a, ∀ i hi, x.val i hi = z i := by
  have := hX.qc
  obtain ⟨p,hp⟩ := X.pi_surjective_local (fun i : (full l).s => a i) (fun i => z i)
  exact ⟨⟨full l,p,fun i _ => z i, fun i hi => congrFun hp ⟨i,hi⟩⟩, fun _ _ => rfl⟩

variable {d : Large l}

def restrict (h : x.dom ≤ d) : X.pt (part a d) :=
  X.map (restr A h) rfl x.joint

lemma incl_restrict (h : x.dom ≤ d) :
    X.map _ (incl_part a d) (x.restrict h) = x.lim := by
  rw [restrict, X.map_map]
  exact X.map_congr (incl_restr A h) _

lemma re_restrict {e : Large l} (h : x.dom ≤ d) (h' : d ≤ e) :
    X.map (restr A h') rfl (x.restrict h) = x.restrict (h.trans h') := by
  rw [restrict, X.map_map]
  rfl

lemma eval_restrict (h : x.dom ≤ d) (i : I) (hi : i ∈ d.s) :
    X.map (g := a i) (Pi.evalRingHom _ (⟨i,hi⟩ : d.s)) rfl (x.restrict h) = x.val i (h hi) := by
  rw [restrict, X.map_map]
  exact x.eval i _

lemma val_eq (y : PtRep X l a) (hX : X.FP) (h : x.lim = y.lim) :
    ∀ᶠ i in l, ∃ hx hy, x.val i hx = y.val i hy := by
  have := hX.lfp
  obtain ⟨d,hx,hy⟩ := directed_of (· ≤ · : Large l → Large l → Prop) x.dom y.dom
  rw [← x.incl_restrict hx, ← y.incl_restrict hy] at h
  obtain ⟨e,he,p⟩ := (netBase l a).exists_pt_eq h
  have p' : x.restrict (hx.trans he) = y.restrict (hy.trans he) := by
    rw [← x.re_restrict hx he, ← y.re_restrict hy he]
    exact p
  exact e.eventually.mono fun i hi => ⟨_,_, (x.eval_restrict _ i hi).symm.trans
    (p' ▸ y.eval_restrict _ i hi)⟩

lemma lim_eq (y : PtRep X l a) (hX : X.FP)
    (h : ∀ᶠ i in l, ∀ hx hy, x.val i hx = y.val i hy) :
    x.lim = y.lim := by
  have := hX.qs
  let d : Large l := ⟨_, x.dom.eventually.and (y.dom.eventually.and h)⟩
  have hx : x.dom ≤ d := fun _ hi => hi.1
  have hy : y.dom ≤ d := fun _ hi => hi.2.1
  rw [← x.incl_restrict hx, ← y.incl_restrict hy]
  apply congrArg
  apply X.pi_injective_qs (fun i : d.s => a i)
  exact funext fun i => (x.eval_restrict hx _ i.property).trans
    ((i.property.2.2 _ _).trans (y.eval_restrict hy _ i.property).symm)

@[instance_reducible]
def app (u : X ⟶ Y) : PtRep Y l a where
  dom := x.dom
  joint := u.app _ x.joint
  val i h := u.app _ (x.val i h)
  eval i h := by rw [← x.eval, u.naturality]

lemma lim_app (u : X ⟶ Y) : (x.app u).lim = u.app _ x.lim :=
  (u.naturality _ _ _).symm

variable {b : ∀ i, R →+* B i} (f : ∀ i, A i →+* B i)
    (w : ∀ i, (f i).comp (a i) = b i)

lemma mapPart_comp (d : Large l) (w : ∀ i, (f i).comp (a i) = b i) :
    (mapPart f d).comp (part a d) = part b d := by
  ext r i
  exact RingHom.congr_fun (w i) r

@[instance_reducible]
def push : PtRep X l b where
  dom := x.dom
  joint := X.map _ (mapPart_comp f _ w) x.joint
  val i h := X.map _ (w i) (x.val i h)
  eval i h := by rw [← x.eval, X.map_map, X.map_map]; rfl

lemma lim_push : (x.push f w).lim = X.map _ (map_base l f w) x.lim := by
  change X.map _ (incl_part b x.dom) (X.map _ (mapPart_comp f _ w) x.joint) = _
  rw [lim, X.map_map, X.map_map]
  exact X.map_congr (incl_mapPart f _) _

end PtRep
end Ultra

/-- A class of local test maps. -/
structure LiftTest where
  good : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop

namespace LiftTest

variable (P : LiftTest) {A B : Type} [CommRing A] [CommRing B]

/-- Stability on local tests under ultraproducts. -/
def Stable : Prop :=
  ∀ (I : Type) (l : Ultrafilter I)
    {A B : I → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (A i)] [∀ i, IsLocalRing (B i)] (f : ∀ i, A i →+* B i),
    (∀ i, P.good (f i)) → P.good (Ultra.map (l : Filter I) f)

def LiftAt (u : X ⟶ Y) {a : R →+* A} {b : R →+* B}
    (f : A →+* B) (w : f.comp a = b) : Prop :=
  ∀ (y : Y.pt a) (x : X.pt b), u.app b x = Y.map f w y →
    ∃ z : X.pt a, u.app a z = y ∧ X.map f w z = x

def UniqueAt (u : X ⟶ Y) {a : R →+* A} {b : R →+* B}
    (f : A →+* B) (w : f.comp a = b) : Prop :=
  ∀ x y : X.pt a, u.app a x = u.app a y → X.map f w x = X.map f w y → x = y

/-- Existence of lifts against local tests. -/
def Lift (u : X ⟶ Y) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B), P.good f → ∀ a : R →+* A, LiftAt u (a := a) f rfl

variable {P} {u : X ⟶ Y} in
lemma Lift.bc (h : P.Lift u) (i : R →+* S) : P.Lift (u.bc i) :=
  fun _ _ _ _ _ _ f hf a => h _ _ f hf (a.comp i)

variable {P} {u : X ⟶ Y} in
lemma Lift.of_factor [IsLocalRing A] [IsLocalRing B] {i : R →+* S}
    (h : P.Lift (u.bc i)) {a : R →+* A} {b : R →+* B} (g : S →+* A)
    (hg : g.comp i = a) (f : A →+* B) (hf : P.good f) (w : f.comp a = b) :
    LiftAt u f w := by
  subst a b
  exact h _ _ f hf g

/-- Uniqueness of lifts against local tests. -/
def Unique (u : X ⟶ Y) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B), P.good f → ∀ a : R →+* A, UniqueAt u (a := a) f rfl

variable {P} {u : X ⟶ Y} in
lemma Unique.bc (h : P.Unique u) (i : R →+* S) : P.Unique (u.bc i) :=
  fun _ _ _ _ _ _ f hf a => h _ _ f hf (a.comp i)

variable {P} {u : X ⟶ Y} in
lemma Unique.of_factor [IsLocalRing A] [IsLocalRing B] {i : R →+* S}
    (h : P.Unique (u.bc i)) {a : R →+* A} {b : R →+* B} (g : S →+* A)
    (hg : g.comp i = a) (f : A →+* B) (hf : P.good f) (w : f.comp a = b) :
    UniqueAt u f w := by
  subst a b
  exact h _ _ f hf g

open Ultra

variable (hX : X.FP) (hY : Y.FP) (u : X ⟶ Y)
variable {A' B' : I → Type} [∀ i, CommRing (A' i)] [∀ i, CommRing (B' i)]
  [∀ i, IsLocalRing (A' i)] [∀ i, IsLocalRing (B' i)] (l : Filter I)
  {a : ∀ i, R →+* A' i} {b : ∀ i, R →+* B' i} (f : ∀ i, A' i →+* B' i)
  (w : ∀ i, (f i).comp (a i) = b i)

include hX hY

lemma exists_liftAt [l.NeBot] (h : LiftAt u _ (map_base l f w)) :
    ∃ i, LiftAt u _ (w i) := by
  by_contra! bad
  unfold LiftAt at bad
  push Not at bad
  choose y x e fail using bad
  obtain ⟨x',hx⟩ := PtRep.of_total (l := l) hX x
  obtain ⟨y',hy⟩ := PtRep.of_total (l := l) hY y
  have E : (x'.app u).lim = (y'.push f w).lim := by
    apply PtRep.lim_eq _ _ hY
    apply Eventually.of_forall
    intro i hx' hy'
    change u.app _ (x'.val i hx') = Y.map _ (w i) (y'.val i hy')
    rw [hx, hy, e]
  rw [PtRep.lim_app, PtRep.lim_push] at E
  obtain ⟨z,hzy,hzx⟩ := h _ _ E
  obtain ⟨z',rfl⟩ := PtRep.surj hX z
  rw [← PtRep.lim_app] at hzy
  rw [← z'.lim_push f w] at hzx
  obtain ⟨i,⟨hz,hy',ey⟩,_,hx',ex⟩ := ((PtRep.val_eq _ _ hY hzy).and
    (PtRep.val_eq _ _ hX hzx)).exists
  exact fail i (z'.val i hz) (ey.trans (hy i hy')) (ex.trans (hx i hx'))

omit [∀ i, IsLocalRing (B' i)] in
lemma exists_uniqueAt [l.NeBot] (h : UniqueAt u _ (map_base l f w)) :
    ∃ i, UniqueAt u _ (w i) := by
  by_contra! bad
  unfold UniqueAt at bad
  push Not at bad
  choose x y e₁ e₂ fail using bad
  obtain ⟨x',hx⟩ := PtRep.of_total (l := l) hX x
  obtain ⟨y',hy⟩ := PtRep.of_total (l := l) hX y
  have E₁ : (x'.app u).lim = (y'.app u).lim := by
    apply PtRep.lim_eq _ _ hY
    apply Eventually.of_forall
    intro i hx' hy'
    change u.app _ (x'.val i hx') = u.app _ (y'.val i hy')
    rw [hx, hy, e₁]
  have E₂ : (x'.push f w).lim = (y'.push f w).lim := by
    apply PtRep.lim_eq _ _ hX
    apply Eventually.of_forall
    intro i hx' hy'
    change X.map _ (w i) (x'.val i hx') = X.map _ (w i) (y'.val i hy')
    rw [hx, hy, e₂]
  rw [PtRep.lim_app, PtRep.lim_app] at E₁
  rw [PtRep.lim_push, PtRep.lim_push] at E₂
  obtain ⟨i,hx',hy',e⟩ := (PtRep.val_eq _ _ hX (h _ _ E₁ E₂)).exists
  rw [hx, hy] at e
  exact fail i e

end LiftTest

structure LiftTest.Arrow (P : LiftTest) (R : Type) [CommRing R] where
  A : Type
  B : Type
  [rA : CommRing A]
  [rB : CommRing B]
  [lA : IsLocalRing A]
  [lB : IsLocalRing B]
  f : A →+* B
  good : P.good f
  a : R →+* A

attribute [instance] LiftTest.Arrow.rA LiftTest.Arrow.rB LiftTest.Arrow.lA LiftTest.Arrow.lB

namespace RingNet.Base

variable [Preorder I] [IsDirectedOrder I] [Nonempty I] {D : RingNet I S}
variable {a : R →+* S} (b : D.Base a) (hX : X.FP) (hY : Y.FP)
  (u : X ⟶ Y) {P : LiftTest} (hp : P.Stable)
include hX hY hp

open LiftTest Ultra

lemma exists_lift_test {A B : I → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (A i)] [∀ i, IsLocalRing (B i)]
    (f : ∀ i, A i →+* B i) (hf : ∀ i, P.good (f i)) (g : ∀ i, D.obj i →+* A i)
    (h : P.Lift (u.bc a)) :
    ∃ i, LiftAt u (a := (g i).comp (b.of i)) (f i) rfl := by
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop (α := I))
  obtain ⟨F,hF⟩ := b.exists_ultra hl g
  exact exists_liftAt hX hY u (l : Filter I) f (fun _ => rfl) (h.of_factor F hF _ (hp I l f hf) _)

lemma exists_unique_test {A B : I → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (A i)] [∀ i, IsLocalRing (B i)]
    (f : ∀ i, A i →+* B i) (hf : ∀ i, P.good (f i)) (g : ∀ i, D.obj i →+* A i)
    (h : P.Unique (u.bc a)) :
    ∃ i, UniqueAt u (a := (g i).comp (b.of i)) (f i) rfl := by
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop (α := I))
  obtain ⟨F,hF⟩ := b.exists_ultra hl g
  exact exists_uniqueAt hX hY u (l : Filter I) f (fun _ => rfl) (h.of_factor F hF _ (hp I l f hf) _)

lemma eventually_lift (h : P.Lift (u.bc a)) :
    ∀ᶠ i in atTop, P.Lift (u.bc (b.of i)) := by
  suffices ∃ i, P.Lift (u.bc (b.of i)) by
    obtain ⟨i,hi⟩ := this
    refine eventually_atTop.mpr ⟨i, fun j hij => ?_⟩
    rw [← b.map_of hij]
    exact hi.bc (D.map hij)
  by_contra! bad
  have fail0 (i) : ∃ t : P.Arrow (D.obj i), ¬LiftAt (u.bc (b.of i)) (a := t.a) t.f rfl := by
    by_contra! hall
    exact bad i (fun A B _ _ _ _ f hf g => hall ⟨A,B,f,hf,g⟩)
  choose t fail using fail0
  obtain ⟨i,hi⟩ := b.exists_lift_test hX hY u hp
    (fun i => (t i).f) (fun i => (t i).good) (fun i => (t i).a) h
  exact fail i hi

lemma eventually_unique (h : P.Unique (u.bc a)) :
    ∀ᶠ i in atTop, P.Unique (u.bc (b.of i)) := by
  suffices ∃ i, P.Unique (u.bc (b.of i)) by
    obtain ⟨i,hi⟩ := this
    refine eventually_atTop.mpr ⟨i, fun j hij => ?_⟩
    rw [← b.map_of hij]
    exact hi.bc (D.map hij)
  by_contra! bad
  have fail0 (i) : ∃ t : P.Arrow (D.obj i), ¬UniqueAt (u.bc (b.of i)) (a := t.a) t.f rfl := by
    by_contra! hall
    exact bad i (fun A B _ _ _ _ f hf g => hall ⟨A,B,f,hf,g⟩)
  choose t fail using fail0
  obtain ⟨i,hi⟩ := b.exists_unique_test hX hY u hp
    (fun i => (t i).f) (fun i => (t i).good) (fun i => (t i).a) h
  exact fail i hi

end RingNet.Base
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
