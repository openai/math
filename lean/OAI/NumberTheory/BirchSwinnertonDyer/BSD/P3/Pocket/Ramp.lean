module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Read
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits.IsLimit.LimitEpi

/-!
# Depth towers of slots and increments

The full slots are limits over finite depths. This then follows for
the increments, defined by kernels. Projections of the increment
towers are epic as the finite-depth transitions are (exact limits).
Likewise epic shrink maps and the critical pair squares persist at
full depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Pocket

variable {C : Type*} [Category* C]

structure Ramp (J : Type) [SmallCategory J] (X : C) where
  obj : J → C
  map : ∀ {i j}, (i ⟶ j) → (obj i ⟶ obj j)
  id (i) : map (𝟙 i) = 𝟙 _
  comp {i j k} (f : i ⟶ j) (g : j ⟶ k) : map (f ≫ g) = map f ≫ map g
  π : ∀ j, X ⟶ obj j
  w {i j} (f : i ⟶ j) : π i ≫ map f = π j

namespace Ramp

variable {J : Type} [SmallCategory J] {X Y Z W : C}
    (R : Ramp J X) (S : Ramp J Y)

abbrev diagram : J ⥤ C := ⟨R.obj,R.map,R.id,R.comp⟩
abbrev cone : Cone R.diagram :=
  ⟨X,⟨R.π, fun _ _ f => (Category.id_comp _).trans (R.w f).symm⟩⟩

def Complete := Nonempty (IsLimit R.cone)

structure Tracks (f : X ⟶ Y) (g : ∀ j, R.obj j ⟶ S.obj j) : Prop where
  nat {i j} (u : i ⟶ j) : R.map u ≫ g j = g i ≫ S.map u
  comm (i) : R.π i ≫ g i = f ≫ S.π i

variable {R S} {f : X ⟶ Y} {g : ∀ j, R.obj j ⟶ S.obj j}

abbrev Tracks.hom (h : R.Tracks S f g) : R.diagram ⟶ S.diagram :=
  ⟨g,@h.nat⟩

lemma Complete.ext (r : R.Complete) {a b : Z ⟶ X}
    (h : ∀ j, a ≫ R.π j = b ≫ R.π j) :
    a = b :=
  r.some.hom_ext h

variable [HasLimitsOfSize.{0,0} C]

def Complete.iso (r : R.Complete) : X ≅ limit R.diagram :=
  r.some.conePointUniqueUpToIso (limit.isLimit _)

@[reassoc] lemma Complete.iso_π (r : R.Complete) (j) :
    r.iso.hom ≫ limit.π R.diagram j = R.π j :=
  limit.lift_π R.cone _

lemma Tracks.iso (h : R.Tracks S f g) (r : R.Complete) (s : S.Complete) :
    r.iso.hom ≫ limMap h.hom = f ≫ s.iso.hom :=
  limit.hom_ext fun i => by
    rw [Category.assoc, limMap_π, Complete.iso_π_assoc, Category.assoc, Complete.iso_π]
    exact h.comm i

lemma Tracks.inv (h : R.Tracks S f g) (r : R.Complete) (s : S.Complete) :
    limMap h.hom ≫ s.iso.inv = r.iso.inv ≫ f := by
  rw [← cancel_epi r.iso.hom, ← Category.assoc, h.iso r s, Category.assoc]
  simp

variable [IsCofiltered J] [Abelian C] [AB5StarOfSize.{0,0} C]

lemma Tracks.epi (h : R.Tracks S f g) (r : R.Complete) (s : S.Complete)
    (e : ∀ j, Epi (g j)) :
    Epi f := by
  have : Epi h.hom := NatTrans.epi_of_epi_app _
  have : Epi (limMap h.hom) := inferInstanceAs (Epi (lim.map h.hom))
  exact epi_of_epi_fac (h.inv r s).symm

lemma Complete.epi (r : R.Complete) (j : J)
    (e : ∀ (i : J) (u : i ⟶ j), Epi (R.map u)) :
    Epi (R.π j) :=
  r.some.epi_π_of_epi_map _ (fun u => e _ u)

omit [Abelian C] in
lemma square {T : Ramp J Z} {U : Ramp J W}
    (r : R.Complete) (s : S.Complete) (t : T.Complete) (u : U.Complete)
    (fg : R.Tracks S f g) {a b c i j k}
    (ai : R.Tracks T a i) (bj : S.Tracks U b j) (ck : T.Tracks U c k)
    (h : ∀ x, IsPullback (g x) (i x) (j x) (k x) ∧ IsPushout (g x) (i x) (j x) (k x)) :
    IsPullback f a b c ∧ IsPushout f a b c := by
  have l : IsPullback fg.hom ai.hom bj.hom ck.hom :=
    .of_forall_isPullback_app (fun x => (h x).1)
  have p : IsPushout fg.hom ai.hom bj.hom ck.hom :=
    .of_forall_isPushout_app (fun x => (h x).2)
  constructor
  · exact (l.map lim).of_iso r.iso.symm s.iso.symm t.iso.symm u.iso.symm
      (fg.inv r s) (ai.inv r t) (bj.inv s u) (ck.inv t u)
  · exact (p.map lim).of_iso r.iso.symm s.iso.symm t.iso.symm u.iso.symm
      (fg.inv r s) (ai.inv r t) (bj.inv s u) (ck.inv t u)

lemma complete (h : ∀ j, Epi (R.π j))
    (detect : ∀ {Z} (a b : Z ⟶ X), (∀ j, a ≫ R.π j = b ≫ R.π j) → a = b) :
    R.Complete := by
  let F := (Functor.const J).obj X
  let q : F ⟶ R.diagram := R.cone.π
  let k : X ⟶ limit R.diagram := limit.lift _ R.cone
  have kk (j) : k ≫ limit.π R.diagram j = R.π j :=
    limit.lift_π R.cone _
  have ep (j) : Epi (q.app j) := h j
  have : Epi q := NatTrans.epi_of_epi_app _
  have : Epi (limMap q) := inferInstanceAs (Epi (lim.map q))
  have : Epi k := by
    let p (i) : limit F ⟶ X := limit.π F i
    have pc {i j} (u : i ⟶ j) : p i = p j :=
      (Category.comp_id _).symm.trans (limit.w F u)
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := J)
    refine epi_of_epi_fac (show p i ≫ k = limMap q from limit.hom_ext (fun j => ?_))
    obtain ⟨_,a,b,_⟩ := IsCofilteredOrEmpty.cone_objs i j
    rw [Category.assoc, kk, ← pc a, pc b, limMap_π]
  have : Mono k := ⟨fun a b e => detect a b fun j => by
    rw [← kk, ← Category.assoc, e, Category.assoc]⟩
  have : IsIso ((limit.isLimit _).lift R.cone) := isIso_of_mono_of_epi k
  exact ⟨(limit.isLimit _).ofPointIso⟩

end Ramp

namespace Pitch

open Stars SharedCat FM

variable [Abelian C] {y : Fielding} (A : Pitch C y) {T U : Shape} {o : ℝ → Window}

/-- Every depth at least the fee. -/
abbrev Index (y : Fielding) := (Set.Ici y.fee)ᵒᵖ

abbrev cash (i : Index y) : WithTop ℝ := ↑i.unop.val
theorem order {i j : Index y} (u : i ⟶ j) :
    cash j ≤ cash i :=
  WithTop.coe_le_coe.mpr (leOfHom u.unop)
theorem ge (i : Index y) :
    (y.fee : WithTop ℝ) ≤ cash i :=
  WithTop.coe_le_coe.mpr i.unop.prop

abbrev down (h : y.Ok T y.fee) : Ramp (Index y) (A.Q T ⊤) where
  obj i := A.Q T (cash i)
  map {i j} _ := A.res T (cash i) T (cash j)
  id i := A.res_id (h.grow (ge i))
  comp f g := ((A.cut (h.grow (ge _)) (order f)).comp
    (A.cut (h.grow (ge _)) (order g))).symm
  π i := A.res T ⊤ T (cash i)
  w f := (A.cut (h.grow (ge _)) le_top).comp
    (A.cut (h.grow (ge _)) (order f))

abbrev rows (h : y.Layer T o y.fee) : Ramp (Index y) (A.K T o ⊤) where
  obj i := A.K T o (cash i)
  map {i j} _ := A.rk o T (cash i) T (cash j)
  id i := A.rk_id (h.grow (ge i))
  comp f g := ((A.depth (h.grow (ge _)) (order f)).comp
    (A.depth (h.grow (ge _)) (order g))).symm
  π i := A.rk o T ⊤ T (cash i)
  w f := (A.depth (h.grow (ge _)) le_top).comp
    (A.depth (h.grow (ge _)) (order f))

lemma tracks (h : y.Layer T o y.fee) (k : y.Layer U o y.fee)
    (p : T.face ⊆ U.face) (r : T.root = U.root) (u : T.Over U.w)
    (free : ∀ i ∈ U.face, i ∉ T.face → o i = 0) :
    (A.rows h).Tracks (A.rows k) (A.rk o T ⊤ U ⊤)
      (fun i => A.rk o T (cash i) U (cash i)) where
  nat {i j} f :=
    ((A.depth (h.grow (ge _)) (order f)).comp
        (A.plays (h.grow (ge j)) (k.grow (ge j)) p r u le_rfl free)).trans
      ((A.plays (h.grow (ge i)) (k.grow (ge i)) p r u le_rfl free).comp
        (A.depth (k.grow (ge _)) (order f))).symm
  comm i :=
    ((A.depth (h.grow (ge _)) le_top).comp
        (A.plays (h.grow (ge i)) (k.grow (ge i)) p r u le_rfl free)).trans
      ((A.plays h.top k.top p r u le_rfl free).comp
        (A.depth (k.grow (ge _)) le_top)).symm

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

/-- Full slot as inverse limit at finite depths. -/
lemma complete (h : y.Ok T y.fee) : (A.down h).Complete := by
  apply Ramp.complete
  · intro i
    rw [FM.epi_iff_surjective]
    intro z
    obtain ⟨x,rfl⟩ := A.surj (h.grow (ge i)) z
    exact ⟨_, ((A.cut (h.grow (ge i)) le_top).read x).trans (congrArg _ (A.via_refl x))⟩
  intro Z a b e
  rw [← sub_eq_zero]
  apply ap_ext
  intro z
  obtain ⟨x,hx⟩ := A.surj h.top (ap (a-b) z)
  rw [ap_zero, ← hx]
  apply A.basic.separate h
  intro d hd
  let i : Index y := .op ⟨d,hd⟩
  have l : ap ((A.down h).π i) (A.read T ⊤ x) = A.read T d x :=
    ((A.cut (h.grow (ge i)) le_top).read x).trans (congrArg _ (A.via_refl x))
  rw [← l,hx, ← ap_comp, Preadditive.sub_comp, e i, sub_self, ap_zero]

-- Coherence of cone vertices and functor objects
set_option backward.isDefEq.respectTransparency false in
lemma complete_rows (h : y.Layer T o y.fee) : (A.rows h).Complete := by
  refine ⟨.ofExistsUnique fun c => ?_⟩
  let k : (A.rows h).Tracks (A.down h.toOk) (A.inc T o ⊤).arrow
      (fun i => (A.inc T o (cash i)).arrow) :=
    ⟨fun f => (A.depth (h.grow (ge _)) (order f)).rk,
     fun i => (A.depth (h.grow (ge i)) le_top).rk⟩
  have l := A.complete h.toOk
  let s : Cone (A.down h.toOk).diagram := ⟨c.pt,c.π ≫ k.hom⟩
  let q : c.pt ⟶ A.Q T ⊤ := l.some.lift s
  have fac (i) : q ≫ (A.down h.toOk).π i = c.π.app i ≫ (A.inc T o (cash i)).arrow :=
    l.some.fac s i
  have f : (A.inc T o ⊤).Factors q := by
    rw [A.factors_inc]
    intro j hj
    apply (A.complete (h.drop hj)).ext
    intro i
    have a := h.grow (ge i)
    rw [Category.assoc, show A.res _ _ _ _ ≫ (A.down (h.drop hj)).π i =
        (A.down h.toOk).π i ≫ A.res T (cash i) (T.set j (o j)) (cash i) from
      ((A.drop h.top hj).comp (A.cut (a.drop hj) le_top)).trans
        ((A.cut a.toOk le_top).comp (A.drop a hj)).symm,
      ← Category.assoc, fac, Category.assoc,
      (A.factors_inc _).mp (Subobject.factors_self _) j hj,
      comp_zero, zero_comp]
  obtain ⟨m,hm⟩ : ∃ m, m ≫ (A.inc T o ⊤).arrow = q := ((A.inc T o ⊤).factors_iff _).mp f
  refine ⟨m, fun i => ?_, fun n hn => ?_⟩
  · rw [← cancel_mono (A.inc T o (cash i)).arrow, Category.assoc,
      k.comm i, ← Category.assoc, hm, fac]
  · rw [← cancel_mono (A.inc T o ⊤).arrow, hm]
    apply l.ext
    intro i
    rw [Category.assoc, ← k.comm i, ← Category.assoc, hn i, fac]

end Pitch

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
