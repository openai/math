module
import OAI.NumberTheory.Transcendence.Deep.Et.Detect

public import OAI.NumberTheory.Transcendence.Et.RelativeCup
public import OAI.NumberTheory.Transcendence.Et.RelativeFiber
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SmoothStrict
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen

/-!
# Proper base change and generization in a family of pairs
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

open Limits Et Function

@[expose] public section

structure Family (S : Scheme.{0}) where
  P : SchPair
  p : P.X ⟶ S
  proper : IsProper p

namespace Family

attribute [instance] proper

variable {S T : Scheme.{0}}

structure BaseChange (A : Family S) (B : Family T) (u : T ⟶ S) where
  f : B.P.Hom A.P
  pb : IsPullback f.map B.p A.p u
  pre : f.map ⁻¹' A.P.boundary = B.P.boundary

variable {A : Family S} {B : Family T} {u : T ⟶ S}

def Good (A : Family S) : Prop :=
  Smooth A.p ∧ ∃ (D : Scheme.{0}) (j : D ⟶ A.P.X), IsClosedImmersion j ∧
    Set.range j = A.P.boundary ∧ Smooth (j ≫ A.p)

abbrev R (A : Family S) (n : ℕ) := (EtSite.map A.p).Rpush (A.P.F (ZMod n))

abbrev R' (A : Family S) (n : ℕ) (i : ℤ) := (A.R n).H i

lemma exists_bc (A : Family S) (u : T ⟶ S) :
    ∃ B, Nonempty (BaseChange A B u) :=
  ⟨⟨A.P.preimage (pullback.fst A.p u), pullback.snd A.p u,
      inferInstanceAs (IsProper (pullback.snd A.p u))⟩,
   ⟨⟨A.P.preimageHom _, .of_hasPullback .., rfl⟩⟩⟩

lemma Good.bc (h : A.Good) (e : BaseChange A B u) : B.Good := by
  obtain ⟨hp,D,j,hj,w,hs⟩ := h
  exact ⟨MorphismProperty.of_isPullback e.pb hp, _,
    pullback.snd j e.f.map, inferInstance,
    by rw [Scheme.Pullback.range_snd, w, e.pre],
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback ..).paste_vert e.pb) hs⟩

lemma boundedBelow (A : Family S) (n : ℕ) : (A.P.F (ZMod n)).BoundedBelow :=
  (A.P.sub _).boundedBelow_cx ⟨_, coeff_isGE _ _⟩

def germ (A : Family S) (n : ℕ) (i : ℤ) (x : S.GeomPt) :
    A.P.H (ZMod n) i →+ (A.R' n i).stalk x :=
  ((EtSite.map A.p).toStalk (A.P.F (ZMod n)) x).H i

namespace BaseChange

variable (e : BaseChange A B u) (n : ℕ)

@[implicit_reducible] def map (i : ℤ) : (A.R' n i).Arrow (B.R' n i) :=
  ((e.f.arrow (ZMod n)).Rpush _ _ _ (EtSite.cart e.pb)).H i

lemma germ_map (i : ℤ) (x : T.GeomPt) (v) :
    (e.map n i).app x (A.germ n i (x.push u) v) =
      B.germ n i x (e.f.pull (ZMod n) i v) :=
  Cx.square_H_apply ((e.f.arrow (ZMod n)).toStalk (EtSite.cart e.pb) x) v

lemma bijective [NeZero n] [EtProperBaseChange.{0}] (i : ℤ) (x : T.GeomPt) :
    Bijective ((e.map n i).app x) := by
  have t := EtProperBaseChange.bc e.pb (A.boundedBelow n)
    (CxSh.KilledBy.of_scalar.isTorsion (NeZero.pos n))
  refine t.arrow (e.f.arrow (ZMod n)) rfl ?_ x i
  intro p k
  refine ⟨fun a b h => Subtype.ext (by have := congrArg Subtype.val h; exact this), fun a => ?_⟩
  exact ⟨⟨a.val, fun h => a.property (not_not.mpr (e.pre ▸ not_not.mp h))⟩, rfl⟩


end BaseChange

lemma germ_global (A : Family S) (n : ℕ) (i : ℤ) (v : A.P.H (ZMod n) i) :
    (A.R' n i).sheets.Global (fun x => A.germ n i x v) := by
  simp only [germ,Geom.toStalk,Geom.pushToStalk,Cx.Hom.comp_H,AddMonoidHom.comp_apply]
  exact ((A.R n).toH (.const _ Unit) i _).isGlobal

variable {K : Type} [Field K] [IsAlgClosed K]

lemma germ_field (A : Family (Sp K)) (n : ℕ) (i : ℤ) (x) :
    Bijective (A.germ n i x) :=
  Geom.toStalk_qiso _ _ (isStrictCenter_field _).etCenter i

variable [EtProperBaseChange.{0}] [EtIntegralBC.{0}] [SmoothGeneric]
  {R : Type} [CommRing R] [StrictHenselian R]
  {n : ℕ} [NeZero n]

lemma Good.smoothStrict {C : Family (Sp R)} (h : C.Good) {Y : Family (Sp K)}
    {u : Sp K ⟶ Sp R} (e : BaseChange C Y u) (hn : IsUnit (n : R)) (i : ℤ) :
    Bijective (e.f.pull (ZMod n) i) := by
  obtain ⟨_,D,j,_,r,_⟩ := h
  have c := IsPullback.of_hasPullback j e.f.map
  have t : Set.range (pullback.snd j e.f.map) = Y.P.boundary := by
    rw [Scheme.Pullback.range_snd,r,e.pre]
  apply (Y.P.qiso_toFiber (ZMod n) _ t).cancel_left _ i
  rw [e.f.toFiber_map _ t r _ c.w]
  exact (Cx.fiber.qiso_map _ (Mu.smoothStrict e.pb hn)
    (Mu.smoothStrict (c.paste_vert e.pb) hn)).comp (C.P.qiso_toFiber _ _ _)

omit [EtProperBaseChange.{0}] [EtIntegralBC.{0}] [SmoothGeneric] in
private lemma via {X Y : Type*} {f g : X → Y} (hf : Bijective f) (w : ∀ x, f x = g x) :
    Bijective g := funext w ▸ hf

lemma Good.germ_strict {C : Family (Sp R)} (h : C.Good)
    (hn : IsUnit (n : R)) (i : ℤ) (x) : Bijective (C.germ n i x) := by
  obtain ⟨Y,⟨e⟩⟩ := C.exists_bc x.hom
  let t : x.Lift x.hom := ⟨𝟙 _, Category.id_comp _⟩
  rw [← t.push_up, ← (e.bijective n i t.up).of_comp_iff']
  exact via ((Y.germ_field n i t.up).comp (h.smoothStrict e hn i))
    (fun v => (e.germ_map n i t.up v).symm)

omit [EtIntegralBC.{0}] [SmoothGeneric] in
lemma BaseChange.gen (e : BaseChange A B u) (i : ℤ)
    {x y} (g : (EtSite T).Gen x y) (b : Bijective (g.act (B.R' n i).sheets))
    (p q) (ex : x.push u = p) (ey : y.push u = q) :
    Bijective ((g.send (EtSite.map u) p q ex ey).act (A.R' n i).sheets) := by
  subst ex ey
  rw [← (e.bijective n i y).of_comp_iff']
  refine via (b.comp (e.bijective n i x)) fun v => ?_
  change _ = (e.map n i).app y ((g.push (EtSite.map u)).act (A.R' n i).sheets v)
  rw [g.push_act]
  exact g.act_map (e.map n i).map v

lemma Good.gen (h : A.Good) (hn : IsUnit (n : Γ(S, ⊤))) (i : ℤ)
    {x y} (g : (EtSite S).Gen x y) : Bijective (g.act (A.R' n i).sheets) := by
  obtain ⟨C, ⟨e⟩⟩ := A.exists_bc x.locMap
  rw [← g.up_send x.locLift]
  refine e.gen i _ ?_ _ _ _ _
  have m : IsUnit (n : x.O) := by
    simpa using (hn.map x.locMap.appTop.hom).map Sp.global.symm
  rw [← ((h.bc e).germ_strict m i x.locLift.up).of_comp_iff]
  exact via ((h.bc e).germ_strict m i _) fun v =>
    ((g.up x.locLift).act_global (C.germ_global n i v)).symm

end Family
end
end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
