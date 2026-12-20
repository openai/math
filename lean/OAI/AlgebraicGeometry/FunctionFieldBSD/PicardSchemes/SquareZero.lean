module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull

/-!
# Infinitesimal lines

We use the seed's frame class to identify infinitesimal Picard groups
by the units sequence, for a split thickening cut out by a square-zero
element trivializing its conormal.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- Short exact sequence of abelian sheaves across a site isomorphism. -/
private lemma exact_h {S : Site} {T : Site}
    {A : AbSh S} {B : AbSh T} {C : AbSh S}
    (f : A.Arrow B) (g : B.Arrow C)
    (fg : f.base.comp g.base = .id S) (gf : g.base.comp f.base = .id T)
    (hinj : ∀ p, Function.Injective (f.app (g.base p)))
    (hex : ∀ p, Function.Exact (f.app (g.base p)) (g.app p))
    (hs : ∀ p, Function.Surjective (g.app p))
    (h0 : Function.Surjective (g.H 0)) :
    Function.Injective (f.H 1) ∧ Function.Exact (f.H 1) (g.H 1) := by
  let b := g.base.pullAbArrow B
  obtain ⟨u,e⟩ := (b.comp f).exists_vertical fg
  let v := g.hom
  have ses : AbSh.ShortExact u v := by
    refine ⟨fun p => ?_, fun p => ?_, hs⟩
    · change Function.Injective (u.arrow.app p)
      rw [e]
      exact hinj p
    · change Function.Exact (u.arrow.app p) (v.app p)
      rw [e]
      exact hex p
  have eu (i) : u.H i = (b.H i).comp (f.H i) := by
    rw [← AbSh.Hom.arrow_H, e, AbSh.Arrow.comp_H]
  have ev (i) : g.H i = (v.H i).comp (b.H i) := by
    rw [← AbSh.Hom.arrow_H, ← AbSh.Arrow.comp_H]
    rw [show v.arrow.comp b = g from AbSh.Arrow.ext (Geom.comp_id _) (fun _ => .rfl)]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (ses.les.left (show 0 + 1 = 1 from rfl) x).mp
      (by rw [eu, AddMonoidHom.comp_apply, hx, map_zero])
    obtain ⟨z,rfl⟩ := h0 y
    exact (ses.les.right _ _).mpr ⟨b.H 0 z, by rw [ev]; rfl⟩
  · have inj : Function.Injective (b.H 1) := by
      have fac := (g.base.isPull_pullAbArrow B).factor_comp (.id B) f.base gf.symm
      have h := congrArg (fun a => a.H 1) fac
      beta_reduce at h
      rw [AbSh.Arrow.comp_H, AbSh.Arrow.id_H] at h
      exact (show Function.LeftInverse _ (b.H 1) from DFunLike.congr_fun h).injective
    intro x
    rw [ev, AddMonoidHom.comp_apply, ses.les.mid, eu]
    exact exists_congr fun _ => inj.eq_iff

/-! ## Units sequence -/

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

private def unitsMap {X Y : Scheme.{0}} (f : X ⟶ Y) :
    Y.𝒪.unitsAb.Arrow X.𝒪.unitsAb :=
  unitsArr f.map𝒪

variable {X Y Z : Scheme.{0}}

private lemma unitsMap_id :
    unitsMap (𝟙 X) = .id _ := by
  unfold unitsMap
  rw [Scheme.Hom.map𝒪_id]
  exact AbSh.Arrow.ext TopSite.map_id fun _ => .rfl

private lemma unitsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitsMap (f ≫ g) = (unitsMap f).comp (unitsMap g) := by
  unfold unitsMap
  rw [Scheme.Hom.map𝒪_comp]
  exact AbSh.Arrow.ext (TopSite.map_comp g.cts f.cts) fun _ => .rfl

private def toUnits (X : Scheme.{0}) : X.Pic →+ X.𝒪.unitsAb.H 1 :=
  Scheme.Pic.lift (fun L => - frameClass L)
    (fun L M => by rw [frameClass_mul, neg_add])
    (fun _ _ h => congrArg Neg.neg (frameClass_eq_iff.mpr h))

private lemma toUnits_pic (L : X.Line) :
    toUnits X (X.pic L) = - frameClass L :=
  Scheme.Pic.lift_pic ..

private def unitsEquiv (X : Scheme.{0}) : X.Pic ≃+ X.𝒪.unitsAb.H 1 :=
  AddEquiv.ofBijective (toUnits X) (by
    constructor
    · intro x y h
      obtain ⟨L,rfl⟩ := X.pic_surjective x
      obtain ⟨M,rfl⟩ := X.pic_surjective y
      rwa [toUnits_pic, toUnits_pic, neg_inj, frameClass_eq_iff, ← X.pic_eq] at h
    · intro c
      obtain ⟨L,h⟩ := frameClass_surj (-c)
      exact ⟨X.pic L, by rw [toUnits_pic, h, neg_neg]⟩)

private lemma unitsEquiv_naturality (f : X ⟶ Y) (p : Y.Pic) :
    unitsEquiv X (f.picMap p) = (unitsMap f).H 1 (unitsEquiv Y p) := by
  change toUnits X _ = (unitsMap f).H 1 (toUnits Y p)
  obtain ⟨L,rfl⟩ := Y.pic_surjective p
  rw [Scheme.Hom.picMap_pic, toUnits_pic, toUnits_pic, map_neg]
  exact congrArg Neg.neg (frameClass_map f.map𝒪 L).symm

private def nilUnit {R : Type} [CommRing R] (e : R) (h : e * e = 0) :
    R →+ Additive Rˣ :=
  AddMonoidHom.mk'
    (fun a => Additive.ofMul ⟨1 + e*a, 1 - e*a, by linear_combination -a^2*h,
      by linear_combination -a^2*h⟩)
    (fun a b => Additive.toMul.injective (Units.ext (by
      change 1 + e*(a+b) = (1 + e*a) * (1 + e*b)
      linear_combination -a*b*h)))

private def intoUnits (e : X.𝒪.Sections) (h : e * e = 0) :
    X.𝒪.self.ab.Hom X.𝒪.unitsAb where
  app p := nilUnit (R := X.Os p) (e p ()) (congrArg (fun a : X.𝒪.Sections => a p ()) h)
  map := by
    intro U s hs
    let stalkValue (p : X) (a : X.𝒪.self.ab.stalk p) : X.𝒪 p := a
    change X.𝒪.sheets.Good (fun p x => 1 + e p () * stalkValue p (s p x))
    exact X.𝒪.good_add X.𝒪.good_one
      (X.𝒪.good_mul (e.map (Sheets.global_const _ () U)) hs)

/-- The map on cohomology induced by the infinitesimal unit 1+ea. -/
@[no_expose] def nilClass (e : X.𝒪.Sections) (h : e * e = 0) :
    X.OH 1 →+ X.Pic :=
  (unitsEquiv X).symm.toAddMonoidHom.comp ((intoUnits e h).arrow.H 1)

private lemma nilClass_units (e : X.𝒪.Sections) (h : e * e = 0) (x : X.OH 1) :
    unitsEquiv X (nilClass e h x) = (intoUnits e h).arrow.H 1 x :=
  (unitsEquiv X).apply_symm_apply _

lemma nilClass_map (f : X ⟶ Y)
    {e : Y.𝒪.Sections} (h : e * e = 0)
    {d : X.𝒪.Sections} (k : d * d = 0) (he : f.map𝒪.sections e = d) (x : Y.OH 1) :
    f.picMap (nilClass e h x) = nilClass d k (f.pullO 1 x) := by
  subst d
  have sq : (unitsMap f).comp (intoUnits e h).arrow =
      (intoUnits _ k).arrow.comp f.map𝒪.toMod.arrow := by
    refine AbSh.Arrow.ext ?_ fun p => heq_of_eq (AddMonoidHom.ext fun a => ?_)
    · exact (Geom.id_comp _).trans (Geom.comp_id _).symm
    · apply Additive.toMul.injective
      apply Units.ext
      change f.mapOs p (1 + _ * _) = 1 + _ * _
      rw [map_add, map_one]
      exact congrArg (fun b : X.Os p => 1 + b) ((f.mapOs p).map_mul _ _)
  apply (unitsEquiv X).injective
  rw [unitsEquiv_naturality, nilClass_units, nilClass_units,
    ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, sq, AbSh.Arrow.comp_H]
  rfl

lemma nilClass_smul {R : Type} [CommRing R] (f : X ⟶ Sp R)
    (r : R) {e : X.𝒪.Sections} (h : e * e = 0)
    {d : X.𝒪.Sections} (k : d * d = 0) (eq : d = e * f.spSections r) (x : X.OH 1) :
    letI := f.osc
    nilClass e h (r • x) = nilClass d k x := by
  let := f.osc
  subst d
  let g := X.𝒪.self.smulEnd (f.spSections r)
  have sq : intoUnits _ k = (intoUnits e h).comp g.ab := by
    apply AbSh.Hom.app_injective
    funext p
    refine AddMonoidHom.ext fun a => Additive.toMul.injective (Units.ext ?_)
    exact congrArg (1 + ·) (mul_assoc (e p ()) (f.spSections r p ()) a)
  apply (unitsEquiv X).injective
  rw [nilClass_units, nilClass_units, sq, AbSh.Hom.arrow_H, AbSh.Hom.arrow_H,
    AbSh.Hom.comp_H, AddMonoidHom.comp_apply, ← X.𝒪.self.smulEnd_H f.spSections r 1 x]
  rfl

private lemma stalk_exact {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (q : A →+* B) (s : B →+* C) (e : B) (sq : Function.Bijective (s.comp q))
    (ker : ∀ b, s b = 0 ↔ e ∣ b)
    (ann : ∀ b, e * b = 0 ↔ e ∣ b)
    (a : A →+ Additive Bˣ) (ha : ∀ x, (a x).toMul.val = 1 + e * q x)
    (g : Additive Bˣ →+ Additive Cˣ) (hg : ∀ x, (g x).toMul.val = s x.toMul.val) :
    Function.Injective a ∧ Function.Exact a g ∧ Function.Surjective g := by
  have one : ∀ {u : Additive Cˣ}, u = 0 ↔ u.toMul.val = 1 :=
    ⟨by rintro rfl; rfl, fun h => Additive.toMul.injective (Units.ext h)⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, ?_⟩
  · intro x hx
    apply sq.1
    rw [map_zero, RingHom.comp_apply, ker, ← ann]
    rw [← add_right_inj (1 : B), ← ha, hx, add_zero]
    rfl
  · intro u
    rw [one, hg, ← sub_eq_zero, ← s.map_one, ← map_sub, ker]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨x,hx⟩ := sq.2 (s b)
      refine ⟨x,Additive.toMul.injective (Units.ext ?_)⟩
      rw [ha, ← eq_sub_iff_add_eq', h, ← sub_eq_zero, ← mul_sub, ann, ← ker, map_sub, sub_eq_zero]
      exact hx
    · rintro ⟨x,rfl⟩
      exact ⟨q x, by rw [ha, add_sub_cancel_left]⟩
  · intro u
    let e' := RingEquiv.ofBijective _ sq
    let j := q.comp e'.symm.toRingHom
    refine ⟨Additive.ofMul (Units.map j.toMonoidHom u.toMul), Additive.toMul.injective (Units.ext ?_)⟩
    rw [hg]
    exact e'.apply_symm_apply u.toMul.val

lemma nil_exact (q : Y ⟶ X) (s : X ⟶ Y) [Surjective s] (sq : s ≫ q = 𝟙 X)
    (e : Y.𝒪.Sections) (h : e * e = 0)
    (ker : ∀ (x : X) (b : Y.Os (s x)), s.mapOs x b = 0 ↔ e (s x) () ∣ b)
    (ann : ∀ (y : Y) (b : Y.𝒪 y), e y () * b = 0 ↔ e y () ∣ b) :
    Function.Injective ((nilClass e h).comp (q.pullO 1)) ∧
    Function.Exact ((nilClass e h).comp (q.pullO 1)) s.picMap := by
  let f := (intoUnits e h).arrow.comp q.map𝒪.toMod.arrow
  let g := unitsMap s
  have stalk (x : X) := stalk_exact (q.mapOs (s x)) (s.mapOs x) (e (s x) ())
    (by
      have : IsOpenImmersion (s ≫ q) := by rw [sq]; infer_instance
      exact s.comp_mapOs q x ▸ (s ≫ q).bijective_mapOs x)
    (ker x) (ann (s x))
    (f.app (g.base x)) (fun _ => rfl) (g.app x) (fun _ => rfl)
  have fg : f.base.comp g.base = .id _ := by
    change ((TopSite.map q.cts).comp (.id _)).comp (TopSite.map s.cts) = _
    rw [Geom.comp_id, ← TopSite.map_comp]
    change TopSite.map (s ≫ q).cts = _
    rw [sq]
    exact TopSite.map_id
  have gf : g.base.comp f.base = .id _ := by
    change (TopSite.map s.cts).comp ((TopSite.map q.cts).comp (.id _)) = _
    have eq : s.cts.comp q.cts = .id Y := by
      ext y
      obtain ⟨x,rfl⟩ := s.surjective y
      change s ((s ≫ q) x) = s x
      rw [sq]; rfl
    rw [Geom.comp_id, ← TopSite.map_comp, eq, TopSite.map_id]
  have surj : Function.Surjective ((unitsMap s).H 0) := by
    intro a
    refine ⟨(unitsMap q).H 0 a, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, ← unitsMap_comp,
      sq, unitsMap_id, AbSh.Arrow.id_H]
    rfl
  obtain ⟨inj,hex⟩ := exact_h f g fg gf (fun x => (stalk x).1)
    (fun x => (stalk x).2.1) (fun x => (stalk x).2.2) surj
  have hf (a : X.OH 1) :
      unitsEquiv Y (((nilClass e h).comp (q.pullO 1)) a) = f.H 1 a := by
    unfold f
    rw [AddMonoidHom.comp_apply, nilClass_units, AbSh.Arrow.comp_H]
    rfl
  refine ⟨fun a b p => inj (by rw [← hf, ← hf, p]), fun a => ?_⟩
  rw [← (unitsEquiv X).injective.eq_iff, unitsEquiv_naturality, map_zero, hex]
  exact exists_congr fun b => by rw [← hf, (unitsEquiv Y).injective.eq_iff]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
