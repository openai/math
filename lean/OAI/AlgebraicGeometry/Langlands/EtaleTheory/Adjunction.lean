module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero

/-! # Degree zero direct image, adjunction, and the acyclic case -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space Function

variable {S : Site} {X Y Z U V : Spc}

namespace Psh

variable (A : Psh X) {u : U ⟶ X}

/-- Present a section of the associated sheaf. -/
def give (hu : S.Chart u) : A.val u →+ (A.sh S).psh.val u :=
  .mk' (fun x => ⟨fun q => A.eval hu q x, A.eval_mem hu x⟩)
    (fun x y => Subtype.ext (funext fun q => map_add (A.eval hu q) x y))

lemma give_res_pt (hu : S.Chart u) {v : V ⟶ X} (g : V ⟶ U) (e : g ≫ u = v) (q : S.Pt V) (x) :
    ((A.sh S).psh.res g e (A.give hu x)).1 q =
      A.germ (x := q.x ≫ v)
        (S := S) ⟨U,u,hu,q.x ≫ g, by rw [Category.assoc,e]⟩ x := by
  subst v; rfl

lemma give_base (f : Y ⟶ X) (hu : S.Chart u) {v : V ⟶ Y} (hv : S.Chart v)
    (g : V ⟶ U) (e : g ≫ u = v ≫ f) (x) :
    (A.shBase S f).psh.app v ((A.sh S).psh.res g e (A.give hu x)) =
      (A.pull f).give hv (A.res g e x) := by
  refine Subtype.ext (funext fun q => ?_)
  change A.base S f (y := q.x ≫ v) rfl (((A.sh S).psh.res _ e _).1 q) = _
  rw [give_res_pt]
  rw [base_germ _ _ _ _ ⟨V,v,hv,q.x,rfl⟩ g e rfl]
  rfl

lemma give_res (hu : S.Chart u) {v : V ⟶ X} (hv : S.Chart v) (g : V ⟶ U) (e : g ≫ u = v) (x) :
    (A.sh S).psh.res g e (A.give hu x) = A.give hv (A.res g e x) := by
  subst v
  exact Subtype.ext (funext fun q => (A.eval_pull hu hv q x).symm)

variable {A} {B : Psh X}

lemma Hom.give (f : A.Hom B) (hu : S.Chart u) (x) :
    (f.sh S).psh.app u (A.give hu x) = B.give hu (f.app u x) :=
  Subtype.ext (funext fun q => f.sh_eval hu q x)

end Psh

namespace Sh

variable (A : Sh S X)

/-- Recovery as cohomology sheaf. -/
def intoCoh : A.Hom (A.resolved.coh S 0) :=
  ((A.psh.enterPresheaf S).sh S).comp A.bijective_ε.symm

lemma bijective_intoCoh : A.intoCoh.Bijective :=
  Hom.Bijective.comp (f := (A.psh.enterPresheaf S).sh S)
    (A.psh.local_enter S) A.bijective_ε.bijective_symm

lemma intoCoh_sec {u : U ⟶ X} (hu : S.Chart u) (x) :
    A.intoCoh.psh.app u x = (A.resolved.H 0).give hu ((A.pull u).enter x) := by
  have t : A.bijective_ε.symm.psh.app u x = A.psh.give hu x := by
    apply (A.bijective_ε.app u).1
    refine Subtype.ext (funext fun q => ?_)
    exact (A.bijective_ε.apply_symm_apply (q.map u) (x.1 q)).trans (A.atPoint_eval hu q x).symm
  change ((A.psh.enterPresheaf S).sh S).psh.app u (A.bijective_ε.symm.psh.app u x) = _
  rw [t, Psh.Hom.give]
  rfl

lemma resolved_succ (i) (q) :
    Subsingleton ((A.resolved.coh S (i+1)).pt q) := by
  let C := A.psh.one
  have t : Subsingleton ((C.coh S (i+1)).pt q) := by
    refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    generalize x-y = z
    obtain ⟨M,b,rfl⟩ := ((C.H (i+1)).colim S q.x).rep z
    have : b = 0 :=
      (inferInstance : (Subsingleton ((Cx.one (A.psh.val M.u)).H (i+1)))).allEq ..
    rw [this, map_zero]
  exact ((C.local_unit S).coh (i+1) q).2.subsingleton

variable (f : X ⟶ Y)

/-- Package sections on base change as image sections. -/
def package {u : U ⟶ Y} (hu : S.Chart u) :
    A.psh.val (pb.fst f u) →+ (A.image f 0).psh.val u :=
  ((A.preImage f 0).give hu).comp (A.pull _).enter

/-- Counit at degree zero. -/
def review : ((A.image f 0).pull f).Hom A :=
  A.bijective_intoCoh.symm.comp
    (Coeff.overCoh S (A := A.dp f) f (A.resolved.evalPush f) 0)

def unpack (u : U ⟶ Y) :
    (A.image f 0).psh.val u →+ A.psh.val (pb.fst f u) :=
  ((A.review f).psh.app _).comp ((A.image f 0).psh.res _ (pb.condition f u).symm)

lemma unpack_package {u : U ⟶ Y} (hu : S.Chart u) (x) :
    A.unpack f u (A.package f hu x) = x := by
  let v := pb.fst f u
  let hv : S.Chart v := S.fst f hu
  let y := (A.pull v).enter x
  let F := A.preImage f 0
  let g : (F.pull f).Hom (A.resolved.H 0) := (A.resolved.evalPush f).H 0
  have h : g.app v (F.res _ (pb.condition f u).symm y) = y := by
    have e (i z) :
        ((A.resolved.evalPush f).app v).f i
          (((A.dp f).res _ (pb.condition f u).symm).f i z) = z :=
      (A.resolved.pushRes_res f _ (pb.condition f u).symm v (𝟙 _) rfl i z).trans
        (A.resolved.pushRes_fst f u i z)
    change ((A.resolved.evalPush f).app v).H 0
      (((A.dp f).H 0).res _ (pb.condition f u).symm y) = y
    rw [Coeff.H_res]
    induction y using Cx.induction
    exact Cx.cls_congr _ (e 0 _)
  have r := F.give_base f hu hv _ (pb.condition f u).symm y
  change A.bijective_intoCoh.symm.psh.app v ((g.sh S).psh.app v
    ((F.shBase S f).psh.app v ((F.sh S).psh.res _ (pb.condition f u).symm (F.give hu y)))) = _
  rw [r, g.give, h, ← A.intoCoh_sec hv]
  exact Subtype.ext (funext fun q => A.bijective_intoCoh.symm_apply_apply _ _)

variable {A}

/-- Coefficient comparison into derived pushforward. -/
def intoDP (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) :
    B.resolved.Hom (A.dp f) :=
  (a.dp f).comp (B.resolved.intoPush f)

def adjoint (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) :
    B.Hom (A.image f 0) :=
  ((B.intoDP f a).coh S 0).comp B.intoCoh

/-- Action on sections on a base change, given a map over f. -/
def actOver (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) (u : U ⟶ Y) :
    B.psh.val u →+ A.psh.val (pb.fst f u) :=
  (a.psh.app _).comp (B.psh.res _ (pb.condition f u).symm)

variable {f}

private lemma res_enter (B : Sh S Y) (u : U ⟶ Y) (v : V ⟶ Y)
    (g : V ⟶ U) (e : g ≫ u = v) (x) :
    (B.resolved.res g e).H 0 ((B.pull u).enter x) =
      (B.pull v).enter (B.psh.res g e x) := by
  subst v
  exact (B.pull u).pullH_enter g x

private lemma factor_H {C D : Coeff Y} (h : C.Hom D) (u : U ⟶ Y) {M : Cx}
    (p : (C.val u).Hom M) (q : M.Hom (D.val u)) (eq : h.app u = q.comp p)
    {x} (y) {z} (a : p.H 0 x = y) (b : q.H 0 y = z) : (h.H 0).app u x = z := by
  change (h.app u).H 0 x = z
  rw [eq, Cx.Hom.comp_H, AddMonoidHom.comp_apply, a, b]

lemma intoDP_enter (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A)
    (u : U ⟶ Y) (x) :
    ((B.intoDP f a).H 0).app u ((B.pull u).enter x) =
      (A.pull (pb.fst f u)).enter (B.actOver f a u x) := by
  let v := pb.fst f u
  exact factor_H (B.intoDP f a) u
    (B.resolved.res _ (pb.condition f u).symm) (a.pull v).R rfl _
    (B.res_enter _ _ _ _ x)
    ((a.pull v).H_enter _)

lemma adjoint_sec (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A)
    {u : U ⟶ Y} (hu : S.Chart u) (x) :
    (B.adjoint f a).psh.app u x = A.package f hu (B.actOver f a u x) := by
  let m := (B.intoDP f a).H 0
  change (m.sh S).psh.app u (B.intoCoh.psh.app u x) = _
  rw [B.intoCoh_sec hu, m.give]
  exact congrArg ((A.preImage f 0).give hu) (B.intoDP_enter f a u x)

lemma adjoint_review (A : Sh S X) (f : X ⟶ Y) :
    (A.image f 0).adjoint f (A.review f) = (A.image f 0).id := by
  let D := A.image f 0
  ext q x
  change (D.adjoint f (A.review f)).pt q x = x
  revert q
  apply (A.preImage f 0).eval_induction
  intro U u hu q x
  obtain ⟨y,rfl⟩ := (A.pull (pb.fst f u)).enter_bijective.2 x
  have h := D.adjoint_sec f (A.review f) hu (A.package f hu y)
  change _ = A.package f hu (A.unpack f u (A.package f hu y)) at h
  rw [unpack_package] at h
  exact congrArg (fun s => s.val q) h

lemma package_unpack (A : Sh S X) (f : X ⟶ Y) {u : U ⟶ Y} (hu : S.Chart u) (x) :
    A.package f hu (A.unpack f u x) = x := by
  have e := (adjoint_sec _ f (A.review f) hu x).symm
  rw [adjoint_review] at e
  exact e

lemma package_bijective (A : Sh S X) (f : X ⟶ Y) {u : U ⟶ Y} (hu : S.Chart u) :
    Bijective (A.package f hu) :=
  bijective_iff_has_inverse.mpr ⟨_, A.unpack_package f hu, A.package_unpack f hu⟩

private lemma as_eval (B : Sh S Y) (p : S.Pt Y) (x : B.pt p) :
    ∃ M : S.Nhd p.x, ∃ b, (B.psh.res M.t M.w b).val ⟨p.probe, 𝟙 _⟩ = x := by
  revert p
  apply B.induction_pt
  intro U u hu s hs q
  exact ⟨⟨U,u,hu,q.x,rfl⟩, ⟨s,hs⟩, rfl⟩

lemma actOver_ext (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} {a b : (B.pull f).Hom A}
    (h : ∀ ⦃U⦄ (u : U ⟶ Y), S.Chart u → ∀ x, B.actOver f a u x = B.actOver f b u x) :
    a = b := by
  ext p x
  obtain ⟨M,y,rfl⟩ := as_eval B (p.map f) x
  let g := pb.lift p.x M.t (show p.x ≫ f = _ from M.w.symm)
  let q : S.Pt (pb f M.u) := ⟨p.probe,g⟩
  let s := B.psh.res _ (pb.condition f M.u).symm y
  have e : s.val q = (B.psh.res M.t M.w y).val ⟨p.probe, 𝟙 _⟩ :=
    congrArg (fun t => t.val ⟨p.probe,𝟙 _⟩) (B.psh.res_res _ g (pb.condition f M.u).symm rfl y)
  exact (congrArg (a.pt p) e.symm).trans
    ((congrArg (fun t => t.val q) (h M.u M.chart y)).trans (congrArg (b.pt p) e))

lemma actOver_review (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (b : B.Hom (A.image f 0))
    (u : U ⟶ Y) (x) :
    B.actOver f ((A.review f).comp (b.pull f)) u x =
      A.unpack f u (b.psh.app u x) := by
  exact congrArg ((A.review f).psh.app (pb.fst f u)) (b.psh.res _ (pb.condition f u).symm x).symm

lemma review_adjoint (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) :
    (A.review f).comp ((B.adjoint f a).pull f) = a :=
  B.actOver_ext f (fun _ u hu x => by rw [actOver_review, adjoint_sec _ _ _ hu, unpack_package])

lemma adjoint_of_review (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (b : B.Hom (A.image f 0)) :
    B.adjoint f ((A.review f).comp (b.pull f)) = b := by
  ext p x
  revert p
  apply B.induction_pt
  intro U u hu s hs q
  have e := B.adjoint_sec f ((A.review f).comp (b.pull f)) hu ⟨s,hs⟩
  rw [actOver_review, package_unpack] at e
  exact congrArg (fun t => t.val q) e

lemma adjoint_bijective (B : Sh S Y) (f : X ⟶ Y) (A : Sh S X) :
    Bijective (B.adjoint f (A := A)) :=
  bijective_iff_has_inverse.mpr
    ⟨fun b => (A.review f).comp (b.pull f), B.review_adjoint f, B.adjoint_of_review f⟩

lemma zero_edge_bijective (A : Sh S X) (f : X ⟶ Y) :
    Bijective (A.edge f 0) := by
  refine Bijective.comp (g := (A.preImage f 0).globalize S) ?_ (A.toPre_bijective f 0)
  let hu := S.id Y
  apply ((A.pull (pb.fst f (𝟙 Y))).enter_bijective.of_comp_iff _).mp
  exact A.package_bijective f hu

lemma intoDP_cochain (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) (i x) :
    (B.intoDP f a).atX.f i x = (A.resolved.pushX f).f i (a.R.f i ((B.pullR f).f i x)) := by
  change (a.dp f).atX.f i ((B.resolved.intoPush f).atX.f i x) = _
  rw [Coeff.intoPush_atX]
  exact (a.resolved.pushX f i _).symm

lemma intoDP_global (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) (i x) :
    (B.intoDP f a).atX.H i x = A.toPre f i (a.H i (B.pullH f i x)) := by
  induction x using Cx.induction
  exact Cx.cls_congr _ (B.intoDP_cochain f a i _)

set_option backward.isDefEq.respectTransparency.types false in
lemma adjoint_gamma (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A) (x) :
    (B.adjoint f a).gamma x = A.edge f 0 (A.enter (a.gamma (B.gammaPull f x))) := by
  rw [← a.H_enter, ← B.pullH_enter, edge, AddMonoidHom.comp_apply, ← intoDP_global]
  let m := (B.intoDP f a).H 0
  change (m.sh S).psh.app (𝟙 Y) (B.intoCoh.psh.app _ x) = _
  rw [B.intoCoh_sec (S.id Y), m.give]
  rfl

lemma review_edge (A : Sh S X) (f : X ⟶ Y) (x) :
    A.edge f 0 (A.enter ((A.review f).gamma ((A.image f 0).gammaPull f x))) = x := by
  rw [← adjoint_gamma, adjoint_review]
  rfl

lemma intoCoh_hom {B C : Sh S Y} (b : B.Hom C) :
    (b.resolved.coh S 0).comp B.intoCoh = C.intoCoh.comp b := by
  ext p x; revert p
  apply B.induction_pt
  intro U u hu s hs q
  let t : B.psh.val u := ⟨s,hs⟩
  have e : (b.resolved.coh S 0).psh.app u (B.intoCoh.psh.app u t) =
      C.intoCoh.psh.app u (b.psh.app u t) := by
    rw [B.intoCoh_sec hu, C.intoCoh_sec hu]
    exact ((b.resolved.H 0).give hu _).trans
      (congrArg _ ((b.pull u).H_enter t))
  exact congrArg (fun z => z.val q) e

lemma intoCoh_review (A : Sh S X) (f : X ⟶ Y) :
    A.intoCoh.comp (A.review f) =
      Coeff.overCoh S (A := A.dp f) f (A.resolved.evalPush f) 0 := by
  ext
  exact A.bijective_intoCoh.apply_symm_apply ..

private lemma cancel {A B C : Sh S X} {a b : A.Hom B} {c : B.Hom C}
    (h : c.Bijective) (e : c.comp a = c.comp b) : a = b := by
  ext q x
  exact (h q).1 (congrArg (fun m => m.pt q x) e)

lemma Hom.review {A D : Sh S X} (a : A.Hom D) (f : X ⟶ Y) :
    (D.review f).comp ((a.image f 0).pull f) = a.comp (A.review f) := by
  apply cancel D.bijective_intoCoh
  rw [← comp_assoc, ← comp_assoc, ← intoCoh_hom a, comp_assoc (a.resolved.coh S 0),
    intoCoh_review, intoCoh_review]
  refine Coeff.overCoh_naturality S f (a.dp f) a.resolved _ _ ?_ 0
  ext _ v i x
  exact a.resolved.natural _ (pb.lift v (𝟙 _) rfl) i x

lemma eq_adjoint (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X}
    (b : B.Hom (A.image f 0)) (a : (B.pull f).Hom A) :
    b = B.adjoint f a ↔ (A.review f).comp (b.pull f) = a := by
  constructor
  · rintro rfl; rw [review_adjoint]
  · rintro rfl; rw [adjoint_of_review]

lemma adjoint_natural {A D : Sh S X} {B C : Sh S Y} (f : X ⟶ Y)
    (x : (B.pull f).Hom A) (y : (C.pull f).Hom D)
    (g : A.Hom D) (h : B.Hom C) (comm : g.comp x = y.comp (h.pull f)) :
    (g.image f 0).comp (B.adjoint f x) = (C.adjoint f y).comp h := by
  apply Eq.trans (b := B.adjoint f (g.comp x))
  · rw [B.eq_adjoint, Hom.pull_comp, ← Hom.comp_assoc, g.review,
      Hom.comp_assoc, review_adjoint]
  · symm
    rw [B.eq_adjoint, Hom.pull_comp, ← Hom.comp_assoc, review_adjoint, comm]

/-! ## Comparing direct images -/

/-- Adjunction comparison is an isomorphism, and no higher direct images. -/
structure AcyclicAdjoint (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X}
    (a : (B.pull f).Hom A) : Prop where
  iso : (B.adjoint f a).Bijective
  higher (i : ℕ) (p : S.Pt Y) : Subsingleton ((A.image f (i+1)).pt p)

namespace AcyclicAdjoint

variable {B : Sh S Y} {a : (B.pull f).Hom A} (h : B.AcyclicAdjoint f a)
include h

lemma local_into : (B.intoDP f a).Local S := by
  rw [Coeff.Hom.local_iff_coh]
  rintro (_|i) q
  · exact ((B.bijective_intoCoh q).of_comp_iff _).mp (h.iso q)
  · exact ⟨fun _ _ _ => (B.resolved_succ i q).allEq _ _, fun x => ⟨0,(h.higher i q).allEq ..⟩⟩

lemma H (i) : Bijective ((a.H i).comp (B.pullH f i)) := by
  apply ((A.toPre_bijective f i).of_comp_iff' _).mp
  rw [show A.toPre f i ∘ ((a.H i).comp (B.pullH f i)) = ⇑((B.intoDP f a).atX.H i)
    from funext fun x => (B.intoDP_global f a i x).symm]
  exact h.local_into.global B.descent_resolved (A.descent_dp f) i

lemma qi {u : U ⟶ Y} (hu : S.Chart u) :
    ((B.intoDP f a).app u).QI :=
  (h.local_into.pull hu).global (B.descent_resolved.pull u) ((A.descent_dp f).pull u)

end AcyclicAdjoint

/-- Comparison map for direct images upon composing. -/
def composeImage (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A)
    (g : Y ⟶ Z) (i) :
    (B.image g i).Hom (A.image (f ≫ g) i) :=
  (a.image _ i).comp (B.base g (𝟙 Z) f (f ≫ g) rfl i)

private theorem compose_into (B : Coeff Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((B.pull f).pushComp f g).comp (B.pushBase g (𝟙 Z) f (f ≫ g) rfl) =
      (B.intoPush f).push g := by
  ext U u i x
  let v := pb.fst g u
  let r := pb.lift _ _ (Coeff.baseSquare g (𝟙 Z) f (f ≫ g) rfl u)
  let t := pb.lift _ _ (Coeff.compSquare f g u).w
  have e : t ≫ r = pb.snd f v := by
    apply pb.hom_ext
    · exact (pb.condition f v)
    · rfl
  exact (B.res_res r t (u := v) rfl rfl i x).trans
    (congrArg (fun k => k.f i x)
      (B.res_congr e (d := (pb.condition f v).symm)))

private lemma compose_bij (B : Coeff Y) (f : X ⟶ Y) (A : Coeff X)
    (a : (B.pull f).Hom A)
    (h : ∀ ⦃U⦄ (u : U ⟶ Y), S.Chart u →
      (((a.push f).comp (B.intoPush f)).app u).QI)
    (g : Y ⟶ Z) (i) :
    (((a.push (f ≫ g)).coh S i).comp (Coeff.overCoh S (𝟙 Z)
      (B.pushBase g (𝟙 Z) f (f ≫ g) rfl) i)).Bijective := by
  let b := B.pushBase g (𝟙 Z) f (f ≫ g) rfl
  let c := A.pushComp f g
  have eq : c.comp ((a.push _).comp b) = ((a.push f).comp (B.intoPush f)).push g := by
    have e := a.pushComp f g
    change ((A.pushComp f g).comp (a.push _)).comp b = _
    rw [e]
    change ((a.push f).push g).comp (((B.pull f).pushComp f g).comp b) = _
    rw [compose_into]
    rfl
  have hc : c.Local S := Coeff.Hom.local_of
    (fun _ u _ => Cx.Hom.qi_of_bijective _ (A.pushComp_bijective f g u))
  have k : ((a.push _).comp b).Local S := hc.of_comp (by
    rw [eq]
    exact Coeff.Hom.local_of (fun _ u hu => h _ (S.fst g hu)))
  have bij := k.coh i
  rw [Coeff.Hom.comp_coh] at bij
  rw [Coeff.overCoh_id]
  exact bij

lemma AcyclicAdjoint.composeImage {B : Sh S Y} {a : (B.pull f).Hom A}
    (h : B.AcyclicAdjoint f a) (g : Y ⟶ Z) (i) :
    (B.composeImage f a g i).Bijective := by
  exact compose_bij B.resolved f A.resolved a.resolved (fun _ _ => h.qi) g i

lemma acyclic_review (A : Sh S X) (f : X ⟶ Y)
    (h : ∀ i p, Subsingleton ((A.image f (i+1)).pt p)) :
    (A.image f 0).AcyclicAdjoint f (A.review f) := by
  refine ⟨?_, h⟩
  rw [adjoint_review]
  exact fun _ => bijective_id

/-! ## Fiber formulas -/

def probeSec (A : Sh S X) (p : S.Pt X) : A.pt p →+ A.psh.val p.x :=
  (A.psh.probe p).comp (A.bijective_ε.symm.pt p)

lemma probeSec_id (A : Sh S X) (p : S.Pt X) (x) :
    (A.probeSec p x).val ⟨p.probe, 𝟙 _⟩ = x :=
  A.bijective_ε.apply_symm_apply p x

lemma intoCoh_probe (A : Sh S X) (p : S.Pt X) (x) :
    A.resolved.probe p 0 (A.intoCoh.pt p x) = (A.pull p.x).enter (A.probeSec p x) :=
  (A.psh.enterPresheaf S).probe p _

lemma fiber_adjoint (B : Sh S Y) (f : X ⟶ Y) {A : Sh S X} (a : (B.pull f).Hom A)
    (q : S.Pt Y) (x) :
    A.fiber f q 0 ((B.adjoint f a).pt q x) =
      (A.pull (pb.fst f q.x)).enter (B.actOver f a q.x (B.probeSec q x)) := by
  have e := (B.intoDP f a).probe q 0 (B.intoCoh.pt q x)
  rw [intoCoh_probe] at e
  exact e.trans (B.intoDP_enter _ _ _ _)

lemma review_fiberTo (A : Sh S X) (f : X ⟶ Y) (p : S.Pt X) (x) :
    (A.pull p.x).enter (A.probeSec p ((A.review f).pt p x)) =
      A.fiberTo f (p.map f) p.x (𝟙 _) rfl 0 x := by
  rw [← intoCoh_probe]
  change A.resolved.probe p 0 ((A.intoCoh.comp (A.review f)).pt p x) = _
  rw [intoCoh_review, Coeff.probe_overCoh]
  rfl

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
