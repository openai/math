module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.AbPush
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

/-!
# Testing a direct image by strict-local H⁰

For an abelian arrow over f, to test whether its adjoint is bijective
(or just surjective, etc.) on a stalk, one can test global sections after
strict-localizing. (Assumes BC for f, e.g. f qcqs.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X Y X' Y' : Site} {A : AbSh X} {B : AbSh Y}

namespace AbSh.Arrow

lemma IsPush.bijective_H_zero {u : B.Arrow A} (h : u.IsPush) : Bijective (u.H 0) := by
  rw [← B.hZero.bijective.of_comp_iff, Function.comp_def, funext u.H_hZero]


  exact A.hZero.bijective.comp (Geom.IsPush.bijective_over h
    (Sh.Piece.unit _ (Sh.const X Unit)).hom (fun _ => bijective_id))


def Onto (strong : Prop) {R S : Type*} (f : R → S) : Prop :=
  Surjective f ∧ (strong → Injective f)

namespace Onto
variable {p : Prop} {R S T V : Type*}

lemma transfer {f : R → S} {g : T → V}
    {a : R → T} {b : S → V}
    (ha : Bijective a) (hb : Bijective b)
    (e : ∀ x, b (f x) = g (a x))
    (h : Onto p g) : Onto p f :=
  ⟨fun y =>
    let ⟨x,hx⟩ := h.1 (b y)
    let ⟨z,hz⟩ := ha.2 x
    ⟨z, hb.1 (by rw [e,hz,hx])⟩,
   fun hp _ _ c => ha.1 (h.2 hp (by rw [← e, ← e,c]))⟩

lemma of_bijective {f : R → S} (h : Bijective f) : Onto p f :=
  ⟨h.2, fun _ => h.1⟩

end Onto

private def link {q : X.pt} (c : X.IsCenter q) (F : AbSh X) :
    F.stalk q ≃ F.H 0 :=
  (Equiv.ofBijective _ (c.bijective F.sheets)).symm.trans F.hZero.toEquiv

private lemma link_nat {q : X.pt} (c : X.IsCenter q) {D : AbSh X} (f : A.Hom D) (x) :
    link c D (f.app q x) = f.H 0 (link c A x) := by
  let e (F : AbSh X) : F.Sections ≃ F.stalk q := .ofBijective _ (c.bijective F.sheets)
  -- universes differ
  refine Eq.trans ?_ (f.H_hZero ((e A).symm x)).symm
  refine congrArg D.hZero ((Equiv.symm_apply_eq _).mpr ?_)
  exact congrArg (f.app q) ((e A).apply_symm_apply x).symm


variable {B' : AbSh Y'} {D : AbSh Y}
  {i : Geom Y' Y} {p : Prop}

private lemma transfer_hom (d : B.Hom D)
    (d' : B'.Hom (i.pullAb D)) (b : B.Arrow B') (hb : b.IsPull)
    (eb : b.base = i)
    (sq : d'.arrow.comp b = (i.pullAbArrow D).comp d.arrow)
    {q : Y'.pt} (c : Y'.IsCenter q)
    (h : Onto p (d'.H 0)) : Onto p (d.app (i q)) := by
  subst i
  refine Onto.transfer (hb q) (b.base.isPull_pullAbArrow D q)
    (g := d'.app q) (fun x =>
      DFunLike.congr_fun (eq_of_heq (app_heq_of_eq sq.symm q)) x)
    (.transfer (link c _).bijective (link c _).bijective (link_nat c d') h)

variable {A' : AbSh X'} {f : Geom X Y} {j : Geom X' X} {g : Geom X' Y'}

lemma stalk_of_push {v : D.Arrow A} (hv : v.IsPush) (ev : v.base = f) (d : B.Hom D)
    {w : i.comp g = f.comp j} (bc : Geom.PushBaseChange w (A.single 0))
    (a : A.Arrow A') (b : B.Arrow B') (u : B'.Arrow A')
    (ha : a.IsPull) (hb : b.IsPull) (ea : a.base = j) (eb : b.base = i) (eu : u.base = g)
    (sq : u.comp b = a.comp (v.comp d.arrow))
    {q : Y'.pt} (c : Y'.IsCenter q) (h : Onto p (u.H 0)) :
    Onto p (d.app (i q)) := by

  obtain ⟨v',ev',hv',sq'⟩ := hv.base_change a ha _ (i.isPull_pullAbArrow D) ev ea rfl bc
  let d' := hb.verticalFactor ((i.pullAbArrow D).comp d.arrow)
    ((Geom.id_comp _).trans eb.symm)
  have sqd : d'.arrow.comp b = _ := hb.verticalFactor_comp _ ((Geom.id_comp _).trans eb.symm)
  have hh : v'.comp d'.arrow = u := by
    apply hb.cancel ((Geom.id_comp _).trans (ev'.trans eu.symm))
    rw [sq, comp_assoc, sqd, ← comp_assoc, sq', comp_assoc]
  refine transfer_hom d d' b hb eb sqd c
    (.transfer bijective_id hv'.bijective_H_zero (fun x => ?_) h)
  rw [← hh, comp_H, AddMonoidHom.comp_apply, Hom.arrow_H]
  rfl

end AbSh.Arrow

open _root_.AlgebraicGeometry CategoryTheory EtSite
universe u v w

namespace AbSh.Arrow
section
variable {S T : Scheme.{0}} {F : AbSh.{_,u} (EtSite S)} {G : AbSh (EtSite T)}

/-- After strict-local base change, the map is bijective (if strong) or
surjective (otherwise) on sections. -/
def StrictTest (v : G.Arrow F) (f : S ⟶ T) (x : T.GeomPt) (strong : Prop) : Prop :=
  ∃ (S' : Scheme.{0}) (j : S' ⟶ S) (g : S' ⟶ x.loc), IsPullback j g f x.locMap ∧
    ∃ (F' : AbSh.{_,v} (EtSite S')) (G' : AbSh.{_,w} (EtSite x.loc))
      (a : F.Arrow F') (b : G.Arrow G') (r : G'.Arrow F'),
      a.IsPull ∧ b.IsPull ∧ a.base = EtSite.map j ∧ b.base = EtSite.map x.locMap ∧
      r.base = EtSite.map g ∧ r.comp b = a.comp v ∧ Onto strong (r.H 0)

variable [EtLocalBC.{u}] {f : S ⟶ T} [QuasiCompact f] [QuasiSeparated f]


lemma StrictTest.stalk {x : T.GeomPt} {p : Prop} {v : G.Arrow F}
    (h : v.StrictTest f x p) {D : AbSh (EtSite T)} {s : D.Arrow F}
    (hs : s.IsPush) (es : s.base = EtSite.map f)
    (d : G.Hom D) (e : s.comp d.arrow = v) :
    Onto p (d.app x) := by
  subst v
  obtain ⟨_,_,_,pb,_,_,a,b,r,ha,hb,ea,eb,er,sq,k⟩ := h
  rw [← x.push_locPt]
  exact stalk_of_push hs es d (EtLocalBC.push_bc pb _) a b r ha hb ea eb er sq
    x.strict_loc.etCenter k

lemma isPush_of_strictTest {v : G.Arrow F} (e : v.base = EtSite.map f)
    (h : ∀ x, v.StrictTest f x True) : v.IsPush := by
  have hs := (EtSite.map f).isPush_counitAbArrow F
  rw [← hs.comp_verticalFactor v e, hs.comp_iff, Hom.isPush_iff]
  intro x
  have w := (h x).stalk hs rfl _ (hs.comp_verticalFactor v e)
  exact ⟨w.2 trivial, w.1⟩

end
end AbSh.Arrow
end OAI.NumberTheory.Transcendence
