module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Sequence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Wide
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGpAPI

/-!
# Maps preserving local conditions
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cx
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Cospan

lemma ShortExact.boundary {A : Cospan} {B : Cospan} {C : Cospan}
    {f : A.Hom B} {g : B.Hom C} (s : ShortExact f g)
    {X Q : Type*} [AddCommGroup X] [AddCommGroup Q] {loc : X →+ Q}
    (L : Low C.diffMap loc)
    (b : C.tot.H 0) (y : B.src.H 0) (z : A.allL.H 0)
    (h : L.left (g.src.H 0 y) = L.inc b)
    (e : B.diffMap.H 0 y = f.allL.H 0 z) :
    -(s.tot.δ (show 0+1=1 from rfl) b) =
      A.toTot.H 1 (fiber.δ _ (show 0+1=1 from rfl) z) := by
  have rhs := fiber.naturality _ _ A.insert.square (show 0+1=1 from rfl) z
  rw [show A.insert.allL.H 0 z = z by change (Cx.Hom.id _).H 0 z = z; simp] at rhs
  exact (L.boundary (hf := f.expanded.square) (hg := g.expanded.square) s.tot b y z h e).trans rhs

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Cospan

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Condition
open La

variable {p : ℕ} [Fact p.Prime] {A B C : AGp (Sp (G p))}
  {D : Condition A} {E : Condition B} {I : Condition C}

structure Preserves (D : Condition A) (E : Condition B) (f : A ⟶ B) : Prop where
  ar (v : Bool) {x} : x ∈ D.ar v → f.pt _ x ∈ E.ar v
  geo (v : Bool) {x} : x ∈ D.geo v → f.pt _ x ∈ E.geo v

namespace Preserves

variable {f : A ⟶ B} (h : Preserves D E f)

def sealAr : D.sealAr.Arrow E.sealAr where
  toArrow := f.pocket.arrow
  D v := ((f.pt _).comp (D.ar v).subtype).codRestrict (E.ar v)
    fun x => h.ar v x.property
  inc _ x := AGp.onGlobal_ptSections_map f x.val

def sealG : D.sealG.Arrow E.sealG where
  toArrow := f.pocketG.arrow
  D v := ((f.pt _).comp (D.geo v).subtype).codRestrict (E.geo v)
    fun x => h.geo v x.property
  inc _ x := AGp.onGlobal_ptSections_map f x.val

lemma base :
    E.sealBase.comp h.sealAr = h.sealG.comp D.sealBase :=
  Seal.Arrow.ext (AGp.pocketBase_natural f).symm fun v =>
    AddMonoidHom.ext fun x => Subtype.ext (f.naturality _ (tip_map_cL p v) x.val).symm

lemma frob :
    E.sealFrob.comp h.sealG = h.sealG.comp D.sealFrob :=
  Seal.Arrow.ext (AGp.pocketFrob_natural f).symm fun v =>
    AddMonoidHom.ext fun x => Subtype.ext (f.naturality _ (tipg_map_φL p v) x.val).symm

attribute [local irreducible] Pocket.bank AbSh.coaugFrom

lemma square_aux
    {S : Site} {T : Bool → Site} {S' : Site} {T' : Bool → Site}
    {X Y : Seal S T} {X' Y' : Seal S' T'}
    {f : X.Arrow Y} {g : X'.Arrow Y'} {a : X.Arrow X'} {b : Y.Arrow Y'}
    (h : b.comp f = g.comp a) :
    b.diagram.tot.comp f.diagram.tot = g.diagram.tot.comp a.diagram.tot := by
  rw [← Cospan.Hom.comp_tot, ← Cospan.Hom.comp_tot,
    ← Seal.Arrow.comp_diagram, ← Seal.Arrow.comp_diagram, h]

attribute [local irreducible] Cx.Hom.comp Cospan.toTot Cospan.Hom.tot Pocket.Arrow.C

def map : D.frame.Hom E.frame where
  ar := h.sealAr.diagram.tot
  geo := h.sealG.diagram.tot
  res := square_aux h.base
  phi := square_aux h.frob

lemma wide_square :
    h.map.ar.comp D.wide.ar = E.wide.ar.comp f.pocket.C := by
  rw [← Pocket.Hom.arrow_C]
  exact h.sealAr.toTot_natural


end Preserves

attribute [local irreducible] CxSh.sectionCx CxSh.Arrow.rg AbSh.coaugFrom

lemma Preserves.low_left {f : A ⟶ B} (h : Preserves D E f) (x) :
    E.low.left (h.sealAr.diagram.src.H 0 x) = f.pt _ (D.low.left x) := by
  rw [Condition.low_left, Condition.low_left, Cospan.Hom.fst_natural]
  rw [AddEquiv.symm_apply_eq, ← AGp.globalClass_natural, AddEquiv.apply_symm_apply]
  rfl

lemma Preserves.ends {f : A ⟶ B} (h : Preserves D E f) (u) :
    h.sealAr.diagram.allL.H 0 (A.endClasses u) = B.endClasses (fun v => f.pt _ (u v)) :=
  AGp.endClasses_natural f u


variable {f : A ⟶ B} {g : B ⟶ C}

/-- Short exact sequence preserving local conditions. -/
structure Exact (D : Condition A) (E : Condition B) (I : Condition C)
    (f : A ⟶ B) (g : B ⟶ C) : Prop where
  pf : Preserves D E f
  pg : Preserves E I g
  ar : Pocket.ShortExact f.pocket g.pocket
  geo : Pocket.ShortExact f.pocketG g.pocketG
  ar_exact (v : Bool) :
    Function.Injective (pf.sealAr.D v) ∧
      Function.Exact (pf.sealAr.D v) (pg.sealAr.D v) ∧ Function.Surjective (pg.sealAr.D v)
  geo_exact (v : Bool) :
    Function.Injective (pf.sealG.D v) ∧
      Function.Exact (pf.sealG.D v) (pg.sealG.D v) ∧ Function.Surjective (pg.sealG.D v)

namespace Exact

variable (s : Exact D E I f g)
include s

attribute [local irreducible] Pocket.bank

lemma diagramAr : Cospan.ShortExact s.pf.sealAr.diagram s.pg.sealAr.diagram :=
  ⟨s.ar.bank, fun v => single.shortExact_map 0 _ _
    (s.ar_exact v).1 (s.ar_exact v).2.1 (s.ar_exact v).2.2⟩

lemma diagramG : Cospan.ShortExact s.pf.sealG.diagram s.pg.sealG.diagram :=
  ⟨s.geo.bank, fun v => single.shortExact_map 0 _ _
    (s.geo_exact v).1 (s.geo_exact v).2.1 (s.geo_exact v).2.2⟩

attribute [local irreducible] Cospan.Hom.tot

lemma ses : Frame.ShortExact s.pf.map s.pg.map :=
  ⟨s.diagramAr.tot,s.diagramG.tot⟩

attribute [local irreducible] Cx.ShortExact.δ Cx.Hom.H Low.inc Cospan.toTot fiber.δ

lemma boundary (b : I.frame.ar.H 0) (x : B.ratPt) (u : ∀ v, A.pt (tip p v))
    (hx : g.pt _ x = I.low.inc b)
    (hu : ∀ v, B.ratMap (tip p v) x - f.pt _ (u v) ∈ E.ar v) :
    -(s.ses.ar.δ (show 0+1=1 from rfl) b) = D.wide.ar.H 1 (A.endPair u) := by
  have e : E.loc x = E.low.right (B.endClasses (fun v => f.pt _ (u v))) := by
    funext v
    rw [low_right]
    change QuotientAddGroup.mk' _ (B.ratMap _ x) = _
    rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hu v
  obtain ⟨y,hy,hy'⟩ := E.low.lift _ _ e
  exact s.diagramAr.boundary I.low b y (A.endClasses u)
    ((s.pg.low_left y).trans ((congrArg _ hy).trans hx)) (hy'.trans (s.pf.ends u).symm)

attribute [local irreducible] Frame.cup Cx.Hom.comp

lemma cup_boundary (hg : A.compactFrame.Good) (hd : D.frame.Good) (hi : I.frame.Good)
    (b : I.frame.ar.H 0) (x : B.ratPt) (u : ∀ v, A.pt (tip p v))
    (hx : g.pt _ x = I.low.inc b)
    (hu : ∀ v, B.ratMap (tip p v) x - f.pt _ (u v) ∈ E.ar v)
    (n : ℕ) [NeZero n] (z : C.compactFrame.ar.H 2)
    (e : I.wide.ar.H 2 z = Frame.cup hi n (show 0+2=2 from rfl) b) :
    -(s.ar.C.δ (show 2+1=3 from rfl) z) = Frame.cup hg n (show 1+2=3 from rfl) (A.endPair u) := by
  apply (D.bijective_wide (by decide)).1
  rw [map_neg,
    ← s.ar.C.naturality s.ses.ar _ _ _ s.pf.wide_square s.pg.wide_square,
    e, s.ses.δ_cup hd n hi _ (show 0+1=1 from rfl),
    ← map_neg, s.boundary b x u hx hu,
    D.wide.cup hg n hd]

end Exact
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Condition
