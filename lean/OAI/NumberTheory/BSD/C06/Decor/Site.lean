module

public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.C12.BLex.Cogen

/-!
# Extension of forms over a site

Given a generic section module, suppose we know arithmetic forms
with integral actions on probe lines comprising a site, with the
pencil columns strict. Then we can extend uniquely to a form on
the module.

Indeed, the site data yield left exact pencil sequences in the arithmetic
category: strictness of the first arrow plus generic left exactness
suffices. Thus we may apply the ordinary site theorem into that
category. The result is automatically torsion-free and linked with
the given module (test on these cogenerators).

Also relate acyclicity and exactness of pencil sequences of forms.
-/

open OAI.NumberTheory.ShaFiniteness Stage

noncomputable section

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {A : AC} {F : LexMod S A.G}

namespace AC.Form

variable {X Y Z : A.G.Obj} {L : A.Form X} {M : A.Form Y} {N : A.Form Z}
variable (s t : L.bundle ⟶ᵦ M.bundle) (p q : M.bundle ⟶ᵦ N.bundle)

private def row : M.bundle ×ᵦ M.bundle ⟶ᵦ N.bundle :=
  p ∘ᵦ M.bundle.fst M.bundle + q ∘ᵦ M.bundle.snd M.bundle

public theorem col_lexact_iff :
    (s.obj.prod t.obj).LExact (p.obj.desc q.obj) ↔
    L.IsStrict (M.prod M) (s.fiber.prod t.fiber) ∧
      (s.fiber.prod t.fiber).LExact (p.fiber.desc q.fiber) := by
  have h := (s.prod t).lexact_iff (row p q)
  rw [← Bundle.Hom.form_strict_iff, bundle_form] at h
  exact h

public theorem row_projects_iff :
    (M.prod M).Projects N (p.fiber.desc q.fiber) ↔ Function.Surjective (p.obj.desc q.obj) := by
  have h := (row p q).form_projects_iff
  rw [bundle_form] at h
  exact h

end AC.Form

namespace BLex.Form

variable {I : Type} (U : I → S.Obj)

section localPencil

variable (m : Form A F)
variable {K : Line S.X} (p : Line.Pencil K) (i j k : I)
variable (e : (U i).vb.twist K ≃ᵥ (U j).vb) (g : (U j).vb.twist K ≃ᵥ (U k).vb)

include g in
public theorem embeds_pencilCol :
    (m.obj (U i)).Embeds ((m.obj (U j)).prod (m.obj (U j)))
      ((F.restrict U).pencilCol p i j e) :=
  ⟨((AC.Form.col_lexact_iff (m.map _ _ (p.stepS e)) (m.map _ _ (p.stepT e))
    (-m.map _ _ (p.stepT g)) (m.map _ _ (p.stepS g))).mp
    (m.toBLex.over.lexact_pencilCol U p i j k e g)).1,
   (F.lexact_pencilCol U p i j k e g).1⟩

public theorem projects_pencilRow_iff :
    ((m.obj (U j)).prod (m.obj (U j))).Projects (m.obj (U k))
      ((F.restrict U).pencilRow p j k g) ↔
    Function.Surjective ((m.toBLex.over.restrict U).pencilRow p j k g) :=
  AC.Form.row_projects_iff (-m.map _ _ (p.stepT g)) (m.map _ _ (p.stepS g))

include e in
public theorem projects_pencilRow (h : m.Acyclic (U i).vb) :
    ((m.obj (U j)).prod (m.obj (U j))).Projects (m.obj (U k))
      ((F.restrict U).pencilRow p j k g) :=
  (m.projects_pencilRow_iff U p j k g).mpr
    (m.toBLex.over.short_pencilCol U p i j k e g h).2.2

end localPencil

variable {P : Type} {s : Line.Setup S.X P} {L : I → Line S.X}
variable (next : I → P → I)
variable (step : ∀ i p, (U i).vb.twist (s.d p) ≃ᵥ (U (next i p)).vb)

public theorem acyclic_site [LexSiteAPI] (m : Form A F)
    (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (h : ∀ i p, let j := next i p
      ((m.obj (U j)).prod (m.obj (U j))).Projects (m.obj (U (next j p)))
        ((F.restrict U).pencilRow (s.pen p) j (next j p) (step j p))) :
    ∀ i, m.Acyclic (U i).vb := by
  apply m.toBLex.over.acyclic_of_pencilFull U hs e
  intro i p
  let j := next i p
  let k := next j p
  have hz := m.toBLex.over.lexact_pencilCol U (s.pen p) i j k (step i p) (step j p)
  exact ⟨j,k,step i p,step j p,hz.1,hz.2,
    (m.projects_pencilRow_iff U _ _ _ _).mp (h i p)⟩

private structure Pattern (F : LexMod S A.G) where
  x : ∀ i, A.Form (F.obj (U i))
  maps : ∀ i j f, (x i).Integral (x j) (F.map (U i) (U j) f)

namespace Pattern

variable {U} (x : Pattern U F)

private def arrow (i j : I) (f : (U i).vb ⟶ᵥ (U j).vb) :
    (x.x i).bundle ⟶ᵦ (x.x j).bundle :=
  (x.maps i j f).lift

open AC.Bundle in
private def data : SecData (fun i => (U i).vb) A.C where
  obj i := (x.x i).obj
  map i j f := (x.arrow i j f).obj
  map_id i := congrArg Hom.obj (show x.arrow i i _ = (x.x i).bundle.id from
    Hom.ext_fiber (F.map_id _))
  map_comp i j k g f := congrArg Hom.obj
    (show x.arrow i k (g.comp f) = x.arrow j k g ∘ᵦ x.arrow i j f from
      Hom.ext_fiber (F.map_comp ..))
  map_add i j f g := congrArg Hom.obj
    (show x.arrow i j (f+g) = x.arrow i j f + x.arrow i j g from
      Hom.ext_fiber (F.map_add ..))

private theorem pencilLex (h : ∀ i p, let j := next i p
    (x.x i).IsStrict ((x.x j).prod (x.x j))
      ((F.restrict U).pencilCol (s.pen p) i j (step i p))) :
    x.data.PencilLex s := by
  intro i p
  let j := next i p
  let k := next j p
  let a := s.pen p
  exact ⟨j,k,step i p,step j p,
    (AC.Form.col_lexact_iff
      (x.arrow i j (a.stepS (step i p))) (x.arrow i j (a.stepT (step i p)))
      (-x.arrow j k (a.stepT (step j p))) (x.arrow j k (a.stepS (step j p)))).mpr
      ⟨h i p, F.lexact_pencilCol U a i j k (step i p) (step j p)⟩⟩

private def dataLink : (x.data.push A.η).Iso (F.restrict U) where
  app i := (x.x i).link.iso
  naturality i j f := (AddFun.Link.relHom_iff ..).mp (x.arrow i j f).comm

variable {G : LexMod S A.C}

private def mapIso (e : (G.restrict U).Iso x.data) :
    ((G.push A.η).restrict U).Iso (x.data.push A.η) where
  app i := A.η.mapIso (e.app i)
  naturality i j f := by
    have h := congrArg A.η.map (e.naturality i j f)
    rw [A.η.map_comp, A.η.map_comp] at h
    exact h

private theorem exists_of_realize [LexCogenAPI] (hc : LexMod.Cogen U)
    (e : (G.restrict U).Iso x.data) :
    ∃ m : Form A F, ∀ i, m.obj (U i) = x.x i := by
  let r := (x.mapIso e).trans x.dataLink
  let l := LexMod.extendIso U hc r
  let B : BLex S A := {
    «over» := G
    gen := F
    link := l
    free := G.free_of_cogen U hc fun i => (x.x i).free.iso (e.app i).symm
  }
  refine ⟨B.form, fun i => ?_⟩
  let c : B.obj (U i) ≅ᵦ (x.x i).bundle := {
    obj := e.app i
    fiber := .refl _
    comm := by
      apply (AddFun.Link.relHom_iff ..).mpr
      exact congrArg Obj.Iso.hom (LexMod.extendIso_app U hc r i).symm
  }
  calc B.form.obj (U i)
    _ = (B.obj (U i)).form.transport (.refl _) :=
      (AC.Form.transport_refl _).symm
    _ = (x.x i).bundle.form := c.form_transport
    _ = x.x i := (x.x i).bundle_form

end Pattern

public theorem exists_of_site [LexSiteAPI] [LexCogenAPI]
    (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (x : ∀ i, A.Form (F.obj (U i)))
    (hi : ∀ i j f, (x i).Integral (x j) (F.map (U i) (U j) f))
    (hc : ∀ i p, let j := next i p
      (x i).IsStrict ((x j).prod (x j))
        ((F.restrict U).pencilCol (s.pen p) i j (step i p))) :
    ∃ m : Form A F, ∀ i, m.obj (U i) = x i := by
  let d : Pattern U F := ⟨x,hi⟩
  obtain ⟨G,⟨g⟩⟩ := LexMod.exists_of_pencilLex U hs e (d.pencilLex next step hc)
  exact d.exists_of_realize (LexMod.cogen_of_site U hs e) g

end BLex.Form
end OAI.NumberTheory.BSD

/-! ## Width grids -/

namespace OAI.NumberTheory.BSD
open AG
open RankCircuits.EC (Geo)

variable [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.CoordAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.ThetaAPI]

variable {E : Geo} {J : Scope} {A : AC} (F : LexMod (widthChart E J) A.G)
variable {R : Set Width}

private theorem grid_local (h : IsGrid J R) (W : R) (i : ↥J) :
    (F.IsAcyclic W → (F.stepCol W i).Short (F.stepRow W i)) ∧
    (∀ m : BLex.Form A F, let y := m.eval (h.next W i)
      (m.eval W).Embeds (y.prod y) (F.stepCol W i)) ∧
    (∀ m : BLex.Form A F, let y := m.eval (h.next W i)
      m.IsAcyclic W → (y.prod y).Projects (m.eval (h.next (h.next W i) i)) (F.stepRow W i)) := by
  let P := tagProbes E J R
  let p := (widthSetup E J).pen i
  let U := h.next W i
  let V := h.next U i
  let e := tagStep E W i
  let g := tagStep E U i
  have hc : (F.restrict P).pencilCol p W U e = F.stepCol W i :=
    F.restrict_pencilCol h W i
  have hr : (F.restrict P).pencilRow p U V g = F.stepRow W i :=
    F.restrict_pencilRow h U i
  rw [← hc, ← hr]
  exact ⟨F.short_pencilCol P p W U V e g,
    fun m => m.embeds_pencilCol P p W U V e g, fun m => m.projects_pencilRow P p W U V e g⟩

variable [stage.SetupAPI] [LexSiteAPI] [LexCogenAPI]

private theorem decorGridFacts : DecorGridFacts F where
  short hw hi := (grid_local F (.all J) ⟨_,hw⟩ ⟨_,hi⟩).1
  embeds m _ _ hw hi := (grid_local F (.all J) ⟨_,hw⟩ ⟨_,hi⟩).2.1 m
  projects hw hi := (grid_local F (.all J) ⟨_,hw⟩ ⟨_,hi⟩).2.2 _
  exact_grid m := m.toBLex.over.exact_of_grid
  acyclic m R h hr W hW := by
    refine m.acyclic_site (tagProbes E J R) h.next (fun W => tagStep E W)
      (h.site_tagLine E) (fun _ => .refl _) ?_ ⟨W,hW⟩
    intro V i
    dsimp only
    rw [F.restrict_pencilRow h]
    exact hr V V.property i i.property
  extend {R} h x hi hs := by
    let P := tagProbes E J R
    let y (W : R) : A.Form (F.obj (P W)) := x W W.property
    have he : ∃ m : BLex.Form A F, ∀ W, m.obj (P W) = y W := by
      refine BLex.Form.exists_of_site P h.next (fun W => tagStep E W)
        (h.site_tagLine E) (fun _ => .refl _) y ?_ ?_
      · intro U V f
        have a := hi U V U.property V.property _
          (encodeHom_tag_mem (h.valid U.property) (h.valid V.property) f)
        rwa [F.act_encodeHom] at a
      · intro W i
        dsimp only [P]
        rw [F.restrict_pencilCol h]
        exact hs W W.property i i.property
    obtain ⟨m,hm⟩ := he
    exact ⟨m,fun W hW => hm ⟨W,hW⟩⟩

public theorem decorGridAPI : DecorGridAPI where
  cogen E _ _ h := h.cogen E
  marker hu hv f := ⟨_, encodeHom_tag_mem hu hv f, decodeHom_encodeHom f⟩
  facts F := decorGridFacts F

end OAI.NumberTheory.BSD
