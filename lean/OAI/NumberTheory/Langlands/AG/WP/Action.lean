module

public import OAI.NumberTheory.Langlands.AG.WP.Basic
public import OAI.NumberTheory.Langlands.AG.Motion
public import OAI.NumberTheory.Langlands.AG.EQC.Word
public import OAI.NumberTheory.Langlands.AG.EQC.QSum
public import OAI.NumberTheory.Langlands.AG.ELine.Line

/-! # Action GD of WP -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.WP
open CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}
  {I : Type} [Finite I]

abbrev family (E : I → EQC G) (i) := (E i).val

variable (w : Weights I) (E : I → EQC G)

abbrev eblock (E : EQC G) := EQC.prod (EQC.unit G) E

abbrev eforms := EQC.qsum fun t : w.Word => EQC.word (fun i => eblock (E i)) t.val

def epart (t : w.Word) :
    EQC.word (fun i => eblock (E i)) t.val ⟶ eforms w E :=
  EQC.incl (fun s : w.Word => EQC.word (fun i => eblock (E i)) s.val) t

def eU : EQC.unit G ⟶ eforms w E := epart w E w.empty

variable {w E}
open EQC.GrassAct

section Vec
variable {x y : X A} {a : G.arr A}

omit [Finite I] in
def turn (h : G.Edge a x y) (v : Vec (family E) x) : Vec (family E) y :=
  ⟨v.u,fun i => (v.v i).comp ((E i).actEquiv h).symm.toLinearMap⟩

omit [Finite I] in
lemma turn_coord (h : G.Edge a x y) (v : Vec (family E) x) (i) (b) :
    (turn h v).coord w i ((eblock (E i)).act h b) = v.coord w i b := by
  let j := (E i).actEquiv h

  exact congrArg (fun z => v.u ^ w.b i * b.1 + v.v i z) (j.symm_apply_apply b.2)

lemma turn_eval (h : G.Edge a x y) (v : Vec (family E) x) (b) :
    (turn h v).eval w ((eforms w E).act h b) = v.eval w b := by
  rw [Vec.eval,Vec.eval,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (v.u ^ w.slack t * ·)
      (WordTensor.eval_map (fun i => (eblock (E i)).act h) (v.coord w)
        ((turn h v).coord w) (turn_coord h v) t.val (b t))

end Vec

section locus
variable {x y : Ambient w (family E) A} {a : G.arr A}

private lemma rep_turn (r : Rel (M:=eforms w E) a x y)
    {v} (p : Rep w x v) : Rep w y (turn r.edge v) := by
  constructor
  · intro c
    obtain ⟨b,rfl⟩ := p.1 c
    exact ⟨_,turn_eval r.edge v b⟩
  · rw [← r.ker,spanMap_eq_map,← p.2]
    ext b
    constructor
    · obtain ⟨d,rfl⟩ := ((eforms w E).act_bij r.edge).2 b
      exact fun h => ⟨d,(turn_eval r.edge v d).symm.trans h,rfl⟩
    · rintro ⟨d,h,rfl⟩
      exact (turn_eval r.edge v d).trans h


lemma stable (r : Rel (M:=eforms w E) a x y)
    (h : (locus w (family E)).mem x) : (locus w (family E)).mem y := by
  intro B _ φ
  obtain ⟨C,ψ,j,v,p⟩ := h B φ
  exact ⟨C,ψ,j,_,rep_turn ((r.map φ).map ψ) p⟩

end locus

variable (w E)

def action : G.Action (π w (family E)) where
  act a x e := ⟨((eforms w E).grassAction 1).act a x.val e,
    stable (rel_act (M:=eforms w E) (x:=x.val) (e:=e)) x.property⟩
  app_act _ _ _ := rfl
  act_map _ _ x e := Subtype.ext (((eforms w E).grassAction 1).act_map _ _ x.val e)
  act_id _ x e := Subtype.ext (((eforms w E).grassAction 1).act_id _ x.val e)
  act_comp _ _ x h e := Subtype.ext (((eforms w E).grassAction 1).act_comp _ _ x.val h e)

lemma equivariant :
    (action w E).Equivariant ((eforms w E).grassAction 1)
      (GD.refl G) (embed w (family E)) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

def eLine : ELine (action w E).gd where
  sheaf := { (EQC.pull (equivariant w E).map).obj ((eforms w E).grassQ 1)
    with val := (line w (family E)).sheaf }
  isLine := (line w (family E)).isLine

def eqForm : (EQC.pull (action w E).map).obj (eforms w E) ⟶ (eLine w E).sheaf :=
  (EQC.pull (equivariant w E).map).map ((eforms w E).grassProj 1)

lemma eqForm_hom : (eqForm w E).hom = q w (family E) := rfl
lemma eLine_val : (eLine w E).val = line w (family E) := rfl

def eBoundary : EQC.unit _ ⟶ (eLine w E).sheaf :=
  (EQC.pull (action w E).map).map (eU w E) ≫ eqForm w E

def eEdge (i) :
    (EQC.pull (action w E).map).obj (EQC.word E (w.power i).val) ⟶
      (eLine w E).sheaf :=
  (EQC.pull (action w E).map).map
    (EQC.wordHom (fun i => EQC.inr _ (E i) : ∀ i, E i ⟶ eblock (E i)) _ ≫
      epart w E (w.power i)) ≫ eqForm w E

lemma eEdge_hom (i) : (eEdge w E i).hom = edge w (family E) i := rfl


variable {w E}
    {t : Y ⟶ space w (family E)} {u : GD.Map H G (t ≫ π _ _)}
    {N : EQC H}

lemma motion (v : (EQC.pull u).obj (eforms w E) ⟶ N)
    (i : (QC.pull t).obj (line w (family E)).sheaf ≅ N.val)
    (e : (QC.pull t).map (q w (family E)) ≫ i.hom = v.hom) :
    (action w E).Motion t u := by
  have m : ((eforms w E).grassAction 1).Motion (t ≫ embed w _) u :=
    EQC.grass_motion v i e
  exact ⟨fun h => Subtype.ext (m.act h)⟩

lemma motion_iso (v : (EQC.pull u).obj (eforms w E) ⟶ N)
    (i : (QC.pull t).obj (line w (family E)).sheaf ≅ N.val)
    (e : (QC.pull t).map (q w (family E)) ≫ i.hom = v.hom) :
    ∃ j : ((eLine w E).pull (motion v i e).map).sheaf ≅ N, j.hom.hom = i.hom :=
  EQC.quotient_iso ((EQC.pull (motion v i e).map).map (eqForm w E))
    (by intro _ y; exact (t.app y).val.pt.kernel.mkQ_surjective) v i e

end OAI.NumberTheory.Langlands.AG.WP
