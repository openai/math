import OAI.CategoryTheory.HorizontalBar.BarAlgebra
import OAI.CategoryTheory.HorizontalBar.ContextPartitions

/-!
Relabeling the inputs of an operation gives a commuting square of context
inclusions. For singleton contexts, a single marked input determines the map.
-/

namespace OAI

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory OAI.Geometry.ExoticSphere.SlotAction OAI.Geometry.ExoticSphere.Incidence
  OAI.Geometry.Manifold.TorusGluing
open OAI.CategoryTheory.DG hiding HasSlots.Slot

namespace CategoryTheory.HorizontalBar.ContextEmbedding

section

variable {C : Type} {x y z : ContextPresentation C}

def single (x : ContextPresentation C) (i : x.ι) : ContextEmbedding (.atom (x.color i)) x :=
  ⟨fun _ => i, fun _ _ _ => rfl, fun _ => rfl⟩

variable [LinearGrammar C]

lemma extend {f : x.toInputs ⟶ y.toInputs} {g : x.toInputs ⟶ z.toInputs}
    (t : Inputs.Total f) (j : ContextEmbedding y z) (e : g ≫ j.select = f) :
    g = f ≫ j.insert := by
  refine Inputs.hom_ext fun a => ?_
  let u := f ≫ j.insert
  have d : u ≫ j.select = f := by
    unfold u
    rw [Category.assoc, j.insert_select, Category.comp_id]
  by_cases h : a ∈ Set.range j.atCell
  · obtain ⟨b, rfl⟩ := h
    have k : (g ≫ j.select).term b = (u ≫ j.select).term b := by rw [e,d]
    rw [select, Inputs.term_comp_pick, Inputs.term_comp_pick] at k
    apply_fun (LinearGrammar.ascribe · _ (j.preservesColor b).symm) at k
    rw [Inputs.chase_ascribe, Inputs.chase_ascribe, LinearGrammar.ascribe_refl,
        LinearGrammar.ascribe_refl] at k
    exact k
  have k : ∀ u : x.toInputs ⟶ z.toInputs, u ≫ j.select = f →
      u.term a = LinearGrammar.vac _ _ := by
    intro u k
    rw [← LinearGrammar.used_empty]
    refine Set.eq_empty_of_forall_notMem fun i p => ?_
    obtain ⟨b, q⟩ := t i
    rw [← k, select, Inputs.term_comp_pick, LinearGrammar.used_ascribe] at q
    exact h ⟨b, u.disjointInputs q p⟩
  exact (k g e).trans (k u d).symm

lemma insert_square {w : ContextPresentation C} {f : x.toInputs ⟶ y.toInputs}
    {g : w.toInputs ⟶ z.toInputs}
    (t : Inputs.Total f) {i : ContextEmbedding x w} {j : ContextEmbedding y z}
    (e : g ≫ j.select = i.select ≫ f) :
    i.insert ≫ g = f ≫ j.insert :=
  extend t j (by rw [Category.assoc, e, i.insert_select_assoc])

end

variable {σ : Bool} {v : Set OAI.Geometry.ExoticSphere.Incidence.Seam}
  {x y z w : ContextPresentation (VertexColor σ v)}

lemma root_comp_select (f : x.toInputs ⟶ y.toInputs) (j : ContextEmbedding z y) (a) :
    ((f ≫ j.select).term a).vertexInput = (f.term (j.atCell a)).vertexInput := by
  rw [select, Inputs.term_comp_pick]; rfl

lemma inputs_comp_select (f : x.toInputs ⟶ y.toInputs) (j : ContextEmbedding z y) (a) :
    ((f ≫ j.select).term a).bandWord = (f.term (j.atCell a)).bandWord := by
  rw [select, Inputs.term_comp_pick]; rfl

lemma root_select_comp (f : x.toInputs ⟶ y.toInputs) (j : ContextEmbedding x z) (a) :
    ((j.select ≫ f).term a).vertexInput = (f.term a).vertexInput.map j.atCell := by
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.vertexInput_sub]
  cases h : (f.term a).vertexInput with
  | none => rfl
  | some b =>
    have k := (f.term a).core h
    have m : z.color (j.atCell b) ≠ .band := by
      rw [j.preservesColor, k.1]; exact k.2
    change (j.select.term b).vertexInput = _
    rw [select, Inputs.term_pick, VertexOperation.vertexInput_ascribe, VertexOperation.var_eq',
        VertexOperation.vertexInput_var, ite_eq_right m]
    rfl

lemma inputs_select_comp (f : x.toInputs ⟶ y.toInputs) (j : ContextEmbedding x z) (a s) :
    ((j.select ≫ f).term a).bandWord s =
      ((f.term a).bandWord s).map (fun p => (j.atCell p.1, p.2)) := by
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub]
  convert relabel_map ((f.term a).bandWord s) j.atCell using 1
  rw [← List.nil_append (relabel _ (fun b => [(j.atCell b, 1)]))]
  congr 1
  · cases h : (f.term a).vertexInput with
    | none => rfl
    | some b =>
      have k := (f.term a).core h
      have m : z.color (j.atCell b) ≠ .band := by
        rw [j.preservesColor, k.1]; exact k.2
      change (j.select.term b).bandWord s = _
      rw [select, Inputs.term_pick, VertexOperation.bandWord_ascribe, VertexOperation.var_eq',
          VertexOperation.bandWord_var,
        ite_eq_right (fun h => m h.left)]
  · apply relabel_congr
    intro b t hb
    have k : z.color (j.atCell b) = .band := (j.preservesColor b).trans ((f.term a).band hb).1
    rw [select, Inputs.term_pick, VertexOperation.bandWord_ascribe, VertexOperation.var_eq',
        VertexOperation.bandWord_var,
      ite_eq_left ⟨k, rfl⟩]

def mapMarkedCell (j : ContextEmbedding x z) (p : x.ι × TorusMatrix) := (j.atCell p.1, p.2)

structure Relabel (i : ContextEmbedding x w) (j : ContextEmbedding y z)
    (f : x.toInputs ⟶ y.toInputs) (g : w.toInputs ⟶ z.toInputs) : Prop where
  root (a) : (g.term (j.atCell a)).vertexInput = (f.term a).vertexInput.map i.atCell
  inputs (a s) : (g.term (j.atCell a)).bandWord s = ((f.term a).bandWord s).map i.mapMarkedCell

variable {f : x.toInputs ⟶ y.toInputs} {g : w.toInputs ⟶ z.toInputs}
    {i : ContextEmbedding x w} {j : ContextEmbedding y z}

lemma Relabel.insert_square (p : Relabel i j f g) (tf : Inputs.Total f) :
    i.insert ≫ g = f ≫ j.insert := by
  refine ContextEmbedding.insert_square tf (Inputs.hom_ext fun a => VertexOperation.ext ?_ (funext fun s => ?_))
  · rw [root_comp_select, root_select_comp, p.root]
  · rw [inputs_comp_select, inputs_select_comp, p.inputs]; rfl

lemma Relabel.send_square (X : SplitDiagram (TermContext (VertexColor σ v))
      BigradedDG.Morita.DGAlgebra)
    (p : Relabel i j f g) (tf : Inputs.Total f) (tg : Inputs.Total g) :
    i.send X ≫ X.totalMap _ _ tg = X.totalMap _ _ tf ≫ j.send X := by
  rw [send, send, X.totalMap_comp, X.totalMap_comp]
  exact X.totalMap_congr _ _ _ _ (p.insert_square tf)

lemma eq_of_fullTerm (f g : x.toInputs ⟶ y.toInputs) (b)
    (h : f.term b = g.term b)
    (use : ∀ i, i ∈ LinearGrammar.used (f.term b)) : f = g := by
  refine Inputs.hom_ext fun a => ?_
  by_cases k : a = b
  · subst a; exact h
  have l : ∀ g : x.toInputs ⟶ y.toInputs, f.term b = g.term b →
      g.term a = LinearGrammar.vac _ _ := by
    intro g h
    rw [← LinearGrammar.used_empty]
    exact Set.eq_empty_of_forall_notMem
      (fun i p => k (g.disjointInputs p (show i ∈ LinearGrammar.used (g.term b) from h ▸ use i)))
  exact (l f rfl).trans (l g h).symm

variable [Subsingleton x.ι]

lemma eqOfFullTerm_root (f g : x.toInputs ⟶ y.toInputs) (b i)
    (h : (f.term b).vertexInput = some i)
    (k : (g.term b).vertexInput = some i) : f = g := by
  refine eq_of_fullTerm f g b (VertexOperation.ext (h.trans k.symm)
    (funext fun s => ?_)) (fun j => Subsingleton.elim i j ▸ VertexOperation.used_vertexInput _ h)
  have l :
      ∀ q : VertexOperation x.color (y.color b), q.vertexInput = some i → q.bandWord s = [] := by
    intro q e
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨j, t⟩ hj
    cases Subsingleton.elim i j
    exact q.ne_band hj e
  exact (l _ h).trans (l _ k).symm

private lemma singletonWord {I : Type} [Subsingleton I] (w : Word I) (h : LinearWord w)
    (p) (hp : p ∈ w) : w = [p] := by
  cases w with
  | nil => cases hp
  | cons q w =>
    cases w with
    | nil => cases List.mem_singleton.mp hp; rfl
    | cons r _ =>
      have e := (List.nodup_cons.mp h).1
      exact (e (List.mem_cons.mpr (Or.inl (Subsingleton.elim q.1 r.1)))).elim

lemma eqOfFullTerm_inputs (f g : x.toInputs ⟶ y.toInputs) (b s i t)
    (h : (i, t) ∈ (f.term b).bandWord s)
    (k : (i, t) ∈ (g.term b).bandWord s) : f = g := by
  refine eq_of_fullTerm f g b (VertexOperation.ext ?_ (funext fun s' => ?_))
    (fun j => Subsingleton.elim i j ▸ VertexOperation.used_bandWord _ h)
  · have l :
        ∀ q : VertexOperation x.color (y.color b), (i, t) ∈ q.bandWord s → q.vertexInput =
          none := by
      intro q e
      cases k : q.vertexInput with
      | none => rfl
      | some j =>
        cases Subsingleton.elim i j
        exact (q.ne_band e k).elim
    exact (l _ h).trans (l _ k).symm
  · by_cases eqn : s = s'
    · subst s'
      exact (singletonWord _ ((f.term b).nodup s) _ h).trans
        (singletonWord _ ((g.term b).nodup s) _ k).symm
    have l :
        ∀ q : VertexOperation x.color (y.color b), (i, t) ∈ q.bandWord s → q.bandWord s' = [] := by
      intro q e
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨j, u⟩ hj
      cases Subsingleton.elim i j
      exact eqn (q.unique e hj)
    exact (l _ h).trans (l _ k).symm

omit [Subsingleton x.ι]

lemma insert_root (j : ContextEmbedding x y) (i : x.ι) (h : x.color i ≠ .band) :
    (j.insert.term (j.atCell i)).vertexInput = some i := by
  rw [j.term_insert, VertexOperation.vertexInput_ascribe, VertexOperation.var_eq',
      VertexOperation.vertexInput_var, ite_eq_right h]

lemma carry_root (j : ContextEmbedding x y) (f : y.toInputs ⟶ z.toInputs)
    {b i} (h : (f.term b).vertexInput = some (j.atCell i)) :
    ((j.insert ≫ f).term b).vertexInput = some i := by
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.vertexInput_sub, h]
  have hb := (f.term b).core h
  exact j.insert_root i (by rw [← j.preservesColor, hb.1]; exact hb.2)

lemma insert_inputs (j : ContextEmbedding x y) (i : x.ι) (h : x.color i = .band) :
    (i, 1) ∈ (j.insert.term (j.atCell i)).bandWord 0 := by
  rw [j.term_insert, VertexOperation.bandWord_ascribe, VertexOperation.var_eq',
      VertexOperation.bandWord_var, ite_eq_left ⟨h, rfl⟩]
  exact List.mem_singleton.mpr rfl

lemma carry_inputs (j : ContextEmbedding x y) (f : y.toInputs ⟶ z.toInputs)
    {b s t i} (h : (j.atCell i, t) ∈ (f.term b).bandWord s) :
    (i, t) ∈ ((j.insert ≫ f).term b).bandWord s := by
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub, List.mem_append,
      mem_relabel]
  exact Or.inr ⟨_, _, h, 1, j.insert_inputs i ((j.preservesColor i).symm.trans
        ((f.term b).band h).1),
    TorusMatrix.right_one t⟩

lemma inputs_comp_insert (f : x.toInputs ⟶ y.toInputs) (j : ContextEmbedding y z) (a) :
    ((f ≫ j.insert).term (j.atCell a)).bandWord = (f.term a).bandWord := by
  rw [← inputs_comp_select, Category.assoc, j.insert_select, Category.comp_id]

end CategoryTheory.HorizontalBar.ContextEmbedding

end

end OAI
