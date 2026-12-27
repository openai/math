module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Vectors for virtual projectives

Here spanning needs a family version of finite columns; a fixed finite set
of vectors cannot generate free objects of unbounded rank. We say a set
spans if it covers the columns of a split epimorphism from a concrete
projective, in the sense that for any sequence of individual columns there
is a vector giving those columns along a subsequence. In particular the
vectors suffice to detect maps at every point. The stronger subsequence
condition allows later transport to precision quotients, while being stable
under arbitrary reindexings.

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor` for the external product instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

private theorem selector {I : Type} {m : I → Shape} (i : ℕ → I) (x : ∀ n, m (i n)) :
    ∃ (f : ∀ i, Option (m i)) (σ : ℕ ↪ ℕ), ∀ n, f (i (σ n)) = some (x (σ n)) := by
  classical
  by_cases h : (Set.range i).Finite
  · let p (n : ℕ) : (Σ j : Set.range i, (m j).carrier) := ⟨⟨i n,n,rfl⟩,x n⟩
    have := h.fintype
    obtain ⟨⟨j,y⟩, hy⟩ := Finite.exists_infinite_fiber p
    let q := Infinite.natEmbedding ↥(p ⁻¹' {⟨j,y⟩})
    refine ⟨Function.update (fun _ => none) j.val (some y),
      ⟨fun n => (q n).val, Subtype.val_injective.comp q.injective⟩, fun n => ?_⟩
    have a : p (q n).val = ⟨j,y⟩ := (q n).property
    change _ = some (x (q n).val)
    dsimp only [Function.Embedding.coeFn_mk]
    generalize (q n).val = k at *
    cases a
    exact Function.update_self ..
  · let q := Set.Infinite.natEmbedding _ h
    choose k hk using fun j : Set.range i => j.property
    let g (j : Set.range i) : m j := hk j ▸ x (k j)
    refine ⟨fun j => if h : j ∈ Set.range i then some (g ⟨j,h⟩) else none,
      ⟨fun n => k (q n), fun a b e => q.injective (Subtype.ext
        ((hk _).symm.trans ((congrArg i e).trans (hk _))))⟩, fun n => ?_⟩
    simp only [Function.Embedding.coeFn_mk, _root_.dite_eq_left (Set.mem_range_self _)]
    have e : k ⟨i (k (q n)), Set.mem_range_self _⟩ = k (q n) :=
      congrArg k (Subtype.ext (hk _))
    congr 1
    dsimp [g]
    have tr {j j' : ℕ} (h : j = j') : (congrArg i h ▸ x j : m (i j')) = x j' := by subst j'; rfl
    exact tr e

variable {I J : Type} {R R' : Type*} [Ring R] [Ring R']
  {L : Plot R} {b : Budget I} {S : I → Subring R}

namespace VP

instance : HasVectors (VP L b S) := ⟨free L S 1 (.one b)⟩
lemma unit_isConcrete : (vunit (VP L b S)).IsConcrete := rfl

instance (i : I) : Vec.Push (eval (L := L) (b := b) (S := S) i) where
  iso := Iso.refl _
  op v := Vec.mk (v.hom.raw i)
  law v := (Category.id_comp (v.hom.raw i)).symm

instance (i : I) : Vec.Push (evalOver (L := L) (b := b) (S := S) i) where
  iso := Iso.refl _
  op v := Vec.mk ((evalOver i).map v.hom)
  law _ := (Category.id_comp _).symm

variable {X Y W : VP L b S}

def Hits (p : W ⟶ X) (s : Set (Vec X)) : Prop :=
  ∀ (i : ℕ → I) (x : ∀ n, (W.raw (i n)).shape), ∃ v ∈ s, ∃ σ : ℕ ↪ ℕ,
    ∀ n, Vec.push (eval (i (σ n))) v = Raw.col (p.raw (i (σ n))) (x (σ n))

def Spans (s : Set (Vec X)) : Prop :=
  ∃ (W : VP L b S) (p : W ⟶ X) (q : X ⟶ W), W.IsConcrete ∧ q ≫ p = 𝟙 _ ∧ Hits p s

variable {s t : Set (Vec X)}

theorem Hits.col_mem {p : W ⟶ X} (h : Hits p s) (i x) :
    Raw.col (p.raw i) x ∈ Vec.push (eval i) '' s := by
  obtain ⟨v,hv,_,e⟩ := h (fun _ => i) (fun _ => x)
  exact ⟨v,hv,e 0⟩

theorem Spans.ap (h : Spans s) (f : X ⟶ Y) (g : Y ⟶ X) (e : g ≫ f = 𝟙 _) :
    Spans (Vec.ap f '' s) := by
  obtain ⟨W,p,q,k,r,h⟩ := h
  refine ⟨W,p ≫ f,g ≫ q,k,?_,?_⟩
  · rw [Category.assoc, ← Category.assoc q, r, Category.id_comp, e]
  intro i x
  obtain ⟨v,hv,σ,m⟩ := h i x
  exact ⟨v.ap f,⟨_,hv,rfl⟩,σ,fun n => by rw [← Vec.push_ap, m]; rfl⟩

theorem Spans.eval (h : Spans s) (i) : Vec.Span (Vec.push (eval i) '' s) := by
  obtain ⟨W,p,q,_,r,h⟩ := h
  refine ⟨(W.raw i).shape,inferInstance,Raw.col (p.raw i),Raw.row (q.raw i),h.col_mem i,?_⟩
  rw [Raw.sum_row_col, ← Hom.raw_comp, r]
  rfl

instance : VectorSpan (VP L b S) where
  spans := Spans
  unit := ⟨_,𝟙 _,𝟙 _,unit_isConcrete,Category.id_comp _, fun _ _ =>
      ⟨Vec.one, Set.mem_singleton _, Function.Embedding.refl _, fun _ => rfl⟩⟩
  mono := by
    rintro X s t ⟨W,p,q,k,r,h⟩ e
    refine ⟨W,p,q,k,r,fun i x => ?_⟩
    obtain ⟨v,hv,m⟩ := h i x
    exact ⟨v,e hv,m⟩
  iso h e := h.ap _ _ e.inv_hom_id
  detect {X Y s f g} h _ e := Hom.ext fun i =>
    (h.eval i).ext (Vec.span_univ _) (by
      rintro _ ⟨v,hv,rfl⟩
      change _ = (Vec.push (eval i) v).ap ((eval i).map g)
      exact congrArg (Vec.push (eval i)) (e v hv))

instance (i : I) : Vec.SpanPush (eval (L := L) (b := b) (S := S) i) where
  map h := Spans.eval h _

instance (i : I) : Vec.SpanPush (evalOver (L := L) (b := b) (S := S) i) where
  map {X s} h := by
    obtain ⟨W,p,q,_,r,h⟩ := h
    choose v hv e using h.col_mem i
    refine ⟨(W.raw i).shape,inferInstance, fun x => Vec.push (evalOver i) (v x),
      fun x => RawOver.liftHom (Raw.row (q.raw i) x) (fun _ y => q.over i x y),
      fun x => ⟨_,hv x,rfl⟩, ?_⟩
    apply (RawOver.forget _).map_injective
    rw [Functor.map_sum]
    change (∑ x, Raw.row (q.raw i) x ≫ (Vec.push (eval i) (v x)).hom) = _
    simp only [e, Raw.sum_row_col]
    rw [← Hom.raw_comp, r]
    rfl

/-- Projected columns, choosing zero when no column is specified. -/
def selectorVec (hx : X.IsConcrete) (x : ∀ i, Option (X.raw i).shape) : Vec X :=
  let bmat : CMat R (fun i => (X.raw i).shape) 1 :=
    fun i => Matrix.of (fun y _ => if x i = some y then 1 else 0)
  Vec.mk {
    raw := fun i => Raw.hom ((X.raw i).proj * bmat i) (Matrix.mul_one _)
      (by rw [← Matrix.mul_assoc, Proj.proj_idem])
    over := fun i y z => (S i).sum_mem fun t _ => (S i).mul_mem (X.over i y t)
      (show bmat i t z ∈ S i by
        simp only [bmat, Matrix.of_apply]; split <;> simp)
    good := (good_iff_concrete unit_isConcrete hx _).mpr
      (hx.good.mul (Plot.Good.bit (x := bmat) hx.good.row (.one _) (by
        intro i y z; simp only [bmat, Matrix.of_apply]; split <;> simp)))
  }

theorem selectorVec_eval (hx : X.IsConcrete) {x : ∀ i, Option (X.raw i).shape}
    {i y} (e : x i = some y) :
    Vec.push (eval i) (selectorVec hx x) = Raw.col (𝟙 (X.raw i)) y := by
  apply Vec.ext
  apply Proj.Hom.ext_matrix
  ext z _
  change (∑ t, (X.raw i).proj z t * (if x i = some t then 1 else 0)) = (X.raw i).proj z y
  simp [e]

theorem IsConcrete.spanned (hx : X.IsConcrete) : Vec.Spanned X := by
  refine ⟨X,𝟙 _,𝟙 _,hx,Category.id_comp _,fun i x => ?_⟩
  obtain ⟨f,σ,e⟩ := selector (m := fun i => (X.raw i).shape) i x
  exact ⟨selectorVec hx f,Set.mem_univ _,σ,fun n => selectorVec_eval hx (e n)⟩

-- existential reduction isolated to avoid exposing a heavy choice
private theorem all_spanned (X : VP L b S) : Vec.Spanned X := by
  let t := L.trivialization b S
  exact (t.isConcrete _).spanned.of_iso (t.forget.objObjPreimageIso X)

instance : VectorSpanned (VP L b S) := ⟨all_spanned⟩

variable (r : J → I) {c : Budget J} {T : J → Subring R}
  (le : (b.comp r).Le c) (hs : ∀ j, S (r j) ≤ T j)

instance : Vec.Push (pull (L := L) r le hs) where
  iso := Iso.refl _
  op v := Vec.mk ((pull r le hs).map v.hom)
  law _ := (Category.id_comp _).symm

instance : Vec.SpanPush (pull (L := L) r le hs) where
  map h := by
    obtain ⟨W,p,q,k,e,h⟩ := h
    refine ⟨_,(pull r le hs).map p,(pull r le hs).map q,
      W.license_pull k r le, by rw [← Functor.map_comp, e, CategoryTheory.Functor.map_id], fun i x => ?_⟩
    obtain ⟨v,hv,m⟩ := h (fun n => r (i n)) x
    exact ⟨Vec.push _ v,⟨_,hv,rfl⟩,m⟩

end VP
namespace PlotHom
open VP

variable {L' : Plot R'} {S' : I → Subring R'} (F : PlotHom L L')
    (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i)

def vpVectorIso : vunit (VP L' b S') ≅ (F.vp hs).obj (vunit (VP L b S)) where
  hom := {
    raw := fun _ => (Vec.pushIso (Raw.baseChange F.f)).hom
    over := by
      intro i x y
      change (1 : R') ∈ S' i
      simp
    good := (good_iff_concrete unit_isConcrete (F.isConcrete hs unit_isConcrete) _).mpr
      (Plot.Good.one (.one b))
  }
  inv := {
    raw := fun _ => (Vec.pushIso (Raw.baseChange F.f)).inv
    over := by
      intro i x y
      change (1 : R') ∈ S' i
      simp
    good := (good_iff_concrete (F.isConcrete hs unit_isConcrete) unit_isConcrete _).mpr
      (Plot.Good.one (.one b))
  }
  hom_inv_id := VP.Hom.ext fun _ => (Vec.pushIso (Raw.baseChange F.f)).hom_inv_id
  inv_hom_id := VP.Hom.ext fun _ => (Vec.pushIso (Raw.baseChange F.f)).inv_hom_id

instance : Vec.Push (F.vp (b := b) hs) where
  iso := vpVectorIso F hs
  op v := Vec.mk {
    raw := fun i => (Vec.push (Raw.baseChange F.f) (Vec.push (eval i) v)).hom
    over := fun i x y => hs i _ (v.hom.over i x y)
    good := by
      let f := (vpVectorIso F hs).hom ≫ (F.vp hs).map v.hom
      exact (show f.raw = _ from funext fun i =>
        (Vec.hom_push (Raw.baseChange F.f) (Vec.push (eval i) v)).symm) ▸ f.good
  }
  law v := VP.Hom.ext fun i => Vec.hom_push (Raw.baseChange F.f) (Vec.push (eval i) v)

instance : Vec.SpanPush (F.vp (b := b) hs) where
  map h := by
    obtain ⟨W,p,q,k,r,h⟩ := h
    refine ⟨_,(F.vp hs).map p,(F.vp hs).map q,F.isConcrete hs k,
      by rw [← Functor.map_comp, r, CategoryTheory.Functor.map_id], fun i x => ?_⟩
    obtain ⟨v,hv,σ,m⟩ := h i x
    exact ⟨Vec.push _ v,⟨_,hv,rfl⟩,σ,fun n => congrArg (Vec.push (Raw.baseChange F.f)) (m n)⟩

end PlotHom
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
