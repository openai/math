module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Vectors for precision quotients

Many precision controls can detect smallness of a good matrix from sequences
of its columns. We define a spanning condition stable under reindexing and
tensor products.

* `Proj.SeqSpan s` for a set of vectors: some split epimorphism to the object
  has a representative matrix such that along any sequence of columns
  we can hit a subsequence **exactly** by a representative of a vector in
  our set, as in `VP.Spans`.
* `Control.SeqDetect C` opts into using this as `VectorSpan` via the
  smallness criterion.
* Then vectors always span, and reindexing and tensoring preserve spanning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log
open CategoryTheory

variable {I J : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C D E : Control R}

/-- A good matrix is small if along any sequence of columns, some
subsequence can be hit by a small matrix (single column family).
Only set this instance for controls where we want to use `Proj.SeqSpan`
(no other overlapping `VectorSpan` instance). -/
class Control.SeqDetect (C : Control R) : Prop where
  detect {m n} {a : MF R m n} : C.Good a →
    (∀ (i : ℕ → I) (x : ∀ k, n (i k)), ∃ b : MF R m 1, C.Small b ∧
      ∃ σ : ℕ ↪ ℕ, ∀ k y, b (i (σ k)) y () = a (i (σ k)) y (x (σ k))) →
    C.Small a

namespace Proj
variable {X X' : Proj C} {Y : Proj D} {s t : Set (Vec X)}

/-- The family s hits the columns of a representative p. -/
def Hits (p : Rep X' X) (s : Set (Vec X)) : Prop :=
  ∀ (i : ℕ → I) (x : ∀ k, X'.n (i k)), ∃ v : Rep (vunit _) X, Vec.mk v.arrow ∈ s ∧
    ∃ σ : ℕ ↪ ℕ, ∀ k y, v.mat (i (σ k)) y () = p.mat (i (σ k)) y (x (σ k))

/-- Seq-spanning: hit a representative of some split epimorphism. -/
def SeqSpan (s : Set (Vec X)) : Prop :=
  ∃ (X' : Proj C) (p : Rep X' X) (g : X ⟶ X'), g ≫ p.arrow = 𝟙 _ ∧ Hits p s

private theorem hit_comp {X'' : Proj C} {p : Rep X' X} (a : Rep X X'')
    {v : Rep (vunit _) X} {i x} (h : ∀ y, v.mat i y () = p.mat i y x) (y) :
    (v.comp a).mat i y () = (p.comp a).mat i y x :=
  Finset.sum_congr rfl fun z _ => congrArg (a.mat i y z * ·) (h z)

theorem Hits.ap {X'' : Proj C} {p : Rep X' X} (h : Hits p s) (a : Rep X X'') :
    Hits (p.comp a) (Vec.ap a.arrow '' s) := by
  intro i x
  obtain ⟨v,hv,σ,m⟩ := h i x
  exact ⟨v.comp a, ⟨_,hv,Vec.ext (v.arrow_comp_arrow _)⟩, σ, fun k => hit_comp a (m k)⟩

theorem SeqSpan.mono (h : SeqSpan s) (e : s ⊆ t) : SeqSpan t := by
  obtain ⟨Z,p,g,hg,h⟩ := h
  refine ⟨Z,p,g,hg,fun i x => ?_⟩
  obtain ⟨v,hv,m⟩ := h i x
  exact ⟨v,e hv,m⟩

theorem SeqSpan.ap (h : SeqSpan s) (f : X ⟶ X') (r : X' ⟶ X)
    (hr : r ≫ f = 𝟙 _) : SeqSpan (Vec.ap f '' s) := by
  obtain ⟨Z,p,g,hg,h⟩ := h
  induction f using Hom.induction with
  | _ a =>
    refine ⟨Z,p.comp a,r ≫ g,?_,h.ap a⟩
    rw [← Rep.arrow_comp_arrow, Category.assoc, ← Category.assoc g, hg, Category.id_comp, hr]

theorem Hits.detect [C.SeqDetect] {Z : Proj C} {p : Rep Z X} (h : Hits p s)
    {f g : X ⟶ X'} (e : ∀ v ∈ s, v.ap f = v.ap g) :
    p.arrow ≫ f = p.arrow ≫ g := by
  induction f using Hom.induction; induction g using Hom.induction
  rename_i a b
  rw [Rep.arrow_comp_arrow, Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
  apply Control.SeqDetect.detect ((p.comp a).good.sub (p.comp b).good)
  intro i x
  obtain ⟨v,hv,σ,m⟩ := h i x
  have hh : v.arrow ≫ a.arrow = v.arrow ≫ b.arrow := congrArg Vec.hom (e _ hv)
  rw [Rep.arrow_comp_arrow, Rep.arrow_comp_arrow, Rep.arrow_eq_iff] at hh
  exact ⟨_, hh, σ, fun k y => congrArg₂ (· - ·) (hit_comp a (m k) y) (hit_comp b (m k) y)⟩

theorem SeqSpan.ext [C.SeqDetect] (h : SeqSpan s) {f g : X ⟶ X'}
    (e : ∀ v ∈ s, v.ap f = v.ap g) : f = g := by
  obtain ⟨Z,p,r,rp,h⟩ := h
  have := congrArg (r ≫ ·) (h.detect e)
  simpa only [← Category.assoc, rp, Category.id_comp] using this

instance (priority := 100) [C.SeqDetect] : VectorSpan (Proj C) where
  spans := SeqSpan
  unit := ⟨_, .id _, 𝟙 _, Category.id_comp _, fun _ _ =>
    ⟨.id _, Set.mem_singleton _, .refl _, fun _ _ => rfl⟩⟩
  mono := SeqSpan.mono
  iso h e := h.ap _ _ e.inv_hom_id
  detect h _ := h.ext

/-! ## Reindex -/

section
variable {r : J → I} {F : Control (fun j => R (r j))} (k : Reindex C r F)

theorem Hits.reindex {p : Rep X' X} (h : Hits p s) :
    Hits (k.mapRep p) (Vec.push k.functor '' s) := by
  intro j x
  obtain ⟨v,hv,σ,m⟩ := h (r ∘ j) x
  exact ⟨k.mapRep v, ⟨_,hv,Vec.ext (k.map_arrow v)⟩, σ, m⟩

theorem SeqSpan.reindex (h : SeqSpan s) : SeqSpan (Vec.push k.functor '' s) := by
  obtain ⟨Z,p,g,hg,h⟩ := h
  refine ⟨_, k.mapRep p, k.functor.map g, ?_, h.reindex k⟩
  rw [← k.map_arrow, ← k.functor.map_comp, hg, k.functor.map_id]

instance (priority := 100) [C.SeqDetect] [F.SeqDetect] : Vec.SpanPush k.functor :=
  ⟨SeqSpan.reindex k⟩

end

/-! ## Kronecker -/

variable (K : Kronecker C D E) {Y' : Proj D} {t : Set (Vec Y)}

theorem prod_arrow (v : Rep (vunit _) X) (w : Rep (vunit _) Y) :
    Vec.prod K.biAdd (Vec.mk v.arrow) (Vec.mk w.arrow) =
      Vec.mk (K.unitRelabel.preRep (K.mapRep v w)).arrow := by
  apply Vec.ext
  change K.unitRelabel.pre (K.map v.arrow w.arrow) = _
  rw [K.map_arrow, Relabel.pre_arrow]; rfl

theorem Hits.prod {p : Rep X' X} {q : Rep Y' Y} (h : Hits p s) (l : Hits q t) :
    Hits (K.mapRep p q) (Set.image2 (Vec.prod K.biAdd) s t) := by
  intro i x
  obtain ⟨v,hv,σ,m⟩ := h i (fun n => (x n).1)
  obtain ⟨w,hw,τ,u⟩ := l (fun n => i (σ n)) (fun n => (x (σ n)).2)
  exact ⟨_,⟨_,hv,_,hw,prod_arrow K v w⟩,τ.trans σ,
    fun n y => congrArg₂ (· * ·) (m (τ n) y.1) (u n y.2)⟩

theorem SeqSpan.prod (h : SeqSpan s) (l : SeqSpan t) :
    SeqSpan (Set.image2 (Vec.prod K.biAdd) s t) := by
  obtain ⟨_,p,f,r,h⟩ := h
  obtain ⟨_,q,g,r',l⟩ := l
  refine ⟨_, K.mapRep p q, K.map f g, ?_, h.prod K l⟩
  rw [← K.map_arrow, ← K.map_comp, r, r', K.map_id]
  rfl

instance (priority := 100) [C.SeqDetect] [D.SeqDetect] [E.SeqDetect] : Vec.SpanProd K.biAdd :=
  ⟨SeqSpan.prod K⟩

/-! ## All objects spanned -/

-- As in VPVector.
theorem selector {m : I → Shape} (i : ℕ → I) (x : ∀ n, m (i n)) :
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

theorem hits_id (X : Proj C) : Hits (Rep.id X) Set.univ := by
  intro i x
  obtain ⟨f,σ,e⟩ := selector (m := X.n) i x
  let b : MF R X.n 1 := fun j => Matrix.of fun y _ => if f j = some y then 1 else 0
  have hb : C.Good b := by
    apply C.good_bit X.size C.size_one
    intro j y z; simp only [b, Matrix.of_apply]; split <;> simp
  refine ⟨Rep.project _ _ b hb, Set.mem_univ _, σ, fun k y => ?_⟩
  change (X.e * b * (1 : MF R 1 1)) _ _ _ = X.e (i (σ k)) y (x (σ k))
  rw [MF.mul_one]
  simp [MF.mul_apply, Matrix.mul_apply, b, e]

theorem seqSpan_univ (X : Proj C) : SeqSpan (X := X) Set.univ :=
  ⟨_, .id _, 𝟙 _, Category.id_comp _, hits_id X⟩

instance (priority := 100) [C.SeqDetect] : VectorSpanned (Proj C) :=
  ⟨seqSpan_univ⟩

end Proj

namespace Control.SeqDetect

/-- Criterion via countably many tests on entries. Each test k
suffices to establish smallness, and a small column passes all large k. -/
theorem of_test (P : ℕ → ∀ i : I, R i → Prop)
    (enough : ∀ {m n} {a : MF R m n}, C.Good a →
      (∃ k, ∀ i y x, P k i (a i y x)) → C.Small a)
    (large : ∀ {m} {b : MF R m 1}, C.Small b →
      ∃ N, ∀ k, N ≤ k → ∀ i y, P k i (b i y ())) :
    C.SeqDetect := by
  refine ⟨fun ha h => enough ha ?_⟩
  by_contra! H
  choose i y x bad using H
  obtain ⟨b,hb,σ,e⟩ := h i x
  obtain ⟨N,hN⟩ := large hb
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := (Set.infinite_range_of_injective σ.injective).exists_gt N
  apply bad (σ k)
  rw [← e]
  exact hN _ hk.le _ _

end Control.SeqDetect

/-!
To activate the vector spanning calculus on a structured family
of controls `A.ctrl`, make an instance

```
instance (A : ...) : Control.SeqDetect (no_index A.ctrl)
```

(`no_index` can avoid discr-tree matching issues when fields involve projections).
-/

end BSD.Log

namespace BSD.Log.Plot.Trivialization
open CategoryTheory

variable {I : Type} {R : Type*} [Ring R]
variable {L : Plot R} {b : Budget I} {S : I → Subring R}
  {C : Control (fun _ : I => R)} [C.Exact]
  (h : L.Trivialization b S C)

instance : Vec.Push h.forget where
  iso := Iso.refl _
  op v := Vec.mk (h.forget.map v.hom)
  law _ := (Category.id_comp _).symm

instance : Vec.Push h.realize :=
  .ofIso (h.equiv.counitIso.symm.app _)

variable {X : VP L b S} {P Q : Proj C} {s : Set (Vec P)}

theorem vec_realize_unit (v : Vec X) :
    Vec.push h.forget (Vec.push h.realize v) = v.ap (h.equiv.unit.app X) := by
  apply Vec.ext
  change h.equiv.inverse.map (h.equiv.counitInv.app (vunit _) ≫ h.equiv.functor.map v.hom) = _
  rw [Functor.map_comp, ← h.equiv.unit_app_inverse]
  exact (h.equiv.unit.naturality v.hom).symm

private theorem col_iff (p : Proj.Rep Q P) (v : Proj.Rep (vunit _) P) (i : I) (x : Q.n i) :
    Vec.push (VP.eval i) (Vec.push h.forget (Vec.mk v.arrow)) =
      Raw.col ((h.forget.map p.arrow).raw i) x ↔
    ∀ y, v.mat i y () = p.mat i y x := by
  constructor
  · intro e y
    rw [← v.mat_arrow, ← p.mat_arrow]
    exact congrArg (fun w => w.hom.matrix y ()) e
  · intro m
    rw [← v.mat_arrow, ← p.mat_arrow] at m
    exact Vec.ext (Proj.Hom.ext_matrix (Matrix.ext fun y _ => m y))

theorem hits_vec_iff (p : Proj.Rep Q P) :
    VP.Hits (h.forget.map p.arrow) (Vec.push h.forget '' s) ↔ Proj.Hits p s := by
  constructor
  · intro hh i x
    obtain ⟨_,⟨v,hv,rfl⟩,σ,m⟩ := hh i x
    exact ⟨v.hom.rep, by simpa, σ, fun k => (h.col_iff ..).mp (by simpa using m k)⟩
  · intro hh i x
    obtain ⟨v,hv,σ,m⟩ := hh i x
    exact ⟨_,⟨_,hv,rfl⟩,σ, fun k => (h.col_iff ..).mpr (m k)⟩

private theorem vec_span_source (w : Set (Vec (h.forget.obj P))) (hw : VP.Spans w) :
    ∃ (Q : Proj C) (f : h.forget.obj Q ⟶ h.forget.obj P) (g : h.forget.obj P ⟶ h.forget.obj Q),
      g ≫ f = 𝟙 _ ∧ VP.Hits f w := by
  obtain ⟨X,f,g,hx,hgf,k⟩ := hw
  have good := h.iff.mpr ⟨hx.good, X.over⟩
  let Q : Proj C := {
    n := _
    e := VP.pmatrix X.raw
    good := good
    idem := Control.Rel.of_eq good.rows good.rows (MF.ext fun i => (X.raw i).proj_idem)
  }
  exact ⟨Q,
    ⟨f.raw, f.over, (VP.good_iff_concrete (h.isConcrete _) (h.isConcrete _) _).mpr
      ((VP.good_iff_concrete hx (h.isConcrete _) _).mp f.good)⟩,
    ⟨g.raw, g.over, (VP.good_iff_concrete (h.isConcrete _) (h.isConcrete _) _).mpr
      ((VP.good_iff_concrete (h.isConcrete _) hx _).mp g.good)⟩, hgf, k⟩

theorem vec_span_iff :
    Vec.Span (Vec.push h.forget '' s) ↔ Proj.SeqSpan s := by
  constructor
  · intro hs
    obtain ⟨Q,f,g,hgf,k⟩ := h.vec_span_source _ hs
    obtain ⟨f,rfl⟩ := h.forget.map_surjective f
    obtain ⟨g,rfl⟩ := h.forget.map_surjective g
    induction f using Proj.Hom.induction with
    | _ p =>
      refine ⟨Q,p,g,h.forget.map_injective ?_,(h.hits_vec_iff p).mp k⟩
      rwa [h.forget.map_id, h.forget.map_comp]
  · rintro ⟨Q,p,g,hgf,k⟩
    exact ⟨_,h.forget.map p.arrow,h.forget.map g,h.isConcrete _,
      by rw [← h.forget.map_comp, hgf, h.forget.map_id],
      (h.hits_vec_iff p).mpr k⟩

variable [C.SeqDetect]

instance : Vec.SpanPush h.forget :=
  ⟨h.vec_span_iff.mpr⟩

instance : Vec.SpanPush h.realize where
  map {X s} hs := h.vec_span_iff.mp <| (hs.iso (h.equiv.unitIso.app X)).mono (by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,h.vec_realize_unit v⟩)

end BSD.Log.Plot.Trivialization

namespace BSD.Log
open CategoryTheory

theorem Kronecker.vec_reindex {I J : Type*} {R : I → Type*} [∀ i, Ring (R i)]
    {C D E : Control R} {p : J → I} {C' D' E' : Control (fun j => R (p j))}
    (K : Kronecker C D E) (L : Kronecker C' D' E')
    (r : Reindex C p C') (s : Reindex D p D') (t : Reindex E p E')
    {X : Proj C} {Y : Proj D} (x : Vec X) (y : Vec Y) :
    Vec.push t.functor (Vec.prod K.biAdd x y) =
      Vec.prod L.biAdd (Vec.push r.functor x) (Vec.push s.functor y) := by
  apply Vec.ext
  change t.functor.map (Vec.prod _ x y).hom = _
  erw [K.prod_hom, t.functor.map_comp, Proj.Relabel.pull_hom,
    K.reindex_map L r s t, L.prod_hom]
  rfl

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
