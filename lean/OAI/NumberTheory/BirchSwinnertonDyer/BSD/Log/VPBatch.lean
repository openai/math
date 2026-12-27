module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BatchAdj

/-!
# Batch sums for virtual projectives

`Budget.Batch β`: the sizes of β fit the budget. For `h : b.Batch β`,
`VP.total h` is batch sum, commuting strictly with pull along
reindexings (including relaxing and enlarging). `VP.adj h`: batch
adjunctions with repetition; inclusion/projection are the raw ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {I J : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget I}

abbrev Budget.Batch (b : Budget I) (β : I → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] :=
  b.Fits (fun i => Shape.of (β i))

variable {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {m n : (Σ i, β i) → Shape} {k : I → Shape}

open Shape (batch)

theorem Budget.Fits.total (ha : (b.comp Sigma.fst).Fits m) (h : b.Batch β) : b.Fits (batch m) :=
  Fits.sigma (m := fun i => Shape.of (β i)) (u := m) h ha

theorem Budget.Fits.slice (ha : b.Fits (batch m)) : (b.comp Sigma.fst).Fits m := by
  apply (ha.comp (Sigma.fst (β := β))).of_le
  rintro ⟨i,j⟩
  change Fintype.card (m ⟨i,j⟩) ≤ Fintype.card (Σ j, m ⟨i,j⟩)
  exact Fintype.card_le_of_injective (fun x => ⟨j,x⟩) (by intro x y h; cases h; rfl)

namespace Plot.Good

theorem cols {x : CMat R k (batch m)} (hx : L.Good b x) :
    L.Good (b.comp Sigma.fst) x.cols := by
  apply test (hx.row.comp _) hx.col.slice
  intro J r u v
  exact hx.entry_reindex (fun j => (r j).1) .rfl u (fun j => ⟨(r j).2,v j⟩)

theorem rows {x : CMat R (batch m) k} (hx : L.Good b x) :
    L.Good (b.comp Sigma.fst) x.rows := by
  apply test hx.row.slice (hx.col.comp _)
  intro J r u v
  exact hx.entry_reindex (fun j => (r j).1) .rfl (fun j => ⟨(r j).2,u j⟩) v

theorem of_cols (h : b.Batch β) (hk : b.Fits k)
    {x : CMat R k (batch m)} (hx : L.Good (b.comp Sigma.fst) x.cols) :
    L.Good b x := by
  apply test hk (hx.col.total h)
  intro J r u v
  exact hx.entry_reindex (fun j => ⟨r j,(v j).1⟩) .rfl u (fun j => (v j).2)

theorem of_rows (h : b.Batch β) (hk : b.Fits k)
    {x : CMat R (batch m) k} (hx : L.Good (b.comp Sigma.fst) x.rows) :
    L.Good b x := by
  apply test (hx.row.total h) hk
  intro J r u v
  exact hx.entry_reindex (fun j => ⟨r j,(u j).1⟩) .rfl (fun j => (u j).2) v

theorem blocks {x : CMat R (batch m) (batch n)} (hx : L.Good b x) :
    L.Good (b.comp Sigma.fst) x.blocks := by
  apply test hx.row.slice hx.col.slice
  intro J r u v
  exact hx.entry_reindex (fun j => (r j).1) .rfl (fun j => ⟨(r j).2,u j⟩) (fun j => ⟨(r j).2,v j⟩)

private theorem diag_eq (x : CMat R m n) (i) (u : batch m i) (v : batch n i) (e : v.1 = u.1) :
    x.diag (fun _ => R) i u v =
      x ⟨i,u.1⟩ u.2 (cast (congrArg (fun t => (n ⟨i,t⟩).carrier) e) v.2) := by
  rcases u; rcases v; cases e
  exact MF.diag_eq ..

theorem diag (h : b.Batch β) {x : CMat R m n} (hx : L.Good (b.comp Sigma.fst) x) :
    L.Good b (x.diag (fun _ => R)) := by
  apply test (hx.row.total h) (hx.col.total h)
  intro J r u v
  let p j := (v j).1 = (u j).1
  refine (Tame.extendZero (b := b.comp r) (p := p) (hx.entry_reindex
    (fun j : Subtype p => ⟨r j,(u j).1⟩) .rfl (fun j => (u j).2)
    (fun j => cast (congrArg (fun t => (n ⟨r j,t⟩).carrier) j.property) (v j).2))).congr ?_
  intro j
  split
  · exact (diag_eq x _ _ _ ‹p j›).symm
  · exact (MF.diag_ne (fun _ => R) x (r j) (u j).2 (v j).2 (Ne.symm ‹¬p j›)).symm

end Plot.Good

namespace Presentation
variable {α : Type} [Fintype α] [DecidableEq α]
  {X Y : α → Raw R} {U : Raw R}

@[instance_reducible]
def sum (p : ∀ i, Presentation (X i)) : Presentation (Raw.sum X) where
  n := Shape.sigma (fun i => (p i).n)
  i := Raw.hom (Raw.sumMap (fun i => (p i).i)).matrix
    (Raw.sumMap (fun i => (p i).i)).right_matrix (Matrix.one_mul _)
  p := Raw.hom (Raw.sumMap (fun i => (p i).p)).matrix
    (Matrix.mul_one _) (Raw.sumMap (fun i => (p i).p)).left_matrix
  ip := by
    have e : Raw.sumMap (fun i => (p i).i) ≫ Raw.sumMap (fun i => (p i).p) = 𝟙 _ := by
      rw [← Raw.sumMap_comp]; simp
    exact e

theorem sum_taut : sum (fun i => taut (X i)) = taut (Raw.sum X) := rfl

theorem sum_over {p : ∀ i, Presentation (X i)} {S : Subring R} (h : ∀ i, (p i).over S) :
    (sum p).over S := ⟨Raw.diag_mem (fun i => (h i).1), Raw.diag_mem (fun i => (h i).2)⟩

theorem encode_sumMap (p : ∀ i, Presentation (X i)) (q : ∀ i, Presentation (Y i))
    (f : ∀ i, X i ⟶ Y i) :
    (sum p).encode (sum q) (Raw.sumMap f) =
      Matrix.blockDiagonal' (fun i => (p i).encode (q i) (f i)) := by
  change (Raw.sumMap (fun i => (p i).p) ≫ Raw.sumMap f ≫ Raw.sumMap (fun i => (q i).i)).matrix = _
  rw [← Raw.sumMap_comp, ← Raw.sumMap_comp]
  rfl

theorem encode_cols (p : ∀ i, Presentation (X i)) (q : Presentation U)
    (f : Raw.sum X ⟶ U) (x i y) :
    (sum p).encode q f x ⟨i,y⟩ = (p i).encode q (Raw.sumIncl X i ≫ f) x y := by
  change (Raw.sumMap (fun i => (p i).p) ≫ f ≫ q.i).matrix x ⟨i,y⟩ = _
  rw [← Raw.sumIncl_comp_matrix, Raw.sumIncl_map_assoc, encode, Category.assoc]

theorem encode_rows (q : Presentation U) (p : ∀ i, Presentation (X i))
    (f : U ⟶ Raw.sum X) (i x y) :
    q.encode (sum p) f ⟨i,x⟩ y = q.encode (p i) (f ≫ Raw.sumProj X i) x y := by
  change (q.p ≫ f ≫ Raw.sumMap (fun i => (p i).i)).matrix ⟨i,x⟩ y = _
  rw [← Raw.comp_sumProj_matrix, Category.assoc, Category.assoc, Raw.map_sumProj,
    encode, Category.assoc]

end Presentation

/-- Reindex a batch. -/
abbrev reindexBatch (β : I → Type) (r : J → I) (jk : Σ j, β (r j)) : (Σ i, β i) :=
  ⟨r jk.1,jk.2⟩

namespace VP

abbrev Batched (L : Plot R) (b : Budget I) (S : I → Subring R) (β : I → Type) :=
  VP L (b.comp Sigma.fst) (spread β S)

variable {S : I → Subring R} (h : b.Batch β)

include h in
@[instance_reducible]
def totalObj (X : Batched L b S β) : VP L b S where
  raw i := Raw.sum (fun j => X.raw ⟨i,j⟩)
  over i := Raw.sum_over (fun j => X.over ⟨i,j⟩)
  license r c le p := ∃ q,
    X.license (reindexBatch β r) (c.comp Sigma.fst) (le.comp _) q ∧
    p = (fun j => Presentation.sum (fun k => q ⟨j,k⟩))
  has := by
    obtain ⟨p,hp⟩ := X.has
    exact ⟨_,p,hp,rfl⟩
  supported := by
    rintro J r c le p ⟨q,hq,rfl⟩ j
    exact Presentation.sum_over (fun k => X.supported hq ⟨j,k⟩)
  compare := by
    rintro J r c le _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    have h' : c.Batch (fun j => β (r j)) := h.reindex r le
    refine ((X.compare hp hq).diag h').congr (fun j => ?_)
    exact (Presentation.encode_sumMap (fun k => p ⟨j,k⟩) (fun k => q ⟨j,k⟩)
      (fun _ => 𝟙 _)).symm
  license_pull := by
    rintro J K r c le _ ⟨p,hp,rfl⟩ s d le'
    exact ⟨_,X.license_pull hp (reindexBatch _ s) (le'.comp _),rfl⟩

variable {X Y : Batched L b S β} {U V : VP L b S}

theorem licensed_totalObj {p} (hp : X.Licensed p) :
    (totalObj h X).Licensed (fun i => Presentation.sum (fun j => p ⟨i,j⟩)) :=
  ⟨p,hp,rfl⟩

theorem Good.total {f} (hf : Good X Y f) :
    Good (totalObj h X) (totalObj h Y) (fun i => Raw.sumMap (fun j => f ⟨i,j⟩)) := by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  refine ((hf hp hq).diag h).congr (fun i => ?_)
  exact (Presentation.encode_sumMap ..).symm

@[instance_reducible]
def total : Batched L b S β ⥤ VP L b S where
  obj := totalObj h
  map f := ⟨_, fun i => Raw.sumMap_over (fun j => f.over ⟨i,j⟩), f.good.total h⟩
  map_id _ := rfl
  map_comp f g := Hom.ext fun i =>
    Raw.sumMap_comp (fun j => f.raw ⟨i,j⟩) (fun j => g.raw ⟨i,j⟩)

instance : (total (L := L) (S := S) h).Additive where
  map_add := by
    intro X Y f g
    exact Hom.ext fun i => Raw.sumMap_add (fun j => f.raw ⟨i,j⟩) (fun j => g.raw ⟨i,j⟩)

theorem IsConcrete.total (hx : X.IsConcrete) : ((total h).obj X).IsConcrete :=
  licensed_totalObj h hx

theorem total_obj_raw (i) : ((total h).obj X).raw i = Raw.sum (fun j => X.raw ⟨i,j⟩) := rfl

theorem total_map_raw (f : X ⟶ Y) (i) :
    ((total h).map f).raw i = Raw.sumMap (fun j => f.raw ⟨i,j⟩) := rfl

abbrev fan (β : I → Type) : VP L b S ⥤ Batched L b S β :=
  reindex Sigma.fst

theorem good_cols_iff (f : ∀ i, ((total h).obj X).raw i ⟶ U.raw i) :
    Good ((total h).obj X) U f ↔
      Good X ((fan β).obj U) (fun p => Raw.sumIncl (fun j => X.raw ⟨p.1,j⟩) p.2 ≫ f p.1) := by
  obtain ⟨p,hp⟩ := X.has
  obtain ⟨q,hq⟩ := U.has
  have ht := licensed_totalObj h hp
  have hr : ((fan β).obj U).Licensed (fun e => q e.1) := U.license_pull hq Sigma.fst .rfl
  constructor
  · intro d
    refine Good.test hp hr (((d ht hq).cols (m := fun e => (p e).n)).congr fun e => Matrix.ext (fun x y => ?_))
    exact Presentation.encode_cols (fun j => p ⟨e.1,j⟩) (q e.1) (f e.1) x e.2 y
  · intro d
    apply Good.test ht hq
    apply Plot.Good.of_cols (m := fun e => (p e).n) h (U.fits hq)
    refine (d hp hr).congr fun e => Matrix.ext (fun x y => ?_)
    exact (Presentation.encode_cols (fun j => p ⟨e.1,j⟩) (q e.1) (f e.1) x e.2 y).symm

theorem good_rows_iff (f : ∀ i, U.raw i ⟶ ((total h).obj X).raw i) :
    Good U ((total h).obj X) f ↔
      Good ((fan β).obj U) X (fun p => f p.1 ≫ Raw.sumProj (fun j => X.raw ⟨p.1,j⟩) p.2) := by
  obtain ⟨p,hp⟩ := X.has
  obtain ⟨q,hq⟩ := U.has
  have ht := licensed_totalObj h hp
  have hr : ((fan β).obj U).Licensed (fun e => q e.1) := U.license_pull hq Sigma.fst .rfl
  constructor
  · intro d
    refine Good.test hr hp (((d hq ht).rows (m := fun e => (p e).n)).congr fun e => Matrix.ext (fun x y => ?_))
    exact Presentation.encode_rows (q e.1) (fun j => p ⟨e.1,j⟩) (f e.1) e.2 x y
  · intro d
    apply Good.test hq ht
    apply Plot.Good.of_rows (m := fun e => (p e).n) h (U.fits hq)
    refine (d hr hp).congr fun e => Matrix.ext (fun x y => ?_)
    exact (Presentation.encode_rows (q e.1) (fun j => p ⟨e.1,j⟩) (f e.1) e.2 x y).symm

def batchIncl (X : Batched L b S β) : X ⟶ (fan β).obj ((total h).obj X) where
  raw p := Raw.sumIncl (fun j => X.raw ⟨p.1,j⟩) p.2
  over p := Raw.sumIncl_over (fun j => X.over ⟨p.1,j⟩) p.2
  good := by
    have a := (good_cols_iff h _).mp (Good.id (X := (total h).obj X))
    have e : (fun p : Σ i, β i => Raw.sumIncl (fun j => X.raw ⟨p.1,j⟩) p.2 ≫
          𝟙 (((total h).obj X).raw p.1)) = _ := funext fun _ => Category.comp_id _
    rw [e] at a
    exact a

def batchProj (X : Batched L b S β) : (fan β).obj ((total h).obj X) ⟶ X where
  raw p := Raw.sumProj (fun j => X.raw ⟨p.1,j⟩) p.2
  over p := Raw.sumProj_over (fun j => X.over ⟨p.1,j⟩) p.2
  good := by
    have a := (good_rows_iff h _).mp (Good.id (X := (total h).obj X))
    simpa using a

def batchDesc (f : X ⟶ (fan β).obj U) : (total h).obj X ⟶ U where
  raw i := Raw.sumDesc (fun j => f.raw ⟨i,j⟩)
  over i := Raw.sumDesc_over (fun j => f.over ⟨i,j⟩)
  good := by
    rw [good_cols_iff]
    simpa using f.good

def batchLift (f : (fan β).obj U ⟶ X) : U ⟶ (total h).obj X where
  raw i := Raw.sumLift (fun j => f.raw ⟨i,j⟩)
  over i := Raw.sumLift_over (fun j => f.over ⟨i,j⟩)
  good := by
    rw [good_rows_iff]
    simpa using f.good

theorem batchIncl_ext {f g : (total h).obj X ⟶ U}
    (e : batchIncl h X ≫ (fan β).map f = batchIncl h X ≫ (fan β).map g) : f = g :=
  Hom.ext fun i => Raw.sumIncl_ext (X := fun j => X.raw ⟨i,j⟩) fun j =>
    congrArg (fun u => Hom.raw u ⟨i,j⟩) e

theorem batchProj_ext {f g : U ⟶ (total h).obj X}
    (e : (fan β).map f ≫ batchProj h X = (fan β).map g ≫ batchProj h X) : f = g :=
  Hom.ext fun i => Raw.sumProj_ext (X := fun j => X.raw ⟨i,j⟩) fun j =>
    congrArg (fun u => Hom.raw u ⟨i,j⟩) e

@[reassoc (attr := simp)] theorem batchIncl_desc (f : X ⟶ (fan β).obj U) :
    batchIncl h X ≫ (fan β).map (batchDesc h f) = f :=
  Hom.ext fun p => Raw.sumIncl_desc (V := U.raw p.1) (fun j => f.raw ⟨p.1,j⟩) p.2

@[reassoc (attr := simp)] theorem lift_batchProj (f : (fan β).obj U ⟶ X) :
    (fan β).map (batchLift h f) ≫ batchProj h X = f :=
  Hom.ext fun p => Raw.lift_sumProj (U := U.raw p.1) (fun j => f.raw ⟨p.1,j⟩) p.2

@[reassoc] theorem batchIncl_map (f : X ⟶ Y) :
    batchIncl h X ≫ (fan β).map ((total h).map f) = f ≫ batchIncl h Y :=
  Hom.ext fun p => Raw.sumIncl_map (fun j => f.raw ⟨p.1,j⟩) p.2

@[reassoc] theorem map_batchProj (f : X ⟶ Y) :
    (fan β).map ((total h).map f) ≫ batchProj h Y = batchProj h X ≫ f :=
  Hom.ext fun p => Raw.map_sumProj (fun j => f.raw ⟨p.1,j⟩) p.2

set_option backward.isDefEq.respectTransparency false in
def adj : BatchAdj (fan (L := L) (S := S) β) (total h) where
  left := {
    unit.app := batchIncl h
    unit.naturality _ _ f := (batchIncl_map h f).symm
    counit.app _ := batchDesc h (𝟙 _)
    counit.naturality _ _ f := by
      simp only [Functor.comp_map, Functor.id_map]
      apply batchIncl_ext h
      simp [batchIncl_map_assoc]
    left_triangle_components X := by
      apply batchIncl_ext h
      simp [batchIncl_map_assoc]
    right_triangle_components U := batchIncl_desc h _
  }
  right := {
    unit.app _ := batchLift h (𝟙 _)
    unit.naturality _ _ f := by
      simp only [Functor.comp_map, Functor.id_map]
      apply batchProj_ext h
      simp [map_batchProj]
    counit.app := batchProj h
    counit.naturality _ _ f := map_batchProj h f
    left_triangle_components U := lift_batchProj h _
    right_triangle_components X := by
      apply batchProj_ext h
      simp [map_batchProj]
  }
  split X := Hom.ext fun p => Raw.sumIncl_proj (X := fun j => X.raw ⟨p.1,j⟩) p.2

theorem adj_incl_raw (p) :
    ((adj h).incl X).raw p = Raw.sumIncl (fun j => X.raw ⟨p.1,j⟩) p.2 := rfl
theorem adj_proj_raw (p) :
    ((adj h).proj X).raw p = Raw.sumProj (fun j => X.raw ⟨p.1,j⟩) p.2 := rfl

theorem adj_desc (f : X ⟶ (fan β).obj U) : (adj h).desc f = batchDesc h f :=
  (adj h).incl_ext (((adj h).incl_desc f).trans (batchIncl_desc h f).symm)

theorem adj_lift (f : (fan β).obj U ⟶ X) : (adj h).lift f = batchLift h f :=
  (adj h).proj_ext (((adj h).lift_proj f).trans (lift_batchProj h f).symm)

theorem adj_desc_raw (f : X ⟶ (fan β).obj U) (i) :
    ((adj h).desc f).raw i = Raw.sumDesc (fun j => f.raw ⟨i,j⟩) := by
  rw [adj_desc]; rfl

theorem adj_lift_raw (f : (fan β).obj U ⟶ X) (i) :
    ((adj h).lift f).raw i = Raw.sumLift (fun j => f.raw ⟨i,j⟩) := by
  rw [adj_lift]; rfl

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.sumLift_sumDesc {α : Type} [Fintype α] [DecidableEq α]
    {A B : Raw R} {X : α → Raw R} (f : ∀ j, A ⟶ X j) (g : ∀ j, X j ⟶ B) :
    Raw.sumLift f ≫ Raw.sumDesc g = ∑ j, f j ≫ g j := by
  rw [← Category.id_comp (Raw.sumDesc g), ← Raw.sum_total]
  simp [Preadditive.comp_sum, Preadditive.sum_comp]

theorem adj_sum_raw (f : (fan β).obj U ⟶ (fan β).obj V) (i) :
    ((adj h).sum f).raw i = ∑ j, f.raw ⟨i,j⟩ := by
  conv_lhs => rw [← Category.id_comp f, ← BatchAdj.lift_desc, Hom.raw_comp,
    adj_lift_raw, adj_desc_raw, Raw.sumLift_sumDesc]
  simp

variable (r : J → I) {c : Budget J} {T : J → Subring R}
    (le : (b.comp r).Le c) (hs : ∀ j, S (r j) ≤ T j)

omit [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] in
variable (β) in
abbrev pullBatch : Batched L b S β ⥤ Batched L c T (fun j => β (r j)) :=
  pull (reindexBatch β r) (le.comp _) (fun p => hs p.1)

theorem total_pull :
    total h ⋙ pull r le hs = pullBatch (L := L) β r le hs ⋙ total (h.reindex r le) := rfl

set_option backward.isDefEq.respectTransparency false in
def pullAdj : (adj (L := L) h).Hom (adj (h.reindex r le))
    (pull r le hs) (pullBatch β r le hs) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by simp; rfl
  total_nat f := by simp; rfl
  incl _ := by simp; rfl
  proj _ := by simp; rfl

end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
