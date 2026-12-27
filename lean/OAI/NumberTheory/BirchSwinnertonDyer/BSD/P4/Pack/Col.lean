module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Align
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Packing coordinates

Equations for columns and rows let us transport coordinates through
packing, staying at the same vector space.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log CategoryTheory Module

variable {R K V : Type*} [Ring R] [Field K] [Algebra K R]
    [AddCommGroup V] [Module K V]

lemma Slide.smul {m n : Type*} {a : m → R} {b : n → R} {M : Matrix m n R}
    (h : Slide a M b) (c : K) : Slide a (c • M) b := by
  intro i j
  rw [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, h]

lemma rs_smul {m n : Type*} (a : m → R) (M : Matrix m n R) (c : K) :
    rs a (c • M) = c • rs a M := by
  ext; simp

section Patch

variable {W : Window R} {x y : ℕ → Raw R} {X Y : Raw R}
    {p : Patch W x X} {q : Patch W y Y}

lemma Patch.Has.smul {f : ∀ n, x n ⟶ y n} {F : X ⟶ Y}
    (hf : p.Has q f F) (c : K) :
    p.Has q (fun n => c • f n) (c • F) where
  loc i := (hf.loc i).smul c
  glob i := (hf.glob i).smul c
  square i := by
    rw [Proj.Hom.matrix_smul, Proj.Hom.matrix_smul, Matrix.smul_mul, Matrix.mul_smul,
      rs_smul,rs_smul,hf.square]

/-- Packed coordinates. -/
structure Patch.HasColumns (p : Patch W x X) (q : Patch W y Y)
    (c : ∀ n, Columns K V (x n) (y n)) (C : Columns K V X Y) : Prop where
  col (v) : p.Has q (fun n => (c n).col v) (C.col v)
  row (u) : q.Has p (fun n => (c n).row u) (C.row u)

lemma Patch.HasColumns.unique {c : ∀ n, Columns K V (x n) (y n)}
    {C C' : Columns K V X Y} (h : p.HasColumns q c C) (sep : W.Separates)
    (h' : p.HasColumns q c C') : C = C' :=
  Columns.ext fun v => (h.col v).eq_of_same sep (h'.col v)

def Patch.packColumns (sep : W.Separates)
    (c : ∀ n, Columns K V (x n) (y n))
    {col : V → (X ⟶ Y)} (hc : ∀ v, p.Has q (fun n => (c n).col v) (col v))
    {row : Dual K V → (Y ⟶ X)} (hr : ∀ u, q.Has p (fun n => (c n).row u) (row u)) :
    Columns K V X Y where
  col := col
  row := row
  col_row v u := ((hc v).comp (hr u)).eq_of_eq sep ((Patch.Has.id p).smul _) fun n =>
    (c n).col_row ..
  span := by
    obtain ⟨ι,i,b,_⟩ := (c 0).span
    refine ⟨ι,i,b,?_⟩
    exact (Patch.Has.sum _ (fun i _ => (hr _).comp (hc _))).eq_of_eq sep
      (Patch.Has.id q) fun n => (c n).total b

end Patch

namespace Ready

variable {I : Type} {L : Plot R} {b : Budget I} {W : I → Window R}
    {s : I × ℕ → Subring R} {t : I → Subring R}
    {x y : I × ℕ → Raw R} {X Y : I → Raw R}
    {p : Patching W x X} {q : Patching W y Y}
    (h : Ready L W s t) (hb : Ordinary b)
    (hp : Align L b s t x X p) (hq : Align L b s t y Y q)
    (c : ∀ j, Columns K V (x j) (y j))
    (hc : ∀ v, L.Shows (b.comp Prod.fst) s (fun j => (c j).col v))
    (hr : ∀ u, L.Shows (b.comp Prod.fst) s (fun j => (c j).row u))

include h hb hp hq c hc hr

def columns (i : I) : Columns K V (X i) (Y i) :=
  Patch.packColumns (h.builds.separates i) _
    (fun v => h.has hb hp hq (hc v) i) (fun u => h.has hb hq hp (hr u) i)

lemma hasColumns (i : I) :
    (p i).HasColumns (q i) (fun n => c (i,n)) (h.columns hb hp hq c hc hr i) :=
  ⟨fun v => h.has hb hp hq (hc v) i, fun u => h.has hb hq hp (hr u) i⟩

lemma shows_col (v) : L.Shows b t (fun i => (h.columns hb hp hq c hc hr i).col v) :=
  h.shows hb hp hq (hc v)

lemma shows_row (u) : L.Shows b t (fun i => (h.columns hb hp hq c hc hr i).row u) :=
  h.shows hb hq hp (hr u)

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
