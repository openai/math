module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Whisker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist

/-!
# Packing a test square

Raw matrix test, compatible with arbitrary base change.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open CategoryTheory Log

variable {R R' : Type*} [Ring R] [Ring R'] {w : Window R} (r : R →+* R')

namespace Encodes

variable {m n k l : Shape} {u v t : ℕ → Shape}
  {e : ∀ i, Matrix m (u i) R} {g : ∀ i, Matrix n (v i) R} {f : ∀ i, Matrix k (t i) R}
  {a b : ∀ i, Matrix (v i) (u i) R} {A B : Matrix n m R}

variable {U : m → Tint} {V : n → Tint} {T : k → Tint}

theorem map (h : Encodes w U V e g a A) :
    Encodes (w.map r) U V (fun i => (e i).map r) (fun i => (g i).map r)
      (fun i => (a i).map r) (A.map r) where
  loc i := (h.loc i).map _
  glob i := (h.glob i).map _
  square i := by
    rw [← Matrix.map_mul,← Matrix.map_mul]
    ext p q
    simp only [rs_apply, Matrix.map_apply]
    change r _ * _ = r _ * _
    rw [← map_mul,← map_mul]
    exact congrArg r (congrArg (· p q) (h.square i))

theorem comp {c : ∀ i, Matrix (t i) (v i) R} {C : Matrix k n R}
    (h : Encodes w U V e g a A) (s : Encodes w V T g f c C) :
    Encodes w U T e f (fun i => c i * a i) (C * A) where
  loc i := (s.loc i).mul (h.loc i)
  glob i := (s.glob i).mul (h.glob i)
  square i := by
    rw [Matrix.mul_assoc, (s.glob i).through, h.square]
    rw [← (s.glob i).through, ← Matrix.mul_assoc, ← rs_mul, s.square,
      rs_mul, Matrix.mul_assoc]

theorem eq_mul (h : Encodes w U V e g a A) (s : Encodes w U V e g b B)
    (sep : w.Separates) (heq : ∀ i, a i = b i)
    (P : Matrix m m R) (D : ∀ i, Matrix (u i) m R)
    (hd : ∀ i, rs (w.e U i) (e i * D i) = rs (w.e U i) P) :
    A * P = B * P := by
  have k (i) : rs (w.e V i) (A * P) = rs (w.e V i) (B * P) := by
    rw [(h.glob i).through, (s.glob i).through, ← hd,
      ← (h.glob i).through, ← (s.glob i).through,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← rs_mul, ← rs_mul _ _ (D i),
      h.square, s.square, heq]
  exact Matrix.ext fun p q => sep (V p) fun i => congrArg (· p q) (k i)

end Encodes

variable {X Y : Raw R} {s t : ℕ → Raw R} {S T : Raw R}
  {p : Patch w s S} {q : Patch w t T} {L M N : Subring R}

abbrev Stitch (X Y : Raw R) (p : Patch w s S) (q : Patch w t T) :=
  Encodes w (by exact fun j => p.tint j.2) (by exact fun j => q.tint j.2)
    (fun i => mkron X.proj (p.enc i).matrix)
    (fun i => mkron Y.proj (q.enc i).matrix)

theorem Patch.Has.stitch (hc : Cross L M N) (hw : w.Away L)
    {f : X ⟶ Y} (hx : X.over L) (hf : f.over L)
    (hq : q.over M)
    {a : ∀ i, s i ⟶ t i} {A : S ⟶ T}
    (h : p.Has q a A) (ha : A.over M) :
    Stitch X Y p q (fun i => mkron f.matrix (a i).matrix) (mkron f.matrix A.matrix) where
  loc i := (hw.d_slide hf i).kron (h.loc i)
  glob i := (hw.e_slide hf q.tint i).kron (h.glob i)
  square i := by
    rw [hc.mul _ _ _ _ hx ha, hc.mul _ _ _ _ hf (hq.1 i),
      f.right_matrix, f.left_matrix,
      (hw.e_slide hf q.tint i).scale, (hw.e_slide hf q.tint i).scale, h.square]

/-- Packing a matrix between trial products to a knot,
in the direction `Y ⊗ S ⟶ X ⊗ T` where S is scalar. -/
abbrev Streams (p : Patch w s S) (q : Patch w t T)
    (a : ∀ i, Matrix (X.shape * (t i).shape : Log.Shape) (Y.shape * (s i).shape : Log.Shape) R)
    (K : Knot X T Y) :=
  Stitch Y X p q a (K.inv.matrix * (Knot.waist Y S).hom.matrix)

namespace Streams

variable
    {a : ∀ i, Matrix (X.shape * (t i).shape : Log.Shape) (Y.shape * (s i).shape : Log.Shape) R}
    {K : Knot X T Y}
    (h : Streams p q a K)
include h

theorem push :
    Streams (p.map r) (q.map r) (fun i => (a i).map r) (K.push r) :=
  (h.map r).congr (fun _ => Knot.push_mkron ..) (fun _ => Knot.push_mkron ..)
    (fun _ => rfl) Matrix.map_mul

theorem read
    (sep : w.Separates)
    (hc : Cross L M N) (hw : w.Away L) (hu : Knot.Simple S)
    (hx : X.over L) (hy : Y.over L) (hp : p.over M)
    {f : Y ⟶ X} (hf : f.over L)
    {g : ∀ i, t i ⟶ s i} {G : T ⟶ S}
    (hg : q.Has p g G) (hG : G.over M)
    (e : ∀ i, mkron X.proj (g i).matrix * a i = mkron f.matrix (s i).proj) :
    K.map (Knot.waist _ _) (𝟙 _) G = f := by
  have d := (h.comp (hg.stitch hc hw hx hx.id hp hG)).eq_mul
    ((Patch.Has.id p).stitch hc hw hy hf hp (hu.over M).id) sep e (mkron Y.proj S.proj)
    (fun i => mkron Y.proj (p.dec i).matrix) (fun i => by
      rw [hc.mul _ _ _ _ hy (hp.1 i), Y.proj_idem,
        (hw.e_slide hy p.tint i).scale, (hw.e_slide hy p.tint i).scale, p.enc_dec])
  have d' : Knot.grid (𝟙 Y) (𝟙 S) ≫
      (((Knot.waist Y S).hom ≫ K.inv) ≫ Knot.grid (𝟙 X) G) =
      Knot.grid (𝟙 Y) (𝟙 S) ≫ Knot.grid f (𝟙 S) :=
    Proj.Hom.ext_matrix d
  have d'' := congrArg (fun z => (Knot.waist Y S).inv ≫ z ≫ (Knot.waist X S).hom) d'
  simp only [Category.assoc, (hu.tight Y).inv_grid_assoc, (hu.tight Y).inv_hom_assoc,
    ← hu.hom_naturality] at d''
  exact d''

end Streams
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
