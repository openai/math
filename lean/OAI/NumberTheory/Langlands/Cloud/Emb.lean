module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Twins
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Cloud embeddings

A morphism of running through data, specified on wires and through matrices.
At each width the rank is to be preserved. The point of this lightweight
interface is that this already gives maps on the entire evaluated module
categories and their PP data by richness (topic of separate files).

For central clouds, `Emb.Central` records optional preservation of central
parameters. For storage, we need not ask for an actual map on stores;
instead, record statements for *pairs* of moves (`Emb.Move`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

/-- A map through all widths preserving rank. -/
structure Emb (A B : Cloud) where
  /-- Neutral tensor functor -/
  F : TFun A.N B.N
  /-- Action on through matrices -/
  mat {X Y : A.N} : A.W.Mat X Y → B.W.Mat (F X) (F Y)
  mat_wire {X Y : A.N} (f : Mor X Y) : mat (A.W.wire.map f) = B.W.wire.map (F.map f)
  mat_seq {X Y Z : A.N} (f : A.W.Mat X Y) (g : A.W.Mat Y Z) :
    mat (f ≫ₐ g) = mat f ≫ₐ mat g
  mat_add {X Y : A.N} (f g : A.W.Mat X Y) :
    mat (f + g) = mat f + mat g
  wr_square {X Y : A.N} (f : A.W.Mat X Y) (Z : A.N) :
    B.R.active.wr (mat f) (F Z) ≫ₐ B.W.wire.map (F.mul Y Z).hom =
      B.W.wire.map (F.mul X Z).hom ≫ₐ mat (A.R.active.wr f Z)
  mat_rk {X Y : A.N} (f : A.W.Mat X Y) (d : ℝ) :
    (len B.C).rk (B.W.coeff (mat f) d) = (len A.C).rk (A.W.coeff f d)

namespace Emb

variable {A B D : Cloud} (e : Emb A B)
variable {X Y : A.N}

attribute [simp] mat_wire mat_seq mat_add mat_rk

/-- Preserves central scalars. -/
def Central [A.Central] [B.Central] : Prop :=
  ∀ (s : ℝ) (X : A.N), e.mat (A.W.scalar s X) = B.W.scalar s (e.F X)

/-- Compatibility for a move in source and a move in target. -/
def Move (a : A.S.Move) (b : B.S.Move) : Prop :=
  ∀ ⦃X Y : A.N⦄ (f : A.W.Mat X Y), e.mat (A.R.stored.move a f) = B.R.stored.move b (e.mat f)

@[simp] theorem mat_aid (X : A.N) : e.mat (aid (A.W.wire X)) = aid (B.W.wire (e.F X)) := by
  simp only [← A.W.wire.map_aid, mat_wire]
  simp only [AF.map_aid]

/-- Additive functor on through categories -/
def af : AF A.W.int B.W.int where
  obj X := B.W.wire (e.F X)
  map := e.mat
  map_seq := e.mat_seq
  map_add := e.mat_add
  map_aid := e.mat_aid

@[simp] theorem mat_zero : e.mat (0 : A.W.Mat X Y) = 0 :=
  e.af.map_zero (A.W.wire X) (A.W.wire Y)
@[simp] theorem mat_neg (f : A.W.Mat X Y) : e.mat (-f) = -e.mat f := e.af.map_neg f
@[simp] theorem mat_sub (f g : A.W.Mat X Y) : e.mat (f - g) = e.mat f - e.mat g :=
  e.af.map_sub f g

variable (g : Emb B D)

/-- Identity embedding. -/
@[instance_reducible] def id (A : Cloud) : Emb A A where
  F := TFun.id _
  mat f := f
  mat_wire _ := rfl
  mat_seq _ _ := rfl
  mat_add _ _ := rfl
  mat_rk _ _ := rfl
  wr_square f Z := by simp [IsoA.refl, AF.id]

@[simp] theorem id_F : (id A).F = TFun.id _ := rfl
@[simp] theorem id_mat (f : A.W.Mat X Y) : (id A).mat f = f := rfl
theorem id_central [A.Central] : (id A).Central := fun _ _ => rfl
theorem id_move (a : A.S.Move) : (id A).Move a a := fun _ _ _ => rfl

/-- Composite in diagrammatic order. -/
@[instance_reducible] def seq : Emb A D where
  F := e.F.seq g.F
  mat f := g.mat (e.mat f)
  mat_wire _ := by rw [mat_wire, mat_wire]; rfl
  mat_seq _ _ := by rw [mat_seq, mat_seq]
  mat_add _ _ := by rw [mat_add, mat_add]
  mat_rk _ _ := by rw [mat_rk, mat_rk]
  wr_square f Z := by
    simp only [TFun.seq_toSTFun, STFun.seq_toAF, STFun.seq_mul, AF.seq, IsoA.trans, AF.iso]
    rw [AF.map_seq, raₐ% g.wr_square, ← g.mat_wire, ← g.mat_seq, e.wr_square, g.mat_seq,
      g.mat_wire, AF.map_seq, Mor.seq_assoc]

@[simp] theorem seq_F : (e.seq g).F = e.F.seq g.F := rfl
@[simp] theorem seq_mat (f : A.W.Mat X Y) : (e.seq g).mat f = g.mat (e.mat f) := rfl

variable {e g}

theorem Central.seq [A.Central] [B.Central] [D.Central] (he : e.Central) (hg : g.Central) :
    (e.seq g).Central := by
  intro s X
  rw [seq_mat, he, hg]
  rfl

theorem Move.seq {a b c} (he : e.Move a b) (hg : g.Move b c) : (e.seq g).Move a c := by
  intro X Y f
  rw [seq_mat, he, hg, seq_mat]

/-- Regions correspond by a pair of move tests in target. -/
def Carries (e : Emb A B) (r : A.S.Region) (s : B.S.Region) : Prop :=
  ∃ m n u v, A.S.Agree r m n ∧ B.S.Twins s u v ∧ e.Move m u ∧ e.Move n v

theorem Carries.supports_mat {r s} (h : e.Carries r s) {f : A.W.Mat X Y}
    (hf : A.R.stored.Supports r f) : B.R.stored.Supports s (e.mat f) := by
  obtain ⟨m, n, u, v, ha, ht, hu, hv⟩ := h
  change (B.R.stored.storage _ _).Supports _ _
  rw [ht.supports_iff]
  change B.R.stored.move _ _ = B.R.stored.move _ _
  rw [← hu, ← hv, hf ha]

end Emb
end OAI.NumberTheory.Langlands.Cloud
