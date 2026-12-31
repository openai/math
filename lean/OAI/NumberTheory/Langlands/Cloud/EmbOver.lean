module

public import OAI.NumberTheory.Langlands.Cloud.Emb

/-!
# Embeddings and clouds over fixed data

`Cloud.EmbOver A B F` packages an embedding whose tensor functor is
definitionally the given `F`.

`Cloud.Screen N S r` packages a cloud whose neutral category, store
and rank are definitionally `N,S,r`. Useful e.g. for subsystems.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

/-- Embedding over a prescribed tensor functor. Use via `EmbOver.emb`. -/
structure EmbOver (A B : Cloud) (F : TFun A.N B.N) where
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

variable {A B : Cloud} {F : TFun A.N B.N}

@[instance_reducible]
def EmbOver.emb (e : EmbOver A B F) : Emb A B := { e with F }

@[instance_reducible]
def Emb.over (e : Emb A B) : EmbOver A B e.F := { e with }

@[simp] lemma Emb.over_emb (e : Emb A B) : e.over.emb = e := rfl

@[simp] lemma EmbOver.emb_F (e : EmbOver A B F) : e.emb.F = F := rfl

@[simp] lemma EmbOver.emb_over (e : EmbOver A B F) : e.emb.over = e := rfl

structure Screen (N : Ac.{0}) (S : Store.{0}) [Tensor N] [DirectedStore S] (r : N → ℝ) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [depths : Depths C]
  W : Wires N C
  [rich : W.Rich]
  R : W.Running S
  handles : R.HasHandles
  rank_eq : W.rank = r

attribute [instance] Screen.abel Screen.measured Screen.depths

namespace Screen

variable {N : Ac.{0}} {S : Store.{0}} [Tensor N] [DirectedStore S] {r : N → ℝ}
variable (g : Screen N S r)

@[instance_reducible]
def wires : Wires N g.C := { g.W with
  rank := r
  len_eval d X := (g.W.len_eval d X).trans (by rw [g.rank_eq])
}

lemma wires_eq : g.wires = g.W := by
  cases g
  subst r
  rfl

@[instance_reducible]
def cloud : Cloud where
  N := N
  S := S
  C := g.C
  W := g.wires
  rich := g.wires_eq.symm ▸ g.rich
  R := g.wires_eq.symm ▸ g.R
  handles := by
    cases g
    subst r
    assumption

lemma rank : g.cloud.W.rank = r := rfl

end Screen

@[instance_reducible]
def screen (A : Cloud) : Screen A.N A.S A.W.rank :=
  { A with rank_eq := rfl }

@[simp] lemma screen_cloud (A : Cloud) : A.screen.cloud = A := rfl

end OAI.NumberTheory.Langlands.Cloud
