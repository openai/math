module

public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Euler on supports
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Compatibility with bundle isomorphisms, and additivity for lines with support. -/
class EulerOnAPI : Prop where
  eulerOn_iso {X : Space k} {E F : QC X} {r : ℕ} (e : E ≅ F)
      (he : E.HasRank r) (s : E.Sec) {S : Set X.Pt} (hS : IsClosed S) :
    eulerOn (s.map e.hom) S = eulerOn s S
  eulerOn_tensor {X : Space k} {E F : QC X}
      (he : E.HasRank 1) (hf : F.HasRank 1) (s : E.Sec) (t : F.Sec)
      {S : Set X.Pt} (hS : IsClosed S) (hs : s.zeroSet ⊆ S) (ht : t.zeroSet ⊆ S) :
    eulerOn (s.tensor t) S = eulerOn s S + eulerOn t S

export EulerOnAPI (eulerOn_iso eulerOn_tensor)

open locus
variable {k} [CycleAPI k] [FlatAPI k] {X Y : Space k}
variable {E : QC X} {r : ℕ} {S S' : Set X.Pt}

section
variable [TotalChowAPI k]

lemma QC.Sec.zerosIn_proper (s : E.Sec) (he : E.HasRank r) (hs : s.zeroSet ⊆ S) :
    BProper (s.zerosIn hs) :=
  BProper.of_comp_mono (g := incl S) (s.zeros_proper he)

lemma eulerOn_sub (he : E.HasRank r) (s : E.Sec)
    (hS : IsClosed S) (hS' : IsClosed S') (hs : s.zeroSet ⊆ S) (h : S ⊆ S') :
    (eulerOn s S).post (sub h) (sub_incl h) = eulerOn s S' := by
  rw [eulerOn_of s hs, eulerOn_of s (hs.trans h)]
  exact Op.post_post _ (s.zerosIn_proper he hs) (proper_sub hS h) (proper hS').rep _ _ rfl

lemma eulerOn_base (he : E.HasRank r) (s : E.Sec) (f : Y ⟶ X)
    (hS : IsClosed S) (hs : s.zeroSet ⊆ S) :
    (eulerOn s S).base (locus.pb f S).flip = eulerOn (s.pull f) (ptMap f ⁻¹' S) := by
  have ht : (s.pull f).zeroSet ⊆ ptMap f ⁻¹' S := by
    rw [s.zeroSet_pull]
    exact Set.preimage_mono hs
  have t : IsPullback (s.zerosMap f) ((s.pull f).zerosIn ht) (s.zerosIn hs) (preMap f S) :=
    .of_bot (s.zerosMap_pb f) rfl (locus.pb f S).flip
  rw [eulerOn_of s hs, eulerOn_of _ ht, Op.post_base _ (s.zerosIn_proper he hs)
    (proper hS).rep _ t ((s.pull f).zerosIn_incl ht) (s.zerosMap_pb f), euler_base he]

end

lemma eulerOn_top [EulerAPI k] (he : E.HasRank r) (s : E.Sec)
    (hS : IsClosed S) (hs : s.zeroSet ⊆ S) :
    (eulerOn s S).post (incl S) (Category.comp_id _) = chern E r := by
  rw [eulerOn_of s hs, ← EulerAPI.top he s]
  exact Op.post_post _ (s.zerosIn_proper he hs) (proper hS) (.id _) _ _ rfl

end OAI.NumberTheory.Langlands.AG
