module

public import OAI.NumberTheory.Langlands.BZ.Segment

/-!
# Hermitian duals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

/-- Hermitian dual. -/
@[instance_reducible]
def Irr.hermDual (x : Irr K) : Irr K := x.dual.conjugate

@[simp] lemma Irr.rank_hermDual (x : Irr K) : x.hermDual.rank = x.rank := rfl

namespace Letter

variable (x : Letter K)

/-- Complex conjugate; on unitary cuspidals this is the smooth dual. -/
@[instance_reducible]
def conjugate : Letter K := ⟨x.base.dual, x.exp⟩

@[simp] lemma base_conjugate : x.conjugate.base = x.base.dual := rfl
@[simp] lemma exp_conjugate : x.conjugate.exp = x.exp := rfl
@[simp] lemma rank_conjugate : x.conjugate.rank = x.rank := rfl

/-- Hermitian dual; negates exponent. -/
@[instance_reducible]
def hermDual : Letter K := ⟨x.base, -x.exp⟩

@[simp] lemma base_hermDual : x.hermDual.base = x.base := rfl
@[simp] lemma exp_hermDual : x.hermDual.exp = -x.exp := rfl
@[simp] lemma rank_hermDual : x.hermDual.rank = x.rank := rfl

@[simp] lemma hermDual_hermDual : x.hermDual.hermDual = x :=
  Letter.ext rfl (neg_neg x.exp)

end Letter

namespace Seg

variable (s : Seg K)

/-- Complex conjugate; on unitary cuspidals this is the smooth dual. -/
@[instance_reducible]
def conjugate : Seg K := ⟨s.toLetter.conjugate, s.ht⟩

@[simp] lemma toLetter_conjugate : s.conjugate.toLetter = s.toLetter.conjugate := rfl
@[simp] lemma ht_conjugate : s.conjugate.ht = s.ht := rfl
@[simp] lemma base_conjugate : s.conjugate.base = s.base.dual := rfl
@[simp] lemma exp_conjugate : s.conjugate.exp = s.exp := rfl
@[simp] lemma rank_conjugate : s.conjugate.rank = s.rank := rfl

/-- Hermitian dual; negates exponent. -/
@[instance_reducible]
def hermDual : Seg K := ⟨s.toLetter.hermDual, s.ht⟩

@[simp] lemma toLetter_hermDual : s.hermDual.toLetter = s.toLetter.hermDual := rfl
@[simp] lemma ht_hermDual : s.hermDual.ht = s.ht := rfl
@[simp] lemma base_hermDual : s.hermDual.base = s.base := rfl
@[simp] lemma exp_hermDual : s.hermDual.exp = -s.exp := rfl
@[simp] lemma rank_hermDual : s.hermDual.rank = s.rank := rfl

@[simp] lemma hermDual_hermDual : s.hermDual.hermDual = s :=
  Seg.ext s.toLetter.hermDual_hermDual rfl

end Seg

end OAI.NumberTheory.Langlands.BZ
