module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lobe.Creation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TensorBasic

/-!
# Returning after an outward chain

A reversed chain may be rearranged in a different order than plain
reversal, e.g. for independent steps. Gives a cup and a cap. Also
records the localization formula based only on the effect on indices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open CategoryTheory

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable (p k A B) in
structure Retrace where
  back : chain p k A ⟶ chain p k B
  src : back ≫ chain.src .. = chain.tgt ..
  tgt : back ≫ chain.tgt .. = chain.src ..

namespace Retrace

variable (t : Retrace p k A B)

/-- Start with an A-path and retrace along the given B-path. -/
def lobe : Lobe p k (A ++ B) where
  space := chain p k A
  base := chain.src ..
  path := chain.append (𝟙 _) t.back (by rw [t.src, Category.id_comp])
  path_src := by simp
  path_tgt := by simp [t.tgt]

abbrev loop : chain p k A ⟶ chain p k (A ++ B) := t.lobe.path

@[reassoc (attr := simp)]
lemma loop_left : t.loop ≫ chain.left .. = 𝟙 _ := by simp [loop, lobe]

@[reassoc (attr := simp)]
lemma loop_right : t.loop ≫ chain.right .. = t.back := by simp [loop, lobe]

variable [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]

def make : Corr p k [] (A ++ B) :=
  t.lobe.create (chain.orient ..)

/-- Supported cut for `take`. -/
def cut : Op t.loop :=
  t.lobe.shrink (chain.orient ..)

def take : Corr p k (A ++ B) [] :=
  Corr.transpose t.make

/-- The localization property, indexed by the effect of retracing on indices. -/
def Localizes [CorrMatrix p k n E] (g : Idxs A → Idxs B) : Prop :=
  ∀ a b i, Corr.loc t.make (a ⊕ₜ b) i =
    if g a = b then Fix.total (Fix.z ℚ) b else 0

variable [ChainOrientationLaws p k n E] [PairProper p k n E]

lemma make_degree : t.make.HasDegree (-(wordDim A : ℤ)) :=
  t.lobe.create_degree (chain.orient_strong ..).degree

lemma make_mid (h : wordDim A = wordDim B) : IsMid t.make :=
  .of t.make_degree (by rw [wordDim_nil, wordDim_append]; omega)

lemma take_mid (h : wordDim A = wordDim B) : IsMid t.take :=
  (t.make_mid h).transpose

lemma take_eq (hp : t.lobe.Proper) :
    t.take = t.lobe.contract t.cut :=
  t.lobe.transpose_create hp _

omit [PairProper p k n E] in
/-- The cut after moving freely on the return path yields the section. -/
lemma then_cut :
    ((chain.orient ..).base (chain.isPullback p k A B).flip).thenAs
      t.cut t.loop_left = Op.unit _ := by
  apply (chain.orient_strong p k A).cancel (.id _) (Category.id_comp _)
  have ha := (chain.src_proper p k A).rep
  have hb := (chain.src_proper ..).rep.base (chain.isPullback p k A B).flip
  have hl := hb.of_section t.loop_left
  have e : t.loop ≫ chain.src .. = chain.src p k A := t.lobe.path_src
  rw [Op.thenAs_unit _ ha, ← Op.assoc _ _ _ ha hb hl chain.left_src e,
    ← chain.orient_append]
  exact (chain.orient_strong ..).then_divide hl e _

lemma Localizes.take [CorrMatrix p k n E] [CorrMatrixLaws p k n E]
    {t : Retrace p k A B} {g} (h : t.Localizes g) (i a b) :
    Corr.loc t.take i (a ⊕ₜ b) =
      if g a = b then 1 / Fix.total (Fix.z ℚ) a else 0 := by
  rw [Retrace.take, Corr.loc_transpose t.make_degree, Fix.total_join,
    Fix.total_nil, mul_one, h]
  split
  · rw [← div_div, div_right_comm,
      div_self (Fix.total_ne_zero (Fix.z_injective _) _)]
  · exact zero_div _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Retrace
