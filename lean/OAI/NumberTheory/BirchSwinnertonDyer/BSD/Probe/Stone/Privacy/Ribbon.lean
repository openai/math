module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.SplitCut.Separate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Program

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.Stone.Privacy
open P3 Preadditive Subobject

variable {P : Probe.{0}} {B : P.Stone}

structure Ribbon (q S : B.Privacy) where
  out (m : ℕ) [NeZero m] : S.panel q m ⟶ q.W (ZMod m)
  natural {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    out n ≫ q.ambientCast h = S.pCast q h ≫ out m

namespace Ribbon
variable {q S T U V : B.Privacy}

def start (q S : B.Privacy) : Ribbon q S where
  out m _ := S.pInc q m
  natural _ := (pCast_inc ..).symm

variable (g f : Ribbon q S)

def add : Ribbon q S where
  out m _ := g.out m + f.out m
  natural h := by rw [add_comp, natural, natural, comp_add]

def neg : Ribbon q S where
  out m _ := -g.out m
  natural h := by rw [neg_comp, natural, comp_neg]

def Ends (T : B.Privacy) : Prop :=
  ∀ (m : ℕ) [NeZero m], imageSubobject (g.out m) ≤ T.group q (ZMod m)

/-- Separated summands are available on all outputs. -/
structure Resolves (U V : B.Privacy) : Prop where
  apart : U ⊓ V = q
  covers (m : ℕ) [NeZero m] :
    imageSubobject (g.out m) ≤ U.group q (ZMod m) ⊔ V.group q (ZMod m)

variable {g f}

lemma Resolves.flip (h : g.Resolves U V) : g.Resolves V U :=
  ⟨inf_comm .. |>.trans h.apart, fun m _ => le_trans (h.covers m) (sup_comm ..).le⟩

lemma Resolves.disjoint (h : g.Resolves U V) (m : ℕ) :
    U.group q (ZMod m) ⊓ V.group q (ZMod m) = ⊥ := by
  rw [← group_inf (h.apart.ge.trans inf_le_right), h.apart,group_self]

private lemma closed {m n : ℕ} (d : m ∣ n) {X : P.RAb} {u : X ⟶ q.W (ZMod n)}
    (k : imageSubobject u ≤ U.group q (ZMod n)) :
    imageSubobject (u ≫ q.ambientCast d) ≤ U.group q (ZMod m) := by
  rw [image_comp, push_le_iff_le_pull]
  exact k.trans (group_le_pull _)

lemma Resolves.exists_left (h : g.Resolves U V) :
    ∃ f : Ribbon q S, f.Ends U ∧ ∀ (m : ℕ) [NeZero m],
      imageSubobject (g.out m - f.out m) ≤ V.group q (ZMod m) := by
  choose f x y using fun m [NeZero m] => SplitCut.exists_left (h.disjoint m) (h.covers m)
  refine ⟨⟨f,?_⟩,x,y⟩
  intro m n _ _ d
  exact SplitCut.unique (g := g.out n ≫ q.ambientCast d) (h.disjoint m)
    (closed d (x n)) (by rw [← sub_comp]; exact closed d (y n))
    ((imageSubobject_comp_le ..).trans (x m)) (by
      rw [natural, ← comp_sub]
      exact (imageSubobject_comp_le ..).trans (y m))

def Resolves.left (h : g.Resolves U V) := h.exists_left.choose
lemma Resolves.first (h : g.Resolves U V) : h.left.Ends U := h.exists_left.choose_spec.1

lemma Resolves.second (h : g.Resolves U V) (m : ℕ) [NeZero m] :
    imageSubobject (g.out m - h.left.out m) ≤ V.group q (ZMod m) :=
  h.exists_left.choose_spec.2 m

lemma Ends.mono (h : g.Ends U) (k : U ≤ T) : g.Ends T :=
  fun m _ => (h m).trans (group_mono k)

lemma Ends.exists_program (h : g.Ends T) :
    ∃ p : Program q S T, ∀ (m : ℕ) [NeZero m], p.op m ≫ T.pInc q m = g.out m := by
  have e (m) [NeZero m] : ∃ f : S.panel q m ⟶ T.panel q m, f ≫ T.pInc q m = g.out m :=
    (factors_iff ..).mp (image_le_iff.mp (h m))
  choose f k using e
  refine ⟨⟨f,?_⟩,k⟩
  intro m n _ _ d
  rw [← cancel_mono (T.pInc q m),Category.assoc,pCast_inc,← Category.assoc,k,natural,
    Category.assoc,k]

def Ends.program (h : g.Ends T) := h.exists_program.choose

lemma Ends.program_inc (h : g.Ends T) (m : ℕ) [NeZero m] :
    h.program.op m ≫ T.pInc q m = g.out m :=
  h.exists_program.choose_spec m

end Ribbon
end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
