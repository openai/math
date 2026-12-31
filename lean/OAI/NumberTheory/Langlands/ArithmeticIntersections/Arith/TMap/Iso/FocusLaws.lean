module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.FocusRat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict

/-!
# Focus on comparison calculus

Records preservation of vertical and horizontal compositions and
transport. Mainly definitional.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

public noncomputable section

open scoped Ac

variable {R S T : Arith} {m n : TMap R S}

namespace Iso

theorem to_bundleT (h : m = n) (f : Focus m) (g : Focus n) :
    f.bundleT = g.bundleT := by
  cases h
  rw [Subsingleton.elim f g]

theorem bundleTI_refl (f : Focus m) :
    (refl m).bundleTI f f = .refl _ := rfl

theorem bundleTI_symm (i : m.Iso n) (f : Focus m) (g : Focus n) :
    (i.symm).bundleTI g f = (i.bundleTI f g).symm := rfl

theorem bundleTI_trans {p : TMap R S} (i : m.Iso n) (j : n.Iso p)
    (f : Focus m) (g : Focus n) (k : Focus p) :
    (i.trans j).bundleTI f k = (i.bundleTI f g).trans (j.bundleTI g k) := rfl

theorem bundleTI_pre {p : TMap T R} (i : m.Iso n) (f : Focus m) (g : Focus n) (k : Focus p) :
    (i.pre p).bundleTI (k.seq f) (k.seq g) = (i.bundleTI f g).pre k.bundleT := rfl

theorem bundleTI_post {p : TMap S T} (i : m.Iso n) (f : Focus m) (g : Focus n) (k : Focus p) :
    (i.post p).bundleTI (f.seq k) (g.seq k) = (i.bundleTI f g).post k.bundleT := rfl

theorem bundleTI_copyEnds {p q : TMap R S} (i : m.Iso n) (h : m = p) (k : n = q)
    (f : Focus m) (g : Focus n) (a : Focus p) (b : Focus q) :
    (i.copyEnds h k).bundleTI a b =
      (i.bundleTI f g).copyEnds (to_bundleT h f a) (to_bundleT k g b) := by
  cases h
  cases k
  rw [Subsingleton.elim a f, Subsingleton.elim b g]
  rfl

theorem to_ratT (h : m = n) (f : Focus m) (g : Focus n) :
    f.ratT = g.ratT := by
  cases h
  rw [Subsingleton.elim f g]

theorem ratTI_refl (f : Focus m) :
    (refl m).ratTI f f = .refl _ := rfl

theorem ratTI_symm (i : m.Iso n) (f : Focus m) (g : Focus n) :
    (i.symm).ratTI g f = (i.ratTI f g).symm := rfl

theorem ratTI_trans {p : TMap R S} (i : m.Iso n) (j : n.Iso p)
    (f : Focus m) (g : Focus n) (k : Focus p) :
    (i.trans j).ratTI f k = (i.ratTI f g).trans (j.ratTI g k) := rfl

theorem ratTI_pre {p : TMap T R} (i : m.Iso n) (f : Focus m) (g : Focus n) (k : Focus p) :
    (i.pre p).ratTI (k.seq f) (k.seq g) = (i.ratTI f g).pre k.ratT := rfl

theorem ratTI_post {p : TMap S T} (i : m.Iso n) (f : Focus m) (g : Focus n) (k : Focus p) :
    (i.post p).ratTI (f.seq k) (g.seq k) = (i.ratTI f g).post k.ratT := rfl

theorem ratTI_copyEnds {p q : TMap R S} (i : m.Iso n) (h : m = p) (k : n = q)
    (f : Focus m) (g : Focus n) (a : Focus p) (b : Focus q) :
    (i.copyEnds h k).ratTI a b =
      (i.ratTI f g).copyEnds (to_ratT h f a) (to_ratT k g b) := by
  cases h
  cases k
  rw [Subsingleton.elim a f, Subsingleton.elim b g]
  rfl

end Iso

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap
