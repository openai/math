module

public import OAI.NumberTheory.BSD.C06.XP.Good
public import OAI.NumberTheory.BSD.C06.XP.Affine
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove

/-! Propagation of `ChangeGood` through boxes. -/

public section
namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo} {t t' : Scope}
variable {G : LexMod (widthChart E t') C} {d : WidthAffine t t'}
variable [XPAPI] [XPStageAPI] [stage.GradeAPI]

theorem XP.changeGood {ι : Type} [Fintype ι] {s s' : ι → Scope}
    {F : ∀ i, LexMod (widthChart E (s' i)) C}
    {c : ∀ i, WidthAffine (s i) (s' i)} {W : ι → Width}
    (x : IsBox F G) (e : WidthAffine.IsSum c d)
    (h : ∀ i, (F i).ChangeGood (c i) (W i)) :
    G.ChangeGood d (∑ i, W i) where
  valid := e.src.sumGoodWidthIn (fun i => (h i).valid)
  good_add hd := by
    rw [← e.src.sum_restrict_diag hd.2 (fun _ _ => hd.off), ← Finset.sum_add_distrib,
      e.wt (fun i => (h i).valid.add (hd.restrict (s i)).valid)]
    exact x.good e.tgt (fun i => (h i).good_add (hd.restrict _))

theorem XP₂.changeGood {s₁ s₂ s₁' s₂' : Scope}
    {F₁ : LexMod (widthChart E s₁') C} {F₂ : LexMod (widthChart E s₂') C}
    {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {W₁ W₂ : Width}
    (x : IsBox₂ F₁ F₂ G) (e : WidthAffine.IsAdd c₁ c₂ d)
    (h₁ : F₁.ChangeGood c₁ W₁) (h₂ : F₂.ChangeGood c₂ W₂) :
    G.ChangeGood d (W₁ + W₂) where
  valid := e.src.addGoodWidthIn h₁.valid h₂.valid
  good_add hd := by
    rw [← e.src.add_restrict_diag hd.2 (fun _ _ => hd.off), add_add_add_comm,
      e.wt (h₁.valid.add (hd.restrict s₁).valid) (h₂.valid.add (hd.restrict s₂).valid)]
    exact x.good e.tgt (h₁.good_add (hd.restrict _)) (h₂.good_add (hd.restrict _))

end OAI.NumberTheory.BSD.LexMod
