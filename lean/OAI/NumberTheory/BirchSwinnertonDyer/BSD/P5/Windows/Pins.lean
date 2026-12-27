module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Data

/-!
# Budgets and projector masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- Entire propagator with delay at least a and budget at most K. -/
def Punctual {X Y : EntCat C} (a K : ℝ) (f : X ⟶ Y) : Prop :=
  ∃ l : Label, a ≤ l.a ∧ l.K ≤ K ∧ EBound l f.mat

/-- A pinned comparison accepting any positive budget. -/
structure PinnedPlus {X Y : EntCat C} (f : X ⟶ Y) : Prop extends Pinned f where
  timely : ∀ K, 0 < K → Punctual 0 K f

structure Mask {X : EntCat C} (b W : X ⟶ X) : Prop where
  pinned : PinnedPlus b
  idem : b ≫ b = b
  comm : b ≫ W = W ≫ b

/-- A compatible idempotent on enlarged space. Not required that b'
literally be b⊕0: allows action on the complement as well. -/
structure Widen {X : EntCat C} (g : Grow X) (b : X ⟶ X) (b' : g.Y ⟶ g.Y) : Prop where
  pinned : PinnedPlus b'
  idem : b' ≫ b' = b'
  inc : g.s ≫ b' = b ≫ g.s
  ret : g.r ≫ b = b' ≫ g.r

lemma Widen.mask {X : EntCat C} {g : Grow X} {b W : X ⟶ X} {b' : g.Y ⟶ g.Y}
    (h : Widen g b b') (m : Mask b W) : Mask b' (g.enlarge W) where
  pinned := h.pinned
  idem := h.idem
  comm := by
    rw [Grow.enlarge, ← reassoc_of% h.ret, reassoc_of% m.comm, ← h.inc]
    simp only [Category.assoc]

/-! ### All-budget comparisons -/

section

variable {X Y Z : EntCat C} {f f' : X ⟶ Y} {g : Y ⟶ Z}
  {a a' K K' : ℝ}

namespace Punctual

lemma weaken (h : Punctual a K f) (ha : a' ≤ a) (hK : K ≤ K') : Punctual a' K' f :=
  let ⟨l, h₁, h₂, h₃⟩ := h
  ⟨l, ha.trans h₁, h₂.trans hK, h₃⟩

lemma delayed (h : Punctual a K f) : Delayed a f :=
  let ⟨l, h₁, _, h₃⟩ := h
  ⟨l, (), h₁, h₃⟩

lemma pos (h : Punctual a K f) : 0 < K :=
  let ⟨l, _, h₂, _⟩ := h
  l.pos.trans_le h₂

lemma id (hK : 0 < K) : Punctual 0 K (𝟙 X) :=
  ⟨.single 0 K hK, le_rfl, le_rfl, DWt.id' (.const ..) (.const ..) (by simp)⟩

lemma comp (hf : Punctual a K f) (hg : Punctual a' K g) (ha : 0 ≤ a) :
    Punctual (a + a') K (f ≫ g) := by
  obtain ⟨l, hl, hl', h⟩ := hf
  obtain ⟨m, hm, hm', k⟩ := hg
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.trans hl))
  exact ⟨l * m, add_le_add hl hm,
    max_le hl' ((mul_le_of_le_one_left m.pos.le he).trans hm'), h.comp k⟩

lemma sub (hf : Punctual a K f) (hf' : Punctual a K f') : Punctual a K (f - f') :=
  let ⟨l, hl, hl', h⟩ := hf
  let ⟨m, hm, hm', k⟩ := hf'
  ⟨l ⊔ m, le_min hl hm, max_le hl' hm',
    (h.weaken le_sup_left).sub (k.weaken le_sup_right)⟩

end Punctual

namespace PinnedPlus

lemma id (X : EntCat C) : PinnedPlus (𝟙 X) where
  toPinned := .id _
  timely _ := .id

lemma comp (hf : PinnedPlus f) (hg : PinnedPlus g) : PinnedPlus (f ≫ g) where
  toPinned := hf.toPinned.comp hg.toPinned
  timely _ h := by simpa using (hf.timely _ h).comp (hg.timely _ h) le_rfl

lemma sub (hf : PinnedPlus f) (hf' : PinnedPlus f') : PinnedPlus (f - f') where
  toPinned := hf.toPinned.sub hf'.toPinned
  timely _ h := (hf.timely _ h).sub (hf'.timely _ h)

/-- Precomposition costs no extra budget. -/
lemma pre (hf : PinnedPlus f) (hg : Punctual a K g) : Punctual a K (f ≫ g) := by
  simpa using (hf.timely _ hg.pos).comp hg le_rfl

lemma post (hg : PinnedPlus g) (hf : Punctual a K f) (ha : 0 ≤ a) :
    Punctual a K (f ≫ g) := by
  simpa using hf.comp (hg.timely _ hf.pos) ha

end PinnedPlus

namespace Grow

variable (g : Grow X) (k : Grow g.Y)

abbrev trans : Grow X where
  Y := k.Y
  s := g.s ≫ k.s
  r := k.r ≫ g.r
  inv := by rw [Category.assoc, reassoc_of% k.inv, g.inv]
  s_pinned := g.s_pinned.comp k.s_pinned
  r_pinned := k.r_pinned.comp g.r_pinned

lemma trans_enlarge (W : X ⟶ X) :
    (g.trans k).enlarge W = k.enlarge (g.enlarge W) := by
  simp only [enlarge, trans, Category.assoc]

lemma widen {b : X ⟶ X} (hb : PinnedPlus b) (hi : b ≫ b = b)
    (hs : PinnedPlus g.s) (hr : PinnedPlus g.r) :
    Widen g b (g.enlarge b) where
  pinned := hr.comp (hb.comp hs)
  idem := by rw [g.comp, hi]
  inc := by rw [enlarge, reassoc_of% g.inv]
  ret := by rw [enlarge, Category.assoc, Category.assoc, g.inv, Category.comp_id]

end Grow

namespace Widen

lemma trans {g : Grow X} {k : Grow g.Y}
    {b : X ⟶ X} {b' : g.Y ⟶ g.Y} {b'' : k.Y ⟶ k.Y}
    (h : Widen g b b') (h' : Widen k b' b'') :
    Widen (g.trans k) b b'' where
  pinned := h'.pinned
  idem := h'.idem
  inc := by simp only [Grow.trans, Category.assoc, h'.inc, reassoc_of% h.inc]
  ret := by simp only [Grow.trans, Category.assoc, h.ret, reassoc_of% h'.ret]

end Widen

end

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
