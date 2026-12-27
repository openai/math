module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Defs

/-!
# Category of pieces

The category of pieces is the first step in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Ranked.realize`.
A piece is a predicate on a label. Morphisms are label maps that carry the
source predicate into the target, modulo maps that carry it into the bottom
predicate (`Piece.hom`, `Piece.hom_surj`, `Piece.hom_eq`). Preadditive; direct sums and
kernels if the predicates allow. Under the ranked hypothesis we have the
weak rank-nullity inequality needed to construct length on the cokernel completion later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe v u w

namespace BSD.H2.Pred

variable {L : Type u} [Category.{v} L] [Preadditive L]
  {X : L → Type w} [∀ A, PartialOrder (X A)] [∀ A, BoundedOrder (X A)]
  {P : Pred X}

structure Piece (hb : P.Bounded) where
  A : L
  x : X A

namespace Piece

variable {hb : P.Bounded} {S T U : Piece hb}

def carriers (S T : Piece hb) : AddSubgroup (S.A ⟶ T.A) where
  carrier := {f | P.carry S.x f T.x}
  zero_mem' := P.zero ..
  add_mem' := P.add
  neg_mem' := P.neg

def trivial (S T : Piece hb) : AddSubgroup (carriers S T) where
  carrier := {f | P.carry S.x f.val ⊥}
  zero_mem' := P.zero ..
  add_mem' := P.add
  neg_mem' := P.neg

abbrev Hom (S T : Piece hb) := (carriers S T) ⧸ (trivial S T)

open Preadditive

def comp : Hom S T → Hom T U → Hom S U :=
  Quotient.lift₂
    (fun f g => QuotientAddGroup.mk ⟨f.val ≫ g.val, P.comp f.property g.property⟩)
    (by
      intro f g f' g' hf hg
      have hf' : P.carry S.x (f.val - f'.val) ⊥ :=
        (QuotientAddGroup.eq_iff_sub_mem (N := trivial S T)).mp (Quotient.sound hf)
      have hg' : P.carry T.x (g.val - g'.val) ⊥ :=
        (QuotientAddGroup.eq_iff_sub_mem (N := trivial T U)).mp (Quotient.sound hg)
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change P.carry S.x (f.val ≫ g.val - f'.val ≫ g'.val) ⊥
      rw [← sub_add_sub_cancel (f.val ≫ g.val) (f'.val ≫ g.val), ← sub_comp, ← comp_sub]
      exact P.add (P.comp hf' (hb.bot ..)) (P.comp f'.property hg'))

instance : CategoryStruct (Piece hb) where
  Hom := Hom
  id _ := QuotientAddGroup.mk ⟨𝟙 _, P.id _⟩
  comp := comp

def hom (S T : Piece hb) (f : S.A ⟶ T.A) (hf : P.carry S.x f T.x) : S ⟶ T :=
  QuotientAddGroup.mk ⟨f, hf⟩

lemma hom_surj (a : S ⟶ T) : ∃ f hf, S.hom T f hf = a := by
  obtain ⟨⟨f, hf⟩, h⟩ := QuotientAddGroup.mk'_surjective (trivial S T) a
  exact ⟨f, hf, h⟩

lemma hom_id (S : Piece hb) : S.hom S (𝟙 _) (P.id _) = 𝟙 S := rfl

lemma comp_hom {f g hf hg} :
    S.hom T f hf ≫ T.hom U g hg = S.hom U (f ≫ g) (P.comp hf hg) := rfl

lemma hom_eq {f g hf hg} :
    S.hom T f hf = S.hom T g hg ↔ P.carry S.x (f - g) ⊥ :=
  QuotientAddGroup.eq_iff_sub_mem

lemma hom_congr {f g hf hg} (h : f = g) : S.hom T f hf = S.hom T g hg := by cases h; rfl

instance : Category (Piece hb) where
  id_comp a := by
    obtain ⟨_, _, rfl⟩ := hom_surj a
    rw [← hom_id, comp_hom]
    exact hom_congr (Category.id_comp _)
  comp_id a := by
    obtain ⟨_, _, rfl⟩ := hom_surj a
    rw [← hom_id, comp_hom]
    exact hom_congr (Category.comp_id _)
  assoc a b c := by
    obtain ⟨_, _, rfl⟩ := hom_surj a
    obtain ⟨_, _, rfl⟩ := hom_surj b
    obtain ⟨_, _, rfl⟩ := hom_surj c
    simp only [comp_hom]
    exact hom_congr (Category.assoc ..)

instance : AddCommGroup (S ⟶ T) := inferInstanceAs (AddCommGroup (Hom S T))

lemma hom_zero (S T : Piece hb) : S.hom T 0 (P.zero ..) = 0 := rfl

lemma add_hom {f g hf hg} :
    S.hom T f hf + S.hom T g hg = S.hom T (f + g) (P.add hf hg) := rfl

instance : Preadditive (Piece hb) where
  add_comp _ _ _ a b c := by
    obtain ⟨_, _, rfl⟩ := hom_surj a
    obtain ⟨_, _, rfl⟩ := hom_surj b
    obtain ⟨_, _, rfl⟩ := hom_surj c
    simp only [comp_hom, add_hom]
    exact hom_congr (add_comp ..)
  comp_add _ _ _ a b c := by
    obtain ⟨_, _, rfl⟩ := hom_surj a
    obtain ⟨_, _, rfl⟩ := hom_surj b
    obtain ⟨_, _, rfl⟩ := hom_surj c
    simp only [comp_hom, add_hom]
    exact hom_congr (comp_add ..)

lemma hom_eq_zero {f hf} :
    S.hom T f hf = 0 ↔ P.carry S.x f ⊥ := by
  rw [← hom_zero, hom_eq, sub_zero]

/-- A predicate as a piece. -/
abbrev of (hb : P.Bounded) {A : L} (x : X A) : Piece hb := ⟨A, x⟩

lemma isZero_bot (hb : P.Bounded) (A : L) : IsZero (of hb (⊥ : X A)) := by
  rw [IsZero.iff_id_eq_zero, ← hom_id, hom_eq_zero]
  exact P.id _

instance [Nonempty L] : HasZeroObject (Piece hb) :=
  ⟨_, isZero_bot hb (Classical.arbitrary L)⟩

variable {A : L} {x y : X A}

/-- Inclusion of predicates. -/
def incl (hb : P.Bounded) (h : x ≤ y) : of hb x ⟶ of hb y :=
  hom _ _ (𝟙 _) (P.carry_id.mpr h)

instance (h : x ≤ y) : Mono (incl hb h) where
  right_cancellation a b hab := by
    obtain ⟨_, _, rfl⟩ := hom_surj a
    obtain ⟨_, _, rfl⟩ := hom_surj b
    simp only [incl, comp_hom, hom_eq, Category.comp_id] at hab ⊢
    exact hab

/-- Labels as top predicates. -/
def whole (hb : P.Bounded) : L ⥤ Piece hb where
  obj A := of hb (⊤ : X A)
  map f := hom _ _ f (hb.top ..)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (whole hb).Additive where
  map_add := by intros; rfl

/-- Inclusion into underlying label. -/
def ι (S : Piece hb) : S ⟶ (whole hb).obj S.A :=
  incl hb (show S.x ≤ ⊤ from le_top)

lemma hom_ι {f hf} :
    S.hom T f hf ≫ T.ι = S.ι ≫ (whole hb).map f := by
  simp only [ι, incl, whole]
  rw [comp_hom, comp_hom]
  exact hom_congr (by simp)

instance (S : Piece hb) : Mono S.ι := inferInstanceAs (Mono (incl hb (show S.x ≤ ⊤ from le_top)))

/-- A direct sum in pieces. -/
def frame {s : SumFrame S.A T.A U.A} (h : P.Split s S.x T.x U.x) :
    SumFrame S T U where
  fst := hom _ _ _ h.fst
  snd := hom _ _ _ h.snd
  inl := hom _ _ _ h.inl
  inr := hom _ _ _ h.inr
  inl_fst := by rw [comp_hom, ← hom_id]; exact hom_congr s.inl_fst
  inl_snd := by rw [comp_hom, ← hom_zero]; exact hom_congr s.inl_snd
  inr_fst := by rw [comp_hom, ← hom_zero]; exact hom_congr s.inr_fst
  inr_snd := by rw [comp_hom, ← hom_id]; exact hom_congr s.inr_snd
  total := by rw [comp_hom, comp_hom, add_hom, ← hom_id]; exact hom_congr s.total

lemma hasBinaryBiproducts (hs : P.Sums) : HasBinaryBiproducts (Piece hb) := by
  constructor
  intro S T
  obtain ⟨_, _, z, h⟩ := hs S.x T.x
  exact (frame (S := S) (T := T) (U := of hb z) h).bin.hasBinaryBiproduct

lemma hasFiniteBiproducts [Nonempty L] (hs : P.Sums) :
    HasFiniteBiproducts (Piece hb) :=
  have := hasBinaryBiproducts (hb := hb) hs
  have : HasFiniteProducts (Piece hb) := hasFiniteProducts_of_has_binary_and_terminal
  .of_hasFiniteProducts

section

variable {f : S.A ⟶ T.A} {hf : P.carry S.x f T.x} {k : X S.A} {i : X T.A}

lemma kernel_w (h : P.Sorts S.x f ⊥ k i) :
    incl hb (h.le_ker.mp le_rfl).1 ≫ S.hom T f hf = 0 := by
  rw [incl, comp_hom, hom_eq_zero]
  simpa using (h.le_ker.mp le_rfl).2

def isKernel (h : P.Sorts S.x f ⊥ k i) :
    IsLimit (KernelFork.ofι _ (kernel_w (hf := hf) h)) :=
  KernelFork.IsLimit.ofι' _ _ fun a ha => Nonempty.some (by
    obtain ⟨g, hg, rfl⟩ := hom_surj a
    rw [comp_hom, hom_eq_zero] at ha
    refine ⟨hom _ _ g (h.ker.mpr ⟨hg, ha⟩), ?_⟩
    rw [incl, comp_hom]
    exact hom_congr (Category.comp_id _))

end

end Piece

open Piece

namespace Ranked

variable {l : ∀ {A}, X A → ℝ} (hr : P.Ranked l) {hb : P.Bounded}
include hr

lemma hasKernels : HasKernels (Piece hb) where
  has_limit {S T} a := by
    obtain ⟨f, hf, rfl⟩ := hom_surj a
    obtain ⟨_, _, h, _⟩ := hr.sorts S.x f ⊥
    exact ⟨_, isKernel h⟩

lemma hasFiniteLimits [Nonempty L] (hs : P.Sums) : HasFiniteLimits (Piece hb) :=
  have := Piece.hasFiniteBiproducts (hb := hb) hs
  have := hr.hasKernels (hb := hb)
  have : HasEqualizers (Piece hb) := Preadditive.hasEqualizers_of_hasKernels
  hasFiniteLimits_of_hasEqualizers_and_finite_products

lemma le_of_mono {S T : Piece hb} (a : S ⟶ T) [Mono a] : l S.x ≤ l T.x := by
  obtain ⟨f, hf, rfl⟩ := hom_surj a
  obtain ⟨k, i, h, hl⟩ := hr.sorts S.x f ⊥
  have hk := kernel_w (hf := hf) h
  rw [← zero_comp (f := S.hom T f hf), cancel_mono, incl, hom_eq_zero, P.carry_id] at hk
  rw [show k = ⊥ from le_bot_iff.mp hk, hr.len_bot, hr.len_bot, zero_add, add_zero] at hl
  exact hl.ge.trans (hr.strictMono.monotone ((h.push hb).le_iff.mpr hf))

lemma iso {S T : Piece hb} (e : S ≅ T) : l S.x = l T.x :=
  le_antisymm (hr.le_of_mono e.hom) (hr.le_of_mono e.inv)

lemma rank_nullity [HasKernels (Piece hb)]
    {S T : Piece hb} {f : S.A ⟶ T.A} {i : X T.A}
    (hf : P.carry S.x f T.x) (hi : P.Push S.x f i) :
    l S.x = l (kernel (S.hom T f hf)).x + l i := by
  obtain ⟨k, _, h, hl⟩ := hr.sorts S.x f ⊥
  have e : kernel (S.hom T f hf) ≅ of hb k :=
    (kernelIsKernel _).conePointUniqueUpToIso (isKernel h)
  rw [hr.iso e, hi.unique (h.push hb)]
  rw [hr.len_bot, add_zero] at hl
  exact hl.symm

lemma kernel_bound [HasKernels (Piece hb)]
    {S T : Piece hb} (a : S ⟶ T) : 0 ≤ l T.x - (l S.x - l (kernel a).x) := by
  obtain ⟨f, hf, rfl⟩ := hom_surj a
  obtain ⟨_, _, h, _⟩ := hr.sorts S.x f ⊥
  rw [hr.rank_nullity hf (h.push hb), add_sub_cancel_left, sub_nonneg]
  exact hr.strictMono.monotone ((h.push hb).le_iff.mpr hf)

lemma split_epi [HasKernels (Piece hb)]
    {S T : Piece hb} {a : S ⟶ T} {b : T ⟶ S} (h : b ≫ a = 𝟙 _) :
    l S.x = l (kernel a).x + l T.x := by
  obtain ⟨f, hf, rfl⟩ := hom_surj a
  obtain ⟨g, hg, rfl⟩ := hom_surj b
  obtain ⟨_, i, hi, _⟩ := hr.sorts S.x f ⊥
  have hi := hi.push hb
  have : i = T.x := by
    refine le_antisymm (hi.le_iff.mpr hf) (P.carry_id.mp ?_)
    rw [comp_hom, ← Piece.hom_id, hom_eq] at h
    simpa using P.sub (P.comp hg hi.carry) (P.right h bot_le)
  subst i
  exact hr.rank_nullity hf hi

lemma add (S T : Piece hb) [HasBinaryBiproduct S T] :
    l (S ⊞ T).x = l S.x + l T.x := by
  have := hr.hasKernels (hb := hb)
  have e : kernel (biprod.snd : S ⊞ T ⟶ T) ≅ S :=
    (kernelIsKernel _).conePointUniqueUpToIso (biprod.isKernelSndKernelFork S T)
  rw [hr.split_epi (S := S ⊞ T) biprod.inr_snd, hr.iso e]

end Ranked

end BSD.H2.Pred

end OAI.NumberTheory.BirchSwinnertonDyer
