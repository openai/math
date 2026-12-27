module

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Arrays

/-!
# Short exact sequences of tail actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}

namespace Act

/-- Short exact sequence with the given tail actions. We use this along with
validity on the middle term; that implies validity on the others. -/
structure Short (A : Act σ X) (B : Act σ Y) (D : Act σ Z) : Prop where
  ses : ∃ (f : X ⟶ Y) (g : Y ⟶ Z), A.Eqv B ∅ f ∧ B.Eqv D ∅ g ∧ IsSES f g

variable {A : Act σ X} {B : Act σ Y} {D : Act σ Z} {s : Set I}
variable {S T : Subobject X}

theorem Short.of {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : A.Eqv B ∅ f) (hg : B.Eqv D ∅ g) (h : IsSES f g) : Short A B D :=
  ⟨f,g,hf,hg,h⟩

theorem Short.left (h : Short A B D) (b : B.Valid ∅) : A.Valid ∅ := by
  obtain ⟨_,_,hf,_,h⟩ := h.ses
  have := h.mono
  exact hf.valid_src b

theorem Short.right (h : Short A B D) (b : B.Valid ∅) : D.Valid ∅ := by
  obtain ⟨_,_,_,hg,h⟩ := h.ses
  have := h.epi
  exact hg.valid_tgt b

theorem Inv.short (h : A.Inv ∅ S) : Short (A.sub S) A (A.quot S) :=
  .of h.arrow h.proj (ses_arrow S)

theorem Inv.short_grade (h : A.Inv ∅ S) (k : A.Inv ∅ T) (e : S ≤ T) :
    Short (A.sub S) (A.sub T) (A.grade S T) :=
  .of (h.ofLE k e) (h.gradeπ k) (Subobject.gradeSC_shortExact e).ses

theorem Inv.short_quot (h : A.Inv ∅ S) (k : A.Inv ∅ T) (e : S ≤ T) :
    Short (A.grade S T) (A.quot S) (A.quot T) :=
  .of (h.gradeι k) (h.quotOfLE k e) (Subobject.gradeSC'_shortExact e).ses

structure Span (A : Act σ X) (B : Act σ Y) (D : Act σ Z) (i : X ⟶ Y) (p : Y ⟶ Z) : Prop where
  incl : A.Eqv B ∅ i
  proj : B.Eqv D ∅ p
  ses : IsSES i p

theorem Span.short {i : X ⟶ Y} {p : Y ⟶ Z} (h : Span A B D i p) : Short A B D :=
  .of h.incl h.proj h.ses

/-- Action on a biproduct. -/
def plus (A : Act σ X) (B : Act σ Y) : Act σ (X ⊞ Y) :=
  ⟨fun r => biprod.map (A r) (B r)⟩

theorem Valid.plus (a : A.Valid s) (b : B.Valid s) : (A.plus B).Valid s := by
  unfold Act.plus
  constructor
  filter_upwards [a.law, b.law] with t ha hb
  constructor <;> dsimp only
  · ext <;> simp [ha.one, hb.one]
  · intro r q hr hq
    ext <;> simp [ha.add hr hq, hb.add hr hq]
  · intro r q hr hq
    ext <;> simp [ha.mul hr hq, hb.mul hr hq]

theorem inl (A : Act σ X) (B : Act σ Y) (s) : A.Eqv (A.plus B) s biprod.inl :=
  ⟨Eventually.of_forall (by simp [plus])⟩

theorem inr (A : Act σ X) (B : Act σ Y) (s) : B.Eqv (A.plus B) s biprod.inr :=
  ⟨Eventually.of_forall (by simp [plus])⟩

theorem fst (A : Act σ X) (B : Act σ Y) (s) : (A.plus B).Eqv A s biprod.fst :=
  ⟨Eventually.of_forall (by simp [plus])⟩

theorem snd (A : Act σ X) (B : Act σ Y) (s) : (A.plus B).Eqv B s biprod.snd :=
  ⟨Eventually.of_forall (by simp [plus])⟩

theorem Eqv.lift {f : Z ⟶ X} {g : Z ⟶ Y} (hf : D.Eqv A s f) (hg : D.Eqv B s g) :
    D.Eqv (A.plus B) s (biprod.lift f g) := by
  constructor
  filter_upwards [hf.eqn, hg.eqn] with r h k
  ext <;> simp [plus,h,k]

theorem Eqv.desc {f : X ⟶ Z} {g : Y ⟶ Z} (hf : A.Eqv D s f) (hg : B.Eqv D s g) :
    (A.plus B).Eqv D s (biprod.desc f g) := by
  constructor
  filter_upwards [hf.eqn, hg.eqn] with r h k
  ext <;> simp [plus,h,k]

/-! ## The lattice exact sequences -/

open SharedCat.FM

private theorem ses_square {W : C} (i : W ⟶ X) (j : W ⟶ Y) (p : X ⟶ Z) (q : Y ⟶ Z)
    (comm : ∀ w, ap p (ap i w) = ap q (ap j w))
    (inj : ∀ w, ap i w = 0 → ap j w = 0 → w = 0)
    (pb : ∀ x y, ap p x = ap q y → ∃ w, ap i w = x ∧ ap j w = y)
    (surj : ∀ z, ∃ x y, ap p x + ap q y = z) :
    IsSES (biprod.lift i (-j)) (biprod.desc p q) := by
  have zero : biprod.lift i (-j) ≫ biprod.desc p q = 0 := by
    apply ap_ext
    intro w
    simp [comm]
  refine ((shortExact_mk_iff _ _ zero).mpr ⟨?_, ?_, ?_⟩).ses
  · apply (injective_iff_map_eq_zero _).mpr
    intro w e
    apply inj
    · simpa using congrArg (ap biprod.fst) e
    · simpa using congrArg (ap biprod.snd) e
  · intro v e
    obtain ⟨x,y,rfl⟩ := biPair_surjective v
    simp [ap_biprod_desc] at e
    obtain ⟨w,h,k⟩ := pb x (-y) (by rwa [map_neg, eq_neg_iff_add_eq_zero])
    exact ⟨w, by simp [ap_biprod_lift, h, k]⟩
  · intro z
    obtain ⟨x,y,e⟩ := surj z
    exact ⟨biPair x y, by simpa [ap_biprod_desc]⟩

theorem Inv.span_sub_lattice (h : A.Inv ∅ S) (k : A.Inv ∅ T) :
    Span (A.sub (S ⊓ T)) ((A.sub S).plus (A.sub T)) (A.sub (S ⊔ T))
      (biprod.lift (Subobject.ofLE _ _ inf_le_left) (-Subobject.ofLE _ _ inf_le_right))
      (biprod.desc (Subobject.ofLE _ _ le_sup_left) (Subobject.ofLE _ _ le_sup_right)) := by
  refine Span.mk
    (((h.inf k).ofLE h inf_le_left).lift ((h.inf k).ofLE k inf_le_right).neg)
    ((h.ofLE (h.sup k) le_sup_left).desc (k.ofLE (h.sup k) le_sup_right))
    (ses_square _ _ _ _ ?_ ?_ ?_ ?_)
  · intro w
    apply injective_ap (S ⊔ T).arrow
    simp only [ap_ofLE]
  · intro w e _
    apply injective_ap (S ⊓ T).arrow
    rw [← ap_ofLE inf_le_left w, e, map_zero, map_zero]
  · intro x y e
    have e' := congrArg (ap (S ⊔ T).arrow) e
    rw [ap_ofLE, ap_ofLE] at e'
    have h : ap S.arrow x ∈ S ⊓ T :=
      FM.mem_inf.mpr ⟨arrow_mem .., by rw [e']; exact arrow_mem ..⟩
    obtain ⟨w,hw⟩ := FM.mem_iff.mp h
    refine ⟨w, injective_ap S.arrow ?_, injective_ap T.arrow ?_⟩
    · rw [ap_ofLE,hw]
    · rw [ap_ofLE,hw,e']
  · intro z
    obtain ⟨x,hx,y,hy,e⟩ := FM.mem_sup.mp (arrow_mem (S ⊔ T) z)
    obtain ⟨x,rfl⟩ := FM.mem_iff.mp hx
    obtain ⟨y,rfl⟩ := FM.mem_iff.mp hy
    refine ⟨x,y,injective_ap (S ⊔ T).arrow ?_⟩
    rw [map_add,ap_ofLE,ap_ofLE,e]

theorem Inv.short_sub_lattice (h : A.Inv ∅ S) (k : A.Inv ∅ T) :
    Short (A.sub (S ⊓ T)) ((A.sub S).plus (A.sub T)) (A.sub (S ⊔ T)) :=
  (h.span_sub_lattice k).short

open Subobject
variable {f : X ⟶ Y}

theorem Inv.span_push (h : A.Inv ∅ S) (hf : A.Eqv B ∅ f) :
    Span (A.sub (S ⊓ kernelSubobject f)) (A.sub S) (B.sub (S.push f))
      (Subobject.ofLE _ _ inf_le_left) (MapsTo.push _ _).restrict :=
  ⟨(h.inf hf.kernel).ofLE h inf_le_left, hf.restrict h (h.push hf) (MapsTo.push ..),
    ses_restrict _ _ rfl rfl⟩

theorem Inv.short_push (h : A.Inv ∅ S) (hf : A.Eqv B ∅ f) :
    Short (A.sub (S ⊓ kernelSubobject f)) (A.sub S) (B.sub (S.push f)) :=
  (h.span_push hf).short

theorem Eqv.iso_epi [Epi f] (hf : A.Eqv B s f) (e : kernelSubobject f = S) :
    ∃ i : S.quot ≅ Y, (A.quot S).Eqv B s i.hom := by
  have hs : A.Inv s S := e ▸ hf.kernel
  let g : S.quot ⟶ Y := cokernel.desc _ f (le_kernel_iff.mp e.ge)
  have w : S.proj ≫ g = f := cokernel.π_desc ..
  have : Epi g := epi_of_epi_fac w
  have : Mono g := by
    rw [← kernel_eq_bot_iff, ← (pull_injective S.proj).eq_iff, ← kernel_comp, w,
      pull_bot, kernel_proj, e]
  have := isIso_of_mono_of_epi g
  exact ⟨asIso g, hs.proj.cancel_left (show A.Eqv B s (S.proj ≫ g) from w.symm ▸ hf)⟩

theorem Eqv.iso_pull [Epi f] (hf : A.Eqv B s f) {U} (hu : B.Inv s U) :
    ∃ i : (U.pull f).quot ≅ U.quot,
      (A.quot (U.pull f)).Eqv (B.quot U) s i.hom :=
  (hf.comp hu.proj).iso_epi (by rw [kernel_comp, kernel_proj])

/-! ## Exact sequences of nested pairs -/

theorem Inv.span_grade (h : A.Inv ∅ S) (k : A.Inv ∅ T) (e : S ≤ T) :
    Span (A.sub S) (A.sub T) (A.grade S T) (Subobject.ofLE _ _ e) (S.gradeπ T) :=
  ⟨h.ofLE k e, h.gradeπ k, (Subobject.gradeSC_shortExact e).ses⟩

section
variable {X' Y' Z' X'' Y'' Z'' : C}
  {A' : Act σ X'} {B' : Act σ Y'} {D' : Act σ Z'}
  {A'' : Act σ X''} {B'' : Act σ Y''} {D'' : Act σ Z''}
  {i : X ⟶ Y} {p : Y ⟶ Z} {j : X' ⟶ Y'} {q : Y' ⟶ Z'}
  {f : X ⟶ X'} {g : Y ⟶ Y'}

theorem Eqv.plus (hi : A.Eqv B ∅ i) (hj : A'.Eqv B' ∅ j) :
    (A.plus A').Eqv (B.plus B') ∅ (biprod.map i j) := by
  constructor
  filter_upwards [hi.eqn, hj.eqn] with r hi hj
  ext <;> simp [Act.plus, hi,hj]

theorem Span.plus (h : Span A B D i p) (k : Span A' B' D' j q) :
    Span (A.plus A') (B.plus B') (D.plus D') (biprod.map i j) (biprod.map p q) :=
  ⟨h.incl.plus k.incl, h.proj.plus k.proj, h.ses.biprod_map k.ses⟩

theorem Span.square (h : Span A B D i p) (k : Span A' B' D' j q)
    (hg : B.Eqv B' ∅ g) (w : i ≫ g = f ≫ j) :
    ∃ e, D.Eqv D' ∅ e ∧ p ≫ e = g ≫ q := by
  have := h.ses.epi
  refine ⟨h.ses.desc _ ?_, h.proj.cancel_left ?_, h.ses.g_desc (g ≫ q) _⟩
  · rw [← Category.assoc, w, Category.assoc, k.ses.zero, comp_zero]
  · rw [h.ses.g_desc]
    exact hg.comp k.proj

theorem Span.nine {a : X'' ⟶ Y''} {b : Y'' ⟶ Z''} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    (h : Span A B D i p) (k : Span A' B' D' j q) (l : Span A'' B'' D'' a b)
    (hf : Span A A' A'' f f') (hg : Span B B' B'' g g')
    (w : i ≫ g = f ≫ j) (w' : j ≫ g' = f' ≫ a) : Short D D' D'' := by
  obtain ⟨_, e, he⟩ := h.square k hg.incl w
  obtain ⟨_, e', he'⟩ := k.square l hg.proj w'
  exact Short.of e e' (h.ses.nine_right k.ses l.ses hf.ses hg.ses w he w' he')
end

theorem Inv.short_grade_lattice {U V}
    (hs : A.Inv ∅ S) (ht : A.Inv ∅ T) (e : S ≤ T)
    (hu : A.Inv ∅ U) (hv : A.Inv ∅ V) (e' : U ≤ V) :
    Short (A.grade (S ⊓ U) (T ⊓ V)) ((A.grade S T).plus (A.grade U V))
      (A.grade (S ⊔ U) (T ⊔ V)) := by
  refine Span.nine ((hs.inf hu).span_grade (ht.inf hv) (inf_le_inf e e'))
    ((hs.span_grade ht e).plus (hu.span_grade hv e'))
    ((hs.sup hu).span_grade (ht.sup hv) (sup_le_sup e e'))
    (hs.span_sub_lattice hu) (ht.span_sub_lattice hv) ?_ ?_
  · ext <;> simp
  · ext <;> simp

theorem Inv.short_grade_push (hs : A.Inv ∅ S) (ht : A.Inv ∅ T) (e : S ≤ T)
    (hf : A.Eqv B ∅ f) :
    Short (A.grade (S ⊓ kernelSubobject f) (T ⊓ kernelSubobject f))
      (A.grade S T) (B.grade (S.push f) (T.push f)) := by
  refine Span.nine ((hs.inf hf.kernel).span_grade (ht.inf hf.kernel) (inf_le_inf e le_rfl))
    (hs.span_grade ht e)
    ((hs.push hf).span_grade (ht.push hf) (push_mono f e))
    (hs.span_push hf) (ht.span_push hf) (by simp) ?_
  rw [← cancel_mono (T.push f).arrow]
  simp

end Act

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
