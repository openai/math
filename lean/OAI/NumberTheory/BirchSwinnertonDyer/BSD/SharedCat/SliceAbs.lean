module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AbsoluteCell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Decomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal

/-!
# Split exactness for sliced cells

Given a pointwise split short exact kernel sequence in one direction,
absolute exactness reduces to that of the kernel cell.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C]

/-- Split short exact sequence in a preadditive category. -/
structure AbsSES [Preadditive C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop extends
    AbsKernel f g, AbsCokernel f g

namespace AbsSES

variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

section
variable [Preadditive C] (h : AbsSES f g)

include h in
lemma map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    AbsSES (F.map f) (F.map g) :=
  ⟨h.toAbsKernel.map F, (h.toAbsCokernel.map F).epi⟩

lemma of_kernel [IsSplitEpi g] (w : f ≫ g = 0) (hf : IsLimit (KernelFork.ofι f w)) :
    AbsSES f g :=
  ⟨(HasGInv.of_isSplitEpi g).absKernel w hf, inferInstance⟩

lemma of_cokernel [IsSplitMono f] (w : f ≫ g = 0) (hg : IsColimit (CokernelCofork.ofπ g w)) :
    AbsSES f g :=
  let h := (HasGInv.of_isSplitMono f).absCokernel w hg
  ⟨⟨h.toAbsExact,inferInstance⟩,h.epi⟩

lemma of_split (r : Y ⟶ X) (s : Z ⟶ Y) (w : f ≫ g = 0)
    (fr : f ≫ r = 𝟙 _) (sg : s ≫ g = 𝟙 _) (id : r ≫ f + g ≫ s = 𝟙 _) :
    AbsSES f g := by
  have : IsSplitMono f := .mk' ⟨_,fr⟩
  have : IsSplitEpi g := .mk' ⟨_,sg⟩
  exact ⟨⟨⟨w,r,s,id.symm⟩,inferInstance⟩,inferInstance⟩

lemma of_splitting {S : ShortComplex C} (s : S.Splitting) : AbsSES S.f S.g :=
  of_split _ _ S.zero s.f_r s.s_g s.id

lemma nonempty_splitting : Nonempty (ShortComplex.mk _ _ h.zero).Splitting := by
  have := h.mono
  have := h.epi
  obtain ⟨r,s,eqn⟩ := h.weak
  have fr : f ≫ r = 𝟙 _ := by
    rw [← cancel_mono f, Category.assoc, Category.id_comp]
    have := congrArg (f ≫ ·) eqn
    rw [Preadditive.comp_add, ← Category.assoc f g, h.zero, zero_comp, add_zero,
      Category.comp_id] at this
    exact this.symm
  have sg : s ≫ g = 𝟙 _ := by
    rw [← cancel_epi g, ← Category.assoc, Category.comp_id]
    simpa [Preadditive.add_comp, h.zero] using congrArg (· ≫ g) eqn.symm
  exact ⟨⟨r,s,fr,sg,eqn.symm⟩⟩

def splitting : (ShortComplex.mk _ _ h.zero).Splitting := h.nonempty_splitting.some

end

lemma ses [Abelian C] (h : AbsSES f g) : IsSES f g :=
  h.splitting.shortExact.ses

lemma biprod [Preadditive C] (A B : C) [HasBinaryBiproduct A B] :
    AbsSES (biprod.inl : A ⟶ A ⊞ B) biprod.snd :=
  of_split biprod.fst biprod.inr (by simp) (by simp) (by simp) biprod.total

end AbsSES

variable [Preadditive C]

namespace Cell.Direction

variable {I J : Type*} [Preorder I] [Preorder J]
  {c : Cell I} {d : Cell J} (u : c.Direction d)

section cochain

variable [∀ n, Finite {i // c.deg i = n}] [∀ n, Finite {j // d.deg j = n}]
  [c.HasCochain C]

lemma absoluteExactAt_kernel_iff [d.HasCochain C]
    {X : I ⥤ C} {K : J ⥤ C} (a : K ⟶ u.lo X)
    (h : ∀ j, AbsSES (a.app j) ((u.transition X).app j)) (n) :
    AbsoluteExactAt (d.cochain K) n ↔ AbsoluteExactAt (c.cochain X) n := by
  rw [Cell.absoluteExactAt_iff_test, Cell.absoluteExactAt_iff_test]
  refine forall_congr' fun F => forall_congr' fun _ => ?_
  exact u.exactAt_kernel_iff (a := Functor.whiskerRight a F)
    (.of_app fun j => ((h j).map F).ses) n

lemma absoluteExactAt_cochain (X : I ⥤ C) (n) [d.HasCochain C]
    (hl : AbsoluteExactAt (d.cochain (u.lo X)) n)
    (hh : AbsoluteExactAt (d.cochain (u.hi X)) (n-1)) :
    AbsoluteExactAt (c.cochain X) n := by
  rw [Cell.absoluteExactAt_iff_test] at *
  exact fun F _ => (u.cochainLES _).exactAt₁ n (hh F) (hl F)

lemma absoluteExactAt_cochain_of_isIso (X : I ⥤ C) (n)
    (h : IsIso (u.transition X)) :
    AbsoluteExactAt (c.cochain X) n := by
  rw [Cell.absoluteExactAt_iff_test]
  intro F _
  exact u.cochain_acyclic (X ⋙ F) ((Functor.whiskeringRight J _ _).obj F |>.map_isIso (u.transition X)) n

lemma absoluteExactAt_cochain_comp {X Y Z : I ⥤ C}
    (h : Composes (u.transition X) (u.transition Y) (u.transition Z)) (n)
    (hx : AbsoluteExactAt (c.cochain X) n) (hy : AbsoluteExactAt (c.cochain Y) n) :
    AbsoluteExactAt (c.cochain Z) n := by
  rw [Cell.absoluteExactAt_iff_test] at hx hy ⊢
  exact fun F _ => u.cochain_exactAt_comp (X := X ⋙ F) (Y := Y ⋙ F) (Z := Z ⋙ F)
    (h.map ((Functor.whiskeringRight J _ _).obj F)) n (hx F) (hy F)

end cochain

section total

variable [Finite I] [Finite J]
  [HasLimitsOfShape (Discrete I) C]

lemma absoluteExactAt_total_kernel_iff [HasLimitsOfShape (Discrete J) C]
    {X : ChDiagram I C} {K : ChDiagram J C} (a : K ⟶ u.lo X)
    (h : ∀ j m, AbsSES ((a.app j).f m) (((u.transition X).app j).f m)) (n) :
    AbsoluteExactAt (d.total K) n ↔ AbsoluteExactAt (c.total X) n := by
  rw [Cell.absoluteExactAt_total_iff_test, Cell.absoluteExactAt_total_iff_test]
  refine forall_congr' fun F => forall_congr' fun _ => ?_
  exact u.total_exactAt_kernel_iff (a := Functor.whiskerRight a (F.mapHomologicalComplex _))
    (.of_app fun j => .of_f fun m => ((h j m).map F).ses) n

lemma absoluteExactAt_total (X : ChDiagram I C) (n) [HasLimitsOfShape (Discrete J) C]
    (hl : AbsoluteExactAt (d.total (u.lo X)) n)
    (hh : AbsoluteExactAt (d.total (u.hi X)) (n-1)) :
    AbsoluteExactAt (c.total X) n := by
  rw [Cell.absoluteExactAt_total_iff_test] at *
  exact fun F _ => (u.totalLES _).exactAt₁ n (hh F) (hl F)

lemma absoluteExactAt_total_of_isIso (X : ChDiagram I C) (n)
    (h : IsIso (u.transition X)) :
    AbsoluteExactAt (c.total X) n := by
  rw [Cell.absoluteExactAt_total_iff_test]
  intro F _
  exact u.total_acyclic (X ⋙ (F.mapHomologicalComplex _))
    ((Functor.whiskeringRight J _ _).obj (F.mapHomologicalComplex _) |>.map_isIso (u.transition X)) n

lemma absoluteExactAt_total_comp {X Y Z : ChDiagram I C}
    (h : Composes (u.transition X) (u.transition Y) (u.transition Z)) (n)
    (hx : AbsoluteExactAt (c.total X) n) (hy : AbsoluteExactAt (c.total Y) n) :
    AbsoluteExactAt (c.total Z) n := by
  rw [Cell.absoluteExactAt_total_iff_test] at hx hy ⊢
  exact fun F _ => u.total_exactAt_comp (X := X ⋙ (F.mapHomologicalComplex _))
    (Y := Y ⋙ (F.mapHomologicalComplex _)) (Z := Z ⋙ (F.mapHomologicalComplex _))
    (h.map ((Functor.whiskeringRight J _ _).obj (F.mapHomologicalComplex _))) n (hx F) (hy F)

end total

end Cell.Direction

variable {K L M : CochainComplex C ℤ}

/-- Degreewise split short exact sequence. -/
def TermAbsSES (f : K ⟶ L) (g : L ⟶ M) : Prop :=
  ∀ n, AbsSES (f.f n) (g.f n)

namespace TermAbsSES

variable {f : K ⟶ L} {g : L ⟶ M} (h : TermAbsSES f g)
include h

lemma zero : f ≫ g = 0 := by ext; exact (h _).zero

lemma ses {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    IsSES ((F.mapHomologicalComplex _).map f) ((F.mapHomologicalComplex _).map g) :=
  .of_f fun n => ((h n).map F).ses

lemma absoluteExactAt₁ (n) (hm : AbsoluteExactAt M (n-1)) (hl : AbsoluteExactAt L n) :
    AbsoluteExactAt K n :=
  (absoluteExactAt_iff_test ..).mpr fun F _ =>
    (h.ses F).les.exactAt₁ n (hm.map F).exactAt (hl.map F).exactAt

lemma absoluteExactAt₂ (n) (hk : AbsoluteExactAt K n) (hm : AbsoluteExactAt M n) :
    AbsoluteExactAt L n :=
  (absoluteExactAt_iff_test ..).mpr fun F _ =>
    (h.ses F).les.exactAt₂ n (hk.map F).exactAt (hm.map F).exactAt

lemma absoluteExactAt₃ (n) (hl : AbsoluteExactAt L n) (hk : AbsoluteExactAt K (n+1)) :
    AbsoluteExactAt M n :=
  (absoluteExactAt_iff_test ..).mpr fun F _ =>
    (h.ses F).les.exactAt₃ n (hl.map F).exactAt (hk.map F).exactAt

end TermAbsSES

namespace Cell

variable {I J T : Type*} [Preorder I] [Preorder J] [Preorder T]
  {c : Cell I} {d : Cell J} {e : Cell T}
  {lo : Embedding c e} {hi : Embedding d e}

lemma Decomp.termAbsSES (h : Decomp lo hi)
    [c.HasCochain C] [d.HasCochain C] [e.HasCochain C] (X : T ⥤ C) :
    TermAbsSES (hi.incl X h.upper) (lo.res X h.lower) :=
  fun n => AbsSES.of_splitting (h.split X n)

lemma Decomp.totalTermAbsSES (h : Decomp lo hi)
    [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
    [HasLimitsOfShape (Discrete T) C] (X : ChDiagram T C) :
    TermAbsSES (hi.totalIncl X h.upper) (lo.totalRes X h.lower) :=
  fun n => AbsSES.of_splitting (h.totalSplit X n)

lemma absoluteExactAt_total (c : Cell I)
    [Finite I] [HasLimitsOfShape (Discrete I) C] (X : ChDiagram I C) (n)
    (h : ∀ i, AbsoluteExactAt (X.obj i) (n - c.deg i)) :
    AbsoluteExactAt (c.total X) n :=
  (c.absoluteExactAt_total_iff_test ..).mpr fun F _ =>
    c.exactAt_total _ _ fun i => ((h i).map F).exactAt

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
