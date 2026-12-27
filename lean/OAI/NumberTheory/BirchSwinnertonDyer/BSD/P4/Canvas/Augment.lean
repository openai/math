module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge

/-!
# Adjoining marking columns

`Marked`: a strictly positive cochain complex and marking by a map
to its first cycles.

`Marked.plus` is literally obtained by inserting the marking object
in degree zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas

structure Marked (C : Type*) [Category* C] [Abelian C] where
  K : CochainComplex C ℤ
  positive : K.IsStrictlyGE 1
  W : C
  col : W ⟶ K.X 1
  cycle : col ≫ K.d 1 2 = 0

open HomologicalComplex

namespace Marked

variable {C : Type*} [Category* C] [Abelian C]
    (X : Marked C)

instance : X.K.IsStrictlyGE 1 := X.positive

def term : ℤ → C
  | .ofNat 0 => X.W
  | n => X.K.X n

def diff : ∀ n, X.term n ⟶ X.term (n+1)
  | .ofNat 0 => X.col
  | .ofNat (_+1) => X.K.d _ _
  | .negSucc _ => 0

lemma below (n : ℤ) (hn : n ≤ 0) : IsZero (X.K.X n) :=
  X.K.isZero_of_isStrictlyGE 1 n (by omega)

lemma sq : ∀ n, X.diff n ≫ X.diff (n+1) = 0
  | .ofNat 0 => X.cycle
  | .ofNat (_+1) => X.K.d_comp_d ..
  | .negSucc _ => zero_comp

def plus : CochainComplex C ℤ := CochainComplex.of X.term X.diff X.sq

lemma plus_d (n : ℤ) : X.plus.d n (n+1) = X.diff n :=
  CochainComplex.of_d ..

lemma start_d : X.plus.d 0 1 = X.col := X.plus_d 0

lemma neg (n : ℤ) (hn : n < 0) : IsZero (X.plus.X n) := by
  cases n with
  | ofNat => exact (not_lt.mpr (Int.natCast_nonneg _) hn).elim
  | negSucc => exact X.below _ hn.le

instance : X.plus.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff ..).mpr X.neg

def slot : ∀ n, X.K.X n ⟶ X.term n
  | .ofNat 0 => 0
  | .ofNat (_+1) | .negSucc _ => 𝟙 _

def incl : X.K ⟶ X.plus where
  f := X.slot
  comm' := by
    rintro n _ rfl
    rw [X.plus_d]
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact (X.below 0 le_rfl).eq_of_src ..
      | succ => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | negSucc => exact (X.below _ (Int.negSucc_lt_zero _).le).eq_of_src ..

lemma incl_one : X.incl.f 1 = 𝟙 _ := rfl

lemma isIso_incl_f (n : ℤ) (h : 0 < n) : IsIso (X.incl.f n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (lt_irrefl (0:ℤ) h).elim
    | succ n => exact inferInstanceAs (IsIso (𝟙 (X.K.X (Int.ofNat (n+1)))))
  | negSucc => omega

lemma acyclic : X.plus.Acyclic ↔ Graph.GoodMarks X.K X.col := by
  rw [Graph.acyclic_iff_goodMarks _ X.neg]
  refine (Graph.goodMarks_ext (Iso.refl X.W)
    (fun i hi => @asIso _ _ _ _ _ (X.isIso_incl_f i hi))
    ?_ (fun i _ => X.incl.comm i _)).symm
  rw [X.start_d]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-! ## Maps over change of category -/

section

variable {D : Type*} [Category* D] [Abelian D]
    {X} {Y : Marked D}
    (F : C ⥤ D) [F.Additive]
    (g : (F.mapHomologicalComplex _).obj X.K ⟶ Y.K)
    (w : F.obj X.W ⟶ Y.W)

def overSlot : ∀ n, F.obj (X.term n) ⟶ Y.term n
  | .ofNat 0 => w
  | .ofNat (_+1) | .negSucc _ => g.f _

variable (hw : F.map X.col ≫ g.f 1 = w ≫ Y.col)

include hw in
def over :
    (F.mapHomologicalComplex _).obj X.plus ⟶ Y.plus where
  f := overSlot F g w
  comm' := by
    rintro n _ rfl
    change _ = F.map (X.plus.d _ _) ≫ _
    cases n with
    | negSucc k =>
      exact (F.map_isZero (X.neg _ (Int.negSucc_lt_zero k))).eq_of_src ..
    | ofNat n =>
      rw [Y.plus_d, X.plus_d]
      cases n with
      | zero => exact hw.symm
      | succ n => exact g.comm (Int.ofNat (n+1)) _

lemma over_zero : (over F g w hw).f 0 = w := rfl

@[reassoc]
lemma incl_over :
    (F.mapHomologicalComplex _).map X.incl ≫ over F g w hw =
      g ≫ Y.incl := by
  ext n
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (F.map_isZero (X.below 0 le_rfl)).eq_of_src ..
    | succ n =>
      let i := Int.ofNat (n+1)
      change F.map (𝟙 _) ≫ g.f i = g.f i ≫ 𝟙 _
      rw [F.map_id, Category.id_comp, Category.comp_id]
  | negSucc k => exact (F.map_isZero (X.below _ (Int.negSucc_lt_zero k).le)).eq_of_src ..

lemma isIso_over [IsIso g] [IsIso w] : IsIso (over F g w hw) := by
  have : ∀ n, IsIso ((over F g w hw).f n) := by
    intro n
    match n with
    | .ofNat 0 => exact inferInstanceAs (IsIso w)
    | .ofNat (n+1) => exact inferInstanceAs (IsIso (g.f (.ofNat (n+1))))
    | .negSucc n => exact inferInstanceAs (IsIso (g.f (.negSucc n)))
  exact HomologicalComplex.Hom.isIso_of_components _

lemma ext_over {Z : CochainComplex D ℤ}
    {f g : (F.mapHomologicalComplex _).obj X.plus ⟶ Z}
    (hz : f.f 0 = g.f 0)
    (hi : (F.mapHomologicalComplex _).map X.incl ≫ f =
        (F.mapHomologicalComplex _).map X.incl ≫ g) : f = g := by
  ext n
  rcases lt_trichotomy n 0 with h|rfl|h
  · exact (F.map_isZero (X.neg _ h)).eq_of_src ..
  · exact hz
  have := X.isIso_incl_f n h
  exact (cancel_epi (F.map (X.incl.f n))).mp (congrArg (fun t => t.f n) hi)

end

/-! ## Exact sequence in homology -/

def paint : X.W ⟶ X.K.homology 1 :=
  X.K.classOf 1 X.col X.cycle

def reveal : X.plus.homology 0 ⟶ X.W := X.plus.lowerι 0

instance : Mono X.reveal :=
  inferInstanceAs (Mono (X.plus.lowerι 0))

@[reassoc]
lemma paint_lower : X.paint ≫ X.K.lowerι 1 = X.col :=
  CochainComplex.classOf_lowerι ..

lemma reveal_exact : ExactPair X.reveal X.paint := by
  rw [← exactPair_comp_mono_iff (X.K.lowerι 1), paint_lower]
  erw [← X.start_d, reveal, ← exactPair_epi_comp_iff (X.plus.homologyπ 0),
    CochainComplex.π_lowerι]
  exact ExactPair.of_isKernel _ (cyclesIsKernel _ _ _ (by simp))

private lemma cycles_iso : IsIso (cyclesMap X.incl 1) := by
  refine ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
    ((shortComplexFunctor C _ 1).map X.incl) (X.isIso_incl_f _ (by decide)) ?_
  change Mono (X.incl.f _)
  have := X.isIso_incl_f ((ComplexShape.up ℤ).next 1) (by simp)
  infer_instance

instance : Epi (homologyMap X.incl 1) := by
  have := X.cycles_iso
  exact epi_of_epi_fac (homologyπ_naturality X.incl 1)

lemma paint_exact : ExactPair X.paint (homologyMap X.incl 1) := by
  have := X.cycles_iso
  have : IsIso (X.K.homologyπ 1) := X.K.isIso_homologyπ 0 1 (by simp)
    ((X.below 0 le_rfl).eq_of_src _ _)
  let e := (asIso (cyclesMap X.incl 1)).symm ≪≫ asIso (X.K.homologyπ 1)
  have eq : cyclesMap X.incl 1 ≫ e.hom = X.K.homologyπ 1 := by simp [e]
  refine (ExactPair.of_isCokernel _ (X.plus.homologyIsCokernel 0 1 (by simp))).of_iso
    (Iso.refl _) e (Iso.refl _) ?_ ?_
  · have : e.hom ≫ X.K.lowerι 1 = X.plus.iCycles 1 := by
      erw [← cancel_epi (cyclesMap X.incl 1), ← Category.assoc, eq,
        CochainComplex.π_lowerι, cyclesMap_i, incl_one, Category.comp_id]
    erw [Iso.refl_hom, Category.id_comp, ← cancel_mono (X.K.lowerι 1),
      paint_lower, Category.assoc, this, toCycles_i, start_d]
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_epi (cyclesMap X.incl 1),
      ← Category.assoc, eq, homologyπ_naturality]

lemma incl_quasi (n : ℤ) (hn : 1 < n) : QuasiIsoAt X.incl n := by
  rw [quasiIsoAt_iff' _ (n-1) n (n+1) (by simp) (by simp)]
  have : IsIso ((shortComplexFunctor' C _ (n-1) n (n+1)).map X.incl) := by
    rw [ShortComplex.isIso_iff]
    exact ⟨X.isIso_incl_f _ (by omega), X.isIso_incl_f _ (by omega),
      X.isIso_incl_f _ (by omega)⟩
  infer_instance

variable {X} {Y : Marked C} (f : X.K ⟶ Y.K) (g : X.plus ⟶ Y.plus)

def base : X.W ⟶ Y.W := g.f 0

@[reassoc]
lemma reveal_nat :
    homologyMap g 0 ≫ Y.reveal = X.reveal ≫ base g :=
  CochainComplex.map_lowerι 0 g

variable (h : X.incl ≫ g = f ≫ Y.incl)
include h

@[reassoc]
lemma paint_nat :
    X.paint ≫ homologyMap f 1 = base g ≫ Y.paint := by
  have hf := congrArg (fun t => t.f 1) h
  dsimp only [comp_f] at hf
  erw [incl_one, incl_one, Category.id_comp, Category.comp_id] at hf
  erw [← cancel_mono (Y.K.lowerι 1), Category.assoc, Category.assoc (base g),
    CochainComplex.map_lowerι, paint_lower, X.paint_lower_assoc, ← hf]
  erw [← start_d, ← start_d]
  exact (g.comm _ _).symm

omit h in
private lemma kernel_iso {C : Type*} [Category* C] [Abelian C]
    {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (hf : ExactPair f g) (hf' : ExactPair f' g') [Mono f] [Mono f']
    (x : A ⟶ A') (y : B ⟶ B') (z : D ⟶ D')
    [IsIso y] [IsIso z]
    (hx : x ≫ f' = f ≫ y) (hy : g ≫ z = y ≫ g') :
    IsIso x := by
  have h : (f' ≫ inv y) ≫ g = 0 := by
    rw [← cancel_mono z, Category.assoc, hy]
    simp [hf'.zero]
  refine ⟨hf.lift _ h, ?_, ?_⟩
  · rw [← cancel_mono f, Category.assoc, hf.lift_f, ← Category.assoc, hx]
    simp
  · rw [← cancel_mono f', Category.assoc, hx, ← Category.assoc, hf.lift_f]
    simp

lemma quasi (hb : IsIso (base g)) (n : ℤ) (hq : QuasiIsoAt f (max 1 n)) :
    QuasiIsoAt g n := by
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have z (V : Marked C) : IsZero (V.plus.homology n) :=
      (exactAt_iff_isZero_homology _ _).mp (.of_isZero (V.neg _ hn))
    exact ⟨0, (z _).eq_of_src .., (z _).eq_of_src ..⟩
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    rw [max_eq_left (by decide : (0:ℤ) ≤ 1)] at hq
    exact kernel_iso X.reveal_exact Y.reveal_exact
      _ _ _ (reveal_nat g) (paint_nat f g h)
  rw [max_eq_right (by omega : (1:ℤ) ≤ n)] at hq
  obtain rfl | hn := (show n = 1 ∨ 1 < n by omega)
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (homologyMap g 1).op := kernel_iso Y.paint_exact.op X.paint_exact.op
      _ (homologyMap f 1).op (base g).op
        (by erw [← op_comp, ← op_comp, ← homologyMap_comp, ← homologyMap_comp, h])
        (by erw [← op_comp, ← op_comp, paint_nat f g h])
    exact isIso_of_op _
  have := X.incl_quasi n hn
  have := Y.incl_quasi n hn
  have : QuasiIsoAt (X.incl ≫ g) n := by rw [h]; infer_instance
  exact quasiIsoAt_of_comp_left X.incl g n

omit h
variable (X)
open scoped ZeroObject

lemma retain (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderLimitsOfShape WalkingParallelPair]
    [P.IsClosedUnderColimitsOfShape WalkingParallelPair]
    (hz : P 0) (hw : P X.W)
    (n : ℤ) (hn : P (X.K.homology (max 1 n))) :
    P (X.plus.homology n) := by
  rcases lt_trichotomy n 0 with h|rfl|h
  · have z := (exactAt_iff_isZero_homology X.plus n).mp (.of_isZero (X.neg _ h))
    exact P.prop_of_iso ((isZero_zero C).iso z) hz
  · rw [max_eq_left (by decide : (0:ℤ) ≤ 1)] at hn
    exact P.prop_of_isLimit X.reveal_exact.isKernel (by rintro (_|_) <;> assumption)
  rw [max_eq_right (by omega : (1:ℤ) ≤ n)] at hn
  obtain rfl|h := show n = 1 ∨ 1 < n by omega
  · exact P.prop_of_isColimit X.paint_exact.isCokernel (by rintro (_|_) <;> assumption)
  have := X.incl_quasi n h
  exact P.prop_of_iso (asIso (homologyMap X.incl n)) hn

end Marked
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
