import OAI.CategoryTheory.DG.SimplicialTotal.Regrading

/-!
We describe normalized and unnormalized chains by simplex generators and their augmentations.
-/

/-! Normalized chains of a simplicial set. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

abbrev scalarModule := ModuleCat.of ℂ ℂ

def natChains : Bool → SSet.{0} ⥤ NatChainComplex
  | false => (SSet.chainComplexFunctor _).obj scalarModule
  | true => SSet.normalizedChainComplexFunctorObj scalarModule

variable (b : Bool)

/-- Chains of a simplicial set. -/
def chain : SSet.{0} ⥤ Cochain :=
  natChains b ⋙ Regrade.total

/-- Normalized chains. -/
abbrev normalizedChains := chain true

variable (X Y : SSet.{0})

def incl {n} (x : X _⦋n⦌) : scalarModule ⟶ ((natChains b).obj X).X n :=
  match b with
  | false => X.ιChainComplex x
  | true => X.ιNormalizedChainComplex x

lemma incl_map (f : X ⟶ Y) {n} (x : X _⦋n⦌) :
    incl b X x ≫ ((natChains b).map f).f n = incl b Y (f.app _ x) := by
  cases b
  · exact SSet.ι_chainComplexMap_f ..
  · exact SSet.ι_normalizedChainComplexMap_f ..

lemma incl_d {n} (x : X _⦋n+1⦌) :
    incl b X x ≫ ((natChains b).obj X).d (n+1) n =
      ∑ (i : Fin (n + 2)), (-1 : ℤ) ^ i.val • incl b X (X.δ i x) := by
  cases b
  · exact SSet.ιChainComplex_d ..
  · exact SSet.ιNormalizedChainComplex_d ..

lemma incl_ext {n Z} {f g : ((natChains b).obj X).X n ⟶ Z}
    (h : ∀ x, incl b X x ≫ f = incl b X x ≫ g) : f = g := by
  cases b
  · exact SSet.chainComplex_hom_ext h
  · exact X.normalizedChainComplex_hom_ext (fun x _ => h x)

lemma incl_desc {n} {Z : Vect} (f : X _⦋n⦌ → (scalarModule ⟶ Z))
    (h : b = true → ∀ x ∈ X.degenerate n, f x = 0) :
    ∃ k, ∀ x, incl b X x ≫ k = f x := by
  cases b
  · exact ⟨Limits.Sigma.desc f, fun x => Limits.Sigma.ι_comp_desc ..⟩
  · let hc := X.isColimitCofanNormalizedChainComplex scalarModule n
    let t := Cofan.mk Z (fun x : X.nonDegenerate n => f x)
    refine ⟨hc.desc t, fun x => ?_⟩
    by_cases hx : x ∈ X.degenerate n
    · rw [h rfl x hx, incl, X.ιNormalizedChainComplex_eq_zero x hx, zero_comp]
    exact hc.fac t ⟨⟨x, hx⟩⟩

/-- Simplex as a homogeneous generator. -/
def cell {n} (x : X _⦋n⦌) : (chain b).obj X :=
  Regrade.ι _ n (incl b X x 1)

lemma cell_mem {n} (x : X _⦋n⦌) :
    cell b X x ∈ ((chain b).obj X).G (weight n) := Regrade.mem ..

variable {X Y}

lemma map_cell (f : X ⟶ Y) {n} (x : X _⦋n⦌) :
    (chain b).map f (cell b X x) = cell b Y (f.app _ x) := by

  unfold cell
  refine (Regrade.map_ι _ _ _).trans (congrArg _ ?_)
  rw [← ModuleCat.comp_apply, incl_map]

variable (X)

lemma cell_zero {n} (x : X _⦋n⦌) (h : x ∈ X.degenerate n) :
    cell true X x = 0 := by
  rw [cell, incl, X.ιNormalizedChainComplex_eq_zero x h]
  exact map_zero _

lemma d_cell_zero (x : X _⦋0⦌) :
    ((chain b).obj X).d (cell b X x) = 0 := Regrade.d_zero _

def atOne (Z : Vect) : (scalarModule ⟶ Z) →+ Z where
  toFun f := f 1
  map_zero' := rfl
  map_add' _ _ := rfl

lemma d_cell_succ {n} (x : X _⦋n+1⦌) :
    ((chain b).obj X).d (cell b X x) =
      ∑ (i : Fin (n + 2)), (-1 : ℤ) ^ i.val • cell b X (X.δ i x) := by
  unfold cell
  refine (Regrade.d_succ _ _).trans ?_
  rw [← ModuleCat.comp_apply, incl_d]
  change Regrade.ι _ _ (atOne _ _) = _
  simp only [map_sum, map_zsmul]
  rfl

lemma graded_cell_induction
    (p : Degree → ((chain b).obj X) → Prop)
    (zero : ∀ i, p i 0)
    (add : ∀ i x y, p i x → p i y → p i (x+y))
    (smul : ∀ i (z : ℂ) x, p i x → p i (z • x))
    (cell_ : ∀ {n} (x : X _⦋n⦌), p (weight n) (cell b X x))
    {i x} (hx : x ∈ ((chain b).obj X).G i) :
    p i x := by
  refine Regrade.on_level zero add ?_ hx
  intro n u
  let M : Submodule ℂ ((chain b).obj X) :=
    { carrier := {x | p (weight n) x}
      zero_mem' := zero _
      add_mem' := add _ _ _
      smul_mem' := fun z _ => smul _ z _ }
  have h : ModuleCat.ofHom (M.mkQ.comp (Regrade.ι _ n)) = 0 := by
    apply incl_ext b X
    intro y
    rw [comp_zero]
    ext
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    exact cell_ y
  exact (Submodule.Quotient.mk_eq_zero M).mp
    (ConcreteCategory.congr_hom h u)

@[elab_as_elim]
lemma cell_induction {p : ((chain b).obj X) → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (z : ℂ) x, p x → p (z • x))

    (cell : ∀ {n} (x : X _⦋n⦌), p (cell b X x))
    (x) : p x := by
  induction x using ((chain b).obj X).cx.toGrading.induction with
  | A x y hx hy => exact add _ _ hx hy
  | H i x hx =>
    exact graded_cell_induction b X (fun _ => p)
      (fun _ => zero) (fun _ => add) (fun _ => smul) cell hx

lemma vanishing {N} [X.HasDimensionLT N]
    {n} (hn : N ≤ n)
    {x} (hx : x ∈ (normalizedChains.obj X).G (weight n)) :
    x = 0 := by
  refine graded_cell_induction true X (fun i x => i = weight n → x = 0)
    (by simp) (fun i x y hx hy h => by rw [hx h, hy h, add_zero])
    (fun i z x hx h => by rw [hx h, smul_zero]) ?_ hx rfl
  intro m x h
  obtain rfl := weight_injective h
  apply cell_zero
  by_contra he
  exact (X.dim_lt_of_nonDegenerate ⟨x, he⟩ N).not_ge hn

lemma cell_ext {Z : Cochain} {f g : (chain b).obj X ⟶ Z}
    (h : ∀ {n} (x : X _⦋n⦌), f (cell b X x) = g (cell b X x)) :
    f = g := by
  apply DFunLike.ext
  intro x
  induction x using cell_induction with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul z x hx => rw [map_smul,map_smul,hx]
  | cell x => exact h x

lemma cell_lift {Z : Cochain}
    (f : ∀ n : ℕ, X _⦋n⦌ → Z)
    (zero : b = true → ∀ n, ∀ x ∈ X.degenerate n, f n x = 0)
    (mem : ∀ n x, f n x ∈ Z.G (weight n))
    (start : ∀ x, Z.d (f 0 x) = 0)
    (step : ∀ n x, Z.d (f (n+1) x) =
      ∑ (i : Fin (n + 2)), (-1 : ℤ) ^ i.val • f n (X.δ i x)) :
    ∃ k : (chain b).obj X ⟶ Z, ∀ n x, k (cell b X x) = f n x := by
  let φ (n x) : scalarModule ⟶ ModuleCat.of ℂ Z :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ (f n x))
  have hφ (n) (hb : b = true) (x) (hx : x ∈ X.degenerate n) : φ n x = 0 := by
    ext
    change (1 : ℂ) • f n x = 0
    rw [zero hb n x hx, smul_zero]
  choose k hk using fun n => incl_desc b X (φ n) (hφ n)
  let L : ((chain b).obj X) →ₗ[ℂ] Z :=
    DirectSum.toModule ℂ _ _ fun n => (k n).hom
  have eq (n) (x : X _⦋n⦌) : L (cell b X x) = f n x := by
    unfold L cell Regrade.ι
    erw [DirectSum.toModule_lof]
    change (incl b X x ≫ k n) 1 = _

    rw [hk]
    exact one_smul ℂ _
  refine ⟨⟨L, ?_, ?_⟩, eq⟩
  · intro i x hx
    refine graded_cell_induction b X (fun i x => L x ∈ Z.G i)
      (by simp) (fun i x y hx hy => by rw [map_add]; exact (Z.G i).add_mem hx hy)
      (fun i z x hx => by rw [map_smul]; exact (Z.G i).smul_mem _ hx)
      (fun x => by rw [eq]; exact mem ..) hx
  · intro x
    induction x using cell_induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | smul z x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]
    | @cell n x =>
      cases n with
      | zero => rw [d_cell_zero,eq,start,map_zero]
      | succ n =>
        rw [d_cell_succ, eq, step]
        simp only [map_sum, map_zsmul, eq]

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

def retractCC : Retract (natChains true) (natChains false) where
  i :=
    { app := fun X => X.fromNormalizedChainComplex scalarModule
      naturality := by
        intro X Y f
        change SSet.normalizedChainComplexMap f scalarModule ≫ _ = _ ≫
          SSet.chainComplexMap f scalarModule
        rw [SSet.normalizedChainComplexMap, Category.assoc, Category.assoc,
          SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
          SSet.chainComplexMap_PInfty,
          ← SSet.toNormalizedChainComplex_fromNormalizedChainComplex X,
          Category.assoc, ← Category.assoc,
          SSet.fromNormalizedChainComplex_toNormalizedChainComplex,
          Category.id_comp] }
  r := SSet.toNormalizedChainComplexNatTrans scalarModule
  retract := by
    apply NatTrans.ext; funext X
    exact SSet.fromNormalizedChainComplex_toNormalizedChainComplex ..

/-- Normalized chains retract of unnormalized. -/
def retract : Retract normalizedChains (chain false) :=
  retractCC.map ((Functor.whiskeringRight _ _ _).obj Regrade.total)

abbrev Δstd : SimplexCategory ⥤ SSet.{0} := SSet.stdSimplex.{0}

abbrev standardChains : SimplexCategory ⥤ Cochain := Δstd ⋙ normalizedChains

variable (X : SSet.{0})

def simplexCocone : Cocone (CostructuredArrow.proj Δstd X ⋙ standardChains) where
  pt := normalizedChains.obj X
  ι :=
    { app := fun t => normalizedChains.map t.hom
      naturality := by
        intro i j f
        change normalizedChains.map _ ≫ normalizedChains.map _ = _ ≫ 𝟙 _
        rw [← Functor.map_comp, Category.comp_id]
        exact congrArg _ (CostructuredArrow.w f) }

def topSimplex (n : SimplexCategory) : (Δstd.obj n).obj (op n) :=
  SSet.yonedaEquiv (𝟙 _)

lemma top_eval {n} (f : Δstd.obj n ⟶ X) :
    f.app (op n) (topSimplex n) = SSet.yonedaEquiv f := rfl

def top (b : Bool) (n : ℕ) : (chain b).obj (Δstd.obj ⦋n⦌) :=
  cell b _ (topSimplex _)

lemma map_top (b) {n} (f : Δstd.obj ⦋n⦌ ⟶ X) :
    (chain b).map f (top b n) = cell b X (SSet.yonedaEquiv f) := by
  rw [top, map_cell, top_eval]

lemma top_mem (b n) :
    top b n ∈ ((chain b).obj (Δstd.obj ⦋n⦌)).G (weight n) :=
  cell_mem ..

lemma exists_yoneda {m n} (x : (Δstd.obj n).obj (op m)) :
    ∃ f, x = SSet.yonedaEquiv (Δstd.map f) := by

  obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective x
  obtain ⟨g, rfl⟩ := Δstd.map_surjective f
  exact ⟨g, rfl⟩

lemma simplexCocone_ext {Z : Cochain} {f g : normalizedChains.obj X ⟶ Z}
    (h : ∀ n (x : Δstd.obj n ⟶ X), normalizedChains.map x ≫ f = normalizedChains.map x ≫ g) :
    f = g := by
  apply cell_ext
  intro n x
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [← map_top]
  exact app_eq (top true n) (h _ x)

lemma diff_app {A B : Cochain} (f : A ⟶ B) (x) :
    B.d (f x) = f (A.d x) := (f.comm x).symm

lemma simplexCocone_desc {Z : Cochain}
    (a : ∀ n, (Δstd.obj n ⟶ X) → (standardChains.obj n ⟶ Z))
    (w : ∀ {m n} (g : m ⟶ n) (f : Δstd.obj n ⟶ X),
      standardChains.map g ≫ a n f = a m (Δstd.map g ≫ f)) :
    ∃ k : normalizedChains.obj X ⟶ Z, ∀ n f, normalizedChains.map f ≫ k = a n f := by
  let t (n) (x : X _⦋n⦌) := a _ (SSet.yonedaEquiv.symm x) (top true n)
  have eq (n) (f : Δstd.obj n ⟶ X) (m) (x : (Δstd.obj n) _⦋m⦌) :
      t m (f.app _ x) = a _ f (cell true _ x) := by
    obtain ⟨g, rfl⟩ := exists_yoneda x
    unfold t
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, ← w,
      comp_apply, ← map_top]
    rfl
  have zero (n) (x : X _⦋n⦌) (hx : x ∈ X.degenerate n) : t n x = 0 := by
    obtain ⟨m, h, g, y, rfl⟩ := hx
    obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective y

    rw [← top_eval, ← NatTrans.naturality_apply, eq, cell_zero, map_zero]
    exact ⟨m, h, g, _, rfl⟩
  have start (x) : Z.d (t 0 x) = 0 := by
    unfold t top
    erw [diff_app, d_cell_zero, map_zero]
  have step (n x) : Z.d (t (n+1) x) =
      ∑ (i : Fin (n + 2)), (-1 : ℤ) ^ i.val • t n (X.δ i x) := by
    obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective x
    erw [← top_eval, eq, diff_app, d_cell_succ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    unfold SimplicialObject.δ
    rw [← NatTrans.naturality_apply, eq]
  obtain ⟨k, hk⟩ := cell_lift true X t (fun _ => zero)
    (fun n x => (a _ _).preservesDegree (top_mem ..)) start step
  refine ⟨k, fun n f => cell_ext true _ fun x => ?_⟩
  erw [Chains.comp_apply, map_cell, hk, eq]
  rfl

def simplexCoconeColim : IsColimit (simplexCocone X) :=
  IsColimit.ofExistsUnique (fun t => by
    let a (n) (f : Δstd.obj n ⟶ X) := t.ι.app (CostructuredArrow.mk f)
    obtain ⟨k, hk⟩ := simplexCocone_desc X a (fun g f =>
      t.w (show
        CostructuredArrow.mk (Δstd.map g ≫ f) ⟶ CostructuredArrow.mk f from
        CostructuredArrow.homMk g rfl))
    exact ⟨k, fun i => hk _ i.hom, fun _ h => simplexCocone_ext X fun n f =>
      (h (CostructuredArrow.mk f)).trans (hk n f).symm⟩)

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory

variable (X Y : SSet.{0})

def aug_gen : ℕ → (𝟙_ Cochain).V
  | 0 => (1 : ℂ)
  | _+1 => 0

lemma aug_exists : ∃ p : normalizedChains.obj X ⟶ 𝟙_ Cochain,
    ∀ {n} (x : X _⦋n⦌), p (cell true X x) = aug_gen n := by
  refine cell_lift true X (fun n _ => aug_gen n) ?_ ?_ (fun _ => rfl) ?_
  · rintro _ (_|n) x hx
    · simp at hx
    rfl
  · rintro (_|n) _
    · exact DGCat.TensorUnit.mem_degree_zero _
    · exact Submodule.zero_mem _
  · rintro (_|n) x
    · simp [aug_gen, Fin.sum_univ_succ]
    · simp [aug_gen]

def aug : normalizedChains.obj X ⟶ 𝟙_ Cochain := (aug_exists X).choose

lemma aug_cell {n} (x : X _⦋n⦌) :
    aug X (cell true X x) = aug_gen n := (aug_exists X).choose_spec x

@[reassoc]
lemma aug_nat {X Y : SSet.{0}} (f : X ⟶ Y) :
    normalizedChains.map f ≫ aug Y = aug X := by
  apply cell_ext; intro n x
  rw [Chains.comp_apply, map_cell, aug_cell, aug_cell]

lemma epi_aug (x : X _⦋0⦌) : Epi (aug X) := by
  apply (Chains.epi_iff _).mpr
  intro (z : ℂ)
  refine ⟨z • cell true X x, ?_⟩
  rw [map_smul, aug_cell]
  exact mul_one (z : ℂ)

lemma iso_aug (ht : IsTerminal X) : IsIso (aug X) := by
  let v : X _⦋0⦌ := SSet.yonedaEquiv (ht.from _)
  have uniq {n} (x y : X _⦋n⦌) : x = y :=
    SSet.yonedaEquiv.symm.injective (ht.hom_ext ..)
  let coin : (𝟙_ Cochain).V →ₗ[ℂ] ℂ := LinearMap.id
  have key (z) : coin (aug X z) • cell true X v = z := by
    induction z using cell_induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,add_smul,hx,hy]
    | smul w x hx => rw [map_smul,map_smul, smul_eq_mul, mul_smul,hx]
    | @cell n x =>
      rw [aug_cell]
      cases n with
      | zero =>
        rw [uniq x v]; exact one_smul ℂ _
      | succ n =>
        rw [cell_zero X x]
        · exact zero_smul ℂ _
        · exact ⟨0, Nat.zero_lt_succ _, SimplexCategory.isTerminalZero.from _, v, uniq ..⟩
  rw [Chains.iso_iff]
  exact ⟨fun a b h => by rw [← key a, h, key], (Chains.epi_iff _).mp (epi_aug X v)⟩

instance : IsIso (aug (𝟙_ SSet.{0})) := iso_aug _ isTerminalTensorUnit

instance : IsIso (aug (Δstd.obj ⦋0⦌)) := iso_aug _ SSet.stdSimplex.isTerminalObj₀

lemma homotopic {X Y : SSet.{0}} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) :
    homologySet.map (normalizedChains.map f) = homologySet.map (normalizedChains.map g) := by
  have key : homologySet.map ((chain false).map f) =
      homologySet.map ((chain false).map g) :=
    Regrade.homotopic (H.sSetChainComplexMap scalarModule)
  let r := retract
  have eq (p : X ⟶ Y) : normalizedChains.map p = r.i.app X ≫ (chain false).map p ≫ r.r.app Y := by
    rw [r.r.naturality, ← Category.assoc,
      show r.i.app X ≫ r.r.app X = _ from NatTrans.congr_app r.retract X]
    simp
  rw [eq f, eq g]
  simp only [Functor.map_comp, key]

abbrev terminalSimplex : SSet.{0} := (Functor.const _).obj (⊤_ Type)

def isTerminal_simplex : IsTerminal terminalSimplex :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => terminal.from _ })
    (fun _ _ => by ext; exact Subsingleton.elim (α := ⊤_ Type) _ _)

@[implicit_reducible]
def augmented : SSet.Augmented where
  left := X
  right := ⊤_ Type
  hom := isTerminal_simplex.from X

def HasExtraDegeneracy : Prop := Nonempty (SimplicialObject.Augmented.ExtraDegeneracy (augmented X))

lemma hasExtraDegeneracy_std (n) : HasExtraDegeneracy (Δstd.obj n) := by
  have e : augmented (Δstd.obj n) = SSet.Augmented.stdSimplex.obj n := by
    rfl
  rw [HasExtraDegeneracy, e]
  infer_instance

lemma HasExtraDegeneracy.trivialFib {X : SSet.{0}} (h : HasExtraDegeneracy X) :
    trivialFib Cochain (aug X) := by
  obtain ⟨d⟩ := h
  let i : terminalSimplex ⟶ X := d.section_
  let p : X ⟶ terminalSimplex := (augmented X).hom
  have := iso_aug terminalSimplex isTerminal_simplex
  have u : WeakEq (normalizedChains.map p) := by
    rw [weakEq_chain, quasi_iff_map_iso]
    exact ⟨homologySet.map (normalizedChains.map i),
      by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact (homotopic d.homotopy).trans (by erw [normalizedChains.map_id, homologySet.map_id]; rfl),
      by rw [← Functor.map_comp,← Functor.map_comp,
             isTerminal_simplex.hom_ext (i ≫ p) (𝟙 _), normalizedChains.map_id, homologySet.map_id]⟩
  rw [trivialFib_iff]

  exact ⟨epi_aug X (i.app _ (default : ⊤_ Type)),
    by rw [← aug_nat p]; exact u.comp (WeakEq.iso _)⟩

lemma HasExtraDegeneracy.tensor {X Y : SSet.{0}} (h : HasExtraDegeneracy X)
    (k : HasExtraDegeneracy Y) :
    HasExtraDegeneracy (X ⊗ Y) := by
  obtain ⟨d⟩ := h
  obtain ⟨e⟩ := k
  exact ⟨{
    s' := ↾fun u => (d.s' u, e.s' u)
    s := fun n => ↾fun x => (d.s n x.1, e.s n x.2)
    s'_comp_ε := terminal.hom_ext ..
    s₀_comp_δ₁ := by
      ext x
      apply Prod.ext
      · refine (ConcreteCategory.congr_hom d.s₀_comp_δ₁ x.1).trans ?_
        change d.s' _ = d.s' _
        exact congrArg _ (Subsingleton.elim (α := ⊤_ Type) _ _)
      · refine (ConcreteCategory.congr_hom e.s₀_comp_δ₁ x.2).trans ?_
        change e.s' _ = e.s' _
        exact congrArg _ (Subsingleton.elim (α := ⊤_ Type) _ _)
    s_comp_δ₀ := fun n => by
      ext x
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (d.s_comp_δ₀ n) x.1
      · exact ConcreteCategory.congr_hom (e.s_comp_δ₀ n) x.2
    s_comp_δ := fun n i => by
      ext x
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (d.s_comp_δ n i) x.1
      · exact ConcreteCategory.congr_hom (e.s_comp_δ n i) x.2

    s_comp_σ := fun n i => by
      ext x
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (d.s_comp_σ n i) x.1
      · exact ConcreteCategory.congr_hom (e.s_comp_σ n i) x.2
  }⟩

end

end OAI.CategoryTheory.DG.SimplicialTotal
