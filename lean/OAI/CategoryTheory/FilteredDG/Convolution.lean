import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.CategoryTheory.FilteredDG.Basic

/-!
The eigenvalues $2^p 3^q$ distinguish the weights $(p,q)$. Weight projections preserve the
filtration, and the tensor filtration is the convolution of the two filtrations.
-/

/-! ## `Weight` projections and decomposition in stable subspaces -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

lemma eigenvalue_injective : Function.Injective eigenvalue := by
  intro u v h
  unfold eigenvalue at h
  have h' : (2 : ℕ)^u.1 * 3^u.2 = 2^v.1 * 3^v.2 := by exact_mod_cast h
  have e := congrArg Nat.factorization h'
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at e
  simp only [Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at e
  exact Prod.ext (by simpa using DFunLike.congr_fun e 2)
    (by simpa using DFunLike.congr_fun e 3)

variable {V : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration V)

lemma induction {motive : V → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (weight : ∀ w x, x ∈ P.weightSpace w → motive x) (x : V) : motive x :=
  Submodule.iSup_induction P.weightSpace (motive := motive)
    (show x ∈ ⨆ w, eigenspace P.weightOperator w by rw [P.span]; trivial)
    weight zero add

lemma indep : iSupIndep P.weightSpace := by
  let d : Module.End ℂ V := P.weightOperator.map
  have e : P.weightSpace = d.eigenspace ∘ eigenvalue :=
    funext fun _ => Submodule.ext fun _ => mem_eigenspace.trans Module.End.mem_eigenspace_iff.symm
  rw [e]
  exact d.eigenspaces_iSupIndep.comp eigenvalue_injective

abbrev complementWeight (w : Weight) := ⨆ v, ⨆ (_ : v ≠ w), P.weightSpace v

lemma compl_weight (w : Weight) : IsCompl (P.weightSpace w) (P.complementWeight w) where
  disjoint := P.indep w
  codisjoint := by
    refine codisjoint_iff_le_sup.mpr ?_
    refine le_trans (le_of_eq P.span.symm) (iSup_le fun v => ?_)
    by_cases e : v = w
    · cases e; exact le_sup_left
    · exact le_trans (le_iSup₂ (f := fun v (_ : v ≠ w) => P.weightSpace v) v e) le_sup_right

def component (w : Weight) : V →ₗ[ℂ] V :=
  Submodule.projection _ _ (P.compl_weight w)

lemma component_mem (w : Weight) (x) : P.component w x ∈ P.weightSpace w :=
  Submodule.projection_apply_mem ..

lemma component_of {w : Weight} {x} (hx : x ∈ P.weightSpace w) :
    P.component w x = x :=
  Submodule.projection_apply_of_mem_left _ hx

lemma component_complementWeight {v w : Weight} {x} (hx : x ∈ P.weightSpace v) (h : v ≠ w) :
    P.component w x = 0 :=
  (Submodule.projection_apply_eq_zero_iff _).mpr
    (le_iSup₂ (f := fun v (_ : v ≠ w) => P.weightSpace v) v h hx)

lemma component_stable (L : Submodule ℂ V) (hL : ∀ x ∈ L, P.weightOperator x ∈ L)
    (w : Weight) {x} (hx : x ∈ L) : P.component w x ∈ L := by
  let d : Module.End ℂ (V ⧸ L) := L.mapQ L P.weightOperator.map (fun x => hL x)
  let E := d.eigenspace ∘ eigenvalue
  let U := ⨆ v, ⨆ (_ : v ≠ w), E v
  have maps {v y} (hy : y ∈ P.weightSpace v) : L.mkQ y ∈ E v :=
    Module.End.mem_eigenspace_iff.mpr
      ((congrArg L.mkQ (mem_eigenspace.mp hy)).trans (map_smul _ _ _))
  have hu (y : V) : L.mkQ (P.component w y) - L.mkQ y ∈ U := by
    induction y using P.induction with
    | zero => rw [map_zero, sub_self]; exact zero_mem _
    | add x y a b =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact add_mem a b
    | weight v y hy =>
      by_cases e : v = w
      · cases e; rw [P.component_of hy, sub_self]; exact zero_mem _
      · rw [P.component_complementWeight hy e, map_zero, zero_sub]
        exact neg_mem (le_iSup₂ (f := fun v (_ : v ≠ w) => E v) v e (maps hy))
  specialize hu x
  have ex : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
  rw [ex, sub_zero] at hu
  have hd : Disjoint (E w) U := d.eigenspaces_iSupIndep.comp eigenvalue_injective w
  exact (Submodule.Quotient.mk_eq_zero L).mp
    (show L.mkQ (P.component w x) = 0 from
      disjoint_iff_inf_le.mp hd ⟨maps (P.component_mem w x), hu⟩)

lemma component_total (x : V) :
    ∃ s : Finset Weight, ∀ t : Finset Weight, s ⊆ t → ∑ w ∈ t, P.component w x = x := by
  induction x using P.induction with
  | zero => exact ⟨∅,by simp⟩
  | add x y hx hy =>
    obtain ⟨s, hx⟩ := hx
    obtain ⟨t, hy⟩ := hy
    refine ⟨s ∪ t, fun u hu => ?_⟩
    obtain ⟨a, b⟩ := Finset.union_subset_iff.mp hu
    simp only [map_add, Finset.sum_add_distrib, hx u a, hy u b]
  | weight w x h =>
    refine ⟨{w}, fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem w (ht (Finset.mem_singleton_self w)),
      P.component_of h]
    exact fun v _ e => P.component_complementWeight h e.symm

lemma stable_induction (L : Submodule ℂ V) (hL : ∀ x ∈ L, P.weightOperator x ∈ L)
    {motive : L → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (weight : ∀ w x, x.val ∈ P.weightSpace w → motive x) (x : L) : motive x := by
  let f (w) : L := ⟨_, P.component_stable L hL w x.property⟩
  obtain ⟨s, e⟩ := P.component_total x.val
  have e' : ∑ w ∈ s, f w = x :=
    Subtype.ext ((map_sum L.subtype _ _).trans (e s le_rfl))
  rw [← e']
  clear e e'
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty]
  | insert w s h ih =>
    rw [Finset.sum_insert h]
    exact add _ _ (weight w _ (P.component_mem w x.val)) ih

lemma stage_induction (n : ℕ) {motive : (P.stage n).S → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (weight : ∀ w x, x.val ∈ P.weightSpace w → motive x) (x) : motive x :=
  P.stable_induction (P.F n) (fun _ h => P.weightOperator_mem h) (motive := motive)
    zero add weight x

abbrev projector (w : Weight) : V ⟶ V where
  map := P.component w
  preservesDegree i _ hx := P.component_stable (V.G i) (fun _ h => P.weightOperator.preservesDegree h) w hx
  comm x := by
    change P.component w (V.d x) = V.d (P.component w x)
    induction x using P.induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
    | weight v x h =>
      have hd : V.d x ∈ P.weightSpace v := (P.weight v).d_mem h
      by_cases e : v = w
      · cases e; rw [P.component_of h, P.component_of hd]
      · rw [P.component_complementWeight h e, P.component_complementWeight hd e, map_zero]

lemma component_stage (w : Weight) {n : ℕ} {x} (hx : x ∈ P.F n) :
    P.component w x ∈ P.F n :=
  P.component_stable _ (fun _ h => P.weightOperator_mem h) w hx

lemma eigenspace_bot {w : Weight} (h : ∀ x, P.component w x = 0) : P.weightSpace w = ⊥ :=
  le_bot_iff.mp fun x hx => (P.component_of hx).symm.trans (h x)

end WeightFiltration

lemma PreservesFiltration.component {V' : Cochain} {P : WeightFiltration V}
    {Q : WeightFiltration V'} {f : V ⟶ V'}
    (h : PreservesFiltration P Q f) (w : Weight) (x) :
    Q.component w (f x) = f (P.component w x) := by
  induction x using P.induction with
  | zero => simp
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | weight v x hx =>
    by_cases e : v = w
    · cases e; rw [P.component_of hx, Q.component_of (h.eigenspace hx)]
    · rw [P.component_complementWeight hx e, Q.component_complementWeight (h.eigenspace hx) e,
          map_zero]

end

end OAI.CategoryTheory.FilteredDG

/-! ## Tensor filtration -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration X) (Q : WeightFiltration Y)

private abbrev pieceMap (i j : ℕ) :
    tensor (P.stage i).S (Q.stage j).S ⟶ tensor X Y :=
  Tensor.map (P.stage i).inclusion (Q.stage j).inclusion

private abbrev CutIndex (n : ℕ) := {z : ℕ × ℕ // z.1 + z.2 ≤ n}

private def tensorStageRaw (n : ℕ) : Submodule ℂ (tensor X Y) :=
  ⨆ t : CutIndex n, LinearMap.range (pieceMap P Q t.val.1 t.val.2).map

private abbrev TensorStageFamily :=
  ∀ {X Y : Cochain} (_ : WeightFiltration X) (_ : WeightFiltration Y) (_ : ℕ),
    Submodule ℂ (tensor X Y)

private def tensorStageHidden : {f : TensorStageFamily // @f = @tensorStageRaw} :=
  Classical.choice ⟨⟨@tensorStageRaw, rfl⟩⟩

def tensorStage (n : ℕ) : Submodule ℂ (tensor X Y) :=
  tensorStageHidden.val P Q n

private lemma tensorStage_eq (n : ℕ) : P.tensorStage Q n = P.tensorStageRaw Q n := by
  rw [tensorStage, tensorStageHidden.property]

variable {i j m n : ℕ}

private theorem range_le_tensorStage (h : i+j ≤ n) :
    LinearMap.range (pieceMap P Q i j).map ≤ P.tensorStage Q n := by
  rw [tensorStage_eq]
  exact le_iSup (fun t : CutIndex n => LinearMap.range (pieceMap P Q t.val.1 t.val.2).map)
    ⟨(i, j), h⟩

private theorem enter_mem_tensorStage (h : i+j ≤ n) (x) :
    pieceMap P Q i j x ∈ P.tensorStage Q n :=
  P.range_le_tensorStage Q h ⟨x, rfl⟩

theorem product_mem_tensorStage {x y} (h : i+j ≤ n)
    (hx : x ∈ P.F i) (hy : y ∈ Q.F j) :
    (product X Y).e x y ∈ P.tensorStage Q n :=
  P.enter_mem_tensorStage Q h ((product (P.stage i).S (Q.stage j).S).e ⟨_, hx⟩ ⟨_, hy⟩)

theorem tensorStage_mono : Monotone (P.tensorStage Q) :=
  fun i j e => by
    rw [P.tensorStage_eq Q i]
    exact iSup_le fun t => P.range_le_tensorStage Q (le_trans t.property e)

private theorem tensorStage_lift {motive : tensor X Y → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (onRange : ∀ i j, i+j ≤ n → ∀ x, motive (pieceMap P Q i j x))
    (z) (hz : z ∈ P.tensorStage Q n) : motive z := by
  rw [tensorStage_eq] at hz
  refine Submodule.iSup_induction _ (motive := motive) hz ?_ zero add
  rintro t _ ⟨x, rfl⟩
  exact onRange _ _ t.property x

theorem tensorStage_ind_deg (n) {motive : tensor X Y → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (pair : ∀ i j d e, i+j ≤ n → ∀ x y, x ∈ P.F i → y ∈ Q.F j →
      x ∈ X.G d → y ∈ Y.G e → motive ((product X Y).e x y))
    (z) (hz : z ∈ P.tensorStage Q n) : motive z := by
  apply tensorStage_lift P Q zero add _ z hz
  intro i j h t
  induction t using Tensor.ind with
  | ha a b ha hb => rw [map_add]; exact add _ _ ha hb
  | hp x y d e dx dy =>
    exact pair i j d e h _ _ x.property y.property
      ((P.stage i).inclusion.preservesDegree dx) ((Q.stage j).inclusion.preservesDegree dy)

theorem tensorStage_ind (n) {motive : tensor X Y → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (pair : ∀ i j, i+j ≤ n → ∀ x y, x ∈ P.F i → y ∈ Q.F j →
      motive ((product X Y).e x y))
    (z) (hz : z ∈ P.tensorStage Q n) : motive z :=
  P.tensorStage_ind_deg Q n zero add
    (fun i j _ _ h x y a b _ _ => pair i j h x y a b) z hz

private theorem tensorStage_stable : (tensor X Y).cx.IsGraded (P.tensorStage Q n) := by
  intro d z hz
  refine P.tensorStage_lift Q (motive := fun w =>
    (tensor X Y).cx.proj d w ∈ P.tensorStage Q n)
    (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_ z hz
  intro i j h x
  rw [← hom_proj]
  exact enter_mem_tensorStage _ _ h _

private theorem tensorStage_diff {z} (hz : z ∈ P.tensorStage Q n) :
    (tensor X Y).d z ∈ P.tensorStage Q n := by
  refine P.tensorStage_lift Q (motive := fun w =>
    (tensor X Y).d w ∈ P.tensorStage Q n)
    (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_ z hz
  intro i j h x
  rw [← (pieceMap P Q i j).commute_d]
  exact enter_mem_tensorStage _ _ h _

private theorem tensorStage_exhaustive (z : tensor X Y) : ∃ n, z ∈ P.tensorStage Q n := by
  induction z using Tensor.induction with
  | _zero => exact ⟨0,zero_mem _⟩
  | _add a b ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact ⟨max i j, add_mem (P.tensorStage_mono Q (le_max_left ..) hi)
      (P.tensorStage_mono Q (le_max_right ..) hj)⟩
  | _prod x y =>
    obtain ⟨i, hi⟩ := P.exhaustive x
    obtain ⟨j, hj⟩ := Q.exhaustive y
    exact ⟨i+j, P.product_mem_tensorStage Q le_rfl hi hj⟩

theorem product_mem_eigenspace {u v} {x y} (hx : x ∈ P.weightSpace u) (hy : y ∈ Q.weightSpace v) :
    (product X Y).e x y ∈ eigenspace (P.weightOperator ⊗ₘ Q.weightOperator) (u+v) := by
  rw [mem_eigenspace]
  change (product X Y).e (P.weightOperator x) (Q.weightOperator y) = _
  rw [mem_eigenspace.mp hx, mem_eigenspace.mp hy, eigenvalue_add]
  rw [map_smul (product X Y).e, LinearMap.smul_apply, map_smul, smul_smul]

theorem convolution_weight_induction {motive : tensor X Y → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (pair : ∀ u v x y, x ∈ P.weightSpace u → y ∈ Q.weightSpace v → motive ((product X Y).e x y))
    (z) : motive z := by
  induction z using Tensor.induction with
  | _zero => exact zero
  | _add a b ha hb => exact add a b ha hb
  | _prod x y =>
    induction x using P.induction with
    | zero => simpa using zero
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply]
      exact add _ _ ha hb
    | weight u x hu =>
      induction y using Q.induction with
      | zero => simpa using zero
      | add a b ha hb => rw [map_add]; exact add _ _ ha hb
      | weight v y hv => exact pair _ _ _ _ hu hv

def convolution : WeightFiltration (tensor X Y) where
  weightOperator := P.weightOperator ⊗ₘ Q.weightOperator
  span := by
    refine top_unique ?_
    intro z hz
    clear hz
    induction z using P.convolution_weight_induction Q with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | pair u v x y hx hy =>
      exact le_iSup (eigenspace (P.weightOperator ⊗ₘ Q.weightOperator)) (u+v)
        (P.product_mem_eigenspace Q hx hy)
  F := P.tensorStage Q
  F_mono := P.tensorStage_mono Q
  exhaustive := P.tensorStage_exhaustive Q
  stable _ := P.tensorStage_stable Q
  diff_mem := fun _ _ hz => P.tensorStage_diff Q hz
  weightOperator_mem := by
    intro n z hz
    revert z
    refine P.tensorStage_ind Q n (by simp)
      (fun _ _ ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    exact fun i j h x y hx hy => P.product_mem_tensorStage Q h (P.weightOperator_mem hx)
      (Q.weightOperator_mem hy)

theorem convolution_weightOperator (x y) :
    (P.convolution Q).weightOperator ((product X Y).e x y) =
      (product X Y).e (P.weightOperator x) (Q.weightOperator y) :=
  rfl

theorem product_mem_convolution {x y} (h : i+j ≤ n)
    (hx : x ∈ P.F i) (hy : y ∈ Q.F j) :
    (product X Y).e x y ∈ (P.convolution Q).F n :=
  P.product_mem_tensorStage Q h hx hy

theorem product_mem_convolution_eigenspace {u v} {x y} (hx : x ∈ P.weightSpace u)
    (hy : y ∈ Q.weightSpace v) :
    (product X Y).e x y ∈ (P.convolution Q).weightSpace (u+v) :=
  P.product_mem_eigenspace Q hx hy

theorem convolution_eigenspace_induction (w) {motive : tensor X Y → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (pair : ∀ u v, u+v = w → ∀ x y, x ∈ P.weightSpace u → y ∈ Q.weightSpace v →
      motive ((product X Y).e x y))
    (z) (hz : z ∈ (P.convolution Q).weightSpace w) : motive z := by
  rw [← (P.convolution Q).component_of hz]
  clear hz
  induction z using P.convolution_weight_induction Q with
  | zero => simpa
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | pair u v x y hx hy =>
    have k := P.product_mem_convolution_eigenspace Q hx hy
    by_cases h : u+v = w
    · subst w; rw [component_of _ k]; exact pair _ _ rfl _ _ hx hy
    rw [component_complementWeight _ k h]
    exact zero

end WeightFiltration

namespace WeightFiltration

variable (P : WeightFiltration X) (Q : WeightFiltration Y) (P' : WeightFiltration U)
  (Q' : WeightFiltration V)

def PreservesWeights (f : X ⟶ Y) : Prop := P.weightOperator ≫ f = f ≫ Q.weightOperator

variable {P Q P' Q'}

lemma preservesWeights_iff {f : X ⟶ Y} :
    P.PreservesWeights Q f ↔ ∀ x, f (P.weightOperator x) = Q.weightOperator (f x) :=
  DFunLike.ext_iff

lemma preservesWeights_of_filteredMap {f : X ⟶ Y} (p : PreservesFiltration P Q f) :
    P.PreservesWeights Q f :=
  preservesWeights_iff.mpr p.weightOperator

lemma PreservesWeights.convolution {f : X ⟶ U} {g : Y ⟶ V} (h : P.PreservesWeights P' f)
    (k : Q.PreservesWeights Q' g) :
    (P.convolution Q).PreservesWeights (P'.convolution Q') (f ⊗ₘ g) := by
  change (P.weightOperator ⊗ₘ Q.weightOperator) ≫ _ = _ ≫ (P'.weightOperator ⊗ₘ Q'.weightOperator)
  rw [tensorHom_comp_tensorHom, h, k, tensorHom_comp_tensorHom]

lemma map_mem_convolution {f : X ⟶ U} {g : Y ⟶ V} {n : ℕ}
    (h : ∀ i ≤ n, ∀ x, x ∈ P.F i → f x ∈ P'.F i)
    (k : ∀ j ≤ n, ∀ y, y ∈ Q.F j → g y ∈ Q'.F j) (z)
    (hz : z ∈ (P.convolution Q).F n) :
    (f ⊗ₘ g) z ∈ (P'.convolution Q').F n := by
  revert z
  refine P.tensorStage_ind Q n (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_

  intro i j e x y hx hy
  exact P'.product_mem_convolution Q' e (h i (by omega) x hx) (k j (by omega) y hy)

end WeightFiltration

lemma PreservesFiltration.convolution {P : WeightFiltration X} {Q : WeightFiltration Y}
    {P' : WeightFiltration U} {Q' : WeightFiltration V}
    {f : X ⟶ U} {g : Y ⟶ V} (h : PreservesFiltration P P' f) (k : PreservesFiltration Q Q' g) :
    PreservesFiltration (P.convolution Q) (P'.convolution Q') (f ⊗ₘ g) where
  weightOperator := WeightFiltration.preservesWeights_iff.mp ((WeightFiltration.preservesWeights_of_filteredMap h).convolution (WeightFiltration.preservesWeights_of_filteredMap k))
  mem := fun _ _ hz => WeightFiltration.map_mem_convolution (f := f) (g := g) (P := P) (Q := Q)
    (P' := P') (Q' := Q') (fun _ _ _ t => h.mem t) (fun _ _ _ t => k.mem t) _ hz

end

end OAI.CategoryTheory.FilteredDG

/-! ## Coherence maps respect the convolution filtration -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}
namespace WeightFiltration

abbrev plain (V : Cochain) : WeightFiltration V where
  weightOperator := 𝟙 _
  span := top_unique fun x _ =>
    le_iSup (eigenspace (𝟙 V)) (0 : Weight) (mem_eigenspace.mpr (by rw [eigenvalue_zero, one_smul]; rfl))
  F _ := ⊤
  F_mono := fun _ _ _ => le_rfl
  exhaustive _ := ⟨0, trivial⟩
  stable := by intro _ _ _ _; trivial
  diff_mem := by intros; trivial
  weightOperator_mem := by intros; trivial

lemma plain_eigenspace_zero : (plain V).weightSpace 0 = ⊤ :=
  top_unique fun x _ => mem_eigenspace.mpr (by rw [eigenvalue_zero, one_smul]; rfl)

lemma plain_eigenspace_ne {w} (h : w ≠ 0) : (plain V).weightSpace w = ⊥ :=
  (plain V).eigenspace_bot (fun x => (plain V).component_complementWeight
    (show x ∈ (plain V).weightSpace 0 by rw [plain_eigenspace_zero]; trivial) h.symm)

lemma plain_fits (c : GradingBounds) : (plain V).Fits c :=
  ⟨fun _ h => plain_eigenspace_ne (fun e => h (e.symm ▸ c.zero_mem)), fun _ _ => rfl⟩

abbrev unitFiltration := plain (𝟙_ Cochain)

lemma PreservesWeights.inv {P : WeightFiltration X} {Q : WeightFiltration Y} {e : X ≅ Y}
    (t : P.PreservesWeights Q e.hom) : Q.PreservesWeights P e.inv := by
  unfold PreservesWeights
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc,
    t, e.inv_hom_id_assoc, e.inv_hom_id, Category.comp_id]

open DGCat.TensorUnit
variable (P : WeightFiltration X) (Q : WeightFiltration Y) (R : WeightFiltration Z)

lemma left_convolution : PreservesFiltration (unitFiltration.convolution P) P (λ_ X).hom where
  weightOperator := preservesWeights_iff.mp (leftUnitor_naturality P.weightOperator)
  mem := by
    intro n z hz
    revert z
    refine unitFiltration.tensorStage_ind P n (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    intro i j h x y _ hy
    exact (P.F n).smul_mem (x : ℂ) (P.F_mono (show j ≤ n by omega) hy)

lemma left_convolution_inv : PreservesFiltration P (unitFiltration.convolution P) (λ_ X).inv where
  weightOperator := preservesWeights_iff.mp (preservesWeights_of_filteredMap P.left_convolution).inv
  mem := by
    intro n z hz
    exact unitFiltration.product_mem_convolution P (show 0+n ≤ n by omega)
      (show (1 : ℂ) ∈ unitFiltration.F 0 from trivial) hz

lemma right_convolution : PreservesFiltration (P.convolution unitFiltration) P (ρ_ X).hom where
  weightOperator := preservesWeights_iff.mp (rightUnitor_naturality P.weightOperator)
  mem := by
    intro n z hz
    revert z
    refine P.tensorStage_ind unitFiltration n (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    intro i j h x y hx _
    change (rightUnitorIso X).hom _ ∈ _
    erw [rightUnitor_hom X x y]
    exact (P.F n).smul_mem (y : ℂ) (P.F_mono (show i ≤ n by omega) hx)

lemma right_convolution_inv : PreservesFiltration P (P.convolution unitFiltration) (ρ_ X).inv where
  weightOperator := preservesWeights_iff.mp (preservesWeights_of_filteredMap P.right_convolution).inv
  mem := by
    intro n z hz
    change (rightUnitorIso X).inv z ∈ _
    rw [rightUnitor_inv]
    exact P.product_mem_convolution unitFiltration (show n+0 ≤ n by omega)
      hz (show (1 : ℂ) ∈ unitFiltration.F 0 from trivial)

lemma braid_convolution : PreservesFiltration (P.convolution Q) (Q.convolution P) (β_ X Y).hom where
  weightOperator := preservesWeights_iff.mp (BraidedCategory.braiding_naturality P.weightOperator Q.weightOperator)
  mem := by
    intro n z hz
    revert z
    refine P.tensorStage_ind_deg Q n (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    intro i j d e h x y hx hy dx dy
    change Tensor.symmH X Y _ ∈ _
    rw [Tensor.symmH_eq X Y dx dy]
    exact Submodule.smul_mem _ _ (Q.product_mem_convolution P (show j+i ≤ n by omega) hy hx)

lemma assoc_convolution :
    PreservesFiltration ((P.convolution Q).convolution R) (P.convolution (Q.convolution R))
      (α_ X Y Z).hom where
  weightOperator := preservesWeights_iff.mp (associator_naturality P.weightOperator Q.weightOperator R.weightOperator)
  mem := by
    intro n t ht
    revert t
    refine (P.convolution Q).tensorStage_ind R n (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    intro m k h t z ht hz
    revert t
    refine P.tensorStage_ind Q m (by simp) (fun a b ha hb => by
      rw [map_add, LinearMap.add_apply, map_add]
      exact add_mem ha hb) ?_
    intro i j h' x y hx hy
    exact P.product_mem_convolution (Q.convolution R) (show i+(j+k) ≤ n by omega) hx
      (Q.product_mem_convolution R le_rfl hy hz)

lemma assoc_convolution_inv :
    PreservesFiltration (P.convolution (Q.convolution R)) ((P.convolution Q).convolution R)
      (α_ X Y Z).inv where
  weightOperator := preservesWeights_iff.mp (preservesWeights_of_filteredMap (P.assoc_convolution Q R)).inv
  mem := by
    intro n t ht
    revert t
    refine P.tensorStage_ind (Q.convolution R) n (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
    intro i m h x t hx ht
    revert t
    refine Q.tensorStage_ind R m (by simp) (fun a b ha hb => by
      rw [map_add, map_add]
      exact add_mem ha hb) ?_
    intro j k h' y z hy hz
    exact (P.convolution Q).product_mem_convolution R (show i+j+k ≤ n by omega)
      (P.product_mem_convolution Q le_rfl hx hy) hz

end WeightFiltration

end

end OAI.CategoryTheory.FilteredDG
