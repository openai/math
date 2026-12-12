/-
The colimit construction in `RelativeDiagonal.tower` follows
`relativeCellComplexOfMono` in Mathlib.AlgebraicTopology.SimplicialSet.Skeleton.
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
This file was modified.
-/
import OAI.AlgebraicTopology.SimplicialSet.WeakEquivalence

/-!
We extend the latching argument to relative inclusions of bisimplicial sets.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  Opposite Limits HomotopicalAlgebra
noncomputable section
universe u

namespace RelativeDiagonal
open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
variable {A B C X Y Z : SSet.{u}}

lemma range_inter (p : X ⟶ Y) (U : X.Subcomplex) (W : Y.Subcomplex) [Mono p]
    (e : U = W.preimage p) :
    Subcomplex.range (U.ι ≫ p) = Subcomplex.range p ⊓ W := by
 rcases e with rfl
 ext m x
 change (∃ y : (W.preimage p).obj m, p.app m y = x) ↔ ((∃ y, p.app m y = x) ∧ x ∈ W.obj m)
 constructor
 · rintro ⟨⟨y, hy⟩, rfl⟩
   exact ⟨⟨y, rfl⟩, hy⟩
 rintro ⟨⟨y, rfl⟩, hy⟩
 exact ⟨⟨y, hy⟩, rfl⟩

private lemma kanLLP_attach (j : A ⟶ B) [Mono j] (W : B.Subcomplex) (h : KanLLP (W.preimage j).ι) :
    KanLLP (Subcomplex.homOfLE (show W ≤ W ⊔ Subcomplex.range j from le_sup_left)) := by
 let M := Subcomplex.range ((W.preimage j).ι ≫ j)
 have e : Subcomplex.range j ⊓ W = M := (range_inter j _ W rfl).symm
 have p : Subcomplex.BicartSq M W (Subcomplex.range j) (W ⊔ Subcomplex.range j) :=
    { sup_eq := rfl, inf_eq := (inf_comm ..).trans e }
 apply of_isPushout p.isPushout
 apply kanLLP_cancel (Subcomplex.toRange ((W.preimage j).ι ≫ j)) _ (KanLLP.of_isIso _)
 convert KanLLP.comp_mem _ _ h (KanLLP.of_isIso (Subcomplex.toRange j)) using 1
 apply (cancel_mono (Subcomplex.range j).ι).mp
 simp [M]

section
variable {X T : SimplicialObject SSet.{u}} (c : T ⟶ X)

private def levelImage (n : ℕ) := Subcomplex.range (c.app (op ⦋n⦌))

private def degeneracyImage (n : ℕ) (j : Fin (n+1)) := Subcomplex.range (X.σ j)

private def partialLatching : (n : ℕ) → (k : ℕ) → (X.obj (op ⦋n⦌)).Subcomplex
  | 0, _ => levelImage c 0
  | n+1, k => levelImage c (n+1) ⊔ ⨆ (j : Fin (n+1)) (_ : j.val < k), (RelativeDiagonal.degeneracyImage (X:=X) n j)

private lemma partialLatching_succ (n : ℕ) (j : Fin (n+1)) :
    partialLatching c (n+1) (j.val+1) = partialLatching c (n+1) j.val ⊔
      RelativeDiagonal.degeneracyImage n j := by
 dsimp only [partialLatching]
 rw [sup_assoc]
 congr! 1
 refine le_antisymm (iSup₂_le fun i hi => ?_) (sup_le ?_ ?_)
 · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with k|k
   · rw [show i = j from Fin.ext k]; exact le_sup_right
   exact le_trans (le_iSup₂ (f := fun i (_ : i.val < j.val) => RelativeDiagonal.degeneracyImage
         (X := X) n i) i k) le_sup_left
 · exact iSup_mono (fun i => iSup_mono' (fun k => ⟨by omega, le_rfl⟩))
 exact le_iSup₂ (f := fun (i : Fin (n+1)) (_ : i.val < j.val +
       1) => RelativeDiagonal.degeneracyImage n i) j (by omega)

private lemma partialLatching_zero (n : ℕ) : partialLatching c n 0 = levelImage c n := by
 cases n with
 | zero => rfl
 | succ n => simp [partialLatching]

private lemma partialLatching_preimage (n : ℕ) (j : Fin (n+1)) :
    (partialLatching c (n+1) j.val).preimage (X.σ j) = partialLatching c n j.val := by
 have self (i m) (x : (X.obj (op ⦋i⦌)).obj m) (j : Fin (i+1)) :
     (X.δ j.succ).app _ ((X.σ j).app m x) = x := by
   exact (ConcreteCategory.congr_hom (congr_app (X.δ_comp_σ_succ) m) x)
 have eqn : (levelImage c (n+1)).preimage (X.σ j) = levelImage c n := by
   ext m x
   constructor
   · rintro ⟨y, hy⟩
     refine ⟨(T.δ j.succ).app m y, ?_⟩
     have z : T.δ j.succ ≫ c.app (op ⦋n⦌) = c.app (op ⦋n+1⦌) ≫ X.δ j.succ := c.naturality _
     calc
       _ = (X.δ j.succ).app m ((c.app _).app m y) := ConcreteCategory.congr_hom (congr_app z m) y
       _ = _ := by rw [hy,self]
   rintro ⟨y, rfl⟩
   refine ⟨(T.σ j).app m y, ?_⟩
   exact ConcreteCategory.congr_hom (congr_app (c.naturality (SimplexCategory.σ j).op) m) y
 cases n with
 | zero =>
    have z : j.val = 0 := by omega
    rw [z, partialLatching_zero, partialLatching_zero]; exact eqn
 | succ n =>
   rw [partialLatching, partialLatching, Subcomplex.preimage_max, eqn]
   congr! 1
   ext m y
   simp only [Subcomplex.preimage_obj, Set.mem_preimage, Subfunctor.iSup_obj, Set.mem_iUnion]
   constructor
   · rintro ⟨i, k, x, hx⟩
     obtain ⟨w, hw⟩ := (show ∃ w : Fin (n+1), w.castSucc = i from ⟨⟨i.val, by omega⟩, rfl⟩)
     refine ⟨w, (show w.val < j.val from lt_of_le_of_lt (le_of_eq (show w.val =
             i.val from congrArg Fin.val hw)) k), (X.δ j).app m x, ?_⟩
     have kbar : w.castSucc < j := by rw [hw]; exact k
     have q := X.δ_comp_σ_of_gt kbar
     rw [hw] at q
     calc
      _ = (X.δ j.succ).app m ((X.σ i).app m x) := (ConcreteCategory.congr_hom (congr_app q m) x).symm
      _ = _ := by rw [hx,self]
   rintro ⟨i, hi, w, hw⟩
   dsimp [RelativeDiagonal.degeneracyImage, Subfunctor.range] at hw
   refine ⟨i.castSucc, hi, ?_⟩
   obtain ⟨r, rfl⟩ := (show ∃ r : Fin (n+1), r.succ = j from by
     have k : j.val > 0 := by omega
     exact ⟨⟨j.val-1,by omega⟩, Fin.ext (by simp; omega)⟩)
   have l : i ≤ r := by simp only [Fin.val_succ] at hi; omega
   refine ⟨(X.σ r).app m w, ?_⟩
   rw [←hw]
   exact ConcreteCategory.congr_hom (congr_app (X.σ_comp_σ l) m) w

private lemma sigma_mono {n} (j : Fin (n+1)) : Mono (X.σ j) :=
 mono_of_mono_fac (X.δ_comp_σ_self)

private lemma kanLLP_partialLatching_zero (h : ∀ n, KanLLP (c.app (op ⦋n⦌)))
    (hm : ∀ n, Mono (c.app (op ⦋n⦌)))
    (n) : KanLLP (partialLatching c n 0).ι := by
 rw [partialLatching_zero]
 have := hm n
 unfold levelImage
 apply kanLLP_cancel (Subcomplex.toRange (c.app (op ⦋n⦌))) _ (KanLLP.of_isIso _)
 exact h n

private lemma kanLLP_partialLatching (h : ∀ n, KanLLP (c.app (op ⦋n⦌)))
    (hm : ∀ n, Mono (c.app (op ⦋n⦌)))
    (n k) (hk : k ≤ n) : KanLLP (partialLatching c n k).ι := by
 induction n generalizing k with
 | zero => exact kanLLP_partialLatching_zero c h hm 0
 | succ n IH =>
   induction k with
   | zero => exact kanLLP_partialLatching_zero c h hm _
   | succ k ih =>
     let j : Fin (n + 1) := ⟨k, hk⟩
     have e :
         partialLatching c (n+1) (k+1) = partialLatching c
           (n+1) k ⊔ RelativeDiagonal.degeneracyImage n j :=
       partialLatching_succ c n j
     rw [e]
     have := sigma_mono (X := X) j
     refine kanLLP_cancel _ _ (kanLLP_attach (X.σ j) (partialLatching c (n+1) j.val) ?_)
       (ih (by omega))
     rw [partialLatching_preimage]
     apply IH _ (by dsimp [j]; omega)

private lemma iSup_degeneracyImage (n) :
    ⨆ (j : Fin (n+1)), RelativeDiagonal.degeneracyImage n j = Lifting.latchingObject X n := rfl

private lemma partialLatching_full (n) :
    partialLatching c (n+1) (n+1) = Subcomplex.range (c.app (op ⦋n+1⦌)) ⊔ Lifting.latchingObject X
      n := by
 unfold partialLatching
 erw [← iSup_degeneracyImage]
 congr! 1
 refine le_antisymm (iSup₂_le fun i hi => le_iSup _ i) (iSup_le fun i => le_iSup₂
     (f := fun j (_ : j.val < n+1) => RelativeDiagonal.degeneracyImage n j) i i.isLt)

lemma kanLLP_latching_succ (h : ∀ n : ℕ, KanLLP (c.app (op ⦋n⦌)))
    (hm : ∀ n : ℕ, Mono (c.app (op ⦋n⦌))) :
    ∀ n : ℕ, KanLLP (Subcomplex.range (c.app (op ⦋n+1⦌)) ⊔ Lifting.latchingObject X n).ι := by
 intro n
 rw [←partialLatching_full c n]
 exact kanLLP_partialLatching c h hm _ _ (by omega)

end

variable {X T : SimplicialObject SSet.{u}} (c : T ⟶ X)

def map : diagonal T ⟶ diagonal X where
 app m := (c.app m).app m
 naturality := by
   intro i j f; apply ConcreteCategory.ext_apply; intro w
   have a := ConcreteCategory.congr_hom (congr_app (c.naturality f) j) ((T.obj i).map f w)
   exact a.trans (congrArg ((X.map f).app j ·) (ConcreteCategory.congr_hom
         ((c.app i).naturality f) w))

abbrev relativeFiltration (n : ℕ) : (diagonal X).Subcomplex :=
  Subcomplex.range (map c) ⊔ filtration X n

abbrev step (k) : (relativeFiltration c k : SSet) ⟶ (relativeFiltration c (k+1)) :=
  Subcomplex.homOfLE (sup_le_sup_left (filtration_mono X (by omega)) _)

def latchingObject : (k : ℕ) → (X.obj (op ⦋k⦌)).Subcomplex
 | 0 => Subcomplex.range (c.app (op ⦋0⦌))
 | n+1 => Subcomplex.range (c.app (op ⦋n+1⦌)) ⊔ Lifting.latchingObject X n

abbrev attachingBoundary (k) :=
  Subcomplex.unionProd (RelativeDiagonal.latchingObject c k) (boundary k)

private lemma kanLLP_latching (h : ∀ n : ℕ, KanLLP (c.app (op ⦋n⦌)))
    (hm : ∀ n : ℕ, Mono (c.app (op ⦋n⦌))) :
    ∀ n : ℕ, KanLLP (RelativeDiagonal.latchingObject c n).ι
 | 0 => by rw [RelativeDiagonal.latchingObject]; exact kanLLP_partialLatching_zero c h hm 0
 | _+1 => kanLLP_latching_succ c h hm _

private lemma epi_of_not_mem_boundary {i} (m : SimplexCategoryᵒᵖ) (yh : stdSimplex.obj ⦋i⦌ |>.obj m)
    (h : yh ∉ (boundary i).obj m) :
    Epi (stdSimplex.objEquiv yh) := by
 rw [SimplexCategory.epi_iff_surjective]
 change ¬¬ _ at h
 exact not_not.mp h

private lemma mem_image_iff_of_epi {i} (m : SimplexCategoryᵒᵖ) (θ : m.unop ⟶ ⦋i⦌) [Epi θ]
    (y : (X.obj (op ⦋i⦌)).obj m) :
    (X.map θ.op).app m y ∈ (Subcomplex.range (map c)).obj m ↔ y ∈
      (Subcomplex.range (c.app (op ⦋i⦌))).obj m := by
 have := isSplitEpi_of_epi θ
 let φ := section_ θ
 constructor
 · rintro ⟨x, hx⟩
   refine ⟨(T.map φ.op).app m x, ?_⟩
   have q := ConcreteCategory.congr_hom (congr_app (c.naturality φ.op) m) x
   change (map c).app m x = _ at hx
   calc
    _ = (X.map φ.op).app m ((map c).app m x) := q
    _ = y := by
      rw [hx]; have E : X.map θ.op ≫ X.map φ.op = 𝟙 _ := by rw [←Functor.map_comp, ← op_comp]; simp [φ]
      exact ConcreteCategory.congr_hom (congr_app E m) y
 rintro ⟨u, rfl⟩
 refine ⟨(T.map θ.op).app m u, ?_⟩
 exact ConcreteCategory.congr_hom (congr_app (c.naturality θ.op) m) u

lemma preimage_relativeFiltration (n) :
    (relativeFiltration c n).preimage (simplexMap X ⦋n⦌) = RelativeDiagonal.attachingBoundary c
      n := by
 cases n with
 | succ n =>
   rw [Subcomplex.preimage_max, preimage_filtration]
   ext m x
   rcases x with ⟨x, y⟩
   change _ ∈ _ ∨ _ ∈ _ ↔ _
   erw [Subcomplex.mem_unionProd_iff, Subcomplex.mem_unionProd_iff]
   change ((X.map (stdSimplex.objEquiv y).op).app m x ∈ (Subcomplex.range (map c)).obj m ∨ y ∈
       (boundary _).obj m ∨ x ∈ (Lifting.latchingObject X n).obj m) ↔
      (y ∈ (boundary _).obj m ∨ x ∈ (Subcomplex.range (c.app (op ⦋n+1⦌))).obj m ∨ x ∈ (Lifting.latchingObject X n).obj m)
   by_cases h : y ∈ (boundary _).obj m
   · simp [h]
   have := epi_of_not_mem_boundary _ y h
   erw [mem_image_iff_of_epi]
   tauto
 | zero =>
   ext m x
   obtain ⟨x, y⟩ := x
   erw [Subcomplex.mem_unionProd_iff]
   have n : ∀ {t : _}, t ∉ (filtration X 0).obj m := by rintro t ⟨i,h,-,-⟩; omega
   change ((X.map (stdSimplex.objEquiv y).op).app m x ∈ (Subcomplex.range (map c)).obj m ∨ _ ∈
       (filtration X 0).obj m) ↔
      (y ∈ (boundary _).obj m ∨ x ∈ (Subcomplex.range _).obj m)
   have h : y ∉ (boundary _).obj m := by rw [boundary_zero]; exact Set.notMem_empty _
   have := epi_of_not_mem_boundary _ y h; erw [mem_image_iff_of_epi]
   exact (or_iff_left n).trans (or_iff_right h).symm

abbrev cellMap (n : ℕ) : X.obj (op ⦋n⦌) ⊗ Δ[n] ⟶ relativeFiltration c (n+1) :=
    Subcomplex.lift (simplexMap X ⦋n⦌) ((range_simplexMap_le X (n.lt_succ_self)).trans le_sup_right)

abbrev attachingMap (n : ℕ) :
    (RelativeDiagonal.attachingBoundary c n : SSet) ⟶ relativeFiltration c n :=
    Subcomplex.lift ((RelativeDiagonal.attachingBoundary c n).ι ≫ simplexMap X ⦋n⦌) (by
      rintro m _ ⟨⟨x, hx⟩, rfl⟩; rw [←RelativeDiagonal.preimage_relativeFiltration] at hx; exact hx)

lemma isPullback_cell (n : ℕ) :
    IsPullback (attachingMap c n) (RelativeDiagonal.attachingBoundary c n).ι (step c n)
      (RelativeDiagonal.cellMap c n) where
 w := rfl
 isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun ⟨⟨m⟩⟩ ↦ by
    apply (isLimitMapConePullbackConeEquiv _ _).2
    apply (IsPullback.isLimit ?_)
    rw [Types.isPullback_iff]
    refine ⟨NatTrans.congr_app (show attachingMap c n ≫ step c n = _ from rfl) _,
       fun x₁ x₂ ⟨_, h⟩ => Subtype.ext h,
       fun ⟨x, hx⟩ y h => ?_⟩
    have hv : x = (simplexMap X ⦋n⦌).app _ y := Subtype.ext_iff.mp h
    subst x
    exact ⟨(⟨y,(by rw [←RelativeDiagonal.preimage_relativeFiltration]; exact hx)⟩ : ↥((RelativeDiagonal.attachingBoundary c n).obj _)), rfl, rfl⟩)⟩

private lemma range_step_union_cell (n m : ℕ) :
    Set.range ((step c n).app (op ⦋m⦌)) ⊔ Set.range ((RelativeDiagonal.cellMap c n).app (op ⦋m⦌)) =
      Set.univ := by
 ext z; obtain ⟨x, hx⟩ := z
 simp only [Set.mem_univ, iff_true]
 rcases hx with hx|⟨i,hi,f,w,rfl⟩
 · exact Or.inl ⟨⟨x, Or.inl hx⟩, rfl⟩
 by_cases e : i = n
 · subst i
   right
   refine ⟨⟨w, (stdSimplex.objEquiv (n:=⦋n⦌)).symm f⟩, ?_⟩
   apply Subtype.ext
   change (X.map _).app _ w = _; erw [show @Eq (⦋m⦌ ⟶ _) ((stdSimplex.objEquiv.{u}) ((stdSimplex.objEquiv.{u} (n:=⦋n⦌)).symm f)) f from (stdSimplex.objEquiv.{u}).apply_symm_apply f]
 left; exact ⟨⟨_, Or.inr ⟨i, (by omega), f, w, rfl⟩⟩, rfl⟩

private lemma injOn_cellInterior (n m : ℕ) (x y : ((X.obj (op ⦋n⦌)) ⊗ Δ[n]).obj (op ⦋m⦌))
    (hx : x ∉ (RelativeDiagonal.attachingBoundary c n).obj (op ⦋m⦌)) (hy : y ∉
        (RelativeDiagonal.attachingBoundary c n).obj (op ⦋m⦌))
    (h : (RelativeDiagonal.cellMap c n).app (op ⦋m⦌) x = (RelativeDiagonal.cellMap c n).app
        (op ⦋m⦌) y) : x = y := by
 cases n with
 | zero =>
    have := isIso_cell_zero X
    exact CategoryTheory.injective_of_mono ((Subcomplex.lift (simplexMap X ⦋0⦌)
          (range_simplexMap_le X Nat.zero_lt_one)).app (op ⦋m⦌))
      (Subtype.ext (show (simplexMap X ⦋0⦌).app _ x = (simplexMap X ⦋0⦌).app _
          y from Subtype.ext_iff.mp h))
 | succ n =>
    refine Lifting.injOn_cellInterior X n m x y (fun e => hx ?_) (fun e => hy ?_)
      (Subtype.ext (show (simplexMap X ⦋n+1⦌).app _ x = (simplexMap X ⦋n+1⦌).app _
          y from Subtype.ext_iff.mp h))
    all_goals
      rw [←RelativeDiagonal.preimage_relativeFiltration];rw [← preimage_filtration] at e; right; exact e

lemma isPushout_cell (n : ℕ) :
    IsPushout (attachingMap c n) (RelativeDiagonal.attachingBoundary c n).ι (step c n)
      (RelativeDiagonal.cellMap c n) where
  w := rfl
  isColimit' :=
    ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ by
      apply (isColimitMapCoconePushoutCoconeEquiv _ _).2
      apply (IsPushout.isColimit ?_)
      let : Mono (step c n) := inferInstanceAs (Mono (Subcomplex.homOfLE _))
      apply Types.isPushout_of_isPullback_of_mono' ((isPullback_cell c n).map
          ((evaluation _ _).obj (op ⦋m⦌))) (range_step_union_cell c n m)
      refine fun x y hx hy h => RelativeDiagonal.injOn_cellInterior c n m x y (fun e => hx ⟨(⟨x, e⟩ : ↥((RelativeDiagonal.attachingBoundary c n).obj _)), rfl⟩) (fun e => hy ⟨(⟨y, e⟩ : ↥((RelativeDiagonal.attachingBoundary c n).obj _)), rfl⟩) h )⟩

private abbrev filtrationHom : ℕ →o (diagonal X).Subcomplex where
 toFun n := relativeFiltration c n
 monotone' _ _ h := sup_le_sup_left (filtration_mono X (by omega)) _

private lemma iSup_filtration : (⨆ n, filtrationHom c n) = ⊤ := by
 refine top_unique ?_
 rintro ⟨⟨m⟩⟩ x -
 have e : x ∈ (filtration X (m+1)).obj (op ⦋m⦌) := by rw [mem_filtration_iff]; exact SSet.mem_skeleton _ _
 apply le_iSup (fun n ↦ filtrationHom c n) (m+1) _ (Or.inr e)

private def tower (h : ∀ n : ℕ, KanLLP (c.app (op ⦋n⦌))) (hm : ∀ n : ℕ, Mono (c.app (op ⦋n⦌))) :
    KanLLP.TransfiniteCompositionOfShape ℕ (relativeFiltration c 0).ι where
  F := (filtrationHom c).monotone.functor ⋙ Subcomplex.toSSetFunctor
  isoBot := Iso.refl _
  incl := { app n := Subcomplex.ι _ }
  isColimit :=
    IsColimit.ofIsoColimit (isColimitOfPreserves (Subcomplex.toSSetFunctor)
      ((CompleteLattice.colimitCocone ((filtrationHom c).monotone.functor)).isColimit))
        (Cocone.ext (Subcomplex.eqToIso (iSup_filtration c) ≪≫ Subcomplex.topIso (diagonal X)) )
  map_mem n hn := KanLLP.of_isPushout (isPushout_cell c n) (kanLLP_unionProd (boundary n) (kanLLP_latching c h hm n))

theorem kanLLP_diagonal (h : ∀ n : ℕ, KanLLP (c.app (op ⦋n⦌)))
    (hm : ∀ n : ℕ, Mono (c.app (op ⦋n⦌))) :
    KanLLP (map c) := by
 have k := KanLLP.transfiniteCompositionsOfShape_le ℕ (relativeFiltration c 0).ι ⟨tower c h hm⟩
 have hc : Mono (map c) := by
   rw [NatTrans.mono_iff_mono_app]; rintro ⟨⟨n⟩⟩
   have := hm n; exact inferInstanceAs (Mono ((c.app (op ⦋n⦌)).app (op ⦋n⦌)))
 have e0 : filtration X 0 = ⊥ := by
   have : filtration X 0 ≤ ⊥ := by rintro i _ ⟨n,h,-⟩; omega
   exact bot_unique this
 rw [relativeFiltration, e0, sup_bot_eq] at k
 exact KanLLP.comp_mem _ _ (KanLLP.of_isIso (Subcomplex.toRange (map c))) k

end RelativeDiagonal

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialObject Opposite Limits HomotopicalAlgebra MonoidalClosed
noncomputable section
universe u

open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
variable {A B C X Y Z : SSet.{u}}
namespace MappingCylinder
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
abbrev attachEnd {X : SSet.{u}} : X ⟶ X ⊗ Δ[1] := ι₁

abbrev obj (p : A ⟶ B) : SSet := pushout p attachEnd

abbrev targetInclusion (p : A ⟶ B) : B ⟶ obj p := pushout.inl p attachEnd

abbrev cylinderInclusion (p : A ⟶ B) : A ⊗ Δ[1] ⟶ obj p := pushout.inr p attachEnd

abbrev sourceInclusion (p : A ⟶ B) : A ⟶ obj p := ι₀ ≫ cylinderInclusion p

abbrev retraction (p : A ⟶ B) : obj p ⟶ B := pushout.desc (𝟙 _) (fst _ _ ≫ p) (by simp [attachEnd])

@[simp] lemma target_retraction (p : A ⟶ B) : targetInclusion p ≫ retraction p = 𝟙 _ := by
  simp [targetInclusion, retraction]

@[simp] lemma source_retraction (p : A ⟶ B) : sourceInclusion p ≫ retraction p = p := by
  simp [sourceInclusion]

instance (p : A ⟶ B) : Mono (targetInclusion p) := mono_of_mono_fac (target_retraction p)

section
variable {X T L N : SimplicialObject SSet.{u}} (c : X ⟶ T)

def levelwise : SimplicialObject SSet.{u} where
 obj m := obj (c.app m)
 map {m m'} θ := pushout.map _ _ _ _ (T.map θ) (X.map θ ▷ Δ[1]) (X.map θ) (c.naturality θ).symm (ι₁_comp _)
 map_id m := by simp
 map_comp f g := by rw [pushout.map_comp _ _ _ _ _ _]; simp

def target : T ⟶ levelwise c where
 app m := targetInclusion (c.app m)
 naturality _ _ _ := Eq.symm (by simp [targetInclusion, levelwise])

def source : X ⟶ levelwise c where
 app m := sourceInclusion (c.app m)
 naturality _ _ _ := by simp [sourceInclusion,levelwise,cylinderInclusion, ←ι₀_comp_assoc]

def proj : levelwise c ⟶ T where
 app m := retraction (c.app m)
 naturality _ _ _ := by apply pushout.hom_ext <;> simp [levelwise,retraction]

lemma source_proj : source c ≫ proj c = c := by ext1 x; apply source_retraction

end

abbrev I := (Δ[1] : SSet.{u})

private def maxTime {n : SimplexCategoryᵒᵖ} (u v : I.{u}.obj n) : I.{u}.obj n :=
    stdSimplex.objMk ((stdSimplex.asOrderHom u) ⊔ stdSimplex.asOrderHom v)

private def contraction (A : SSet.{u}) : (A ⊗ I) ⊗ I ⟶ A ⊗ I where
 app _n := ↾fun ⟨⟨x, t⟩, s⟩ => (x, maxTime t s)
 naturality _ _ _ := rfl

private lemma contraction_zero (A : SSet.{u}) : ι₀ ≫ contraction A = 𝟙 _ := by
 apply NatTrans.ext; funext m; rcases m with ⟨⟨m⟩⟩; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
 refine Prod.ext rfl ?_
 apply stdSimplex.ext
 intro j
 change t j ⊔ 0 = t j
 exact sup_bot_eq (t j)

private lemma contraction_one (A : SSet.{u}) : ι₁ ≫ contraction A = fst _ _ ≫ ι₁ := by
 apply NatTrans.ext; funext m; rcases m with ⟨⟨m⟩⟩; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
 refine Prod.ext rfl (stdSimplex.ext _ _ fun j => ?_)
 change t j ⊔ 1 = 1
 exact sup_top_eq (t j)

private lemma contraction_attachEnd (A : SSet.{u}) :
    attachEnd ▷ I ≫ contraction A = fst _ _ ≫ ι₁ := by
 apply NatTrans.ext; funext m; rcases m with ⟨⟨m⟩⟩; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
 refine Prod.ext rfl (stdSimplex.ext _ _ fun j => ?_)
 change 1 ⊔ t j = 1
 exact top_sup_eq (t j)

private lemma pushout_condition (p : X ⟶ Y) :
    p ≫ targetInclusion p = attachEnd ≫ cylinderInclusion p :=
  pushout.condition

lemma exists_deformation_retract (p : X ⟶ Y) :
    ∃ η : obj p ⊗ I ⟶ obj p, ι₀ ≫ η = 𝟙 _ ∧ ι₁ ≫ η = retraction p ≫ targetInclusion p := by
 let Q : IsPushout (p ▷ I) (attachEnd ▷ I) (targetInclusion p ▷ I) (cylinderInclusion p ▷ I) :=
    ((tensorRight I).map_isPushout (IsPushout.of_hasPushout _ _))
 have e :
     p ▷ I ≫ fst _ _ ≫ targetInclusion p = attachEnd ▷ I ≫ contraction X ≫ cylinderInclusion p := by
    have d : p ▷ I ≫ fst _ _ ≫ targetInclusion p = fst _ _ ≫ p ≫ targetInclusion p := rfl
    rw [d, pushout_condition, ←Category.assoc _ (contraction X), contraction_attachEnd]; rfl
 let β := Q.desc (fst _ _ ≫ targetInclusion p) (contraction X ≫ cylinderInclusion p) e
 have H : targetInclusion p ▷ I ≫ β = fst _ _ ≫ targetInclusion p := Q.inl_desc ..
 have T : cylinderInclusion p ▷ I ≫ β = contraction X ≫ cylinderInclusion p := Q.inr_desc ..
 refine ⟨β, pushout.hom_ext ?_ ?_, pushout.hom_ext ?_ ?_⟩
 · change targetInclusion p ≫ ι₀ ≫ β = _
   rw [←Category.assoc, ←ι₀_comp, Category.assoc, H]; rfl
 · change cylinderInclusion p ≫ ι₀ ≫ β = _
   rw [←Category.assoc, ←ι₀_comp, Category.assoc, T, ←Category.assoc, contraction_zero]; rfl
 · change targetInclusion p ≫ ι₁ ≫ β = targetInclusion p ≫ retraction p ≫ targetInclusion p
   rw [←Category.assoc _ (retraction p), target_retraction, ←Category.assoc, ←ι₁_comp,
       Category.assoc, H]
   rfl
 · change cylinderInclusion p ≫ ι₁ ≫ β = cylinderInclusion p ≫ retraction p ≫ targetInclusion p
   rw [←Category.assoc, ←ι₁_comp, Category.assoc, T, ←Category.assoc, contraction_one]
   simp [← pushout_condition]

variable {X Y : SimplicialObject SSet.{u}} (c : X ⟶ Y)

lemma diagonal_source_proj :
    RelativeDiagonal.map (source c) ≫ RelativeDiagonal.map (proj c) = RelativeDiagonal.map c := by
 apply NatTrans.ext; funext m
 exact (congr_app (congr_app (source_proj c) m) m)

end MappingCylinder

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialObject Opposite Limits HomotopicalAlgebra
noncomputable section
universe u

open KanTest
open Lifting Lifting.MappingCylinder
variable {A B C : SSet.{u}} (f : A⟶B)

lemma mono_sourceInclusion : Mono (sourceInclusion f) := by
 rw [NatTrans.mono_iff_mono_app]; rintro ⟨⟨m⟩⟩
 rw [mono_iff_injective]
 let P :=
   (evaluation _ _).obj (Opposite.op ⦋m⦌) |>.map_isPushout (IsPushout.of_hasPushout f attachEnd)
 let X := Option (A _⦋m⦌)
 classical
 let g₁ : B _⦋m⦌ → X := fun _ => none
 let g₂ : (A⊗Δ[1]) _⦋m⦌ → X := fun x => if (x.2 : Δ[1] _⦋m⦌) 0 = 0 then some x.1 else none
 have e : (f.app _) ≫ ↾g₁ = attachEnd.app _ ≫ ↾g₂ := by
   apply ConcreteCategory.ext_apply; intro x; change none = if ((ι₁.app _ x).2 : Δ[1] _⦋m⦌) 0 = 0 then some x else none; simp
 let g := P.desc (↾g₁) (↾g₂) e
 have t (x) : g ((sourceInclusion f).app (Opposite.op ⦋m⦌) x) = some x := by
   have t := ConcreteCategory.congr_hom (P.inr_desc (↾g₁) (↾g₂) e) ((ι₀.app _ x))
   have u : g₂ ((ι₀.app _ x))=some x:= by change (if ((ι₀.app _ x).2 : Δ[1] _⦋m⦌) 0=0 then some x else none)= _; simp
   exact t.trans u
 intro x y h; exact Option.some.inj ((t x).symm.trans ((congrArg g h).trans (t y)))

private theorem weakEquiv_targetInclusion : IsWeakEquiv (targetInclusion f) := by
 obtain ⟨H, x, y⟩ := exists_deformation_retract f
 refine weakEquiv_of_kanLLP (kanLLP_of_mono_homotopyEquiv ?_)
 refine ⟨retraction f, ?_, ?_⟩
 · exact congrArg (Quot.mk _) (target_retraction f)
 apply Eq.symm
 apply Quot.sound
 refine ⟨RelativeMorphism.Homotopy.mk H x y ?_⟩
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨z, h⟩, i⟩; cases h

lemma weakEquiv_id (A : SSet) : IsWeakEquiv (𝟙 A) := by
 intro Z _
 suffices h: precompose (𝟙 A) (Z:=Z)=id by rw [h]; exact Function.bijective_id
 funext x; induction x using Quot.inductionOn with | _ x=> exact congrArg (Quot.mk _) (Category.id_comp x)

lemma weakEquiv_sourceInclusion (h : IsWeakEquiv f) : IsWeakEquiv (sourceInclusion f) :=
 IsWeakEquiv.of_after (IsWeakEquiv.of_before (weakEquiv_targetInclusion f) (by rw [target_retraction]; exact weakEquiv_id _)) (by rw [source_retraction]; exact h)

lemma weakEquiv_diagonal {X Y : SimplicialObject SSet.{u}} (p : X ⟶ Y)
    (w : ∀ n : ℕ, IsWeakEquiv (p.app (Opposite.op ⦋n⦌))) :
    IsWeakEquiv (RelativeDiagonal.map p) := by
 have u : IsWeakEquiv (RelativeDiagonal.map (target p)) :=
    weakEquiv_of_kanLLP (RelativeDiagonal.kanLLP_diagonal _ (fun n => kanLLP_of_weakEquiv (i := targetInclusion (p.app (Opposite.op ⦋n⦌))) (weakEquiv_targetInclusion _)) (fun n => inferInstanceAs (Mono (targetInclusion _))))
 have v : IsWeakEquiv (RelativeDiagonal.map (source p)) :=
    weakEquiv_of_kanLLP (RelativeDiagonal.kanLLP_diagonal _
                 (fun n => by let := mono_sourceInclusion (p.app (Opposite.op ⦋n⦌)); exact kanLLP_of_weakEquiv (i := sourceInclusion (p.app (Opposite.op ⦋n⦌))) (weakEquiv_sourceInclusion _ (w n)))
                 (fun n => mono_sourceInclusion _))
 have g : RelativeDiagonal.map (target p) ≫ RelativeDiagonal.map (proj p) = 𝟙 _ := by
    apply NatTrans.ext; funext m; exact congr_app (target_retraction (p.app m)) m
 rw [← diagonal_source_proj p]; exact IsWeakEquiv.comp v (IsWeakEquiv.of_before u (by rw [g]; exact weakEquiv_id _))

end

end OAI.AlgebraicTopology.SimplicialSet
