module

public import OAI.NumberTheory.Langlands.AG.Gr.Arena
public import OAI.NumberTheory.Langlands.AG.Gr.Rep
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic

import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import Mathlib.Algebra.MvPolynomial.Funext

/-! # The Stiefel open in a list of copies of a representation -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}
    {G H : Space k} [Gr G] [Gr H] {X Y Z : Space k}


variable {ι : Type}

@[expose] def table (X : Space k) (ι : Type) [Finite ι] : QC X where
  obj {A} _ := ModuleCat.of A (ι → A)
  map φ _ v := φ ∘ v
  map_add' _ _ _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ _ _ := funext fun _ => map_mul _ _ _
  map_id _ _ := rfl
  map_map _ _ _ _ _ := rfl
  isBC' φ h := IsBC.piMap (fun _ : ι => (QC.unit X).isBC φ h)

lemma table_rank (X : Space k) (ι : Type) [Finite ι] :
    (table X ι).HasRank (Nat.card ι) := fun _ _ => HasRank.pi ..

@[expose] def cards (k : Type) [Field k] (ι : Type) (n : ℕ) : Space k where
  obj A := Fin n → ι → A
  map φ x j := φ ∘ x j
  map_id _ := rfl
  map_comp _ _ _ := rfl


variable {n : ℕ}
open QC

section
variable (k ι n) [Finite ι]

private def col (j : Fin n) : (table (cards k ι n) ι).Sec where
  eval x := x j
  naturality φ h := by subst_vars;rfl

def deck : Subsp (cards k ι n) :=
  (cards ..).onSet (surjLocus (freeLift (col k ι n)))

lemma deck_open : OpenImm (deck k ι n).ι :=
  openImm_onSet ((table_rank ..).isBundle.isFinite.isOpen_surjLocus _)

end

lemma deck_mem [Finite ι] (x : cards k ι n A) :
    (deck k ι n).mem x ↔ Submodule.span A (Set.range x) = ⊤ := by
  unfold deck
  have h := (table_rank ..).isBundle.isFinite.surj_iff (freeLift (col k ι n)) x
  change Function.Surjective ((freeLift (col k ι n)).appL x) ↔ _ at h
  rw [← LinearMap.range_eq_top,freeLift_range] at h
  exact h.symm

/-- The repeated action. -/
@[expose] def Rep.cardsAc (r : Rep G ι) (n : ℕ) : Ac G (cards k ι n) where
  act g x j := r.act g (x j)
  one_act _ := funext fun _ => r.one _
  mul_act _ _ _ := funext fun _ => r.mul ..
  natural _ _ _ := funext fun _ => (r.map ..).symm


lemma Rep.deckStable (r : Rep G ι) (n : ℕ) [Finite ι] :
    (r.cardsAc n).Stable (deck k ι n) := by
  intro A g x h
  rw [deck_mem] at h ⊢
  change Submodule.span A (Set.range ((r.act g) ∘ x)) = ⊤
  erw [Set.range_comp, ← Submodule.map_span,h,Submodule.map_top,LinearMap.range_eq_top]
  exact fun v => ⟨_,r.mul_inv g v⟩

@[expose] def Rep.deckAc (r : Rep G ι) (n : ℕ) [Finite ι] :
    Ac G (deck k ι n).space := (r.cardsAc n).restrict (r.deckStable n)

lemma cards_court (k : Type) [Field k] (ι : Type) (n : ℕ) [Finite ι] : Court (cards k ι n) := by
  let A := CommAlgCat.of k k
  let e : cards k ι n ≅ AffSpace (Spec A) (Fin n × ι) := {
    hom := {
      app x := (fromBase _, Function.uncurry x)
      naturality _ _ := Prod.ext (fromBase_unique _) rfl }
    inv := {
      app x := Function.curry x.2
      naturality _ _ := rfl }
    hom_inv_id := Space.hom_ext fun _ _ => rfl
    inv_hom_id := Space.hom_ext fun _ _ => Prod.ext (fromBase_unique _) rfl }
  let t := asIso (AffSpace.ofSpec A (Fin n × ι)) ≪≫ e.symm
  refine ⟨⟨_,⟨t⟩⟩,?_,?_⟩
  · have : IsIso e.hom := e.isIso_hom
    exact ((OpenImm.of_isIso e.hom).etale.smooth.comp (AffSpace.smooth_π ..)).comp
      (OpenImm.of_isIso (ptIso k).inv).etale.smooth
  · have : IsDomain (AffSpace.Poly A (Fin n × ι)) :=
      inferInstanceAs (IsDomain (MvPolynomial _ k))
    let i := (ptSpec _).symm.trans (ptHomeo t)
    exact i.surjective.preirreducibleSpace i.continuous

namespace Pilot

variable (D : Pilot G)

private def combine (x : cards k ι n A) (w : Fin n → k) : ι → A :=
  ∑ j, algebraMap k A (w j) • x j

set_option backward.isDefEq.respectTransparency.types false in
private lemma combine_map (φ : A ⟶ B) (x : cards k ι n A) (w) :
    combine ((cards ..).map φ x) w = φ ∘ combine x w := by
  funext i
  simp only [combine, Finset.sum_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul,cards,map_sum,map_mul]
  exact Finset.sum_congr rfl (fun _ _ => congrArg₂ _ (φ.hom.commutes _).symm rfl)

set_option backward.isDefEq.respectTransparency.types false in
private lemma combine_act (g : G A) (x : cards k D.ι n A) (w) :
    combine ((D.rep.cardsAc n).act g x) w = D.rep.act g (combine x w) := by
  simp [combine,Rep.cardsAc]

/-- Semi-invariant controls on n copies tested on all combinations. -/
def controls (n : ℕ) : Controls (D.rep.cardsAc n) (Fin n → k) where
  test w x := D.P (combine x w)
  map_test φ w x := by rw [combine_map,D.map_P]
  semi g x := ⟨(D.χ_unit g).unit,fun w => by rw [combine_act]; exact D.semi ..⟩
  gauge _ _ h := D.gauge _ h
  map_gauge φ w x h h' := by simp only [combine_map]; exact D.map_gauge ..
  equiv g i x h h' := by simp only [combine_act]; exact D.equiv ..


private lemma first_col (x : cards k D.ι n A) (j : Fin n) :
    (D.controls n).test (Pi.single j 1) x = D.P (x j) := by
  change D.P (combine x _) = _
  rw [combine,Finset.sum_eq_single j]
  · simp
  · intro b _ h; simp [h]
  · simp

lemma instant_of_col {x : cards k D.ι n A} (j : Fin n)
    (h : IsUnit (D.P (x j))) : (D.controls n).instant.mem x :=
  (D.controls n).of_unit (i := Pi.single j 1) (by rwa [first_col])


set_option backward.isDefEq.respectTransparency.types false in
open MvPolynomial in
private lemma detects [Infinite k] [IsDomain A]
    (y : (deck k D.ι n).space A) :
    ∃ w, (D.controls n).test w y.val ≠ 0 := by
  by_contra! h
  let B := AffSpace.Poly A (Fin n)
  let Y : D.ι → B := fun i => ∑ j, MvPolynomial.X j * C (y.val j i)
  let p : MvPolynomial (Fin n) A := D.P (A := B) Y
  have ev (x : Fin n → A) :
      eval x p = D.P (∑ j, x j • y.val j) := by
    let φ : B ⟶ A := CommAlgCat.ofHom ((aeval x).restrictScalars k)
    rw [← aeval_eq_eval]
    change φ (D.P Y) = _
    rw [← D.map_P φ]
    congr 1
    funext i
    change aeval x (∑ j, MvPolynomial.X j * C (y.val j i)) = _
    simp
  have van : p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k A))
      (fun _ => Set.infinite_range_of_injective (algebraMap k A).injective)
    intro x hx
    choose w hw using (fun j => hx j (Set.mem_univ _))
    rw [ev,map_zero,← show (fun j => algebraMap k A (w j)) = x from funext hw]
    exact h w
  let b := fromBase A ∘ D.base
  obtain ⟨x,e⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    ((deck_mem y.val |>.mp y.property).ge (Submodule.mem_top (x := b)))
  have good : IsUnit (D.P b) := D.map_P .. ▸ D.good.map (fromBase A).hom
  rw [← e,← ev, van, map_zero] at good
  exact good.ne_zero rfl


lemma deck_quot [Grass.API] [StadiumAPI k] [Infinite k] [Zariski G] (n : ℕ) :
    (D.rep.deckAc n).IsTorsor (D.rep.deckAc n).proj ∧ Stadium (D.rep.deckAc n).quot := by
  refine (D.controls n).certify (cards_court ..) (deck_open ..) (fun _ _ _ => rfl) ?_
  intro A x q
  let B := CommAlgCat.of k (A ⧸ q.asIdeal)
  have : IsDomain B := inferInstanceAs (IsDomain (A ⧸ q.asIdeal))
  let φ : A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k q.asIdeal)
  obtain ⟨w,h⟩ := D.detects ((deck k D.ι n).space.map φ x)
  refine ⟨w,fun e => h ?_⟩
  refine ((D.controls n).map_test φ w x.val).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr e

end OAI.NumberTheory.Langlands.AG.Gr.Pilot
