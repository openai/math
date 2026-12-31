module

public import OAI.NumberTheory.Langlands.AG.Higher.Badge
public import OAI.NumberTheory.Langlands.AG.EulerOn
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Higher.Caliber
import OAI.NumberTheory.Langlands.AG.LineCut
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.Space.External

/-!
# Splitting a bead

Geometric witness that placing a cycle at a bead (rational interior
point of simplex) passes to homology. For a boundary coming from
a chain over Δ¹, push that chain along an inclusion splitting the
first coordinate of the bead in two; the first two facets induce
the original boundary. The Euler cut formula for a face handles
multiplicities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {t : ℕ}

namespace Dot
variable (q : Dot k t) {A : CommAlgCat.{0} k}
open simplex

def phase : k := q.x.val 0

lemma phase_ne : q.phase ≠ 0 := q.center 0

private lemma total (x : simplex k 2 A) : x.val 0 + x.val 1 = 1 := by
  simpa [Fin.sum_univ_succ] using x.prop

set_option backward.isDefEq.respectTransparency.types false in
/-- Split the leading coordinate of an interior point in two. -/
def fold : simplex k 2 ⟶ simplex k (t+2) where
  app {A} x := ⟨Fin.cons (algebraMap k A q.phase * x.val 0)
    (Fin.cons (algebraMap k A q.phase * x.val 1)
      (fun j => algebraMap k A (q.x.val j.succ))), by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [← add_assoc, ← mul_add,total,mul_one,← map_sum,← map_add]
    have : q.phase + ∑ j : Fin t, (q.x.val j.succ : k) = 1 := by
      exact (Fin.sum_univ_succ q.x.val).symm.trans q.x.prop
    rw [this, map_one]⟩
  naturality f x := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases <;> simp

abbrev twin (t : ℕ) (i : Fin 2) : Fin (t+2) := i.castLE (by omega)

lemma fold_twin (x : simplex k 2 A) (i : Fin 2) :
    (q.fold.app x).val (twin t i) = algebraMap k A q.phase * x.val i := by
  fin_cases i <;> rfl

private lemma fold_higher (x : simplex k 2 A) (j : Fin t) :
    (q.fold.app x).val j.succ.succ = algebraMap k A (q.x.val j.succ) := by simp [fold]

set_option backward.isDefEq.respectTransparency.types false in
private def onto : simplex k (t+2) ⟶ simplex k 2 where
  app {A} x :=
    let u := algebraMap k A (q.phase⁻¹) * x.val 0
    ⟨Fin.cons u (fun _ => 1-u), by simp [Fin.sum_univ_succ]⟩
  naturality f x := by
    ext i
    cases i using Fin.cases <;> simp

private lemma two_ext {x y : simplex k 2 A} (h : x.val 0 = y.val 0) : x = y := by
  have g : x.val 1 = y.val 1 := add_left_cancel (a:=x.val 0)
    (by rw [total,h,total])
  ext i
  fin_cases i; exact h; exact g

private lemma fold_onto : q.fold ≫ q.onto = 𝟙 _ := by
  refine Space.hom_ext fun A x => two_ext ?_
  change algebraMap k A (q.phase⁻¹) * ((q.fold.app x).val (twin t 0)) = x.val 0
  rw [fold_twin,← mul_assoc,← map_mul,inv_mul_cancel₀ q.phase_ne,map_one,one_mul]

private lemma fold_facet (i : Fin 2) (x : simplex k 1 A) :
    q.fold.app ((facet i).app x) =
    (facet (twin t i)).app ((baseConst _ q.x).app x) := by
  ext a
  cases a using Fin.succAboveCases (twin t i)
  · rw [zero_facet, fold_twin, zero_facet,mul_zero]
  · rename_i j
    rw [arrow_in Fin.succAbove_right_injective]
    change _ = algebraMap k A (q.x.val j)
    cases j using Fin.cases with
    | zero =>
      let b := i.succAbove 0
      have : (twin t i).succAbove 0 = twin t b := by fin_cases i <;> rfl
      rw [this, fold_twin, arrow_in Fin.succAbove_right_injective,
        show x.val 0 = 1 by simpa using x.prop, mul_one]; rfl
    | succ j =>
      have : (twin t i).succAbove j.succ = j.succ.succ := by
        fin_cases i
        · exact Fin.zero_succAbove _
        · change (0 : Fin (t+1)).succ.succAbove j.succ = _
          rw [Fin.succ_succAbove_succ,Fin.zero_succAbove]
      rw [this, fold_higher]

private lemma fold_pb (i : Fin 2) :
    IsPullback (baseConst _ q.x) (facet i) (facet (twin t i)) q.fold := by
  apply isPullback_of_app (Space.hom_ext fun _ x => (fold_facet q i x).symm)
  · exact fun _ _ _ _ eq => arrow_inj Fin.succAbove_right_injective eq
  · intro A x y e
    have nz : IsUnit (algebraMap k A q.phase) := q.phase_ne.isUnit.map _
    obtain ⟨y,rfl⟩ := relift_facet i (y:=y) (nz.mul_right_inj.mp
      (by rw [← fold_twin,← e,zero_facet,mul_zero]))
    exact ⟨y, arrow_inj Fin.succAbove_right_injective ((fold_facet q i y).symm.trans e.symm), rfl⟩

def spread (X : Space k) : pad X 2 ⟶ pad X (t+2) := prod.map (𝟙 _) q.fold

lemma spread_pb (X : Space k) (i : Fin 2) :
    IsPullback (button X q) (rush X i.succAbove)
      (rush X (twin t i).succAbove) (q.spread X) :=
  prod.map_pb (.id_vert _) (fold_pb q i)

end Dot

open scoped RatTopology
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] {X : Space k} [Good X] {i : ℤ}
open Cy CycleAPI

/-- Verify admissibility by the facet restrictions. -/
lemma chain_facets {n} {z : block X (n+1)}
    (g : z ∈ graded _ (i+n))
    (h : ∀ j : Fin (n+1), Clean i (ptMap (rush X j.succAbove) ⁻¹' carrier z)) :
    z ∈ chain X i (n+1) := by
  refine chain_small (by rwa [show i + ↑(n+1) - 1 = i+n by omega])
    (fun m _ hm e he => ?_)
  obtain ⟨j,hj⟩ : ∃ j, j ∉ Set.range e := by
    by_contra! all
    exact hm.not_ge (by simpa using Fintype.card_le_of_surjective e all)
  choose a ha using fun b => Fin.exists_succAbove_eq (show e b ≠ j from fun r => hj ⟨b,r⟩)
  rw [← show j.succAbove ∘ a = e from funext ha, ← rush_comp,ptMap_comp',Set.preimage_comp]
  exact (h j).any a

namespace Dot

open Langlands

variable (q : Dot k t)

lemma spread_proper (X : Space k) [Good X] : BProper (q.spread X) := by
  let u := prod.map (𝟙 X) q.onto
  apply BProper.of_comp (g := u) _ (.of_good _)
  rw [show q.spread X ≫ u = prod.map (𝟙 X) (q.fold ≫ q.onto) from rfl, fold_onto]
  exact BProper.id (pad X 2)

lemma spread_void (w : Set (pad X 2).Pt) (j : Fin t) :
    ptMap (rush X j.succ.succ.succAbove) ⁻¹' (ptMap (q.spread X) '' w) ⊆ ∅ := by
  apply Set.Subset.trans (Set.preimage_mono (Set.image_mono (Set.subset_univ w)))
  open _root_.Topology in
  apply of_tr_sub ((PlotAPI.image _ (.univ)).pre_noeth (continuous_ptMap _)) .empty
  rw [tr_pre,tr_image _ (.univ)]
  rintro x ⟨y,-,e⟩
  apply (q.center j.succ _).elim
  change algebraMap k (CommAlgCat.of k k) (q.x.val j.succ) = 0
  rw [← fold_higher q y.2]
  change ((q.spread X).app y).2.val _ = 0
  rw [e]; exact simplex.zero_facet _ _

private lemma button_clean {w : Set (pad X 1).Pt}
    (h : w ⊆ dimLE _ (i+t)) : Clean i (ptMap (button X q) '' w) := by
  intro m e he
  by_cases hs : Function.Surjective e
  · have hm : m = t+1 := by simpa using Fintype.card_congr (Equiv.ofBijective e ⟨he,hs⟩)
    rw [show i+m-1 = i+t - -↑(m-(t+1) : ℕ) by omega]
    apply (rush_smooth hs).flat.dimLE_pre
    rintro _ ⟨x,hx,rfl⟩
    exact (ptMap_le _ _).trans (h hx)
  · apply Set.Subset.trans (Set.preimage_mono (Set.image_mono (Set.subset_univ w)))
    apply Set.Subset.trans _ (Set.empty_subset _)
    apply of_tr_sub ((PlotAPI.image _ (.univ)).pre_noeth (continuous_ptMap _)) .empty
    rw [tr_pre,tr_image _ (.univ)]
    rintro x ⟨y,-,eq⟩
    obtain ⟨j,hj⟩ : ∃ j, j ∉ Set.range e := not_forall.mp hs
    exact (q.center j (by rw [← button_snd q y,eq]; exact simplex.arrow_out x.2 hj)).elim

lemma spread_chain {w : block X 2} (h : w ∈ chain X (i+t) 2) :
    Cy.push (q.spread X) w ∈ chain X i (t+2) := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  apply chain_facets
  · rw [show i + ↑(t+1) = i+t+↑(2:ℕ)-1 by omega]
    exact push_graded (spread_proper q X) g
  let S := ptMap (q.spread X) '' carrier w
  have twin' (a : Fin 2) : Clean i (ptMap (rush X (twin t a).succAbove) ⁻¹' S) := by
    dsimp only [S]
    rw [← (spread_pb q X a).pt_image_preimage]
    exact button_clean q (by simpa using c a.succAbove Fin.succAbove_right_injective)
  intro j
  refine Clean.sub (s:=ptMap (rush X j.succAbove) ⁻¹' S) ?_
    (Set.preimage_mono (carrier_push (spread_proper q X) w))
  cases j using Fin.cases with
  | zero => exact twin' 0
  | succ j =>
    cases j using Fin.cases with
    | zero => exact twin' 1
    | succ j => exact fun _ _ _ _ hx => (spread_void q (carrier w) j hx).elim

section
omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X]

private def tint (u : k) : QC.unit X ⟶ QC.unit X :=
  QC.Hom.mk' (fun {A} _ => LinearMap.lsmul A A (algebraMap k A u)) <| by
    intro A B _ _ φ _ x
    change algebraMap k B u * φ x = φ (algebraMap k A u * x)
    simp

private lemma tint_cancel (u v : k) (e : v*u=1) :
    tint u ≫ tint v = 𝟙 (QC.unit X) := by
  ext A x w
  change algebraMap k A v * (algebraMap k A u * w) = w
  rw [← mul_assoc,← map_mul,e,map_one,one_mul]

private def tone : QC.unit X ≅ QC.unit X :=
  ⟨tint q.phase, tint (q.phase⁻¹), tint_cancel _ _ (inv_mul_cancel₀ q.phase_ne),
    tint_cancel _ _ (mul_inv_cancel₀ q.phase_ne)⟩

private lemma hue (a : Fin 2) :
    (coord X (twin t a)).pull (q.spread X) = (coord X a).map q.tone.hom :=
  QC.Sec.ext fun _ x => q.fold_twin x.2 a

end

variable [EulerOnAPI k] {w : block X 2}

private lemma twin_euler (a : Fin 2) (h : w ∈ chain X (i+t) 2) :
    eCut (coord X (twin t a)) (Cy.push (q.spread X) w) =
      Cy.push (q.spread X) (eCut (coord X a) w) := by
  have hr (Y : Space k) : (QC.unit Y).HasRank 1 := fun _ _ => HasRank.self _
  obtain ⟨g,c⟩ := mem_chain.mp h
  have l : carrier w ∩ (coord X a).zeroSet ⊆ dimLE _ (i+t+↑(2:ℕ)-1-↑(1:ℕ)) := by
    rw [slot_pts]
    rintro _ ⟨hy,x,rfl⟩
    exact (ptMap_le _ _).trans ((show iDim x ≤ i+t+↑(1:ℕ)-1 from c.any a.succAbove hy).trans (by omega))
  rw [eCut_push (spread_proper q X) (hr _) _ g]
  · congr 1
    rw [hue]
    exact eCut_iso q.tone (hr _) (hr _) _ g l
  · rw [hue]
    change carrier w ∩ ((coord X a).map q.tone.hom).zeroSet ⊆ _
    rwa [QC.Sec.zeroSet_iso]

lemma spread_twin (a : Fin 2) (h : w ∈ chain X (i+t) 2) :
    page X (twin t a).succAbove (Cy.push (q.spread X) w) =
      sew X q (page X a.succAbove w) := by
  apply push_injective (proper_rush X (twin t a))
  · have := ClosedImm.mono (Shapes.rush_closed X
      (Fin.succAbove_right_injective (p:=twin t a)))
    exact injective_ptMap _
  · rw [← page_euler (by omega) _ (spread_chain q h),twin_euler q a h,
      page_euler (by decide) _ h,sew,
      ← Cy.push_comp (proper_rush X _) (spread_proper q X),
      ← (spread_pb q X a).w, Cy.push_comp (button_proper X q) (proper_rush X _)]

lemma spread_edge (h : w ∈ chain X (i+t) 2) :
    edge X (Cy.push (q.spread X) w) = sew X q (edge X w) := by
  have zero (j : Fin t) : page X j.succ.succ.succAbove (Cy.push (q.spread X) w) = 0 := by
    ext x
    by_contra ne
    have hx := supported_carrier _ (Finsupp.mem_support_iff.mpr ne)
    exact spread_void q (carrier w) j (carrier_push (spread_proper q X) w (draw_carrier _ _ _ hx))
  simp only [edge_alt,alt,Fin.sum_univ_succ,zero,smul_zero,Finset.sum_const_zero,add_zero]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, map_add, map_smul]
  congr 2
  · exact spread_twin q 0 h
  · exact spread_twin q 1 h

end Dot

theorem Seal.proved [EulerOnAPI k] : Seal k where
  thread q _ hz := by
    obtain ⟨w,h,rfl⟩ := Tape.mem_b.mp hz
    exact Tape.mem_b.mpr ⟨_,Dot.spread_chain q h,Dot.spread_edge q h⟩
