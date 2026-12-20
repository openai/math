module
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Axes

/-!
# Determinant-sized detecting sets

Given positive definite diagonally dominant B, consider a
two-variable tuple. If on each primitive line vanishing
propagates at q_B sites, detect the tuple by det B sites.
The proof uses axes and one of the two signed diagonals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open C11EC
open scoped Classical

lemma pair_form (z : Tor2) : ![z 0,z 1] = z := by
  funext i; fin_cases i <;> rfl

def boxSites (X Y : Finset Γ) : Finset Tor2 :=
  (X ×ˢ Y).image (fun p => ![p.1,p.2])

lemma mem_boxSites {X Y : Finset Γ} {z} :
    z ∈ boxSites X Y ↔ z 0 ∈ X ∧ z 1 ∈ Y := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mp hp
  · intro h
    exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr h, pair_form z⟩

lemma pair_box {X Y : Finset Γ} {x y} (hx : x ∈ X) (hy : y ∈ Y) :
    ![x,y] ∈ boxSites X Y :=
  mem_boxSites.mpr ⟨hx,hy⟩

lemma card_boxSites (X Y : Finset Γ) :
    (boxSites X Y).card = X.card * Y.card := by
  rw [boxSites, Finset.card_image_of_injective, Finset.card_product]
  exact fun p q h => Prod.ext (congrFun h 0) (congrFun h 1)

structure Dom (B : BMat) : Prop where
  symm : B.IsSymm
  lt (i) : |B 0 1| < B i i

lemma Dom.pos {B : BMat} (h : Dom B) : BinPos B :=
  .of_diag_dom h.symm (h.lt 0) (h.lt 1)

def Spreads (B : BMat) (van : Tor2 → Prop) : Prop :=
  ∀ a w, IsCoprime (w 0) (w 1) → ∀ S : Finset Γ, qval B w ≤ S.card →
    (∀ x ∈ S, van (pathT a w x)) →
      ∀ x, van (pathT a w x)

namespace Spreads
variable {B : BMat} {van : Tor2 → Prop} (h : Spreads B van)
include h

lemma hor {y} (X : Finset Γ) (hX : B 0 0 ≤ X.card) :
    (∀ x ∈ X, van ![x,y]) → ∀ x, van ![x,y] := by
  simpa only [XY.hor] using
    h (anchor 0 y) (dir 0) (dir_prim _) X ((qval_single _ _).trans_le hX)

lemma vert {x} (Y : Finset Γ) (hY : B 1 1 ≤ Y.card) :
    (∀ y ∈ Y, van ![x,y]) → ∀ y, van ![x,y] := by
  simpa only [XY.vert] using
    h (anchor 1 x) (dir 1) (dir_prim _) Y ((qval_single _ _).trans_le hY)

lemma box (X Y : Finset Γ) (hX : B 0 0 ≤ X.card) (hY : B 1 1 ≤ Y.card)
    (hv : ∀ z ∈ boxSites X Y, van z) (z) : van z := by
  rw [← pair_form z]
  exact h.vert Y hY (fun y hy => h.hor X hX (fun x hx => hv _ (pair_box hx hy)) _) _

end Spreads

private lemma many (n : ℤ) (hn : 0 ≤ n) (Y : Finset Γ) :
    ∃ X : Finset Γ, X.card = n ∧ Disjoint X Y := by
  obtain ⟨Z,i,c⟩ := Infinite.exists_superset_card_eq Y (Y.card + n.toNat)
    (Nat.le_add_right ..)
  refine ⟨Z \ Y, ?_, Finset.sdiff_disjoint⟩
  rw [Finset.card_sdiff_of_subset i, c]
  omega

private lemma by_diagonal {B : BMat} {van : Tor2 → Prop} (h : Spreads B van)
    {X Y : Finset Γ}
    (hX : ∀ x ∈ X, ∀ y, van ![x,y])
    (hY : ∀ y ∈ Y, ∀ x, van ![x,y])
    (s : ℤ) (hs : s * s = 1)
    (hq : qval B ![1,s] ≤ (X.card : ℤ) + Y.card)
    (z : Tor2) : van z := by
  let bad := (boxSites X Y).image fun t => t 1 - s • t 0
  obtain ⟨C,hC,hgood⟩ := many _ (le_max_left 0 (B 1 1)) bad
  let line (c x : Γ) := c + s • x
  suffices spread : ∀ c ∈ C, ∀ x, van ![x,line c x] by
    rw [← pair_form z]
    refine h.vert (C.image (fun c => line c (z 0))) ?_ ?_ _
    · rw [Finset.card_image_of_injective _ (fun _ _ => add_right_cancel), hC]
      exact le_max_right ..
    · intro y hy
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
      exact spread c hc _
  intro c hc
  have path (x) : pathT ![0,c] ![1,s] x = ![x,line c x] := by
    funext i; fin_cases i <;> simp [pathT, line]
  simp_rw [← path]
  let f (y) := s • (y - c)
  have lf : Function.LeftInverse (line c) f := by
    intro y
    simp [line, f, smul_smul, hs]
  have disj : Disjoint X (Y.image f) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y,hY',rfl⟩ := Finset.mem_image.mp hy
    refine Finset.disjoint_left.mp hgood hc
      (Finset.mem_image.mpr ⟨_,pair_box hx hY',?_⟩)
    exact sub_eq_iff_eq_add.mpr (lf y).symm
  refine h _ _ ⟨1,0,by simp⟩ (X ∪ Y.image f) ?_ ?_
  · rw [Finset.card_union_of_disjoint disj,
      Finset.card_image_of_injective _ lf.injective, Nat.cast_add]
    exact hq
  · intro x hx
    rw [path]
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hX x hx _
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [lf y]
      exact hY y hy _

lemma sites {B : BMat} (hB : Dom B) :
    ∃ S : Finset Tor2, S.card = B.det ∧
      ∀ van, Spreads B van → (∀ z ∈ S, van z) → ∀ z, van z := by
  obtain ⟨X,hX,_⟩ := many _ (sub_nonneg.mpr (hB.lt 0).le) ∅
  obtain ⟨Y,hY,_⟩ := many _ (sub_nonneg.mpr (hB.lt 1).le) ∅
  obtain ⟨U,hU,hd⟩ := many _ (abs_nonneg (B 0 1)) X
  obtain ⟨V,hV,_⟩ := many _ ((abs_nonneg _).trans (hB.lt 1).le) ∅
  refine ⟨boxSites X V ∪ boxSites U Y, ?_, ?_⟩
  · have disj : Disjoint (boxSites X V) (boxSites U Y) :=
      Finset.disjoint_left.mpr fun _ hx hu => Finset.disjoint_left.mp hd
        (mem_boxSites.mp hu).1 (mem_boxSites.mp hx).1
    rw [Finset.card_union_of_disjoint disj, card_boxSites, card_boxSites]
    push_cast
    rw [hX,hY,hU,hV, Matrix.det_fin_two, hB.symm.apply 0 1, ← sq, ← sq_abs]
    ring
  · intro van h hv
    have vX : ∀ x ∈ X, ∀ y, van ![x,y] :=
      fun x hx => h.vert V hV.ge fun y hy =>
        hv _ (Finset.mem_union_left _ (pair_box hx hy))
    have vY : ∀ y ∈ Y, ∀ x, van ![x,y] := by
      intro y hy
      refine h.hor (U ∪ X) ?_ ?_
      · rw [Finset.card_union_of_disjoint hd]
        omega
      · intro x hx
        rcases Finset.mem_union.mp hx with hx|hx
        · exact hv _ (Finset.mem_union_right _ (pair_box hx hy))
        · exact vX x hx y
    rcases le_total (B 0 1) 0 with e|e
    · refine by_diagonal h vX vY 1 (by decide) ?_
      rw [qval_fin_two hB.symm, hX, hY, abs_of_nonpos e]
      simp
      omega
    · refine by_diagonal h vX vY (-1) (by decide) ?_
      rw [qval_fin_two hB.symm, hX, hY, abs_of_nonneg e]
      simp
      omega

end OAI.NumberTheory.BSD.RADCOM.C11.XY
