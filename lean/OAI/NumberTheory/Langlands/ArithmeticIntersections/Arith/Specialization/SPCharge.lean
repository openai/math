module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarLayer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
public import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.GridFinite
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Specializing rectangles and staircases

Supplement to the SP §4.1–2 dictionary for arithmetic metric systems.

* 'pane': cylinder of an arbitrary lattice in a scalar window, intersect
  cylinder of an arbitrary generic cut in a second factor, as in SP (4.7).
* 'rk_pane': the formula, in total units.
* Specialization of a staircase (successive prefixes of one factor
  paired with decreasing sections in the other). See SP supplement
  in Realization/24 for interpreting the finite grids.

As elsewhere the two LMS theory classes have no mathematical hypotheses,
given once and for all by their proof providers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Combinatorics.Langlands

open Place

variable {R : Arith} {v : R.Place} (s : Specialization v)
  (A B : Row R.B)

section pane

def pane (a b : ℝ) (x : v.Lat A.bdl) (Y : B.bdl.Cut) : v.Lat (A * B).bdl :=
  s.strip a b (A * B).bdl ((⊤ : A.bdl.Cut).tensor Y) ⊓ x.tensor (0 : v.Lat B.bdl)

variable [LengthComplete R.G]

private theorem cyl_ind (Y : B.bdl.Cut) :
    R.generic.mul (0 : R.generic A) (B.ofScore (.ind Y)) =
      (A * B).ofScore (.ind ((⊤ : A.bdl.Cut).tensor Y)) := by
  apply (A * B).toScore.injective
  rw [Row.toScore_mul, Row.toScore_zero, Row.toScore_ofScore, Row.toScore_ofScore]
  apply Score2.ext
  apply congrArg Score.ge
  change (Sb.pair A.bdl.gen B.bdl.gen).tensor 0 (.ind Y) = Score.ind _
  rw [IndepPair.zero_tensor, RankHom.mapScore_ind, Sb.top_tensor]
  rfl

variable [LMS.CompletionTheory.{0}] [s.Good] [LMS.JTheory.{0}]

private theorem J_cyl (x : v.Lat A.bdl) (Y : B.bdl.Cut) :
    (s.prismSystem (A * B)).J (.ind ((⊤ : A.bdl.Cut).tensor Y))
      ⟨Lat.pt (A := A * B) (x.tensor (0 : v.Lat B.bdl))⟩ =
      rk x * rk Y := by
  have mean : B.dim * rk (B.ofScore (.ind Y)) = rk Y := by
    rw [← Row.mean_toScore]
    exact Score.mean_ind Y
  have pt : A.dim * rk x.pt = rk x := by rw [Lat.rank_pt, mul_div_cancel₀ _ A.dim_ne_zero]
  rw [show Score.ind ((⊤ : A.bdl.Cut).tensor Y) =
    ((A * B).toScore (R.generic.mul 0 (B.ofScore (.ind Y)))).toScore by
      rw [cyl_ind]; rfl]
  rw [prismSystem_J, ← Lat.mul_pt, Lat.pt_zero, s.solar.laws.J_mul,
    s.solar.laws.J_zero_left, s.solar.laws.J_zero_right]
  simp only [Row.dim_mul, LMS.rk_zero, zero_add, zero_mul]
  rw [← pt, ← mean]
  ring

variable {a b : ℝ} {x z : v.Lat A.bdl}

/-- SP (4.7), measuring lengths from bottom of the window. -/
theorem rk_pane (hab : a ≤ b) (hx : x ∈ Set.Icc (v.scalarLat A.bdl a) (v.scalarLat A.bdl b))
    (Y : B.bdl.Cut) :
    rk (s.pane A B a b x Y) - (A * B).dim * a = (rk x - A.dim * a) * rk Y := by
  have cyl (c) : (v.scalarLat A.bdl c).tensor (0 : v.Lat B.bdl) =
      v.scalarLat (A * B).bdl c := by
    rw [← scalarLat_zero, Lat.scalar_tensor, add_zero]
    rfl
  have h := s.J_lat (A * B) hab (x.tensor (0 : v.Lat B.bdl))
    ((cyl a).symm.le.trans (Lat.tensor_mono hx.1 le_rfl))
    ((Lat.tensor_mono hx.2 le_rfl).trans (cyl b).le)
    ((⊤ : A.bdl.Cut).tensor Y)
  have rank_top : rk (⊤ : A.bdl.Cut) = A.dim := Sb.rk_top _
  rw [J_cyl, Sb.rk_tensor, rank_top] at h
  rw [pane]
  linarith only [h]

omit [LengthComplete R.G] [s.Good] [LMS.JTheory.{0}] in
theorem pane_inf (x z : v.Lat A.bdl) (Y : B.bdl.Cut) :
    s.pane A B a b (x ⊓ z) Y = s.pane A B a b x Y ⊓ s.pane A B a b z Y := by
  have h : (x ⊓ z).tensor (0 : v.Lat B.bdl) =
      x.tensor (0 : v.Lat B.bdl) ⊓ z.tensor (0 : v.Lat B.bdl) := by
    apply Lat.pt_injective (A := A * B)
    rw [Lat.pt_inf, ← Lat.mul_pt, ← Lat.mul_pt, ← Lat.mul_pt, Lat.pt_inf, LMS.mul_inf_left]
  unfold pane
  rw [h, ← inf_inf_distrib_left]

set_option backward.isDefEq.respectTransparency.types false in
theorem pane_sup (hab : a ≤ b) (hx : x ∈ Set.Icc (v.scalarLat A.bdl a) (v.scalarLat A.bdl b))
    (hz : z ∈ Set.Icc (v.scalarLat A.bdl a) (v.scalarLat A.bdl b)) (Y : B.bdl.Cut) :
    s.pane A B a b (x ⊔ z) Y = s.pane A B a b x Y ⊔ s.pane A B a b z Y := by
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (inf_le_inf_left _ (Lat.tensor_mono le_sup_left le_rfl))
      (inf_le_inf_left _ (Lat.tensor_mono le_sup_right le_rfl))
  · have h := rk_sup_add_rk_inf (s.pane A B a b x Y) (s.pane A B a b z Y)
    rw [← pane_inf] at h
    linarith only [h, congrArg (· * rk Y) (rk_sup_add_rk_inf x z),
      s.rk_pane A B hab hx Y, s.rk_pane A B hab hz Y,
      s.rk_pane A B hab ⟨le_inf hx.1 hz.1, inf_le_of_left_le hx.2⟩ Y,
      s.rk_pane A B hab ⟨le_sup_of_le_left hx.1, sup_le hx.2 hz.2⟩ Y]

omit [LMS.JTheory.{0}] [LMS.CompletionTheory.{0}] [LengthComplete R.G] in
theorem strip_tensor_eq_pane (X : A.bdl.Cut) (Y : B.bdl.Cut) :
    s.strip a b (A * B).bdl (X.tensor Y) = s.pane A B a b (s.strip a b A.bdl X) Y := by
  rw [pane, inf_comm]
  exact (s.strip_rect a b _ _ X Y).trans (congrArg (· ⊓ _) (s.strip_tensor_zero ..).symm)

end pane

section grids

open Set

variable [LengthComplete R.G] (a b : ℝ)
  {P : Type*} [PartialOrder P] [MeasurableSpace P]

/-- Union preservation on specialized grid cuts. -/
def Stable (G : Grid P A.bdl.Cut) : Prop :=
  ∀ ⦃S T⦄, UpperEvent S → UpperEvent T →
    s.strip a b A.bdl (G.cut (S ∪ T)) =
      s.strip a b A.bdl (G.cut S) ⊔ s.strip a b A.bdl (G.cut T)

variable [s.Good]

theorem Stable.chain {I : Type*} [LinearOrder I] [MeasurableSpace I] (G : Grid I A.bdl.Cut) :
    s.Stable A a b G := by
  intro S T h k
  rcases h.upper.total k.upper with hs | hs
  · rw [union_eq_self_of_subset_left hs, sup_eq_right.mpr
      (s.monotone_strip _ _ _ (G.cut_mono h k hs))]
  · rw [union_eq_self_of_subset_right hs, sup_eq_left.mpr
      (s.monotone_strip _ _ _ (G.cut_mono k h hs))]

theorem Stable.inter (G : Grid P A.bdl.Cut) (stable : s.Stable A a b G)
    {S T} (h : UpperEvent S) (k : UpperEvent T) :
    s.strip a b A.bdl (G.cut (S ∩ T)) =
      s.strip a b A.bdl (G.cut S) ⊓ s.strip a b A.bdl (G.cut T) := by
  rw [G.cut_inter h k]
  refine eq_of_le_of_rk_ge (le_inf (s.monotone_strip _ _ _ inf_le_left)
    (s.monotone_strip _ _ _ inf_le_right)) ?_
  have e := rk_sup_add_rk_inf (s.strip a b A.bdl (G.cut S)) (s.strip a b A.bdl (G.cut T))
  rw [← stable h k, G.cut_union h k] at e
  simp only [rank_strip] at e ⊢
  have d : R.rank (Sb.obj (G.cut S ⊔ G.cut T)) + R.rank (Sb.obj (G.cut S ⊓ G.cut T)) =
      R.rank (Sb.obj (G.cut S)) + R.rank (Sb.obj (G.cut T)) := rk_sup_add_rk_inf (G.cut S) (G.cut T)
  linarith only [e, congrArg (width a b * ·) d]

variable [UpperCodes P] [StandardBorelSpace P]
  {I : Type*} [LinearOrder I] [MeasurableSpace I] [UpperCodes I] [StandardBorelSpace I]
  (G : Grid P A.bdl.Cut) (H : Grid I B.bdl.Cut)

/-- The ordinary product grid. We append a chain on the right. -/
def lastGrid : Grid (P × I) (A * B).bdl.Cut := (Sb.pair ..).tensorGrid G H

omit [s.Good] in
theorem lastGrid_cut {X Y} (h : UpperEvent X) (k : UpperEvent Y) :
    (lastGrid A B G H).cut (X ×ˢ Y) = (G.cut X).tensor (H.cut Y) :=
  ((Sb.pair A.bdl.gen B.bdl.gen).cut_tensorGrid_prod G H h k).trans
    (Sb.rect_eq_tensor (G.cut X) (H.cut Y))

private abbrev printCut (X) := s.strip a b (A * B).bdl ((lastGrid A B G H).cut X)

-- Adding a rectangle. If the overlap specializes exactly, so does the union.
private theorem printStep {U S X T}
    (hU : UpperEvent U) (hS : UpperEvent S) (hX : UpperEvent X) (hT : UpperEvent T)
    (contained : U ⊆ univ ×ˢ S)
    (shared : X ×ˢ S ⊆ U ∩ (X ×ˢ T)) :
    s.printCut A B a b G H (U ∪ X ×ˢ T) =
      s.printCut A B a b G H U ⊔
        s.pane A B a b (s.strip a b A.bdl (G.cut X)) (H.cut T) := by
  let K := lastGrid A B G H
  unfold printCut
  rw [K.cut_union hU (hX.prod hT), ← strip_tensor_eq_pane, ← lastGrid_cut A B G H hX hT]
  apply strip_sup_of_inf
  refine le_antisymm (le_inf (s.monotone_strip _ _ _ inf_le_left)
    (s.monotone_strip _ _ _ inf_le_right)) ?_
  rw [← K.cut_inter hU (hX.prod hT)]
  apply le_trans _ (s.monotone_strip _ _ _ (K.cut_mono (hX.prod hS) (hU.inter (hX.prod hT)) shared))
  have h := K.cut_mono hU (.prod .univ hS) contained
  dsimp [K] at h ⊢
  rw [lastGrid_cut _ _ _ _ .univ hS, G.cut_univ] at h
  rw [lastGrid_cut _ _ _ _ hX hS, lastGrid_cut _ _ _ _ hX hT]
  exact le_trans
    (le_inf
      (inf_le_of_right_le (s.monotone_strip _ _ _ (Sb.tensor_mono le_rfl le_top)))
      (inf_le_of_left_le (s.monotone_strip _ _ _ h)))
    (s.strip_rect a b _ _ (G.cut X) (H.cut S)).ge

private abbrev atLast (i : I) (X : Set (P × I)) : Set P := (fun p => (p, i)) ⁻¹' X

omit [UpperCodes P] [StandardBorelSpace P] [UpperCodes I] [StandardBorelSpace I] in
private theorem upperAtLast (i : I) {X : Set (P × I)} (h : UpperEvent X) :
    UpperEvent (atLast i X) :=
  h.preimage (measurable_id.prodMk measurable_const) fun _ _ e => ⟨e, le_rfl⟩

private abbrev capLast (S : Set I) (X : Set (P × I)) := X ∩ (univ ×ˢ S)

variable [Finite I]

-- Slice a downset by the last coordinate (all orders dualized).
private theorem printLast {S} (hS : UpperEvent S) (i : I) (hi : i ∉ S)
    (step : S ∪ Ici i = S ∪ {i}) {X} (hX : UpperEvent X) :
    s.printCut A B a b G H (capLast (S ∪ Ici i) X) =
      s.printCut A B a b G H (capLast S X) ⊔
        s.pane A B a b (s.strip a b A.bdl (G.cut (atLast i X))) (H.cut (Ici i)) := by
  have hI : UpperEvent (Ici i) := ⟨(to_countable _).measurableSet, isUpperSet_Ici _⟩
  have decomp : capLast (S ∪ Ici i) X = capLast S X ∪ atLast i X ×ˢ Ici i := by
    ext ⟨p, t⟩
    constructor
    · rintro ⟨h, -, ht⟩
      change t ∈ S ∪ Ici i at ht
      rw [step] at ht
      rcases ht with h' | rfl
      · exact .inl ⟨h, trivial, h'⟩
      · exact .inr ⟨h, self_mem_Ici⟩
    · rintro (⟨h, -, ht⟩ | ⟨h, ht⟩)
      · exact ⟨h, trivial, .inl ht⟩
      · exact ⟨hX.upper (a := (p, i)) ⟨le_rfl, ht⟩ h, trivial, .inr ht⟩
  rw [decomp]
  refine printStep _ _ _ _ _ _ _ (hX.inter (.prod .univ hS)) hS
    (upperAtLast i hX) hI inter_subset_right ?_
  rintro ⟨p, t⟩ ⟨h, ht⟩
  have e : i ≤ t := le_of_not_ge fun e => hi (hS.upper e ht)
  exact ⟨⟨hX.upper (a := (p, i)) ⟨le_rfl, e⟩ h, trivial, ht⟩, h, e⟩

/-- Stable grids remain stable under taking product with a finite chain grid.
Iterate to see specialization of all finite product staircases. -/
theorem Stable.lastGrid [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}] (hab : a ≤ b)
    (hg : s.Stable A a b G) : s.Stable (A * B) a b (lastGrid A B G H) := by
  intro X Y hX hY
  have main : ∀ S, UpperEvent S →
      s.printCut A B a b G H (capLast S (X ∪ Y)) =
        s.printCut A B a b G H (capLast S X) ⊔ s.printCut A B a b G H (capLast S Y) := by
    refine UpperEvent.induction_finite ?_ ?_
    · simp [capLast]
    intro S hS i hi _ step ih
    rw [s.printLast A B a b G H hS i hi step (hX.union hY),
      s.printLast A B a b G H hS i hi step hX,
      s.printLast A B a b G H hS i hi step hY, ih]
    have slot : atLast i (X ∪ Y) = atLast i X ∪ atLast i Y := rfl
    have bound (T) : s.strip a b A.bdl T ∈
        Icc (v.scalarLat A.bdl a) (v.scalarLat A.bdl b) :=
      ⟨by simpa [min_eq_left hab] using s.strip_lower a b A.bdl T, s.strip_upper a b A.bdl T⟩
    rw [slot, hg (upperAtLast i hX) (upperAtLast i hY),
      s.pane_sup A B hab (bound _) (bound _)]
    exact sup_sup_sup_comm ..
  simpa [capLast, printCut] using main univ .univ

end grids

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
