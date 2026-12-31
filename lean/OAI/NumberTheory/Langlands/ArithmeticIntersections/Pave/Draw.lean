module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.GridComplement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score
import OAI.Combinatorics.Langlands.Complement
import Mathlib.Tactic.Linarith

/-!
# Producing the frame grid, part I (event image)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid
open Set Search.Payload

variable {ι S L : Type}

private def body (C : Cell ι) : Block := ⟨C.x, C.x' - C.x, C.t⟩

private lemma body_band (C : Cell ι) : (body C).band = Ioc C.x C.x' := by
  simp [body, Block.band]

private lemma body_le {C D : Cell ι} (h : C.Inside D) : body C ≤ body D :=
  ⟨by rw [body_band, body_band]; exact Ioc_subset_Ioc h.left h.right, h.time⟩

variable {d : Block} {w : ℝ}

private lemma body_box (u v : ι → ℝ) : body (box d u v) = d := by simp [box, body]

private lemma bound {C : Cell ι} (h : C.Sub (box d 0 1)) : body C ≤ d := by
  simpa only [body_box] using body_le h.2

private lemma weak (hd : d.Weak w) {C : Cell ι} (h : C.Sub (box d 0 1)) :
    (body C).Weak w := hd.sub (sub_nonneg.mpr h.1.x_le) h.1.nonneg (bound h)

variable [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Pavement ι S L} (R : P.Valid w) {s t : ι → S}

include R

private lemma data (hd : d.Weak w) (hst : ∀ i, s i ≠ t i) :
    Data (box d 0 1) (rk (⊤ : L) / w) (fun C => P.cell (body C) s t C.a C.b) where
  valid := ⟨le_add_of_nonneg_right hd.ℓ_nonneg, hd.h_nonneg, zero_le_one⟩
  nonneg := div_nonneg (rk_nonneg _) R.pos.le
  mono h g le := R.cell_mono (weak hd h) (weak hd g) (body_le le) s t
    g.2.lo le.lo (h.1.le.trans h.2.hi) (h.2.lo.trans h.1.le) le.hi g.2.hi
  rank {C} h := by
    rw [R.rk_cell (weak hd h) hst ⟨h.2.lo, h.1.le.trans h.2.hi⟩
      ⟨h.2.lo.trans h.1.le, h.2.hi⟩, R.rank (weak hd h)]
    simp_rw [fun i => max_eq_left (sub_nonneg.mpr (h.1.le i))]
    dsimp only [Cell.weight, body]
    ring
  disj {C D} h g alt := by
    have hc := weak hd h
    have gd := weak hd g
    rw [← disjoint_iff]
    rcases alt with edge|⟨i, sep⟩
    · refine (R.disjoint hc gd ?_ ?_).mono (P.cell_le_rect ..) (P.cell_le_rect ..)
      · rw [body_band, body_band]
        exact Set.disjoint_left.mpr fun _ a b => b.1.not_ge (a.2.trans edge)
      · apply (add_le_add (mul_le_mul_of_nonneg_left (bound h).2 hc.ℓ_nonneg)
          (mul_le_mul_of_nonneg_left (bound g).2 gd.ℓ_nonneg)).trans
        rw [← add_mul]
        refine (mul_le_mul_of_nonneg_right ?_ hd.h_nonneg).trans hd.fits
        have e := h.2.left
        have e' := g.2.right
        dsimp only [box, body] at e e' ⊢
        linarith
    · exact (R.cell_disjoint hd i (hst i) ((h.2.lo.trans h.1.le) i)
        ((g.1.le.trans g.2.hi) i) sep).mono
          (R.cell_mono hc hd (bound h) s t h.2.lo le_rfl (h.1.le.trans h.2.hi)
            (h.2.lo.trans h.1.le) le_rfl h.2.hi)
          (R.cell_mono gd hd (bound g) s t g.2.lo le_rfl (g.1.le.trans g.2.hi)
            (g.2.lo.trans g.1.le) le_rfl g.2.hi)

public lemma paint [Search.PayloadResults] (hd : d.Weak w) (hst : ∀ i, s i ≠ t i) :
    ∃ G : Grid (Ω ι) L, G.law = law (box d 0 1) (rk (⊤ : L) / w) (rk (⊤ : L)) ∧
      Painted w P d s t G := by
  obtain ⟨G, hG, f⟩ := Search.PayloadResults.exists_grid (R.data hd hst)
  refine ⟨G, hG, fun {b} hb le {u v} hu huv hv => ?_⟩
  rcases hb.ℓ_nonneg.eq_or_lt with h|h
  · have : (box b u v).event = ∅ := by simp [Cell.event, box, ← h]
    rw [this, G.cut_empty]
    apply eq_of_le_of_rk_ge bot_le
    rw [R.rk_cell hb hst ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩, R.rank hb, ← h]
    simp
  obtain ⟨a, e⟩ := (Ioc_subset_Ioc_iff (lt_add_of_pos_right _ h)).mp le.1
  rw [f, body_box]
  · rfl
  · exact ⟨⟨le_add_of_nonneg_right h.le, hb.h_nonneg, huv⟩, e, a, le.2, hu, hv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid

/-!
# Producing the frame grid, part II (score realization)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Search.Payload Set Filter Topology

variable {ι : Type} [Fintype ι]
  {r : ι → ℝ} {u v h a : ℝ} {y z : ι → ℝ} {b : Block}

public lemma affine_anti (hh : 0 ≤ h) (hr : 0 ≤ r) (hu : u ≤ v) (hy : y ≤ z) :
    affine h r v z ≤ affine h r u y :=
  sub_le_sub (sub_le_sub_left (div_le_div_of_nonneg_right hu hh) _)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (hr i))

public lemma continuous_face (h : ℝ) (r : ι → ℝ) : Continuous (face h r) := by
  unfold face affine
  fun_prop

public lemma measurable_drawing (b : Block) (r : ι → ℝ) : Measurable (drawing b r) :=
  .indicator (measurable_of_point ((continuous_face _ _).measurable.comp measurable_snd))
    ((box b 0 1).upperEvent).1

public lemma drawing_nonneg (b : Block) (r : ι → ℝ) (x : Ω ι) : 0 ≤ drawing b r x :=
  indicator_nonneg (by rintro _ ⟨p, _, rfl⟩; exact le_max_right ..) x

private lemma mono (hh : 0 ≤ b.h) (hr : 0 ≤ r) : Monotone (drawing b r) := by
  intro x y h
  by_cases hx : x ∈ (box b 0 1).event
  · have hy := (box b 0 1).upperEvent.upper h hx
    rw [drawing, indicator_of_mem hx, indicator_of_mem hy]
    obtain ⟨p, -, rfl⟩ := hx
    obtain ⟨q, -, rfl⟩ := hy
    obtain ⟨-, u, v⟩ := point_le.mp h
    exact max_le_max (affine_anti hh hr (max_le_max u le_rfl) v.ge) le_rfl
  · rw [drawing, indicator_of_notMem hx]
    exact drawing_nonneg b r y

private lemma tile_subset (hr : 0 ≤ r) (hu : u ∈ Icc 0 b.h) (hy : y ∈ Icc 0 1)
    (ha : a < affine b.h r u y) :
    (box (b.age u) 0 y).event ⊆ {x | a < drawing b r x} := by
  intro x hx
  obtain ⟨p, -, rfl⟩ := id hx
  obtain ⟨hb, h, hs⟩ := (box_event ..).mp hx
  rw [mem_ofPred, drawing, indicator_of_mem ((box_event b 0 1 p).mpr
    ⟨hb, h.trans hu.2, fun i => ⟨(hs i).1, (hs i).2.trans (hy.2 i)⟩⟩)]
  exact ha.trans_le ((affine_anti (hu.1.trans hu.2) hr (max_le h hu.1)
    (fun i => (hs i).2)).trans (le_max_left ..))

private def U (h : ℝ) (q : ℚ × (ι → ℚ)) := min (q.1 : ℝ) h
private def Y (q : ℚ × (ι → ℚ)) (i : ι) := min (q.2 i : ℝ) 1
private abbrev Idx (h : ℝ) (r : ι → ℝ) (a : ℝ) :=
  {q // U h q ∈ Icc 0 h ∧ Y q ∈ Icc 0 1 ∧ a < affine h r (U h q) (Y q)}

private lemma find (hr : 0 ≤ r) (hu : u ∈ Icc 0 h) (hy : y ∈ Icc 0 1)
    (ha : a < affine h r u y) :
    ∃ i : Idx h r a, u ≤ U h i.1 ∧ y ≤ Y i.1 := by
  have c : Continuous fun e => affine h r (u + e) (fun i => y i + e) := by
    unfold affine
    fun_prop
  have : ∀ᶠ e in 𝓝[>] (0 : ℝ), a < affine h r (u + e) (fun i => y i + e) :=
    c.continuousWithinAt.eventually (lt_mem_nhds (by simpa))
  obtain ⟨e, he, ge⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi 0)).and this).exists
  have rat := fun x : ℝ => exists_rat_btwn (lt_add_of_pos_right x (show 0 < e from he))
  obtain ⟨b, b₁, b₂⟩ := rat u
  choose d d₁ d₂ using fun i => rat (y i)
  have h₁ : u ≤ U h (b, d) := le_min b₁.le hu.2
  have h₂ : y ≤ Y (b, d) := fun i => le_min (d₁ i).le (hy.2 i)
  refine ⟨⟨(b, d), ⟨hu.1.trans h₁, min_le_right ..⟩,
    ⟨hy.1.trans h₂, fun _ => min_le_right ..⟩, ge.trans_le ?_⟩, h₁, h₂⟩
  exact affine_anti (hu.1.trans hu.2) hr ((min_le_left ..).trans b₂.le)
    (fun i => (min_le_left ..).trans (d₂ i).le)

private lemma union (hr : 0 ≤ r) (hb : 0 ≤ b.h) (ha : 0 ≤ a) :
    {x | a < drawing b r x} =
    ⋃ i : Idx b.h r a, (box (b.age (U b.h i.1)) 0 (Y i.1)).event := by
  refine Subset.antisymm ?_ (iUnion_subset fun i =>
    tile_subset hr i.2.1 i.2.2.1 i.2.2.2)
  intro x hx
  rw [mem_ofPred, drawing, indicator] at hx
  split_ifs at hx with h
  · obtain ⟨p, -, rfl⟩ := id h
    obtain ⟨h₁, h₂, h₃⟩ := (box_event ..).mp h
    rw [cases_point, face, lt_max_iff] at hx
    obtain ⟨i, hi, hi'⟩ := find hr ⟨le_max_right _ 0, max_le h₂ hb⟩
      ⟨fun j => (h₃ j).1.le, fun j => (h₃ j).2⟩ (hx.resolve_right ha.not_gt)
    refine mem_iUnion.mpr ⟨i, (box_event ..).mpr ?_⟩
    exact ⟨h₁, (le_max_left ..).trans hi, fun j => ⟨(h₃ j).1, hi' j⟩⟩
  · exact (ha.not_gt hx).elim

public lemma simplex_gt_eq_top {S L : Type} [CompleteLattice L]
    (P : Pavement ι S L) (s : ι → S) (ha : a < 0) :
    (P.simplex b s r).gt a = ⊤ :=
  top_unique ((by simpa using (P.simplex_inRange b s r).1 0 :
    ⊤ ≤ (P.simplex b s r).ge 0).trans ((P.simplex b s r).ge_le_gt ha))

public lemma Pavement.Valid.exists_canvas {S L : Type} [CompleteLattice L] [Ranked L]
    [CutOK L] [Search.PayloadResults]
    {w : ℝ} {P : Pavement ι S L} (R : P.Valid w)
    {d : Block} (hd : d.Weak w) {s t : ι → S} (hst : ∀ i, s i ≠ t i) :
    ∃ G, Canvas w P d s t G := by
  obtain ⟨G, law, A⟩ := R.paint hd hst
  refine ⟨G, law, A, fun {b r} hb le hr => Grid.Realizes.of_gt (measurable_drawing ..)
    (mono hb.h_nonneg hr) (fun a => ?_)⟩
  rcases lt_or_ge a 0 with ha | ha
  · rw [show {x | a < drawing b r x} = univ from eq_univ_of_forall
      (fun x => ha.trans_le (drawing_nonneg b r x)), G.cut_univ, simplex_gt_eq_top P s ha]
  apply le_antisymm
  · rw [union hr hb.h_nonneg ha, G.cut_iUnion (fun _ => Cell.upperEvent _)]
    refine iSup_le fun i => ?_
    obtain ⟨hu, hy, h⟩ := i.property
    rw [A.tile R (hb.age hu) ((Block.age_le hu.2).trans le) hy]
    exact (P.tile_le_simplex hr s hu hy).trans ((P.simplex b s r).ge_le_gt h)
  · refine P.simplex_gt_le ha (fun u hu y hy h => ?_)
    rw [← A.tile R (hb.age hu) ((Block.age_le hu.2).trans le) hy]
    exact G.cut_mono (Cell.upperEvent _)
      ((UpperEvent.Ioi a).preimage (measurable_drawing ..) (mono hb.h_nonneg hr))
      (tile_subset hr hu hy h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

/-!
# Complements of simplex levels

Each strict level is a join of intersections of a pure-age
event (these events form a chain) and a jet selector; apply
`rectangle_complement`. Closed levels follow by monotone closure.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set Search.Payload

variable {ι : Type}

private def sel (s : Set (ι → ℝ)) : Set (Ω ι) :=
  point '' {p | p.2.2 ∈ s}

private lemma event {s : Set (ι → ℝ)} (hs : MeasurableSet s) : UpperEvent (sel s) := by
  refine ⟨(measurable_snd.snd hs).inr_image, ?_⟩
  rintro _ y h ⟨p, hp, rfl⟩
  induction y using Search.Payload.induction with
  | bot => cases h
  | pt q =>
    refine ⟨q, ?_, rfl⟩
    rwa [mem_ofPred, ← (point_le.mp h).2.2]

private lemma event' {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    UpperEvent (range point \ sel s) := by
  rw [sel, ← image_univ, ← image_sdiff (show Function.Injective
    (point (ι := ι)) from Sum.inr_injective), sdiff_eq, univ_inter]
  exact event hs.compl

private lemma inter (b : Block) {y : ι → ℝ} (hy : y ≤ 1) :
    (box b 0 1).event ∩ sel (Iic y) = (box b 0 y).event := by
  ext x
  induction x using Search.Payload.induction with
  | bot => simp
  | pt p =>
    have e : point p ∈ sel (Iic y) ↔ p.2.2 ≤ y :=
      (show Function.Injective (point (ι := ι)) from Sum.inr_injective).mem_set_image
    rw [mem_inter_iff, box_event, e, box_event]
    exact ⟨fun ⟨⟨u, v, h⟩, le⟩ => ⟨u, v, fun i => ⟨(h i).1, le i⟩⟩,
      fun ⟨u, v, h⟩ => ⟨⟨u, v, fun i => ⟨(h i).1, (h i).2.trans (hy i)⟩⟩, fun i => (h i).2⟩⟩

namespace Pavement.Valid

open Combinatorics.Langlands

variable {S L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L] [Search.PayloadResults]
  {P : Pavement ι S L} {w : ℝ} (R : P.Valid w) {b : Block}
include R

private lemma tiles {α : Type} (hb : b.Weak w) (s : ι → S)
    (u : α → ℝ) (y : α → ι → ℝ) (hu : ∀ i, u i ∈ Icc 0 b.h) (hy : ∀ i, y i ∈ Icc 0 1) :
    IsComplemented (⨆ i, P.tile (b.age (u i)) s (y i)) := by
  obtain ⟨t, ht⟩ := R.other s
  obtain ⟨G, C⟩ := R.exists_canvas hb ht
  have e i : P.tile (b.age (u i)) s (y i) =
      G.cut ((box (b.age (u i)) 0 1).event ∩ sel (Iic (y i))) := by
    rw [inter _ (hy i).2, C.paint.tile R (hb.age (hu i)) (Block.age_le (hu i).2) (hy i)]
  simp_rw [e]
  refine rectangle_complement G u (fun _ => Cell.upperEvent _) (fun _ => image_subset_range ..)
    ?_ (fun _ => event measurableSet_Iic) (fun _ => event' measurableSet_Iic) (fun i => ?_)
  · intro i j le x hx
    obtain ⟨p, -, rfl⟩ := id hx
    rw [box_event] at hx ⊢
    exact ⟨hx.1, hx.2.1.trans le, hx.2.2⟩
  · rw [C.paint.tile R (hb.age (hu i)) (Block.age_le (hu i).2)
      (right_mem_Icc.mpr zero_le_one), R.tile_one (hb.age (hu i))]
    exact R.complement (hb.age (hu i))

public lemma complemented_gt (hb : b.Weak w) (s r) (a : ℝ) :
    IsComplemented ((P.simplex b s r).gt a) := by
  rcases lt_or_ge a 0 with ha|ha
  · rw [simplex_gt_eq_top P s ha]
    exact isComplemented_top
  let α := {z : Icc (0 : ℝ) b.h × Icc (0 : ι → ℝ) 1 //
    a < min (affine b.h r z.1 z.2) 1}
  have : (P.simplex b s r).gt a = ⨆ i : α, P.tile (b.age i.1.1) s i.1.2 := by
    apply le_antisymm
    · exact (score_gt_le _ _ ha _).mpr (fun z hz => le_iSup_of_le ⟨z, hz⟩ le_rfl)
    · have h := (score_gt_le _ _ ha _).mp (le_refl ((P.simplex b s r).gt a))
      exact iSup_le (fun i => h _ i.2)
  rw [this]
  exact R.tiles hb s _ _ (fun i => i.1.1.2) (fun i => i.1.2.2)

public lemma complemented (hb : b.Weak w) (s r) (a : ℝ) :
    IsComplemented ((P.simplex b s r).ge a) := by
  rw [Score.ge_eq_iInf_gt, iInf_subtype']
  exact isComplemented_iInf (fun _ _ h => (P.simplex b s r).gt_antitone h)
    (fun _ => R.complemented_gt hb s r _)

end Pavement.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
