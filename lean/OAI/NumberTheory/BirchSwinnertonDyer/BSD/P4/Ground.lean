module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Soil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Locker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.QuoteCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves.Eaves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum

/-! # Rank of a plate

First, the physical charge of a scalar plate. Then for a general
primary: read the prototype, splitting at the finite fibre. The
scalar slots seen by that splitting have thickness the individual
weights of any adapted frame, and their ranks sum to the total rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.WX

open P2 SharedCat Log Rect

variable {C : Context}

open Real (exp)

variable {W : WX C} {i : W.α} {x : W.I} {ps : List (Cut W.T)} {τ : ℕ}
variable {D : Backdrop C} {A : Plate}
variable (h : W.Anchor i D τ (.cell A) ps x)

private theorem charge (s : W.Probe) (y : W.I) :
    Sense.Pruning.charge y ((s.tw W.dial).cut (h.tooth y)) =
      (τ : ℝ) * max (exp (A.slab (W.k i y)).hi - exp (A.slab (W.k i y)).lo) 0 := by
  rw [Anchor.tooth, legBand, tw_legCut, Sense.Pruning.charge_leg]
  change Leg.charge (τ • (A.slab _).leg) = _
  rw [map_nsmul, nsmul_eq_mul, Slab.leg, Leg.charge_band, Slab.bottom]
  generalize A.slab (W.k i y) = I
  obtain hl|hl := le_total I.lo I.hi
  · rw [min_eq_left hl, max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr hl))]
  · rw [min_eq_right hl, max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr hl)), sub_self]

private theorem anchored (hall : h.nodes = Finset.univ) :
    C.R.rankA.raw (𝟙 (D.groundZ τ (.cell A))) =
      (↑τ / C.R.b) ^ A.face.card *
        ∏ j ∈ A.face, max (exp (A.slab j).hi - exp (A.slab j).lo) 0 := by
  let s : W.Probe := Sonde.mk i ⟨2, Nat.prime_two⟩ 1
  let ys := (Finset.univ (α := W.I)).toList
  have hy : (ys.map h.tooth).Perm ps := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe, show (ys : Multiset W.I) = _ from Finset.coe_toList _,
      ← hall, h.teeth]
  have prune := Sense.Pruning.box ys (Finset.nodup_toList _) (s := ∅) (by simp [ys])
    ((s.tw W.dial).cut ∘ h.tooth)
    (fun _ _ => (W.tw_forestMap s true).mark (.leg _ rfl))
  rw [← List.map_map, Finset.compl_empty] at prune
  simp only [Function.comp_apply, charge] at prune
  have hx := h.baseFloor (.clear _) h.base_stamp
  let z := (W.shelf ps 1).box h.base
  have hz : z.Solid := (W.loose_bounded _ h.bounded).solid hx.blank.valid h.forest
  refine (Box.rank_full (x := z) hz s (one_ne_zero' ℕ) (prune.perm (hy.map _)) hx.see).trans ?_
  have hc : Fintype.card (z.w s.i).ι = 1 := rfl
  rw [hc, ← show h.nodes.map (W.k i) = A.face from h.map_nodes, hall,
    Finset.card_map, Finset.prod_map, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, div_pow, Nat.cast_one]
  ring

theorem ground_plate (τ : ℕ) (ha : Here C A.face) :
    C.R.rankA.raw (𝟙 ((Backdrop.nominal C).groundZ τ (.cell A))) =
      (↑τ / C.R.b) ^ A.face.card *
        ∏ j ∈ A.face, max (exp (A.slab j).hi - exp (A.slab j).lo) 0 := by
  let B : C.Block A.face := ⟨A.face.finite_toSet, ha⟩
  have w : (basis B).Covers ((Backdrop.nominal C).foot (Packet.cell A).face) () := by
    rw [Backdrop.nominal_foot]; exact covers_basis B
  obtain ⟨_,_,a⟩ := w.anchor τ
  apply anchored a
  exact Finset.eq_univ_of_forall fun y => a.mem_nodes.mpr y.2

end BSD.P4.WX

namespace BSD.P4.Rect.Badge

open Log Stem
open scoped Pool

variable {C : Context} {S : Stem C} {P : Pool C} {s : Set ℝ} {p : Nat.Primes} {Y : Primary}
variable {ι : Type} [Fintype ι]
variable (b : Module.Basis ι ℚ_[p] (Y.dR p)) (m : ι → ℕ)
variable (hm : ∀ i, m i ≤ Y.height ∧ b i ∈ Y.flag p (m i) ∧
    (0 < m i → Y.Silent p (m i - 1) (b.coord i)))

variable (S P) in
private def put (j : Index Y) (i : ι) :
    (S.q j).toFinite p ⟶ (S.prototype P Y).toFinite p :=
  (Knot.waist _ _).map (S.bladeF P Y p j) (𝟙 _) ((P.jetD Y p).col (b i))

variable (S P) in
private def get (j : Index Y) (i : ι) :
    (S.prototype P Y).toFinite p ⟶ (S.q j).toFinite p :=
  (S.bladeF P Y p j).map (Knot.waist _ _) (𝟙 _) ((P.jetD Y p).row (b.coord i))

variable (z : FreshZone P s) (a : S.Alive s)

omit [Fintype ι] in
include z a hm in
private theorem match_grade [DecidableEq ι] (j : Index Y) {i l}
    (hi : m i = j) (hl : m l = j) :
    put S P b j i ≫ get S P b j l = if i = l then 𝟙 _ else 0 := by
  have hmul := (hm l).2.2
  rw [hl] at hmul
  have v := Eaves.muted_row P (hmul (pos j))
  have w :
      (P.jetD Y p).col (b i) ≫ (P.chip Y j).finite p ≫ (P.jetD Y p).row (b.coord l) =
      (P.jetD Y p).col (b i) ≫ (P.jetD Y p).row (b.coord l) := by
    conv_rhs => rw [← v.total (pos j), comp_sum]
    symm
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    intro k _ ne
    rcases lt_or_gt_of_ne (show (k : ℕ) ≠ j from fun e => ne (Subtype.ext e)) with g | g
    · rw [v.chip g, comp_zero]
    · rw [← assoc, P.chip_col Y (hi.trans_lt g) p _ (hm i).2.1, zero_comp]
  have d := Eaves.blades z a p Y
  rw [put, get, d.chain _ _ j (d.left j).id _ _ v.over,
    w, id_comp, (P.jetD Y p).col_row, b.coord_apply, b.repr_self, Finsupp.single_apply]
  split
  · rw [one_smul, ((Pool.simple_unit_finite C p).tight _).map_id]
  · rw [zero_smul, Knot.map_zero₂]

omit [Fintype ι] in
include z a hm in
private theorem mismatch (j : Index Y) (i) (hi : m i ≠ j) :
    get S P b j i ≫ put S P b j i = 0 := by
  have d := Eaves.blades z a p Y
  rcases lt_or_gt_of_ne hi with g | g
  · rw [put, d.enter _ _ (d.left j).id, P.chip_col Y g p _ (hm i).2.1, Knot.map_zero₂, comp_zero]
  · have v := Eaves.muted_row P ((hm i).2.2 ((pos j).trans g))
    rw [get, d.leave _ _ _ v.over, v.chip g, Knot.map_zero₂, zero_comp]

include z a in
private theorem spread :
    ∑ i, ∑ j : Index Y, get S P b j i ≫ put S P b j i = 𝟙 _ := by
  have d := Eaves.blades z a p Y
  rw [Finset.sum_comm, ← d.sum_id]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (P.jetD Y p).total b, Knot.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get, put, ((Pool.simple_unit_finite C p).tight _).map_comp _ _ d.cross
    (d.left j) (d.left j).id ((P.jetD_over Y p).col _), id_comp]

private theorem split_rank (C : Context) (X : Raw C.R.A) (F : ι → Raw C.R.A)
    (e : ∀ i, (F i).finite p ⟶ X.finite p)
    (r : ∀ i, X.finite p ⟶ (F i).finite p)
    (er : ∀ i, e i ≫ r i = 𝟙 _)
    (orth : Pairwise fun i j => e i ≫ r j = 0)
    (total : ∑ i, r i ≫ e i = 𝟙 _) :
    C.R.rankA.raw (𝟙 X) = ∑ i, C.R.rankA.raw (𝟙 (F i)) := by
  classical
  refine Eq.trans ?_ (C.R.rankA_direct_sum (Raw.sumIncl F) (Raw.sumProj F)
    Raw.sumIncl_proj (fun _ _ ne => Raw.sumIncl_proj_ne ne) (Raw.sum_total F))
  let G := Pool.dip C p
  let f : X.finite p ⟶ G.obj (Raw.sum F) := ∑ i, r i ≫ G.map (Raw.sumIncl F i)
  let g : G.obj (Raw.sum F) ⟶ X.finite p := ∑ i, G.map (Raw.sumProj F i) ≫ e i
  refine le_antisymm (C.R.rankA_le_of_finite_retract p f g ?_)
    (C.R.rankA_le_of_finite_retract p g f ?_)
  · refine (sum_comp_sum ?_ ?_).trans total
    · intro i j ne
      rw [assoc, ← assoc (G.map ..), ← G.map_comp, Raw.sumIncl_proj_ne ne,
        G.map_zero, zero_comp, comp_zero]
    · intro i
      rw [assoc, ← assoc (G.map ..), ← G.map_comp, Raw.sumIncl_proj, G.map_id, id_comp]
  · rw [← G.map_id, ← Raw.sum_total, G.map_sum]
    apply sum_comp_sum
    · intro i j ne
      rw [assoc, ← assoc (e _), orth ne, zero_comp, comp_zero]
    · intro i
      rw [assoc, ← assoc (e _), er, id_comp, G.map_comp]

omit [Fintype ι] in
include z a hm in
private theorem miss_grade (j k : Index Y) {i l} (ne : i ≠ l)
    (hi : m i = j) (hl : m l = k) :
    put S P b j i ≫ get S P b k l = 0 := by
  classical
  obtain rfl|n := eq_or_ne j k
  · rw [match_grade b m hm z a j hi hl, ite_eq_right ne]
  · exact (Eaves.blades z a p Y).miss _ _ n ..

include z a hm in
theorem reed_rank :
    C.R.rankA.raw (𝟙 (S.reed P Y)) =
      ∑ i : {i // 0 < m i}, C.R.rankA.raw (𝟙 (S.z (m i))) := by
  classical
  let j (i : {i // 0 < m i}) : Index Y :=
    ⟨m i, Finset.mem_Icc.mpr ⟨i.2, (hm i).1⟩⟩
  refine split_rank C _ _ (fun i => put S P b (j i) i) (fun i => get S P b (j i) i)
    (fun i => (match_grade b m hm z a (j i) rfl rfl).trans (ite_eq_left rfl))
    (fun _ _ ne => miss_grade b m hm z a _ _ (fun e => ne (Subtype.ext e)) rfl rfl)
    (Eq.trans ?_ (spread b z a))
  apply Fintype.sum_of_injective _ Subtype.val_injective
  · intro i hi
    refine Finset.sum_eq_zero fun k _ => mismatch b m hm z a k i fun e =>
      hi ⟨⟨i, e.symm ▸ pos k⟩, rfl⟩
  · intro i
    symm
    refine Finset.sum_eq_single_of_mem (j i) (Finset.mem_univ _) ?_
    exact fun k _ ne => mismatch b m hm z a k i fun e => ne (Subtype.ext e.symm)

include hm in
theorem packet_rank (D : Backdrop C) (q : Packet) (h : Here C q.face) :
    C.R.rankA.raw (𝟙 (D.KZ Y q)) =
      ∑ i : {i // 0 < m i}, C.R.rankA.raw (𝟙 (D.groundZ (m i) q)) := by
  have f := D.reference_free q
  refine Eq.trans ?_ (reed_rank b m hm (D.fresh h f) (D.alive h))
  let e := (Raw.baseChange (C.R.af p)).mapIso (D.tether Y h f)
  exact le_antisymm
    (C.R.rankA_le_of_finite_retract p e.hom e.inv e.hom_inv_id)
    (C.R.rankA_le_of_finite_retract p e.inv e.hom e.inv_hom_id)

open Real (exp)

include hm in
theorem plate_rank (A : Plate) (h : Here C A.face) :
    C.R.rankA.raw (𝟙 ((Backdrop.nominal C).cellZ Y A)) =
      (∑ i, (↑(m i) / C.R.b) ^ A.face.card) *
        ∏ j ∈ A.face, max (exp (A.slab j).hi - exp (A.slab j).lo) 0 := by
  have hn := (Finset.card_pos.mpr (show A.face.Nonempty from ⟨_, A.root_mem⟩)).ne'
  refine (packet_rank b m hm _ (.cell A) h).trans ?_
  rw [Finset.sum_mul]
  apply Fintype.sum_of_injective _ Subtype.val_injective
  · intro i hi
    rw [show m i = 0 from Nat.eq_zero_of_not_pos (fun g => hi ⟨⟨i, g⟩, rfl⟩),
      Nat.cast_zero, zero_div, zero_pow hn, zero_mul]
  · exact fun i => WX.ground_plate _ h

end BSD.P4.Rect.Badge

end OAI.NumberTheory.BirchSwinnertonDyer
