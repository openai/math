module

public import OAI.NumberTheory.BSD.MRP.StencilLaw
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
public import OAI.NumberTheory.BSD.C05.Initial.CutRel
public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.MRP.SpanMore
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.RIso

/-- A correspondence preserving gaps realizes a rank isomorphism. -/
theorem exists_of_gap {L M : Type*} [RankLat L] [RankLat M]
    {ι : Type*} {x : ι → L} {y : ι → M}
    (hx : Function.Surjective x) (hy : Function.Surjective y)
    (h : ∀ i j, gap (y i) (y j) = gap (x i) (x j)) :
    ∃ e : RIso L M, ∀ i, e (x i) = y i := by
  have le (i j) : y i ≤ y j ↔ x i ≤ x j := by
    rw [← gap_eq_zero, h, gap_eq_zero]
  have eq (i j) : y i = y j ↔ x i = x j := by
    rw [le_antisymm_iff, le, le, ← le_antisymm_iff]
  choose a ha using hx
  choose b hb using hy
  let g : L ≃o M :=
    { toFun := fun u => y (a u)
      invFun := fun v => x (b v)
      left_inv := fun u => ((eq _ _).mp (hb _)).trans (ha u)
      right_inv := fun v => ((eq _ _).mpr (ha _)).trans (hb v)
      map_rel_iff' := by
        intro u v
        change y (a u) ≤ y (a v) ↔ u ≤ v
        rw [le, ha, ha] }
  have gap' (u v) : gap (g u) (g v) = gap u v := by
    change gap (y (a u)) (y (a v)) = _
    simpa only [ha] using h (a u) (a v)
  refine ⟨⟨g, fun u => ?_⟩, fun i => (eq _ _).mpr (ha (x i))⟩
  simpa [gap_eq] using gap' u ⊥

end OAI.NumberTheory.ShaFiniteness.RIso

namespace OAI.NumberTheory.BSD.MRP.SpanFil

variable {C : Stage} {X Y : C.Obj} {R : Type}
variable {s : SpanFil X R} {t : SpanFil Y R}

/-- An isomorphism of presentations. -/
structure Change (s : SpanFil X R) (t : SpanFil Y R) where
  ambient : X ≅ₒ Y
  source (r : R) : s.pre r ≅ₒ t.pre r
  target (r : R) : s.layer r ≅ₒ t.layer r
  incl (r : R) : Sq (s.incl r) (t.incl r) (source r).hom ambient.hom
  proj (r : R) : Sq (s.proj r) (t.proj r) (source r).hom (target r).hom

namespace Change

variable (e : Change s t)

def symm : Change t s where
  ambient := e.ambient.symm
  source r := (e.source r).symm
  target r := (e.target r).symm
  incl r := (e.incl r).hinv
  proj r := (e.proj r).hinv

theorem map_incl (r) : e.ambient.hom.map (s.incl r).range = (t.incl r).range := by
  rw [← Hom.range_comp, ← (e.incl r).w, Hom.range_comp, Iso.range_hom, Hom.map_top]

theorem map_kernel (r) : (e.source r).hom.map (s.proj r).ker = (t.proj r).ker := by
  simpa using Hom.map_comap_eq (e.source r).bijective.2 (e.target r).bijective.1
    (e.proj r).w ⊥

end Change

variable [C.Full]

/-- The ambient rank isomorphism respects left-leg ranges. -/
def Ranges (s : SpanFil X R) (t : SpanFil Y R) (e : RIso X.Cut Y.Cut) : Prop :=
  ∀ r, e (s.incl r).range = (t.incl r).range

theorem Ranges.symm {e : RIso X.Cut Y.Cut} (h : s.Ranges t e) :
    t.Ranges s e.symm := fun r => by
  rw [← h]
  exact e.toOrderIso.symm_apply_apply _

theorem Change.ranges (e : Change s t) :
    s.Ranges t (e.ambient.hom.rIso e.ambient.bijective) :=
  e.map_incl

section Preorder

variable [Preorder R]

theorem Ranges.prior {e : RIso X.Cut Y.Cut} (h : s.Ranges t e) (r) :
    e (s.prior r) = t.prior r := by
  simp only [SpanFil.prior, OrderIso.map_iSup, h _]

namespace Change

variable (e : Change s t)

theorem map_prior (r) : e.ambient.hom.map (s.prior r) = t.prior r :=
  e.ranges.prior _

include e

theorem valid (h : s.Valid) : t.Valid where
  surj r := (e.proj r).surj (h.surj r)
  cover := by
    simp_rw [← e.map_incl]
    rw [← e.ambient.hom.gc.l_iSup, h.cover, Hom.map_top]
    exact Hom.range_eq_top.mpr e.ambient.bijective.2
  kernel r := by
    rw [← e.map_kernel, ← Hom.comp_map, (e.incl r).w, Hom.comp_map, ← e.map_prior]
    exact e.ambient.hom.map_mono (h.kernel r)
  mass := by
    simp_rw [← fun r => (e.target r).vol_eq]
    rw [h.mass, e.ambient.vol_eq]

theorem valid_iff : s.Valid ↔ t.Valid := ⟨e.valid, e.symm.valid⟩

end Change

theorem Ranges.gap_gradeCut {e : RIso X.Cut Y.Cut} (h : s.Ranges t e)
    (hs : s.Valid) (ht : t.Valid) (r) (U V : X.Cut) :
    gap (t.gradeCut r (e U)) (t.gradeCut r (e V)) =
      gap (s.gradeCut r U) (s.gradeCut r V) := by
  rw [ht.gap_gradeCut, hs.gap_gradeCut, ← h.prior, ← h]
  simp only [← map_sup, ← map_inf, gap_eq, e.len_eq]

end Preorder

variable [LinearOrder R] [Finite R]

/-- Identify grade cut lattices using only a match of the ambient lattice and left-leg ranges. -/
theorem Ranges.exists_layer {e : RIso X.Cut Y.Cut} (h : s.Ranges t e)
    (hs : s.Valid) (ht : t.Valid) (r) :
    ∃ g : RIso (s.layer r).Cut (t.layer r).Cut, ∀ U,
      g (s.gradeCut r U) = t.gradeCut r (e U) :=
  RIso.exists_of_gap (x := s.gradeCut r) (y := (t.gradeCut r) ∘ e)
    (fun V => ⟨_, hs.gradeCut_lift r V⟩)
    ((show Function.Surjective (t.gradeCut r) from fun V => ⟨_, ht.gradeCut_lift r V⟩).comp
      e.toOrderIso.surjective)
    (h.gap_gradeCut hs ht r)

end OAI.NumberTheory.BSD.MRP.SpanFil

namespace OAI.NumberTheory.BSD.CutRel

variable {L M : Type*} [RankLat L] [RankLat M]

def graph (e : RIso L M) : CutRel L M 1 where
  Rel x y := e x = y
  pos := zero_lt_one
  bot := map_bot _
  top := map_top _
  inf := by rintro _ _ _ _ rfl rfl; exact map_inf _ _ _
  sup := by rintro _ _ _ _ rfl rfl; exact map_sup _ _ _
  len_eq := by rintro _ _ rfl; rw [e.len_eq, one_mul]

variable {c : ℝ} {r : CutRel L M c}
variable {S P : Type} [Fintype S] [Fintype P] {a : Blocks L S} {b : Blocks M S}
variable {x : F L} {y : F M}

theorem BlocksRel.width_scale (h : r.BlocksRel a b) (g : r.FlagsRel x y) (s) :
    b.width y s = c * a.width x s := by
  rw [Blocks.width, Blocks.width, g.pair_scale (h.flag s), g.pair_scale (h.flag (-s)),
    mul_sub, mul_neg]

theorem BlocksRel.pooled_scale (h : r.BlocksRel a b) (g : r.FlagsRel x y)
    (n) (π : S → Equiv.Perm P) :
    b.pooled n π y = c * a.pooled n π x := by
  simp only [Blocks.pooled, h.width_scale g, ← Finset.mul_expect]

end OAI.NumberTheory.BSD.CutRel

namespace OAI.NumberTheory.BSD.MRP.Stencil

variable {C : Stage} [C.Full] {R S : Type}
variable {Y Z : C.Obj} {ok : R → S → Prop} {D : Stencil Y ok} {D' : Stencil Z ok}
variable {e : Y ≅ₒ Z}

/-- A common ambient isomorphism matching ranges in every sector. -/
def Ranges (D : Stencil Y ok) (D' : Stencil Z ok) (e : Y ≅ₒ Z) : Prop :=
  ∀ s, (D.sector s).Ranges (D'.sector s) (e.hom.rIso e.bijective)

theorem Ranges.left (h : D.Ranges D' e) (r) (a) :
    e.hom.map (D.left r a).range = (D'.left r a).range :=
  h a ⟨r, a.property⟩

variable [C.Tensor] [Fintype S] (X : S → C.Obj)

-- Expansion along sectors.
private theorem span_range [DecidableEq S] (D : Stencil Y ok) (r) :
    ((D.span X).incl r).range =
      ⨆ a, (single X a.val).range ⊗ₛ (D.left r a).range := by
  classical
  have h := (sectors (D.sources X r)).cover
  rw [← Hom.map_top, ← h, Hom.map_iSup]
  exact iSup_congr fun a => by
    rw [sectors_block_single, ← Hom.range_comp, D.span_incl_single, Hom.range_tens]

theorem Ranges.span (h : D.Ranges D' e) :
    let f := (Iso.refl (C.pi X)).tens e
    (D.span X).Ranges (D'.span X) (f.hom.rIso f.bijective) := by
  classical
  dsimp only
  intro r
  change ((C.pi X).id ⊗ₕ e.hom).map _ = _
  simp only [span_range, Hom.map_iSup, Hom.map_tens, Hom.id_map, h.left]

variable [LinearOrder R] [Fintype R] {X}

theorem Ranges.exists_layer (h : D.Ranges D' e) (hD : D.Laws X) (hD' : D'.Laws X) (r) :
    ∃ g : RIso (C.pi (D.lanes X r)).Cut (C.pi (D'.lanes X r)).Cut,
      ∀ U : (C.pi X).Cut, g (D.gradeCut U r) = D'.gradeCut U r := by
  obtain ⟨g, hg⟩ := (h.span X).exists_layer hD.valid hD'.valid r
  refine ⟨g, fun U => (hg _).trans (congrArg ((D'.span X).gradeCut r) ?_)⟩
  change ((C.pi X).id ⊗ₕ e.hom).map (Y.tensRight.cut U) = Z.tensRight.cut U
  rw [tensRight_cut, tensRight_cut, Hom.map_tens, Hom.id_map, Hom.map_top, Iso.range_hom]

variable [∀ r s, Decidable (ok r s)]

theorem Laws.gradeCut_block (h : D.Laws X) (r) (a : {s // ok r s}) :
    D.gradeCut ((sectors X).block a.val) r = (sectors (D.lanes X r)).block a := by
  classical
  rw [sectors_block_pi, h.gradeCut_pi, sectors_block_pi]
  refine congrArg Cut.pi (funext fun i => ?_)
  rw [tensRight_cut]
  by_cases hi : i = a
  · rw [ite_eq_left (congrArg Subtype.val hi), ite_eq_left hi, Cut.top_tens_top]
  · rw [ite_eq_right (mt Subtype.ext hi), ite_eq_right hi, Cut.bot_tens]

namespace Ranges

variable (h : D.Ranges D' e) (hD : D.Laws X) (hD' : D'.Laws X)
include h hD hD'

theorem exists_rel (F : (C.pi X).Flt) (r) :
    ∃ j : CutRel _ _ 1,
      j.BlocksRel (sectors (D.lanes X r)) (sectors (D'.lanes X r)) ∧
      j.FlagsRel (D.grade F r) (D'.grade F r) := by
  obtain ⟨g, hg⟩ := h.exists_layer hD hD' r
  refine ⟨.graph g, fun i => ?_, fun t => ?_⟩
  · rw [← hD.gradeCut_block, ← hD'.gradeCut_block]
    exact hg _
  · rw [hD.cut_grade, hD'.cut_grade]
    exact hg _

theorem layer_vol (r) :
    (C.pi (D'.lanes X r)).vol = (C.pi (D.lanes X r)).vol := by
  obtain ⟨j, _⟩ := h.exists_rel hD hD' 0 r
  simpa only [one_mul, total_cut] using j.total_eq

theorem lane_vol (r) (a) :
    (D'.lanes X r a).vol = (D.lanes X r a).vol := by
  obtain ⟨j, b, _⟩ := h.exists_rel hD hD' 0 r
  simpa only [one_mul, len_sectors_block] using j.len_eq (b a)

variable (F : (C.pi X).Flt)

theorem grade_len (r) :
    len (D'.grade F r) = len (D.grade F r) := by
  obtain ⟨_, _, g⟩ := h.exists_rel hD hD' F r
  simpa only [one_mul] using g.len_scale

theorem grade_width (r) (c) :
    (sectors (D'.lanes X r)).width (D'.grade F r) c =
      (sectors (D.lanes X r)).width (D.grade F r) c := by
  obtain ⟨_, b, g⟩ := h.exists_rel hD hD' F r
  simpa only [one_mul] using b.width_scale g c

theorem grade_pooled {P : Type} [Fintype P] (r) (n) (π : _ → Equiv.Perm P) :
    (sectors (D'.lanes X r)).pooled n π (D'.grade F r) =
      (sectors (D.lanes X r)).pooled n π (D.grade F r) := by
  obtain ⟨_, b, g⟩ := h.exists_rel hD hD' F r
  simpa only [one_mul] using b.pooled_scale g n π

theorem bounds {w : ℝ} (hB : D.Bounds F w) : D'.Bounds F w where
  width c := by
    simp only [h.grade_width hD hD', ← e.vol_eq]
    exact hB.width c
  mean z := by
    simp only [h.grade_len hD hD', h.lane_vol hD hD', h.layer_vol hD hD', ← e.vol_eq]
    exact hB.mean z

end Ranges

end OAI.NumberTheory.BSD.MRP.Stencil
