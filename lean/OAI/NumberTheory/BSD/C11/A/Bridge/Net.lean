module

public import OAI.NumberTheory.BSD.C11.A.Bridge.GradeAPI
public import OAI.NumberTheory.BSD.C11.Mural.Degree

/-! Net grading version of Bridge transfer. -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {D : Degree L} {H : Degree M}
variable {ι : Type} [PartialOrder ι]

lemma Degree.FullEmbedding.symm_iso {e : RIso L M} (h : D.FullEmbedding H e) :
    H.FullEmbedding D e.symm where
  embed := e.symm.embed
  reg x := by rw [← h.reg, e.apply_symm_apply]
  d x := by rw [← h.d, e.apply_symm_apply]
  surj _ := ⟨_, e.symm_apply_apply _⟩

namespace Net

variable (N : Net ι L) (f : BoundedLatticeHom L M)

/-- Map of a canonical grading cell. -/
def cellMap (i : ι) (x : N.Cell i) : (N.map f).Cell i :=
  ⟨f x, OrderHomClass.mono f x.2.1, OrderHomClass.mono f x.2.2⟩

theorem cellMap_val (i : ι) (x : N.Cell i) : (N.cellMap f i x).1 = f x := rfl

theorem cellMap_embed (hf : Embed 1 f) (i) : Embed 1 (N.cellMap f i) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ h := hf.mono h
  len_eq x := by rw [len_Icc, len_Icc, cellMap_val, map_lo, hf.len_eq, hf.len_eq, mul_sub]
  inf _ _ := Subtype.ext (hf.inf _ _)

variable [Fintype ι]

/-- Map of graded lattices in canonical cells. -/
def pieces : N.Gr → (N.map f).Gr :=
  C11.stackCuts (N.cellMap f)

theorem pieces_embed (hf : Embed 1 f) : Embed 1 (N.pieces f) :=
  C11.embed_stackCuts (N.cellMap_embed f hf)

omit [Fintype ι] in
theorem pieces_val (x : N.Gr) (i) : (N.pieces f x i).1 = f (x i) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pieces_grading_symm (hf : Embed 1 f) (x : N.grading.Gr) :
    (N.map f).grEquiv.symm (N.grading.pieces hf.toPush x) =
      N.pieces f (N.grEquiv.symm x) := by
  refine WProd.ext fun i => Subtype.ext ?_
  rw [pieces_val, grEquiv_symm_apply, cellEquiv_symm_val, grEquiv_symm_apply,
    cellEquiv_symm_val, map_hi, hf.inf]
  rfl

/-- Convenient wrapper to control `order` index inference through linearization. -/
abbrev idxEquiv : ι ≃ N.grading.I := @order ι

theorem total_idxCell (i : ι) : total (N.grading.Cell (N.idxEquiv i)) = N.wt i :=
  N.total_grading_cell i

theorem Flat.idx_cellMean {N : Net ι L} (hn : N.Flat D) (i : ι) :
    D.cellMean N.grading (N.idxEquiv i) = N.dw D i / N.wt i :=
  hn.grading_cellMean i

theorem Flat.fullEmbedding_grEquiv_symm {N : Net ι L}
    (hn : N.Flat D) (s : ι → ℝ) :
    (D.gShift hn.gradingRegular (s ∘ N.idxEquiv.symm)).FullEmbedding (N.gShift hn s) N.grEquiv.symm :=
  (hn.fullEmbedding_grEquiv s).symm_iso

end Net

namespace C11

variable (f : BoundedLatticeHom L M) {N : Net ι L}

theorem Matches.flat_map (ha : Matches f D H) (hn : N.Flat D) :
    (N.map f).Flat H where
  diamond s t := by
    rw [Net.map_apply, Net.map_apply]
    obtain ⟨hx, hy, e⟩ := hn.diamond s t
    refine ⟨(ha _ hx).1, (ha _ hy).1, ?_⟩
    rw [← map_inf, ← map_sup, (ha _ hx).2, (ha _ hy).2,
      (ha _ (D.reg_inf hx hy)).2, (ha _ (D.reg_sup hx hy)).2]
    exact e

variable [Fintype ι]

theorem Matches.grade_net (ha : Matches f D H) (hf : Embed 1 f)
    (hn : N.Flat D) (s : ι → ℝ) :
    Matches (N.pieces f) (N.gShift hn s)
      ((N.map f).gShift (ha.flat_map f hn) s) :=
  (ha.grade hf hn.gradingRegular (s ∘ N.idxEquiv.symm)).transfer
    (hn.fullEmbedding_grEquiv_symm s)
    (((ha.flat_map f hn).fullEmbedding_grEquiv_symm s).escort)
    (fun x _ => N.pieces_grading_symm f hf x)

theorem Bridge.cost_grading (hn : N.Flat D) (β c : ℝ) (s : ι → ℝ) :
    cost D β c N.grading (s ∘ N.idxEquiv.symm) =
      c + (1-β) * ∑ i, N.wt i * ((N.dw D i / N.wt i + s i)^2 - (N.dw D i / N.wt i)^2) := by
  unfold cost
  symm
  refine congrArg (fun v => c + (1-β)*v) (Fintype.sum_equiv N.idxEquiv _ _ fun i => ?_)
  rw [N.total_idxCell i, hn.idx_cellMean i, Function.comp_apply,
    Equiv.symm_apply_apply]

end C11

namespace C11.BridgeGrade

variable {L M : Type 1} [RankLat L] [RankLat M]
variable {D : Degree L} {H : Degree M}
variable (f : BoundedLatticeHom L M)
variable [Fintype ι]

theorem grade_net [BridgeGrade]
    {N : Net ι L} {β c : ℝ}
    (hb : Bridge f D.reg D H β c) (hf : Embed 1 f)
    (ha : Matches f D H) (hβ : 0 < β)
    (hn : N.Flat D) (s : ι → ℝ) :
    Bridge (N.pieces f) (N.gShift hn s).reg
      (N.gShift hn s) ((N.map f).gShift (ha.flat_map f hn) s) β
      (Bridge.cost D β c N.grading (s ∘ N.idxEquiv.symm)) :=
  transfer (grade hb hf ha hβ hn.gradingRegular _)
    (N.grading.pieces_embed hf) (N.pieces_embed f hf) hβ
    (hn.fullEmbedding_grEquiv_symm s)
    (((ha.flat_map f hn).fullEmbedding_grEquiv_symm s).escort)
    (fun x _ => N.pieces_grading_symm f hf x)

end C11.BridgeGrade
end OAI.NumberTheory.BSD
