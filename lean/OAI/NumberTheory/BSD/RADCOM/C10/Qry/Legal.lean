module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Legal covariances

Openness and upward closure; preservation under restricting both anchors and pins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology

variable {I I' : Type} [Finite I] [Finite I']

namespace Pins

variable {P : Pins I} {X Y : HMat I}

theorem Legal.mono (h : P.Legal X) (hXY : X ≤ Y) : P.Legal Y :=
  legal_iff.mpr ⟨h.base_pos, h.margin.of_le (sub_le_sub_right hXY _)⟩

theorem Legal.floor_le (h : P.Legal X) : P.floor ≤ X :=
  sub_nonneg.mp h.margin.nonneg

theorem Legal.pos (h : P.Legal X) : X.PosDef :=
  h.base_pos.inv.of_le h.floor_le

theorem Legal.eventually (h : P.Legal X) : ∀ᶠ Y in 𝓝 X, P.Legal Y := by
  filter_upwards [(tendsto_id.sub tendsto_const_nhds).eventually h.margin.eventually]
    with Y hY using legal_iff.mpr ⟨h.base_pos, hY⟩

theorem isOpen_legal (P : Pins I) : IsOpen { X | P.Legal X } :=
  isOpen_iff_mem_nhds.mpr fun _ h => Legal.eventually h

@[simp] lemma base_empty : (empty I).base = 1 := by
  unfold base empty
  change 1 - (0 : QMat I Empty).cov = 1
  hmat

@[simp] lemma floor_empty : (empty I).floor = 1 := by
  rw [floor, base_empty]
  hmat [(HMat.posDef_one (ι := I)).mul_inv]

@[simp] lemma legal_empty : (empty I).Legal X ↔ (X - 1).PosDef := by
  simp [legal_iff, HMat.posDef_one]

lemma base_map_select (P : Pins I) (f : I ↪ I') :
    (P.map f).base.select f = P.base := by
  rw [base, base]
  change (1 - ((QMat.select f).adj * P.mat).cov).select f = _
  hmat [QMat.select_mul_adj f.injective]

private lemma map_mul_inv (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) :
    (P.map f).base.mat * (1 + (P.floor - 1).pull (QMat.select f)).mat = 1 := by
  have hu : (1 - P.mat.cov).mat * P.floor.mat = 1 := h.mul_inv
  change (1 - ((QMat.select f).adj * P.mat).cov).mat * _ = _
  hmat [hu, QMat.select_mul_adj f.injective]

lemma base_map_pos (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) : (P.map f).base.PosDef := by
  rw [HMat.posDef_iff_nonneg_and_isUnit]
  constructor
  · let F := QMat.select f
    have : (P.map f).base = P.base.pull F + (1 - F.adj * F).cov := by
      change 1 - (F.adj * P.mat).cov = (1 - P.mat.cov).pull F + _
      unfold F
      hmat [QMat.select_mul_adj f.injective]
    rw [this]
    exact add_nonneg (HMat.pull_nonneg h.nonneg _) (QMat.cov_nonneg _)
  · have h1 := map_mul_inv P f h
    exact ⟨⟨_, _, h1, by hmat [h1]⟩, rfl⟩

lemma floor_map_formula (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) :
    (P.map f).floor = 1 + (P.floor - 1).pull (QMat.select f) :=
  HMat.ext (QMat.inv_eq_of_mul_eq_one (map_mul_inv P f h))

lemma floor_map_select (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) :
    (P.map f).floor.select f = P.floor := by
  rw [floor_map_formula P f h]
  hmat [QMat.select_mul_adj f.injective]

end Pins

variable {P : Pins I} {P' : Pins I'} {X' : HMat I'}

namespace PinEmb

variable (e : PinEmb P P')

lemma base_le_map : P'.base ≤ (P.map e.anc).base := by
  rw [← sub_nonneg]
  let F := QMat.select e.pin
  suffices (P.map e.anc).base - P'.base = (P'.mat * (1 - F.adj * F)).cov by
    rw [this]
    exact QMat.cov_nonneg _
  change (1 - ((QMat.select e.anc).adj * P.mat).cov) - (1 - P'.mat.cov) = _
  rw [← e.compat]
  unfold F
  hmat [QMat.select_mul_adj e.pin.injective]

include e
lemma base_pos (h : P'.base.PosDef) : P.base.PosDef := by
  rw [← P.base_map_select e.anc]
  exact (h.of_le e.base_le_map).select e.anc.injective

lemma floor_le (h : P'.base.PosDef) : P.floor ≤ P'.floor.select e.anc := by
  rw [← P.floor_map_select e.anc (e.base_pos h)]
  exact HMat.select_mono _ (h.inv_anti e.base_le_map)

end PinEmb

theorem Pins.Legal.select (h : P'.Legal X') (e : PinEmb P P') :
    P.Legal (X'.select e.anc) := by
  rw [legal_iff]
  refine ⟨e.base_pos h.base_pos, (h.margin.select e.anc.injective).of_le ?_⟩
  rw [show (X' - P'.floor).select e.anc = X'.select e.anc - P'.floor.select e.anc by hmat]
  exact sub_le_sub_left (e.floor_le h.base_pos) _

end OAI.NumberTheory.BSD.RADCOM.C10
