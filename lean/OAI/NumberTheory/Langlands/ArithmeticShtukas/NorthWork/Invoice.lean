module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
import OAI.NumberTheory.Langlands.CatLimit
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Swell.Summit

/-!
Crest of the invoice. Two complementary facts:
* the rank of the plate value has a limit depending just on width for
  root-like seeds, by positivity;
* *any* viewer with eye scale one reads that limit as length.

This lets us vary eye and viewer (even the playbill) with station width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork

open LatticeModifications PIT Supply Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I} {M : Machine I} {D : Type}

def Peak (M : Machine I) (U : UFrame I) (p : Batch M.N) (k : ℝ) : Prop :=
  Tendsto (fun i => (M.bench i).rank (M.value p i)) U.f (𝓝 k)

section
variable [Serre.Available.{0}]

private lemma total {H : I → Heart} (X : ∀ i, (H i).C) {k : ℝ}
    (t : Tendsto (fun i => len (H i).C (X i)) U.f (𝓝 k)) :
    len _ ((U.ranked _).totalObj X) = k := by
  let P := U.ranked (fun i => (H i).C)
  have ok : P.ok X :=
    (U.ranked_ok ..).mpr ⟨_, t.eventually (ge_mem_nhds (lt_add_one k))⟩
  rw [P.totalObj_eq X ok]
  refine tendsto_nhds_unique ((P.tendsto_real (P.obj X ok)).congr (fun i => ?_)) t
  exact ENNReal.toReal_ofReal ((len _).nonneg (X i))

lemma length_of_peak (v : Viewer M) (scale : ∀ i, (v.lamp i).eye.scale = 1)
    (p : Sheet M.N D) {k} (t : Peak M U p.box k) :
    len _ ((v.reader U).obj p) = k := by
  refine total (H := fun i => (v.lamp i).H) (v.obj p.box) (Tendsto.congr ?_ t)
  intro i
  exact ((v.lamp i).eye.len_eval (M.value p.box i) |>.trans (by rw [scale, one_mul])).symm

end

lemma root_rank (U : UFrame I) (M : Machine I) (a : Aglet I) :
    rank M U (a.root M).box = 1 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr fun i => ?_
  exact ((a.root M).weight_box i |>.trans (M.bench i).rank_unit).symm

variable [AddCommGroup D] {ι : Type} {B : Playbill M D ι}

local notation "s" => B.edict.st

lemma peak_uniform (h : B.Setup) (pad : (s).pad = 0)
    (l : Lamps M) {vol}
    (pos : Positive (s).U (s).K (s).F (s).s M.book (fun i => (l i).cost) vol)
    (p : B.edict.Packet) (x : Qty) (w : (s).F.White (x + p.val.tag.width)) :
    ∃ k, ∀ i, (B.grove.sheet i).tag.width = x →
      rank M (s).U (B.grove.sheet i).box = 1 →
      Peak M (s).U (B.plate i p.val).box k := by
  refine ⟨(1 * rank M (s).U p.val.box) *
    vol (fun j => ((x + p.val.tag.width) j : ℝ)), fun i e r => ?_⟩
  subst x
  have ok : B.edict.loom.OK p.val := p.ok
  rw [← r]
  exact (h.stamp.stack_swell (h.parcel i) ok.toParcel h.roles w).crest pad pos

end OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork
