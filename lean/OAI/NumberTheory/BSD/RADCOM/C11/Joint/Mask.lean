module

public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Eval
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet

/-!
# Mask degrees

A scalar column chart regards the grid operators as integral.
Thus it behaves additively on lane cuts. Under the shape condition
`EvalShape`, a box of lane cuts is moved by a chart isometry, so
its degree is preserved and explicitly given by lane widths.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid.Integral
open Sheet Energy Chart

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I Λ : Type}
  {g : Grid W I Λ} {d : Chart W.columnShell ℝ}
  (hg : g.Integral d) (hd : d.Law)
include hg

public lemma on_lane (s) :
    d.Integral W.oneCol W.oneCol (g.lane s).arr :=
  hg.B _

include hd

public lemma lane_reg (s) : d.Reg W.oneCol (g.lane.cut s) :=
  (hg.on_lane s).im hd

public lemma lane_deg (s : Finset Λ) :
    d.deg W.oneCol (g.lane.cut ↑s) =
      ∑ i ∈ s, d.deg W.oneCol (g.lane.cut {i}) := by
  rw [g.lane.cut_finset]
  refine hd.deg_finset_sup trivial (fun i _ => hg.lane_reg hd _) fun i _ =>
    ⟨_,hg.on_lane {i},g.lane.proj _,le_rfl,fun j _ h => ?_⟩
  rw [g.lane.ker_event]
  exact g.lane.cut_mono (Set.singleton_subset_iff.mpr (Ne.symm h))

public lemma sum_lane_deg [Fintype Λ] :
    (∑ i, d.deg W.oneCol (g.lane.cut {i})) = d.d W.oneCol := by
  rw [← hg.lane_deg hd, Finset.coe_univ, g.lane.cut_univ]
  rfl

variable (hc : d.Columns) {c : W.Col}
include hc

lemma of_entries {f} (hf : f :ₒ c.total ⟶ c.total)
    (h : g.GridEntries c f) : d.Integral c c f := by
  refine ((hc.stable c).integral_iff_entries hd (hc.stable c) hf).mpr fun i j => ?_
  obtain ⟨a,u,he⟩ := h i j
  change d.Integral _ _ (c.pr i ⊚ f ⊚ c.inc j)
  rw [he]
  exact (hg.σ a).comp hd (hg.B u)

variable [Fintype Λ] [Fintype I]

public theorem mask_deg {A : Atlas I Λ} {x h} {X : c.total.Lat}
    (ht : g.EvalShape A x h c X) :
    (d.lat c).Reg X ∧
    (d.lat c).deg X =
      ∑ i, d.deg W.oneCol (g.lane.cut {i}) * (h + (A.width i x : ℝ)) := by
  classical
  let := Fintype.ofFinite c.I
  obtain ⟨S,f,hn,hf,hi,he,-,hX⟩ := ht
  have km := (hg.of_entries hd hc hf he).isom hd hi le_rfl
  have kb := hc.stable c
  have kr := fun j => hg.lane_reg hd {i | j ∈ S i}
  change d.Reg _ X.val ∧ d.deg _ X.val = _
  rw [hX, km.deg_map hd (kb.box hd kr), kb.deg_box hd kr]
  refine ⟨km.map hd (kb.box hd kr), ?_⟩
  have coe (j : c.I) :
      {i | j ∈ S i} = (↑({i | j ∈ S i} : Finset Λ) : Set Λ) := by ext; simp
  simp only [coe, hg.lane_deg hd, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  exact_mod_cast hn i

end OAI.NumberTheory.BSD.RADCOM.C11.Grid.Integral
