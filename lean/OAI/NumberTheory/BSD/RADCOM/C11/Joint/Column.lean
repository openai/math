module

public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Repeat
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Echelon
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferScalar
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Charges

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Chart OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory

variable {C : Sheet} [C.Length] [C.Complete] {W : C.Ob}
  {d : Chart W.columnShell ℝ}

private lemma pair_to_rows (A : W.Col) [Fintype A.I]
    (x : A.total.Lat) (y : A.I → W.Lat)
    (hl : len x = ∑ i, len (y i))
    (hm : ∀ u, len (A.rep u ⊓ x) ≤ ∑ i, len (u ⊓ y i))
    (P : F W.Lat) :
    pair (pushF A.rep P) (indic x) ≤ ∑ i, pair P (indic (y i)) := by
  rw [← integral_layer_pair]
  simp only [← integral_layer_pair P]
  rw [← integral_finsetSum _ (fun _ _ => integrable_layer_pair ..)]
  refine integral_mono (integrable_layer_pair ..)
    (integrable_finsetSum _ (fun _ _ => integrable_layer_pair ..)) ?_
  intro t
  simp only [layer, A.embed_rep.toGrade.toPush.cut_pushF, indic, pair_ind, top_inf_eq]
  rw [Finset.sum_sub_distrib]
  refine sub_le_sub (hm (cut P t)) ?_
  split
  · exact hl.ge
  · simp

/-- A regular column cut is dominated (for degree, and pairing with repeated
flags) by an assembly of row cuts. -/
private theorem exists_rows (hc : d.Columns) (hd : d.Law)
    (A : W.Col) [Fintype A.I]
    {x : A.total.Lat} (hx : (d.lat A).Reg x) :
    ∃ y : A.I → W.Lat, (∀ i, d.single.Reg (y i)) ∧
      len x = ∑ i, len (y i) ∧ (d.lat A).deg x ≤ ∑ i, d.single.deg (y i) ∧
      ∀ P, pair (pushF A.rep P) (indic x) ≤ ∑ i, pair P (indic (y i)) := by
  let U := fun i => (A.stack.pr i).map (A.stack.echelon x)
  have le (i) : U i ≤ (A.stack.part i).full := by
    rw [← (A.stack.pr_on i).tgt]
    exact Arr.map_le_full ..
  have e : A.stack.box U = A.stack.echelon x := A.stack.split_echelon x.2
  let y : A.I → W.Lat := fun i => ⟨U i, A.part i ▸ le i⟩
  have hs := hc.stable A
  have r := (hs.reg_box_iff hd le).mp (e.symm ▸ hs.echelon hd hx)
  have hl : len x = ∑ i, len (y i) := by
    change len x.val = ∑ i, len (U i)
    rw [← A.stack.len_box le, e, A.stack.len_echelon x.2]
  refine ⟨y,r,hl, ?_,pair_to_rows A x y hl ?_⟩
  · refine (hs.le_echelon hd hx).trans ?_
    rw [← e, hs.deg_box hd r]
    exact le_rfl
  · intro z
    change len ((A.rep z).val ⊓ x.val) ≤ ∑ i, len (z.val ⊓ U i)
    have ez : A.stack.echelon (A.rep z).val = (A.rep z).val :=
      (A.stack.split_box _).echelon_eq
    have hg := A.stack.gap_echelon (A.rep z).2 x
    rw [ez, gap, gap, sub_le_sub_iff_left] at hg
    rw [← A.stack.len_box (fun i => inf_le_right.trans (le i)), A.stack.box_inf, e]
    exact hg

open Deg

private theorem rep_transfer (hc : d.Columns) (hd : d.Law)
    (A : W.Col) [Nonempty A.I] :
    d.single.Transfer ((d.lat A).restrict (· ∈ range A.rep)) (Nat.card A.I) A.rep where
  toEmbed := A.embed_rep
  pos := by exact_mod_cast Nat.card_pos
  iff x := by
    have h := (hc.stable A).reg_box_iff hd (U := fun _ => x.val)
      (fun i => by rw [A.part]; exact x.2)
    exact ⟨fun hx => (h.mp hx.1) (Classical.ofNonempty),
      fun hx => ⟨h.mpr fun _ => hx, mem_range_self _⟩⟩
  deg {x} hx := by
    let := Fintype.ofFinite A.I
    refine ((hc.stable A).deg_box hd (U := fun _ => x.val) (fun _ => hx)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rfl
  range hx := hx.2

public theorem Chart.Columns.opt_repeat_charges
    {ι : Type*} [Fintype ι] (hc : d.Columns) (hd : d.Law)
    (A : W.Col) [Nonempty A.I]
    (f : ι → F W.Lat) {a : ι → ℝ} (ha : 0 ≤ a)
    (hr : (d.single.charges f a).EFin)
    (hs : ((d.lat A).charges (pushF A.rep ∘ f) a).EFin) :
    ((d.lat A).charges (pushF A.rep ∘ f) a).opt =
      pushF A.rep (d.single.charges f a).opt := by
  let := Fintype.ofFinite A.I
  let D := d.single.charges f a
  let E := (d.lat A).charges (pushF A.rep ∘ f) a
  let K := E.restrict (· ∈ range A.rep)
  have ht : D.Transfer K (Nat.card A.I) A.rep := (rep_transfer hc hd A).charges f a
  have hk := ht.eFin.mpr hr
  have sub : K.Subdegree E := subdegree_restrict _ _

  -- Finite calls do not change upon restricting to repetitions.
  have hcall (t) : E.H t ≤ K.H t := by
    rw [ht.H]
    refine hs.feasible.H_le_iff.mpr fun x hx => ?_
    obtain ⟨y,r,l,b,p⟩ := exists_rows hc hd A (x := x) hx
    calc
      _ ≤ ∑ i, D.score t (y i) := by
        rw [score, l, Finset.mul_sum]
        unfold D
        simp only [score, deg_charges, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        refine sub_le_sub_right (add_le_add b ?_) _
        conv_rhs => rw [Finset.sum_comm]
        simp only [smul_eq_mul, ← Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p (f i)) (ha i)
      _ ≤ ∑ _i : A.I, D.H t := Finset.sum_le_sum fun i _ => hr.score_le_H t (r i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

  have he : K.energy = E.energy := by
    refine le_antisymm sub.energy_le ?_
    rw [← hs.coe_s, ← hk.coe_s, EReal.coe_le_coe_iff]
    exact hs.s_mono hk hcall (fun t => sub_le_sub_right (hcall t) _)
  exact (sub.opt hk.toEBase hs he).symm.trans (ht.opt hr)

end OAI.NumberTheory.BSD.RADCOM
