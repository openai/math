module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CashCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control

/-! Control of buffers and width adjustments. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {r : I → Ribbon} {C : Context} {v : I → Place ℚ}
  {b : I → ℝ → ℝ}

/-- Family of leaf occurrences. -/
abbrev Fringe (r : I → Ribbon) := {x : I × ℝ // x.2 ∈ (r x.1).leaves}

lemma fringe_sum {f : I → ℝ → ℝ} (card : ExpLin u (fun i => (r i).leaves.card))
    (hf : ExpLin (fun x : Fringe r => u x.1.1) (fun x => f x.1.1 x.1.2)) :
    ExpLin u (fun i => ∑ x ∈ (r i).leaves, f i x) := by
  obtain ⟨A,_,h⟩ := hf.bound
  refine (card.mul (((Lin.const u 1).add (Lin.refl u).abs).const_mul A).exp).of_le' ?_
  intro i
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _ ∈ (r i).leaves, Real.exp (A * (1 + |u i|)) :=
             Finset.sum_le_sum fun x hx => h ⟨(i,x),hx⟩
       _ = _ := by simp

/-- Reciprocal gap control for activation of all leaves. -/
def Gapped (u : I → ℝ) (r : I → Ribbon) : Prop :=
  ExpLin (fun x : Fringe r => u x.1.1)
    (fun x => let i := x.1.1; let j := x.1.2; ((r i).width j - ((r i).star.spoke j).mass)⁻¹)

namespace Geo

lemma fringe (g : Geo u r) :
    Spoke.Ctrl (fun x : Fringe r => u x.1.1) (fun x => (r x.1.1).star.spoke x.1.2) :=
  (g.comp (fun x : Fringe r => x.1.1)).spoke (fun x => x.2)

lemma buffer (g : Geo u r) (card : ExpLin u (fun i => (r i).leaves.card)) :
    ExpLin u (fun i => (r i).buffer) :=
  have G := g.comp (fun x : Fringe r => x.1.1)
  fringe_sum card (g.fringe.cash G.scale G.inv_scale (G.width _))

lemma ceil (g : Geo u r) (card : ExpLin u (fun i => (r i).leaves.card)) (C) :
    ExpLin u (fun i => (r i).ceil C) :=
  ((g.margin C).add (g.buffer card)).sub (g.width _)

lemma floor (g : Geo u r) (card : ExpLin u (fun i => (r i).leaves.card)) (C) :
    ExpLin u (fun i => (r i).floor C) :=
  ((g.margin C).add (g.buffer card)).neg.sub (g.width _)

lemma bonus (g : Geo u r) (card : ExpLin u (fun i => (r i).leaves.card)) (gap : Gapped u r) :
    ExpLin u (fun i => (r i).bonus) :=
  have G := g.comp (fun x : Fringe r => x.1.1)
  fringe_sum card (g.fringe.bonus (G.width _) gap)

lemma resetFee (g : Geo u r) (card : ExpLin u (fun i => (r i).leaves.card))
    (hv : ExpLin u (fun i => (v i).size))
    (hb : ExpLin (fun x : I × ℝ => u x.1) (fun x => b x.1 x.2)) :
    ExpLin u (fun i => (r i).resetFee (v i) (b i)) :=
  have G := g.comp (fun x : Fringe r => x.1.1)
  fringe_sum card (g.fringe.toll (hv.comp _) (((hb.comp Subtype.val).sub
    (G.width _)).min (.const ..)))

lemma widths (g : Geo u r) : ExpLin (fun x : I × ℝ => u x.1) (fun x => (r x.1).width x.2) :=
  g.bases.pole_mass

lemma reset (g : Geo u r) (hv : ExpLin u (fun i => (v i).size))
    (hb : ExpLin (fun x : I × ℝ => u x.1) (fun x => b x.1 x.2)) :
    Geo u (fun i => (r i).reset (v i) (b i)) :=
  ⟨g.bases.add ((Controlled.pole_atBase (hv.comp Prod.fst)).pole_smul (hb.sub g.widths)),
   g.edges,g.coeff,g.scale,g.inv_scale⟩

lemma targets (g : Geo u r) :
    ExpLin (fun x : I × ℝ => u x.1) (fun x => (r x.1).target x.2) := by
  refine (g.edges.mass.ite (fun x => x.2 ∈ (r x.1).leaves) g.widths).congr ?_
  intro x
  by_cases h : x.2 ∈ (r x.1).leaves
  · rw [ite_eq_left h, edge_of_mem _ h, target_leaf _ h]
  · rw [ite_eq_right h, target_off _ h]

lemma raised (g : Geo u r) :
    ExpLin (fun x : I × ℝ => u x.1) (fun x => (r x.1).raised x.2) := by
  refine ((g.widths.max (g.edges.mass.add (g.scale.comp Prod.fst))).ite
    (fun x => x.2 ∈ (r x.1).leaves) g.widths).congr ?_
  intro x
  by_cases h : x.2 ∈ (r x.1).leaves
  · rw [ite_eq_left h, edge_of_mem _ h, raised_leaf _ h]
  · rw [ite_eq_right h, raised_off _ h]

lemma adjust (g : Geo u r) (hv : ExpLin u (fun i => (v i).size)) :
    Geo u (fun i => (r i).adjust (v i)) :=
  g.reset hv g.targets

lemma raise (g : Geo u r) (hv : ExpLin u (fun i => (v i).size)) :
    Geo u (fun i => (r i).raise (v i)) :=
  g.reset hv g.raised

lemma raiseFee (g : Geo u r) (card : ExpLin u (fun i => (r i).leaves.card))
    (hv : ExpLin u (fun i => (v i).size)) :
    ExpLin u (fun i => (r i).raiseFee (v i)) :=
  (g.raise hv).resetFee card hv g.widths

lemma gapped_raise (g : Geo u r) (hp : ∀ i, 0 < (r i).scale) (v : I → Place ℚ) :
    Gapped u (fun i => (r i).raise (v i)) := by
  unfold Gapped
  refine (g.inv_scale.comp _).of_le' ?_
  rintro ⟨⟨i,x⟩,hx⟩
  simp only [Ribbon.raise, width_reset, star_reset]
  have h := (r i).gap_raised hx
  rw [abs_of_pos (inv_pos.mpr ((hp i).trans_le h))]
  simpa only [one_div] using one_div_le_one_div_of_le (hp i) h

end Geo
namespace Ctrl


lemma buffer (g : Ctrl C u r) : ExpLin u (fun i => (r i).buffer) :=
  g.toGeo.buffer g.leaves_card.expLin

lemma ceil (g : Ctrl C u r) : ExpLin u (fun i => (r i).ceil C) :=
  g.toGeo.ceil g.leaves_card.expLin C

lemma floor (g : Ctrl C u r) : ExpLin u (fun i => (r i).floor C) :=
  g.toGeo.floor g.leaves_card.expLin C

lemma bonus (g : Ctrl C u r) (gap : Gapped u r) : ExpLin u (fun i => (r i).bonus) :=
  g.toGeo.bonus g.leaves_card.expLin gap

lemma reset_of (g : Ctrl C u r) (hv : ExpLin u (fun i => (v i).size))
    (hb : ExpLin (fun x : I × ℝ => u x.1) (fun x => b x.1 x.2))
    (e : ∀ i x, x ∉ (r i).star.face → b i x = (r i).width x) :
    Ctrl C u (fun i => (r i).reset (v i) (b i)) :=
  g.of_axes (g.toGeo.reset hv hb)
    (fun i => (g.valid i).reset _ _ (e i)) (fun i => (live_reset _ _ _ (e i)).subset)

lemma adjust (g : Ctrl C u r) (hv : ExpLin u (fun i => (v i).size)) :
    Ctrl C u (fun i => (r i).adjust (v i)) :=
  g.reset_of hv g.toGeo.targets fun i => (r i).target_outside

lemma raise (g : Ctrl C u r) (hv : ExpLin u (fun i => (v i).size)) :
    Ctrl C u (fun i => (r i).raise (v i)) :=
  g.reset_of hv g.toGeo.raised fun i => (r i).raised_outside

lemma raiseFee (g : Ctrl C u r) (hv : ExpLin u (fun i => (v i).size)) :
    ExpLin u (fun i => (r i).raiseFee (v i)) :=
  g.toGeo.raiseFee g.leaves_card.expLin hv

lemma gapped_raise (g : Ctrl C u r) (v : I → Place ℚ) :
    Gapped u (fun i => (r i).raise (v i)) :=
  g.toGeo.gapped_raise (fun i => (g.valid i).pos) v

end Ctrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
