module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Latch

/-!
# A carousel of paired port reads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Filter
open scoped Ac _root_.Topology

attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {χ : Chime T.K d}

namespace Glow

variable {D : Desire T} (g : Glow D.q χ (Pole.width D.M))

variable [HaveManyScalars] [SetupPricesAPI] [PennantAPI]

lemma masks {Z} (p : g.Plate Z) {f}
    (h : ∀ j, (drop D.q f).Rect (p.x j).slot (p.y j).slot) :
    p.Masks f := by
  intro t x hx
  apply Mor.mem_ker.mpr
  rw [← Mor.aid_apply (p.scan t _),← p.bathCut.total,Mor.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Mor.seq_apply, ← Mor.seq_apply (p.scan _), p.scan_proj]
  have e : g.seam f t ≤ ((p.x j).read t.1 ⊗ₐ (p.y j).read t.2).ker := by
    have k : g.seam f t ≤ Sb.boxPlus ((p.x j).read t.1).ker ((p.y j).read t.2).ker := by
      rw [(p.x j).ker_read,(p.y j).ker_read]
      exact (g.deck t.1).J_le (g.deck t.2) (h j)
    apply k.trans
    conv_rhs => rw [← Mor.pull_bot]
    rw [Sb.boxPlus, ← Mor.push_le_iff, Mor.push_sup, ← Sb.tensor_top, ← Sb.top_tensor,
      Sb.push_tensor, Sb.push_tensor, Mor.push_ker, Mor.push_ker,
      Sb.bot_tensor,Sb.tensor_bot,sup_idem]
  rw [Mor.mem_ker.mp (e hx)]
  simp

open ED.Code
variable [SecondCountableTopology T.K] [PriorAPI]
  [Jet.SetupAPI] [TorsionData] [TorsionLaws] [PencilExtension.{0}]
  [Phases] [PhaseLaws] [UnaryLaws]

def Crisp {Z} (p : g.Plate Z) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∀ l, (l.Valid ∧ l.cost χ.weight < δ) →
    p.platen.Resolves (g.master.prior (δ • Pole.pin T.K Pin.H)) (fun c => g.hue c l)

lemma crisp {Z} (p : g.Plate Z) {n : ℕ} (hn : 0 < n)
    {a : Fin n → Stripe D.q (Pole.width D.M/n)}
    (sep : Pairwise (fun i j => Apart (a i).f (a j).f))
    (h : ∀ i, ∃ j, (p.y j).slot = (a i).slot) :
    g.Crisp p := by
  intro δ hδ l hl
  have v : Pole.Valid D.q (δ • Pole.pin T.K Pin.H) :=
    Pole.valid_pin_H.smul hδ.le
  refine p.resolves hl.1 (g.wire v).filtering (fun x hx hy =>
    Stripe.extinguish _ (g.deck_pos _).le a sep (fun i => ?_) v hx ?_ ?_)
  · obtain ⟨j,eq⟩ := h i
    have k := hy j
    rw [eq] at k
    exact k
  · intro i x
    left
    rw [Pole.depth_apply v.nonneg]
    change δ • (0:ℝ) = 0
    exact smul_zero _
  · change Pole.width D.M + g.D.shift (g.liftStep l).val ≤ _
    rw [g.lift_val,g.shift_band,mul_div_cancel₀ _ (by positivity)]
    simpa [add_comm] using (add_le_add_right hl.2.le (Pole.width D.M))

variable [HaveEdgeGeometry] [ParadeAPI] [Division.Laws]

lemma carousel {R} (price : g.Prices R)
    (s : Shelf T.K) (hf : GentleAt D.q s.f) (hw : Narrow s.f)
    (hn : 0 < s.n)
    (ht : 0 < s.t (Pole.width D.M)) (hs : s.t (Pole.width D.M) ≤ 1)
    (he : s.t (Pole.width D.M) < s.f.mass)
    (F : AF B.R.G B.R.G) {I : Type} [Finite I] (S : I → Sb (F g.master.space)) :
    ∃ p : g.Plate (g.line s).obj, p.Masks s.f ∧ p.Cork (g.line s).incl ∧
      g.Crisp p ∧ ∀ i, p.platen.Sharp F (S i) := by
  obtain ⟨m,hm,a,b,xa,xb,xv,pair⟩ :=
    caravan hf hw ht he D.width_pos (trim D (s.t (Pole.width D.M))).depth
  choose x ex dx using fun i => g.latched price ht hs (a i) (xv i)
  have span : Spans s.n (fun i => (x i).read g.root) := fun r =>
    g.split hn (fun i => x (r i)) (fun _ _ e => xa (r.injective.ne e)) (fun _ => ex _)
  have hs := eventually_all.mpr fun i => span.rank hn F (S i)
  let e := Set.Infinite.natEmbedding _ (frequently_cofinite_iff_infinite.mp hs.frequently)
  let r : Fin m ↪ ℕ :=
    ⟨fun i => (e i).val,Subtype.val_injective.comp (e.injective.comp Fin.val_injective)⟩
  choose Z y ey using fun i => g.attach price (b (r i))

  have sep : Pairwise (fun i j => Apart (b (r i)).f (b (r j)).f) :=
    fun _ _ e => xb (r.injective.ne e)
  obtain ⟨c,cut⟩ := g.split hm y sep ey
  let p : g.Plate (g.line s).obj :=
    { J := Fin m
      blocks := Z
      cut := c
      x := fun i => x (r i)
      y := y
      match_cut := congrFun cut }
  refine ⟨p,g.masks _ ?_,fun _ => dx _,g.crisp p hm sep (fun i => ⟨i,ey i⟩),
    fun i (j : Fin m) => (e j).property i⟩
  intro j
  rw [show (p.x j).slot = _ from ex (r j),show (p.y j).slot = _ from ey j]
  exact pair _

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
