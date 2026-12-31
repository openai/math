module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Toll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe

/-!
# Probe toll, lowering to a common root

Writing the finite-stage raw probe as an expanded rectangle, its
cost is recovered by deletion. At root width, the seam itself lies
in each slot wall, so cost is bounded by the seam toll.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Join
open scoped Ac

namespace Toll

variable {B : Base} [B.Valid] {T : Tower B}
  {qx qy q : LieQuotient T.K}

/-- Delete independent starting priors, and lower to a common level. -/
lemma move [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] [PriorAPI]
    (tr : TransitLaw T)
    (X : Deck qx) (Y : Deck qy) (hq : q ≤ qx) (hr : q ≤ qy)
    {a b : Pole T.K} (ha : Pole.Valid qx a) (hb : Pole.Valid qy b)
    {d : ℝ} (hx : X.free a = d) (hy : Y.free b = d) (hd : 0 ≤ d) :
    ∃ X' Y' : Deck q, X'.w = d ∧ Y'.w = d ∧
      ∃ L : Link _ _, ∀ {x y : Pole T.K}, Pole.Valid q x → Pole.Valid q y →
        L.rel (X.box Y (a + x) (b + y)) (X'.box Y' x y) := by
  have ux : 0 ≤ X.w := ha.width_nonneg.trans (sub_nonneg.mp (hd.trans hx.ge))
  have uy : 0 ≤ Y.w := hb.width_nonneg.trans (sub_nonneg.mp (hd.trans hy.ge))
  let X' := X.resize d
  let Y' := Y.resize d
  obtain ⟨L,hL⟩ := tr.remote X Y Y' ux uy hd hb .zero (by simpa [Y'])
  obtain ⟨M,hM⟩ := tr.remote Y' X X' hd ux hd ha .zero (by simpa [X'])
  simp only [zero_add] at hL hM
  let M' := ((M.into (tBraid _ _)).rev.into (tBraid _ _)).rev
  refine ⟨X'.lower hq, Y'.lower hr, rfl, rfl, L.trans M', ?_⟩
  intro x y vx vy
  refine (hL (ha.add (vx.of_le hq)) (vy.of_le hr)).trans ?_
  change M.rel ((tBraid _ _).hom.push _) ((tBraid _ _).hom.push _)
  unfold Deck.box
  rw [X'.lower_prior hd hq vx, Y'.lower_prior hd hr vy,
    Sb.braid_push_tensor, Sb.braid_push_tensor]
  exact hM (vy.of_le hr) (vx.of_le hq)

variable {H : Type} [Fintype H] (f : Profile T.K)

/-- A pair of hook decrements, testing at the common level. -/
structure Fang (q : LieQuotient T.K) (f : Profile T.K) where
  x : Anchor T.K
  y : Anchor T.K
  xpos : 0 ≤ x
  ypos : 0 ≤ y
  xon : OnLevel q x
  yon : OnLevel q y
  test : (drop q f).Rect (drop q (Anchor.profile xpos)) (drop q (Anchor.profile ypos))

def row (e g : Pole T.K) (a : H → Anchor T.K) : Node H → Pole T.K
  | .root => 0
  | .coin => (e ⊔ g) - e
  | .mark => (e ⊔ g) - g
  | .hook i => Pole.anchor (a i)

variable {f}
variable {e g : Pole T.K}
variable (he : Pole.Fits q e) (hg : Pole.Fits q g)
variable (t : H → Fang q f)

def xrow (e g : Pole T.K) := row e g (fun i ↦ (t i).x)
def yrow (e g : Pole T.K) := row e g (fun i ↦ (t i).y)

include he hg in
omit [B.Valid] [Fintype H] in
lemma rows (i) : Pole.Valid q (xrow t e g i) ∧ Pole.Valid q (yrow t e g i) := by
  have h := he.sup hg
  cases i with
  | root => exact ⟨.zero, .zero⟩
  | coin => exact ⟨h.diff he le_sup_left, h.diff he le_sup_left⟩
  | mark => exact ⟨h.diff hg le_sup_right, h.diff hg le_sup_right⟩
  | hook i => exact ⟨(Pole.valid_anchor _).mpr ⟨(t i).xon,(t i).xpos⟩,
      (Pole.valid_anchor _).mpr ⟨(t i).yon,(t i).ypos⟩⟩

def rootProbe (e g : Pole T.K) (X Y : Deck q) :
    Probe H (Sb (X.space ⊗ₒ Y.space)) :=
  fun i j ↦ X.box Y (xrow t e g i) (yrow t e g j)

variable [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] [PriorAPI]

lemma root_bound (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) :
    (rootProbe t e g X Y).cost ≤ X.toll Y f (e ⊔ g) e g := by
  suffices X.J Y f ≤ (rootProbe t e g X Y).veil from gap_anti_right this _
  apply Probe.le_veil.mpr
  constructor
  · change _ ≤ (X.prior 0).tensor (Y.prior 0)
    simp [X.prior_zero hx, Y.prior_zero hy]
  intro i
  change _ ≤ (X.prior (Pole.anchor (t i).x)).tensor (Y.prior 0) ⊔
    (X.prior 0).tensor (Y.prior (Pole.anchor (t i).y))
  rw [X.prior_zero hx, Y.prior_zero hy, X.prior_anchor hx (t i).xpos,
    Y.prior_anchor hy (t i).ypos, Sb.tensor_top, Sb.top_tensor]
  exact X.J_le Y (t i).test

include he hg in
/-- Cost bound on the actual probe if its rows are given by the
expanded rectangle. -/
lemma Bound.probe {r : ℝ} (h : Bound q f e g r)
    (tr : TransitLaw T)
    (X : Deck qx) (Y : Deck qy) (hq : q ≤ qx) (hr : q ≤ qy)
    {a b : Pole T.K} (ha : Pole.Valid qx a) (hb : Pole.Valid qy b)
    (hx : X.free a = Pole.width (e ⊔ g)) (hy : Y.free b = Pole.width (e ⊔ g))
    (he' : 0 ≤ Pole.width e)
    {w : Probe H (Sb (X.space ⊗ₒ Y.space))}
    (hw : ∀ i j, w i j = X.box Y (a + xrow t e g i) (b + yrow t e g j)) :
    w.cost ≤ r := by
  have hd := he'.trans (Pole.width_mono (le_sup_left (b := g)))
  obtain ⟨X',Y',vx,vy,L,hL⟩ := move tr X Y hq hr ha hb hx hy hd
  have rel (i j) : L.rel (w i j) (rootProbe t e g X' Y' i j) := by
    rw [hw]
    exact hL (rows he hg t i).1 (rows he hg t j).2
  obtain ⟨p,v⟩ := Probe.rel _ L.pairSup L.pairInf rel
  rw [Probe.cost, p.gap_eq v]
  exact (root_bound t X' Y' (vx.symm ▸ hd) (vy.symm ▸ hd)).trans (h X' Y' vx vy)

end Toll
end OAI.NumberTheory.Langlands.BlochKato.TP
