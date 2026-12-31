module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.GlowSeam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowPattern
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowCharge
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Wires on the glowing stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {χ : Chime T.K d} [SecondCountableTopology T.K]

namespace Glow
variable {w : ℝ} {q : LieQuotient T.K} (g : Glow q χ w)
  {R : Rates T.K} {f : Profile T.K} {a b : Pole T.K}

def base : Deck q where
  L := 1/50
  tape := g.t
  label := g.l
  w := w
  valid := (Tower.Level.isTape_lie _).mpr ⟨g.trip.run.full,
    T.motion q, Tower.Valid.level q, T.proj_motion q, g.trip.run.toPhase⟩
  mult := g.trip.run.mult
  uses := g.uses

lemma prices (h : Tariffs R) : g.Prices R where
  ok hf hn := { h.firm g.base hf with
    fits := Or.inr (narrow_box (narrow_drop hn hf.onLevel))
  }
  slot hf := h.cost g.base hf

@[instance_reducible] def pane (a : Pole T.K) (i : g.Step) :=
  (g.deck i).prior a

def block (a b : Pole T.K) := g.rect (g.pane a) (g.pane b)
variable [PriorAPI]

section
variable [TorsionData] [TorsionLaws] [PencilExtension.{0}]
  [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI]

lemma wire (ha : Pole.Valid q a) : g.Wire (g.pane a) (Pole.width a) where
  nonneg := ha.width_nonneg
  rk i := (g.deck i).prior_rk (g.deck_pos i).le ha
  filtering := by
    have h := g.filtering_pin ha.nonneg.1 ha.fits.pin
    have h' := g.filtering_ker (drop q a.depth)
    exact
      { send := fun _ _ _ hw _ hx => ⟨h.send _ _ _ hw hx.1,h'.send _ _ _ hw hx.2⟩
        test := fun hw _ hx => ⟨h.test hw _ (fun i => (hx i).1),h'.test hw _ (fun i => (hx i).2)⟩ }

lemma fabric_block (ha : Pole.Valid q a) (hb : Pole.Valid q b) : g.Fabric (g.block a b) :=
  g.fabric_rect (g.wire ha).filtering (g.wire hb).filtering

end

lemma heights {u : ℝ} (h : TicketBook R)
    (hf : R.RatedAt q f u) (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (i j : g.Step) (hi : u + Pole.width a < (g.deck i).w)
    (hj : u + Pole.width b < (g.deck j).w) :
    rk (g.block a b (i,j)) = (g.deck i).free a * (g.deck j).free b ∧
    rk (g.seam f (i,j)) = ((g.deck i).w - f.mass) * ((g.deck j).w - f.moment) - R.energy f ∧
    rk (g.block a b (i,j) ⊔ g.seam f (i,j)) =
      (g.deck i).w * (g.deck j).w - (Pole.width a * f.moment + Pole.width b * f.mass) := by
  have hb' : rk (g.block a b (i,j)) = (g.deck i).free a * (g.deck j).free b :=
    (Sb.rk_tensor ..).trans <| congrArg₂ _ ((g.deck i).prior_rank (g.deck_pos _).le ha
      (by linarith [hf.nonneg])) ((g.deck j).prior_rank (g.deck_pos _).le hb (by linarith [hf.nonneg]))
  have hs := h.surface (g.deck i) (g.deck j) hf
    (by linarith [ha.width_nonneg]) (by linarith [hb.width_nonneg])
  change rk (g.seam f (i,j)) = _ at hs
  refine ⟨hb',hs,?_⟩
  have he := h.exact_cost (g.deck i) (g.deck j) hf ha hb
    (lt_sub_iff_add_lt.mpr hi) (lt_sub_iff_add_lt.mpr hj)
  change rk (g.block a b (i,j) ⊓ g.seam f (i,j)) = _ at he
  have h := rk_sup_add_rk_inf (g.block a b (i,j)) (g.seam f (i,j))
  rw [he,hb',hs] at h
  unfold Deck.free at h
  linear_combination h

lemma full (i j : g.Step) :
    rk (⊤ : Sb (g.square (i,j))) = (g.deck i).w * (g.deck j).w := by
  change rk (⊤ : Sb ((g.deck i).space ⊗ₒ (g.deck j).space)) = _
  rw [← Sb.top_tensor_top,Sb.rk_tensor]
  exact congrArg₂ _ ((g.deck i).top_rk (g.deck_pos _).le)
    ((g.deck j).top_rk (g.deck_pos _).le)

variable [TorsionData] [TorsionLaws] [PencilExtension.{0}]
  [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI]
variable [Stabilizers T.K] [HasContact T.K] [HaveEdgeGeometry]
  [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI] [Division.Laws]

variable [R.Valid] {u : ℝ}

lemma bound (h : TicketBook R) (hf : R.RatedAt q f u) (hn : Narrow f)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    {i j i' j' : g.Step} (hi : u + Pole.width a < (g.deck i).w)
    (hj : u + Pole.width b < (g.deck j).w)
    {r s} (hi' : i'.val - i.val = quad r) (hj' : j'.val - j.val = quad s)
    {I J : Type} [Finite I] [Finite J] {p : I → P → K0} {t : J → P → K0}
    (hp : ∀ k, p k ∈ unary 2) (ht : ∀ k, t k ∈ unary 2) :
    rate (g.pair.mix r s p t (i,j) (i',j')) (g.block a b (i,j))
      (g.block a b (i',j') ⊓ g.seam f (i',j')) ≤
        R.area f ((g.deck i).free a) ((g.deck j).free b) + 2 * χ.charge f (cx r) (cx s) := by
  have eight := g.heights h hf ha hb
  have m : f.mass < (g.deck i).w := by linarith [ha.width_nonneg, h.mass hf]
  have le := restrict_price (g.fabric_block ha hb) (g.fabric_seam f)
    ⟨Pole.width a, Pole.width b, 0, fun _ _ x y => by rw [sub_zero]; exact (eight _ _ x y).1⟩
    ⟨_,_,_, fun _ _ x y => (eight _ _ x y).2.1⟩
    ⟨0,0,Pole.width a * f.moment + Pole.width b * f.mass,
      fun _ _ x y => by rw [sub_zero,sub_zero]; exact (eight _ _ x y).2.2⟩ hi hj hi' hj'
    (fun _ _ _ => charge (g.prices h.toTariffs) hf.gentleAt hn m hi' hj') hp ht
  rw [gap_eq,top_sup_eq,g.full,(eight _ _ hi hj).2.2] at le
  unfold Deck.free Rates.area
  unfold Rates.area at le
  linear_combination le

variable [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

lemma within (h : TicketBook R) (hf : R.RatedAt q f u) (hn : Narrow f)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    {l r : Lens (Vect d)} {neg : Bool} {m : Pattern l r} {x y L : ℝ}
    (ex : x = w - Pole.width a - 4 * χ.weight l.v)
    (ey : y = w - Pole.width b - 4 * χ.weight r.v)
    (hx : u < x) (hy : u < y)
    (e : L = R.area f x y + 2 * χ.charge f (cx l.v) (cx (if neg then -r.v else r.v)))
    (hl : l.Valid) (hr : r.Valid) (hm : m.Expands neg) (c c') :
    let W := g.block a b (g.root,g.root)
    m.Within Spike.sbSize {z | z ∈ g.seam f (g.root,g.root) ⊓ W}
      (fun z => bipro.tuple z ∈ (tRight _).columns (g.hue c l) ⊓ rep _ W)
      (fun z => bipro.tuple z ∈ (tLeft _).columns (g.hue c' r) ⊓ rep _ W) L := by
  obtain ⟨i, hi⟩ := g.behind g.root (X := quad l.v)
    (by rw [g.shift_quad,g.width]; linarith [ha.width_nonneg,hf.nonneg])
  obtain ⟨j, hj⟩ := g.behind g.root (X := quad r.v)
    (by rw [g.shift_quad,g.width]; linarith [hb.width_nonneg,hf.nonneg])
  refine g.pattern hm hl hr (g.wire ha).filtering (g.wire hb).filtering _ _ hi hj _ _ ?_
  intro p t hp ht
  have ex' : x = (g.deck i).free a := by
    rw [ex,Deck.free]
    nth_rw 1 [← g.width]
    rw [g.deck_change hi,g.shift_quad]
    ring
  have ey' : y = (g.deck j).free b := by
    rw [ey,Deck.free]
    nth_rw 1 [← g.width]
    rw [g.deck_change hj,g.shift_quad]
    ring
  rw [ex'] at hx e
  rw [ey'] at hy e
  rw [inf_comm,e]
  exact g.bound h hf hn ha hb (lt_sub_iff_add_lt.mp hx) (lt_sub_iff_add_lt.mp hy)
    hi (by rw [hj]; split; rw [quad_neg]; rfl) hp ht

end Glow

variable [PriorAPI] [TorsionData] [TorsionLaws] [PencilExtension.{0}]
  [PennantAPI] [SetupPricesAPI] [Jet.SetupAPI]
variable [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

open Filter
variable {I : Type} {D : I → Desire T} {U : UFrame I}
  (g : ∀ i, Glow (D i).q χ (Pole.width (D i).M)) (cs : I → ℕ → Vect d)

lemma unary [Division.Laws] (h : Desire.Rises U.f D) (n : ℕ) :
    Raw.PigmentLaw (C := fun _ => B.stageCat.cat) U.f Poles.width χ.weight
      (fun i => (D i).raw (g i).master) (fun i => (g i).hue (cs i n)) where
  rank p l hl := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.takes p,h.width.eventually (eventually_gt_atTop (l.cost χ.weight))]
      with i hp hw
    have a := ((g i).wire hp.valid).cost (cs i n) hl hw
    rw [Desire.width_reserve,sub_sub_cancel] at a
    exact a.symm
  trace p l hl hp := by
    filter_upwards [h.takes p] with i hi
    exact ((g i).wire hi.valid).trace _ hl (by simpa)
  detect _ hl := .of_forall fun i => (g i).detect _ hl
  vanish _ hl := .of_forall fun i => (g i).vanish _ hl
  hit _ _ hl hr := .of_forall fun i => (g i).hit _ hl hr

variable [Stabilizers T.K] [HasContact T.K] [HaveEdgeGeometry]
  [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI] [Division.Laws]

variable {R : Rates T.K} [R.Valid]

lemma outfit (hR : TicketBook R) (h : Desire.Rises U.f D) (ci : U.CI)
    (gd : GD (C := fun _ => B.stageCat.cat) U
      (fun i => (D i).raw (g i).master) (fun i n => (g i).hue (cs i n))) :
    Outfit R χ U D (fun i => (g i).master) (fun i n => (g i).hue (cs i n)) where
  ci := ci
  rises := h
  width i := (g i).width
  length _ := rfl
  pigment := unary g cs h
  gd := gd
  mixed ℓ := by
    dsimp only
    rintro f p l r m neg L ⟨-,hl,hr,hm,hn,⟨u,hu,left,right⟩,e⟩
    filter_upwards [h.takes (Pole.large (p false)),h.takes (Pole.large (p true)),
      h.q.eventually hu.eventually] with i ha hb hf
    refine (g i).within hR hf hn ha.valid hb.valid ?_ ?_ left right e hl hr hm
      (cs i (ℓ false)) (cs i (ℓ true))
    all_goals rw [Desire.reserve_large,map_sub,sub_sub_cancel]; rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
