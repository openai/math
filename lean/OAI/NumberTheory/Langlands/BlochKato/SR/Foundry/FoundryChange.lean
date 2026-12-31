module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.Reissue
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundrySpot
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryModel
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Blend
public import OAI.NumberTheory.Langlands.BlochKato.Ordinary
import OAI.NumberTheory.Langlands.BlochKato.Radar.Projection
import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# A foundry issues raw changes with Guard estimates

On the slate's axis readings: `Blending.edit_rel` gives the change
even comparison-cell by comparison-cell, and it depends only on
the pools of the modification (the original wall slate prescriptions
are zero there). Thus the new slate remains decoupled. Furthermore
it has a common ordinary spectral field (its response agrees with
that of the modification itself).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

def update (S : Foundry F L) (M : F.Model) : S.mint.Reissue where
  d := (S.loaded M).pair
  vec := M.field

namespace Valid

variable (h : S.Valid)

include h

private def test (i : Bool) (z : TimeGroup G) : ℝ := if i then Age.u z else 1

variable [F.Sound] [OrdinaryAPI] [PaintAPI] [Scope.RoomAPI] [Scope.SunAPI]

private lemma witness (hm : On f M) (x) (k) :
    ∀ᵐ z ∂kappa G,
      (S.R.rel z).Jpt x ((S.loaded M).model k) - (S.R.rel z).Jpt x (S.base.model k) =
        (S.R.rel z).Jpt x M := by
  filter_upwards [h.loc_same (h.load hm k).1.symm, h.loc_same (h.near k).symm]
    with z h₁ h₀
  have e : B.age (S.wall k) z = 0 := by rw [h.wall_age]; rfl
  let j := (S.R.rel z).scope.J x
  change j (S.loc _ z) - j (S.loc _ z) = j (S.loc _ z)
  rw [h₁ e,h₀ e,h.loc_free]; unfold j
  rw [(h.scope z).sf.J_zero_right, sub_zero]

variable [BasicAPI] [Scope.MeasAPI] [Radar.BlendAPI]

private lemma factor (hm : On f M) (hc : f.Compact) (x) (k i) :
    let R := F.axisScope (B.rel f) (S.base.model k) i
    B.D.deg (B.rel f) i * R.J x (R.pt ((S.loaded M).model k)) =
      S.mint.update (test i) (S.spot M) x := by
  dsimp only
  rw [h.radar.toCore.blend.edit_rel (h.base_tame _) (h.loaded_tame hm hc k)
    hm.age (h.load hm k).2 i x]
  have it := (h.radar.toCore.rel_weights i).integrable_Jpt h.radar.rel_laws x M
  refine Eq.trans ?_ (S.mint.bill.integral it).symm
  exact integral_congr_ae ((h.witness hm x k).mono fun _ hz => congrArg (_ * ·) hz)

lemma decoupled_loaded (hm : On f M) (hc : f.Compact) :
    (S.loaded M).Decoupled := by
  have key {k l i} (e : (S.base.model k).axis i = (S.base.model l).axis i) :
      ((S.loaded M).model k).axis i = ((S.loaded M).model l).axis i := by
    ext x
    rw [F.ord.axis_J hm.nonneg (h.load hm k).2,
        F.ord.axis_J hm.nonneg (h.load hm l).2,
        h.factor hm hc, h.factor hm hc, e]
  exact ⟨fun _ _ hpq => key (h.decoupled.h hpq), fun _ _ hpq => key (h.decoupled.v hpq)⟩

variable [Slate.API]

private lemma change (hm : On f M) (hc : f.Compact) (i)
    {x} (hx : x ∈ (S.base.axis i).potential.dom) :
    ((S.loaded M).axis i).potential x =
      (S.base.axis i).potential x + S.mint.update (test i) (S.spot M) x := by
  rw [S.base.projection.pot_dom] at hx
  rw [(S.loaded M).projection.pot_eq i hx, S.base.projection.pot_eq i hx,
      ← (Slate.keys L).avg_const (S.mint.update (test i) (S.spot M) x),
      ← Lottery.avg_add]
  refine Lottery.avg_congr _ (fun k => ?_)
  have hk : x ∈ ((S.base.model k).pot i).dom := F.ord.pot_dom F.free _ i ▸ hx
  rw [F.ord.pot_J hm.nonneg (h.load hm k).2 hk, h.factor hm hc]

variable [AxisAPI] [RRAPI]

lemma pull (hm : On f M) (hc : f.Compact) : (S.loaded M).Pullback M.spectral (S.price M) :=
  ((S.loaded M).records_spectral h.radar.affine h.sound.dense (h.loaded_adm hm)
    (h.loaded_spectral hm)).pull (h.decoupled_loaded hm hc)

lemma trace : HS.Trace S.mint.d S.mint.w S.mint.χ := by
  have e := (h.pull (h.free le_rfl) (Paper.zero (M:=B.score)).compact).trace
  rw [h.loaded_free,h.price_free] at e
  exact e

omit [Radar.BlendAPI] in
private lemma spectral_change (hm : On f M) (hc : f.Compact) {x}
    (hx : x ∈ S.mint.d.dom) (hg : Paper B.score g) :
    ⟪B.score.vec g, (S.update M).vec x⟫ - ⟪B.score.vec g, S.mint.w x⟫ =
      S.mint.update (fun z => Age.rt z * B.score.K g z) (S.spot M) x := by
  rw [← inner_sub_right, real_inner_comm]
  have hx' : x ∈ F.free.pair.dom := S.base.projection.dom ▸ hx
  have w := h.radar.toCore.field_formula h.sound.dense (hm.tame hc) hg.compact hg.test hx'
  simp_rw [mul_right_comm (Age.rt _) _ (B.score.K _ _)] at w
  obtain ⟨c,b⟩ := hg.test.kernel.bounded
  have i := ((h.radar.toCore.rel_rt.mul_bdd hg.test.kernel.continuous.aemeasurable
    (.of_forall b)).integrable_Jpt h.radar.rel_laws x M)
  exact w.trans (S.mint.bill.integral i).symm

lemma reissue (hm : On f M) (hc : f.Compact) :
    (S.update M).Valid (S.spot M) (S.price M) := by
  have hc₀ {x} (hx : x ∈ S.mint.d.h.dom) :
      (S.update M).d.h x = S.mint.d.h x + S.mint.update (fun _ => 1) (S.spot M) x :=
    h.change hm hc false hx
  have hc₁ {x} (hx : x ∈ S.mint.d.v.dom) :
      (S.update M).d.v x = S.mint.d.v x + S.mint.update Age.u (S.spot M) x :=
    h.change hm hc true hx
  have dom i := ((S.loaded M).projection.pot_dom i).trans (S.base.projection.pot_dom i).symm
  refine ⟨(h.pull hm hc).guard, dom false, dom true, hc₀, hc₁, ?_⟩
  intro x hx g hg
  have e := sub_eq_iff_eq_add'.mp (h.spectral_change hm hc hx hg)
  rw [Mint.Reissue.fare, Mint.fare, hc₀ hx.1, hc₁ hx.2, e]
  rw [mul_add, mul_add]
  have eqn :
      Age.V g * S.mint.update (fun _ => 1) (S.spot M) x +
      Age.H g * S.mint.update Age.u (S.spot M) x -
      S.mint.update (fun z => Age.rt z * B.score.K g z) (S.spot M) x =
        S.mint.update (B.score.r g) (S.spot M) x := by
    unfold Mint.update
    gather_meter
    congr 1
    funext z
    simp only [Age.Score.r,id_eq]
    ring
  linarith

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
