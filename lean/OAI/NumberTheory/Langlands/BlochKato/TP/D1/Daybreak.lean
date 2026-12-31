module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.TwinAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Coffee
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duet
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Churn
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pot
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Union
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse

/-!
# Assembly of high-width Tate synchronization from a positive-leg criterion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio ENV Local Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Filter

abbrev porch (S : Stage K) : Floor K := ⟨S.P,S.b⟩

/-- Positive-leg generation at a Tate site. -/
def Daybreak (S : Stage K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {D : Finset (Place ℚ)} {k : BKF.Kit p Unit}
    {T : ENV.Staff (S.spools.warp p) Unit} {O : Coat (.ofKit k) T}
    {g : Gleam p (S.spools.warp p) (tack K)} {c : ℝ},
    k.Tate → g.Vicinal → Aglow S g → Orchestra (S.spools.warp p) (Shader.square ℚ p 1) D →
    O.Seated (Shader.square ℚ p 1) D g → Coffee O (porch S) D c →
    Noon (morning S T) (porch S) D c

variable {S : Stage K} {Z : Zoom S.E} {L : Fabric Z.target.R (Paint K)}
  {p : ℕ} [Fact p.Prime] {D : Finset (Place ℚ)}
  {T : ENV.Staff (S.spools.warp p) Unit}

private lemma foundation (h : S.Ready) :
    Clad p (porch S) 0 (S.spools.warp p) where
  flat := h.vertical.warp_flat p
  woven m := ⟨h.loom (digit p m),h.boost (digit p m)⟩
  weft m := h.weft (digit p m)
  polished m := h.polished (digit p m)

private lemma runway [HaveSpray] (receipt : Pixel.ReceiptAPI K) (frost : Fabric.FrostTheorem)
    (h : S.Ready) (a : Armor.Strong S) (br : Daybreak S)
    (hot : Steaming S Z L D p T) :
    ∃ M : Mallet Z L (morning S T).scalar, ∀ᶠ c in atTop,
      Runway M (porch S) D c ∧ Noon (morning S T) (porch S) D c := by
  obtain ⟨g,k,O,v,ag,t,seated⟩ := hot.kit
  obtain ⟨M,m⟩ := hot.linkage
  have crew := seated.toCrew
  have band := h.toPrimed.orchestra a hot.safe hot.sound
  have ch (U) := (h.weft U).chord receipt
  have house := h.toPrimed.house p ch
  refine ⟨M,?_⟩
  filter_upwards [budget O t.n not_false] with c b
  have o : Coffee O (porch S) D c := plum receipt b crew hot.safe (foundation h) fun x y n =>
    pot receipt b (foundation h) x y n
      (crew.house house x y 0).toMerit (crew.traces house x y 0)
      (fun i => crew.polished house frost (h.polished (digit p i)) x y 0)
  obtain ⟨r,j⟩ := o.mirror band
  have ready : M.Ready (porch S) :=
    ⟨m, fun _ => h.deck (digit p _), fun _ => ch (digit p _)⟩
  exact ⟨⟨o.toDawn,⟨_,rat_mem hot.safe⟩,ready,o.scorch band,
      ⟨_,le_add_of_nonneg_right j.reserve.le,j.loupe⟩,
      ⟨_,add_pos zero_lt_one j.reserve,j.dew⟩,o.spin band Z L,
      o.twirl band house (fun _ => a.cyclone (U:=digit p _))⟩,
    br t v ag band seated o⟩

theorem of_daybreak
    (noon : ∀ [Fabric.ForestTheorem] [HaveSpray], Pixel.ReceiptAPI K → Pixel.EraAPI K →
      Fabric.FrostTheorem → ∀ S : Stage K, S.Ready → Armor.Strong S → Daybreak S) :
    TwinAPI K := by
  intro _ _ receipt era frost S h a Z L D p p' _ _ T T' l r y
  have br : Daybreak S := noon receipt era frost S h a
  obtain ⟨M,m⟩ := runway receipt frost h a br l
  obtain ⟨M',m'⟩ := runway receipt frost h a br r
  apply twinned (M:=M) (M':=M') (q:=porch S) (h.pos y)
  filter_upwards [m,m'] with c f f'
  exact pair f.1 f'.1 f.2 f'.2 era (fun w => w.chord receipt)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
