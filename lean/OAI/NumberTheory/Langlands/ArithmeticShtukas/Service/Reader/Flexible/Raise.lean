module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Park
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Open
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Flex
public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeFreight
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Grilles
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Grilles.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Straight
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.PanelProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio.Stretch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.TimeWidth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Toss

/-!
# Raising the bridge (sufficiency)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Lander Rush Supply Emission
open Vice

variable {E : Type} [Field E] [NumberField E] {g : Config E}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {C : Costumer K} {S : Script}
variable {G : GGov g K}

variable {s : Stage g.d.N} {Ang : Type} {q : Nat.Primes} {l : g.setup.Scope q}
variable (P : Plate l C S) (v : Variable K G.script Multiplier)
variable (R : P.wideService.service.Reader (v.stock G) s Ang)

variable {P v R} {x y : s.Packet} {Ω : UFrame Ang}

theorem Service.Reader.Flexible.bascule
    [PairYears.HorizontalLaw] [Lab.BookLaw] [Price.InitialAPI]
    (f : R.Flexible P.wideService v x Ω) (law : (bareDepot K .direct).Law)
    (o : R.Open x y Ω)
    (goods : ∀ a, (P.dressed a).film.Freights) (gates : P.Grilles) :
    R.Bascule P v x y Ω := by
  intro I J U V B b d e w W r t u h z a hz ha cw cW p F c i hp hF ne hi
  let Z := fun _ : I => z
  let A := fun _ : StageIdx J => a
  have narr := ((o.finale t hp hF).shot ne hi).resize cw
    (.of_forall fun _ => hz) (.of_forall fun _ => ha)
  have wider := ((o.finale u hp hF).shot ne hi).resize cW
    (.of_forall fun _ => hz) (.of_forall fun _ => ha)
  have al := f.step (t.post (stageStep V)) (u.post (stageStep V)) h.le
  have src : (v.dress z).Stretches d e r := h.stretches f.stock
  have tgt : (P.dressed a).reel.Stretches (wide w) (wide W) r :=
    (t.widthRatio u h).stretches_real f.reel
  have panel := WideFilm.panel (P := (v.dress z).pair d e) (q := P.dressed a)
    (e := (v.dress z).coupon d)
    tgt narr wider (src.spans U) (al.dress Z A) law
  exact gates.parks (e := (v.dress z).coupon d) (goods a)
    t.thick (t.mono u h.le) narr wider panel

end OAI.NumberTheory.Langlands.ArithmeticShtukas
