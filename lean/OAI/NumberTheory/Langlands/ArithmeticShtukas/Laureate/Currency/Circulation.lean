module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Arrival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Flight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Coins

/-!
# Turret displays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Currency

variable {p} [Probe.PricingAPI] [Probe.ComparisonAPI] (w : Currency p)

variable (d) {q} (pos : q ∈ Probe.upper (ι := σ))

omit [Fintype σ] [Probe.PricingAPI] [Probe.ComparisonAPI] in
lemma tur_d : (turret p d).d = (turret p d).P.eta :=
  DGCat.Obj.eta_post (guild p).P _

include pos

lemma horizon :
    (w.plainPrice d q).Display (w.pinPrice d q) (turret p d).η.h :=
  Pace.one.mp ((Pace.one.mpr (guildHorizontal p)).air d w.source w.pin pos)

lemma colorful :
    (w.plainPrice d q).Display (w.colorPrice d q) (turret p d).j.h :=
  Pace.one.mp ((Pace.one.mpr (guildColor p)).air d w.source w.color pos)

lemma chime (i) :
    (w.colorPrice d q).Display (w.pinPrice d q) ((turret p d).u i).h :=
  Pace.one.mp ((Pace.one.mpr (guildPin p i)).air d w.color w.pin pos)

end Currency

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
