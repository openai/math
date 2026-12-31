module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Barge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Whale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Portage

/-!
# Crossing offers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {L₀ : Layout S} {r₀ : Derby z w F L₀}
  {W₀ : Wake H r₀.a r₀.o r₀.η} {W : Wake H r.a r.o r.η}
  {k : Wind L₀ L}

variable {a : Chart p F d} {u : Cider p ap r.a m}
  {Q : towPot r W k R a u}
local notation "e" => tug r₀ r W₀ W k
local notation "basisC" => (castle r W R (Winch.word (tow k)) a u)

variable (q : King Q) (h : Barge r₀ r W₀ W k R m)
variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw] [WakeLaw]
include q h

lemma King.cross {Y : Venue DyeIndex} (yfits : Y.Fits)
    {f : Leg r.pier Y.toPier} (l : f.Fits)
    {f₀ : Leg r₀.pier Y.toPier}
    (o : Offered (lakes p r₀.a W₀ m) f₀)
    (c : ∃ i j, (f.comp e).Compares f₀ i j) :
    Offered (fun i => ((basisC).κ i).reduce (basisC).s.ten) f := by
  obtain ⟨_,_,c⟩ := c
  let t := whale p r₀.a r.a (tow k) 1
  refine (o.compare yfits c).cross yfits l (a := t.hop) ?_
  have sq : k.ν * m = m * 1 := by rw [h.motion,one_mul,mul_one]
  have w : t.Lands (lakes p r₀.a W₀ m) e (basisC).κ :=
    whale_lands p W₀ W _ .refl sq h.small.snug q.medal.royal.snug h.ready
  refine ⟨w.fits,fun i v _ _ g => ?_⟩
  have a := w.pin i v g
  have eq : t.send v g = g := (rainbow p).stored.move_one g
  rw [eq] at a
  exact a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
