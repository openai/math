module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Fund
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Chime
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Bulb

/-!
# Paying thermal masks in one world of arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open Analysis.Langlands

open ArithmeticIntersections Price GaloisReciprocity.Winding ProbabilityTheory _root_.MeasureTheory

variable {E : Base} [E.R.Full]

def Gaussed (Y : E.R.Bundle) (m : Score2 Y.Cut) : Prop :=
  (∀ t, Y.Clear (m.ge t)) ∧ m.toScore.law = gaussianReal 0 1

variable [E.R.Ambient] [E.Regular] [E.R.GroupingKit] [Air.API]

theorem award {F : GField} {X Y : E.R.Bundle}
    {w : ℝ} {P : Profile F.G → X.Cut}
    (hp : IsActive (E.pal F) X 1 w P)
    (hy : Y.Neutral) (hr : Y.rank = 1)
    {m : F.G → Score2 Y.Cut} {bare : Score2 Y.Cut}
    (hm : ∀ i, Gaussed Y (m i)) (hbare : Gaussed Y bare)
    {f : Recipe F} (hf : Air.Mono f)
    {T} (thick : ∀ i z, Age.u z * f i z ≤ T)
    {M} (fit : M * ∑ i, (f i).mass < w)
    {u : Finset Nat.Primes} (ram : ramPrimes F ⊆ u)
    {s b c} (h : Bulb M s b c)
    {ε} (hd : (∑ p ∈ u, Air.cost E p f) * (moment c - moment b) ≤ ε)
    {j : Nat.Primes → (X.tensor Y).Cut → ℝ} (pay : ∀ p ∈ u, Funding p X Y P m (j p) w (T * s)) :
    let mask := ⨆ i, coatCut X Y P m f c i
    Bet (X.tensor Y) mask (⨆ i, coatCut X Y P (fun _ => bare) f c i)
      (∑ p ∈ u, j p mask) ε := by
  have hb : Barrel w T s M f b :=
    ⟨hf,thick,fit.le,h.b_mem,h.mono,fun {t u} => h.lip t u⟩
  intro mask
  obtain ⟨fm,fb,ineq⟩ := Air.API.air hp hy hr
    (m := fun i => (m i).toScore) (M := bare.toScore)
    (fun i => (hm i).1) hbare.1
    (fun i => (hm i).2.trans hbare.2.symm) h.mono' h.finite h.c_mem hf fit u ram
  rw [hbare.2] at ineq
  exact place_bet _ _ _ u _ _ _ (moment b) (moment c) _ fm fb ineq
    (fun p hp => paid hb (pay p hp) h.cap h.le) hd

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
