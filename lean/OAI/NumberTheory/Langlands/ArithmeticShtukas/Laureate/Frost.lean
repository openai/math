module

public import OAI.NumberTheory.Langlands.StorageCountable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Glitter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Skein
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Raindrop

/-!
# Detecting pin squeeze via shimmer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} {h : Helm p r d} {Q : Pot h}
open DG.Brand

set_option backward.isDefEq.lazyProjDelta false

namespace Pot

def Frostly (Q : Pot h) : Prop :=
  ∀ n, Shimmer (warehouse p).tails Q.t.rep (Q.t.recolor (file p n)).rep

end Pot

def Chords.Sparks (κ : Chords p r) : Prop :=
  ∀ (i s : DyeIndex) y ⦃X Y⦄ (f : (rainbow p).arr X Y),
    (κ i).act y (sheen p s f) = (κ (i * s)).act y f

namespace Pot.Fuel

variable (q : Q.Fuel) (k : Chords.Sparks h.κ)
include q k

lemma strike (i s : DyeIndex) :
    Nonempty ((Q.t.recolor (sheen p s)).rep.post (Q.c.u i).h ≅ Q.t.rep.post (Q.c.u (i*s)).h) := by
  have z : (Q.t.recolor (sheen p s)).To
      (((h.κ (i*s)).reduce h.s.ten).push Q.c.d) (Q.c.u i) (Q.c.bond i) := by
    refine ⟨(q.nod i).fits,?_⟩
    intro y X Y f
    change Across _ _ _ (Q.c.d.h.map ((h.κ (i*s)).act (h.s.ten y) f))
    rw [← k i s]
    exact (q.nod i).across y (sheen p s f)
  exact ⟨z.path.iso ≪≫ (q.nod _).path.iso.symm⟩


omit [Serre.Available] [Db.Law] [Probe.PricingAPI] q k in
private lemma tailsOk (S : Store.{0}) : S.tails.NeBot := inferInstance

lemma fresh [BUP.Law] (f : Q.Frostly) {n : ℕ ↪ ℕ} {s : DyeIndex}
    {M : Enh Q.c.C Q.c.C} {t}
    (m : Speed Q.c.priceC Q.c.priceC 1 M)
    (a : Q.t.To (Q.t.recolor (glitter p n s)) M t)
    {j : Zone F} {r : Q.c.P.triCat → ℝ} {b : ℝ}
    (c : IsCharge r) (d : ∀ X, |r X| ≤ b * (Q.c.priceP j).mass X) (i : DyeIndex) (X) :
    r ((Q.c.u i).ob (M.ob X)) = r ((Q.c.u (i*s)).ob X) := by
  have u i : Speed Q.c.priceC Q.c.priceP 1 (Q.c.u i) :=
    Speed.one.mpr (fun _ => q.clear.pin _ i)
  have := tailsOk (warehouse p)
  refine (q.toCuredPot.basis q.helm).dew (L := (warehouse p).tails)
    q.clear.completeP q.clear.closeP (m.post (u i)) (u (i*s)) ?_ c d X
  rw [nest]
  exact (((Shimmer.ofIso a.path.iso).trans ((f n).recolor (sheen p s)).symm).post _).trans
    (Shimmer.ofIso (q.strike k i s).some)

end Pot.Fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
