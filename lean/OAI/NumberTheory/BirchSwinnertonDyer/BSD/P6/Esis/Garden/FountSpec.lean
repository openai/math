module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2

/-!
# Data for algebraizing Hecke arrows

A chart prescription: from a label M at level L and z, go to a
label d(M) at level D and p z. Only adapted M are used (good).
Also in fibers apply T to each torus coordinate. The data for
algebraization include the recipe for which markings map to which.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

open Edge Polar BSD.Modular.Auto

structure Fount (L D p : ℕ) [Tall L] [Tall D] where
  good : Label L → Prop
  d : Label L → Label D
  T : Tor →+ Tor
  probe : Tile D → Finset (Tile L)
  pos : 0 < p
  dvd : D ∣ L
  per (z : ℂ) (hz : 0 < z.im) (w : ℂ) :
    T (proj (pair z w)) = proj (pair (p*z) (p*w))
  fiber (M : Label L) (h : good M) (P : Tile D) (x : Tor) :
    T x = spot (d M) P ↔ ∃ Q ∈ probe P, spot M Q = x
  adapt (M : Label L) : ∃ γ : Mob, good (tag γ M)
  orbit (M : Label L) (γ : Mob) (h : good M) (h' : good (tag γ M)) :
    ∃ δ : Mob, d (tag γ M) = tag δ (d M) ∧
      ∀ z : ℂ, 0 < z.im → mz δ (p*z) = p * mz γ z
  twist (M : Label L) (h : good M) (u : (ZMod L)ˣ) :
    good (M * (GL2.diag 1 u).gl) ∧
    d (M * (GL2.diag 1 u).gl) = d M * (GL2.diag 1 (ZMod.unitsMap dvd u)).gl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
