module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AQFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeaderJet

/-!
# Finite jet coordinates of beads

Finite-place coordinates (bounded towers, **plus** supports) of integral
bead gauges. Coordinates are columns indexed by the full de Rham space
even on thickened upper-cutoff restrictions.
`beta` inserts a constant étale basis vector at the **lower** cutoff.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)


noncomputable abbrev rho (C : Context) (p : Nat.Primes) :
    Raw C.R.A ⥤ Raw (C.R.F p) :=
  { Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p) with
    obj X := (Raw.baseChange (C.R.af p)).obj ((Raw.baseChange C.R.W.aAQ).obj X)
    map f := (Raw.baseChange (C.R.af p)).map ((Raw.baseChange C.R.W.aAQ).map f) }

noncomputable def jetD (τ : ℕ := 1) :
    Columns ℚ_[p] (V.dR p)
      ((rho C p).obj (B.S τ)) ((rho C p).obj (B.D V τ)) := by
  exact (B.record p).pos V τ

noncomputable def jetN (τ : ℕ := 1) :
    Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
      ((rho C p).obj (B.S τ)) ((rho C p).obj (B.N V τ)) := by
  exact (B.record p).neg V τ

noncomputable def jetF :
    Columns ℚ_[p] (V.fil p)
      ((rho C p).obj (B.S)) ((rho C p).obj (B.F V)) := by
  exact (B.record p).sub V

noncomputable def jetJ :
    Columns ℚ_[p] (V.tangent p)
      ((rho C p).obj (B.S)) ((rho C p).obj (B.J V)) := by
  exact (B.record p).quo V

noncomputable def beta (_i : V.obj.ι) (τ : ℕ := 1) :
    (rho C p).obj (B.S τ) ⟶ (rho C p).obj (B.L V τ) := by
  exact (B.record p).beta V τ _i


open Common Hodge

noncomputable def jet (τ : ℕ) :
    C(GalAbs ℚ, Jet p τ) →ₐ[ℚ_[p]] End ((rho C p).obj (B.S τ)) := by
  exact (B.record p).jet τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
