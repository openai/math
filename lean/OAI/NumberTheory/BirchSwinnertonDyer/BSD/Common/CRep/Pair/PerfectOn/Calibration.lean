module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.CalibrationImpl

/-!
# BK frames and duality of lattices
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.PerfectOn
open Hodge Module

variable {p : Nat.Primes}
    {V W : CRep ℚ_[p] (Gp p)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    {L : V.ZLattice p} {M : W.ZLattice p}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : Basis ι ℚ_[p] (DR (base p) V)} {e : Basis ι ℚ_[p] (DR (base p) W)}
    {w w' : ι → ℤ} {u : Basis ι ℚ_[p] V.H1} {v : Basis ι ℚ_[p] W.H1}

theorem tau_add_tau {P : Pair V W (tateQ ℚ_[p] p 1)}
    (hp : P.PerfectOn L M)
    (hd : IsDR (base p) V) (he : IsDR (base p) W)
    (h : NoCrisFixed (base p) V) (h' : NoCrisFixed (base p) W)
    (hu : IsBK d w u) (hv : IsBK e w' v) :
    L.tau u + M.tau v =
      Padic.valuation (Matrix.of (fun i j => P.dr (base p) (d i) (e j))).det := by
  exact hp.tau_calibration hd he h h' hu hv

theorem tau_eq_zero {P : Pair V V (tateQ ℚ_[p] p 1)}
    (hp : P.PerfectOn L L)
    (hd : IsDR (base p) V) (h : NoCrisFixed (base p) V)
    (hu : IsBK d w u)
    (hn : Padic.valuation (Matrix.of (fun i j => P.dr (base p) (d i) (d j))).det = 0) :
    L.tau u = 0 := by
  have := (hp.tau_add_tau hd hd h h hu hu).trans hn
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.PerfectOn
