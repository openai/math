module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell

/-!
# Integer twists with coordinates and periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

/-- Pole weights after twisting. -/
def wt (n : ℤ) (i : Fin 2) : ℤ := i.val + n

abbrev Reg (n : ℤ) : Prop := 2 ≤ n ∨ n ≤ -2

structure Hue (p : Nat.Primes) where
  V : CRep ℚ_[p] (Gp p)
  [top : IsModuleTopology ℚ_[p] V]
  [fg : Module.Finite ℚ_[p] V]
  b : Basis (Fin 2) ℚ_[p] V
  d : Basis (Fin 2) ℚ_[p] (DR (base p) V)

namespace Hue

attribute [instance] top fg

variable (V : Hue p)

abbrev c : Coord V.V where
  ι := Fin 2
  b := V.b

abbrev atT (n : ℤ) : Hue p where
  V := V.V.tateTwist p n
  b := V.b
  d := V.d.map (DR.twist (base p) V.V n)

abbrev Adapt (n : ℤ) : Prop :=
  DR.Adapted (K := base p) (V := V.V) V.d (wt n)

/-- Seed hypotheses. -/
structure Nice : Prop where
  int : V.c.Integral
  dr : IsDR (base p) V.V
  ad : V.Adapt 0
  reg (n : ℤ) : Reg n → Regular (V.atT n).V 1

abbrev Frame := Basis (Fin 2) ℚ_[p] V.V.H1
abbrev BK (n : ℤ) (x : V.Frame) : Prop := IsBK V.d (wt n) x

structure Frames where
  x (n : ℤ) (hn : Reg n) : (V.atT n).Frame
  bk (n : ℤ) (hn : Reg n) : (V.atT n).BK n (x n hn)

private lemma build_eq
    {E : Type} [AddCommGroup E] [Module ℚ_[p] E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℚ_[p] E]
    [IsModuleTopology ℚ_[p] E] [Module.Finite ℚ_[p] E]
    {R S : Representation ℚ_[p] (Gp p) E} (h : ∀ g x, R g x = S g x)
    (r s) (b : Basis (Fin 2) ℚ_[p] E)
    (d : Basis (Fin 2) ℚ_[p] (DR (base p) (CRep.of R r)))
    (e : Basis (Fin 2) ℚ_[p] (DR (base p) (CRep.of S s)))
    (he : ∀ i, (d i).val = (e i).val) :
    Hue.mk (CRep.of R r) b d = Hue.mk (CRep.of S s) b e := by
  obtain rfl : R = S := MonoidHom.ext fun g => LinearMap.ext (h g)
  congr 1
  exact DFunLike.ext _ _ fun i => D.ext (he i)

lemma atT_atT (m n : ℤ) : (V.atT m).atT n = V.atT (m+n) := by
  apply build_eq
  · intro g x
    change tateChar (base p) p ℚ_[p] n g •
      tateChar (base p) p ℚ_[p] m g • V.V.ρ g x = tateChar (base p) p ℚ_[p] (m+n) g • V.V.ρ g x
    rw [smul_smul, mul_comm, tateChar_add]
  · intro i
    simp only [atT, Basis.map_apply, DR.twist]
    erw [D.val_twist, D.val_twist, D.val_twist]
    rw [smul_smul, ← zpow_add₀ (BDR.t_ne_zero p)]
    congr 2; omega

lemma atT_ρ (n : ℤ) (g i j) :
    (V.atT n).c.ρ g i j = chiQp p g ^ n * V.c.ρ g i j := by
  rw [Coord.ρ, Coord.ρ, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change V.b.repr (tateChar ℚ_[p] p ℚ_[p] n g • V.V.ρ g (V.b j)) i = _
  simp [tateChar_apply, chiQp_apply]
  left
  let f := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  change (f (cyc ℚ_[p] p g ^ n)).val = (f (cyc ℚ_[p] p g)).val ^ n
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

variable {V}

lemma Nice.int_atT (h : V.Nice) (n : ℤ) : (V.atT n).c.Integral := by
  intro g i j
  rw [atT_ρ, norm_mul, norm_zpow, norm_chiQp_one, one_zpow, one_mul]
  exact h.int ..

lemma Nice.dr_atT (h : V.Nice) (n : ℤ) : IsDR (base p) (V.atT n).V :=
  h.dr.twist n

lemma Nice.ad_atT (h : V.Nice) (n : ℤ) : (V.atT n).Adapt n := by
  unfold Adapt
  rw [show wt n = fun i => wt 0 i + n by ext; simp [wt]]
  exact h.ad.twist n

end Hue


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
