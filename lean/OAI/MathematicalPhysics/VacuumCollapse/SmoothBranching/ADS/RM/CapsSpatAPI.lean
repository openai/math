module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSSwap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs

/-!
# Spatial quantization and calculus

Contract `SpatAPI`: the spatial calculus (`Roll`), spatial spectral
multipliers, and construction (`shoot`) from a pair of smooth symbols.
In the latter, in addition to the spatial properties we have conic
estimates when treating the family of spatial operators as a single
space-time operator. This implements the type of local-in-time spatial
quantization called for in ADS, e.g. Xlocal in the construction of the
root operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Spatial calculus -/

class Spat.RollOps : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b b' : Budget} {A A' : Hy ℝ} {m m' : ℝ}
      {k k' : ℕ} {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) (hb : b ≤ b') (hA : A ≲[b'] A')
      (hm : m ≤ m') (hk : k' ≤ k) : Roll b' A' m' k' X a
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A A' : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) (hA : A ≲[b] A') : Roll b A' m k X a
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X X' : Hy (SOp I J)} {a a' : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) (hX : Ev (X = X'))
      (ha : Ev (∀ x ξ, ξ ≠ 0 → a x ξ = a' x ξ)) :
    Roll b A m k X' a'

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      : Roll b A m k (I:=I) (J:=J) 0 0
  add [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X X' : Hy (SOp I J)} {a a' : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) (h' : Roll b A m k X' a') :
    Roll b A m k (X + X') (a + a')
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) : Roll b A m k (-X) (-a)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X X' : Hy (SOp I J)} {a a' : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) (h' : Roll b A m k X' a') :
    Roll b A m k (X - X') (a - a')
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} (h : Roll b A m k X a) (c : Hy ℂ) :
    Roll b (‖c‖ * A) m k (c • X) (c • a)

  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {α : Type} {s : Finset α} (F : Hy (α → SOp I J))
      (g : Hy (α → Page.space.Sym I J))
      (h : ∀ i ∈ s, Roll b A m k (F i) (g i)) :
    Roll b A m k (∑ i ∈ s, F i) (∑ i ∈ s, g i)
  one [HPeriod] {I : Type} [Fintype I] {b : Budget} {k : ℕ}
      [DecidableEq I] : Roll b 1 0 k (I:=I) (J:=I) 1 (fun _ _ => 1)
  mul [HPeriod] {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget} {A A' : Hy ℝ}
      {m m' : ℝ} {k : ℕ} {X : Hy (SOp I J)} {Y : Hy (SOp L I)} {a : Hy (Page.space.Sym I J)}
      {d : Hy (Page.space.Sym L I)} (h : Roll b A m k X a) (g : Roll b A' m' k Y d) :
    Roll b (A * A') (m + m') k (X ⊚ Y) (fun q ξ => a q ξ * d q ξ)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} (h : Roll b A m k X a) :
    Roll b A m k X† (fun q ξ => (a q ξ)ᴴ)
  rowFin [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} (h : Roll b A m k X a) : Ev X.RowFin
  colFin [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} (h : Roll b A m k X a) : Ev X.ColFin
  omb [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
      (h : Roll b A m k X a) (s : ℝ) : OMB b (spat (s + m)) (spat s) X A
  right [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} {χ : ℝ → ℝ}
      (h : Roll b A m k X a) (hχ : RingCut χ) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b (A * p^m) p 1 n k (X ⊚ ringOp χ p) (ringSym χ p a)
  sandwich [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {m : ℝ}
      {k : ℕ} {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} {χ ψ : ℝ → ℝ}
      (h : Roll b A m k X a) (hχ : RingCut χ)
      (hψ : RingCut ψ) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b (A * p^m) p 1 n k (ringOp χ p ⊚ X ⊚ ringOp ψ p) (ringSym (χ*ψ) p a)

  comm_ring [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {m : ℝ}
      {k : ℕ} {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} {χ : ℝ → ℝ}
      (h : Roll b A m k X a) (hχ : RingCut χ) (hp : Ev (1 ≤ p)) :
    OMB b 1 1 (ringOp χ p ⊚ X - X ⊚ ringOp χ p) (A * p^(m-1))
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} (h : Roll b A m k X a) :
    Roll b A m k (sbarMat X) (fun q ξ => (a q (-ξ)).map (starRingEnd ℂ))

  snap [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Hy ℝ} {k : ℕ} {χ : ℝ → ℝ}
      [DecidableEq I] (hχ : RingCut χ) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b 1 p 1 n k (ringOp (I:=I) χ p) (fun _ ξ => χ (rad ξ) • 1)

  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} [Swap I] [Swap J] (h : Roll b A m k X a) :
    Roll b A m k (scbarMat X) (fun q ξ => .of fun j i => conj (a q (-ξ) (Swap.rev j) (Swap.rev i)))
  reflect [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)} (h : Roll b A m k X a) (r : Reflection) :
    Roll b A m k (sreflectOp r ⊚ X ⊚ sreflectOp r)
      (fun q ξ => a (r.space q) (Reflection.rot q *ᵥ ξ))

  snap_mul [HPeriod] {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget} {A p : Hy ℝ}
      {m : ℝ} {k : ℕ} {X : Hy (SOp I J)} {Y : Hy (SOp L I)} {a : Hy (Page.space.Sym I J)}
      {f : Hy (Page.space.Sym L I)}
      {r B : Hy ℝ} {n : ℕ}
      (h : Roll b A m k X a) (g : Snap .space b B p r (n+96) k Y f)
      (hp : Ev (1 ≤ p)) (hr : Ev (1 ≤ r)) (hrp : r ≲[b] p)
      (R : ℝ) (hR : 1 ≤ R)
      (hout : Ev (∀ j i, Y.get j i ≠ 0 → slam j.1 / p ∈ Set.Icc R⁻¹ R))
      (hf : Ev (∀ q ξ, f q ξ ≠ 0 → rad ξ ∈ Set.Icc R⁻¹ R)) :
    Snap .space b ((A * p^m) * B) p r n k (X ⊚ Y) (fun q ξ => a q (p • ξ) * f q ξ)

  snap_mul' [HPeriod] {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget} {A p : Hy ℝ}
      {m : ℝ} {k : ℕ} {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
      {Y : Hy (SOp J L)} {f : Hy (Page.space.Sym J L)}
      {r B : Hy ℝ} {n : ℕ}
      (h : Roll b A m k X a) (g : Snap .space b B p r (n+96) k Y f)
      (hp : Ev (1 ≤ p)) (hr : Ev (1 ≤ r)) (hrp : r ≲[b] p)
      (R : ℝ) (hR : 1 ≤ R)
      (hin : Ev (∀ j i, Y.get j i ≠ 0 → slam i.1 / p ∈ Set.Icc R⁻¹ R))
      (hf : Ev (∀ q ξ, f q ξ ≠ 0 → rad ξ ∈ Set.Icc R⁻¹ R)) :
    Snap .space b (B * (A * p^m)) p r n k (Y ⊚ X) (fun q ξ => f q ξ * a q (p • ξ))

namespace Roll
export Spat.RollOps (adjust mono congr zero add neg sub smul sum one mul dag rowFin colFin omb
  right sandwich comm_ring bar cbar reflect snap_mul snap_mul')
end Roll

namespace RingCut
export Spat.RollOps (snap)
end RingCut

/-! ## Wave operators -/

class Spat.WaveOps : Prop where
  roll_sp_sense [HPeriod] {b : Budget} {k : ℕ} (s : Sense) :
    Roll b 1 0 k (sp fun u _ => if u = s then 1 else 0) (fun _ _ => senseMat s)
  roll_sp_n [HPeriod] {b : Budget} {k : ℕ} :
    Roll b 1 1 k (sp fun _ n => n) (fun _ ξ => rad ξ • 1)
  roll_sprojectTT [HPeriod] {b : Budget} {k : ℕ} :
    Roll b 1 0 k sprojectTT (fun _ => ttMat)

  reflectWave [HPeriod] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy (SOp WaveIx WaveIx)}
      {a : Hy (Page.space.Sym WaveIx WaveIx)} (h : Roll b A m k X a) (r : Reflection) :
    Roll b A m k (sreflectWave r ⊚ X ⊚ sreflectWave r)
      (fun q ξ => viaWave q * a (r.space q) (Reflection.rot q *ᵥ ξ) * viaWave (r.space q))
  left_wave [HPeriod] {b : Budget} {A p : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy (SOp WaveIx WaveIx)}
      {a : Hy (Page.space.Sym WaveIx WaveIx)} {χ : ℝ → ℝ} (h : Roll b A m k X a) (hχ : RingCut χ)
      (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b (A * p^m) p 1 n k
      ((sp fun _ l => χ (l / p)) ⊚ X) (ringSym χ p a)
  right_wave [HPeriod] {b : Budget} {A p : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy (SOp WaveIx WaveIx)}
      {a : Hy (Page.space.Sym WaveIx WaveIx)} {χ : ℝ → ℝ} (h : Roll b A m k X a) (hχ : RingCut χ)
      (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b (A * p^m) p 1 n k
      (X ⊚ sp fun _ l => χ (l / p)) (ringSym χ p a)
  comm_wave [HPeriod] {b : Budget} {A p : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy (SOp WaveIx WaveIx)}
      {a : Hy (Page.space.Sym WaveIx WaveIx)} {χ : ℝ → ℝ}
      (h : Roll b A m k X a) (hχ : RingCut χ) (hp : Ev (1 ≤ p)) :
    OMB b 1 1
      ((sp fun _ l => χ (l / p)) ⊚ X - X ⊚ (sp fun _ l => χ (l / p))) (A * p^(m-1))

  snap_wave [HPeriod] {b : Budget} {p : Hy ℝ} {k : ℕ} {χ : ℝ → ℝ}
      (hχ : RingCut χ) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b 1 p 1 n k (sp fun _ l => χ (l / p)) (fun _ ξ => χ (rad ξ) • 1)

export Spat.WaveOps (roll_sp_sense roll_sp_n roll_sprojectTT)

namespace Roll
export Spat.WaveOps (reflectWave left_wave right_wave comm_wave)
end Roll

namespace RingCut
export Spat.WaveOps (snap_wave)
end RingCut

/-! ## Construction -/

namespace Spat

variable {I J : Type}

/-- Agreement along the wall, tested away from spatial frequency zero. -/
structure Match [Fintype I] [Fintype J] (k : ℕ) (a : Hy (Bool → SpatialSym I J)) : Prop where
  val (c : ℝ) (hc : 0 < c) :
    Ev (∀ x, ESU.z x = 0 → ∀ ξ, c ≤ ‖ξ‖ → a true x ξ = a false x ξ)
  der (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    Ev (∀ x, ESU.z x = 0 → ∀ ξ, c ≤ ‖ξ‖ → ∀ i,
      Ederiv i (fun y => a true y ξ) x = Ederiv i (fun y => a false y ξ) x)

/-- The two frequency sizes are comparable, away from zero. -/
def both (t r : ℝ) : Prop := r / 1000 ≤ |t| ∧ |t| ≤ 1000 * r

/-- Single spatial family with given symbol, viewed as spacetime operator. -/
structure Shot [Fintype I] [Fintype J] [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℝ)
    (k : ℕ) (ε R : ℝ) (X : Hy (COp I J)) (a : Hy (SpatialSym I J)) : Prop where
  localTime : Ev (LocalTime X (readSlice X))
  roll (t : Hy ℝ) : Roll b A m k (readSlice X t) (fun q => a (t,q))
  narrow : Ev (∀ j i, X.get j i ≠ 0 →
    R < slam i.1.2 ∧ |slam j.1.2 - slam i.1.2| ≤ ε * slam i.1.2 ∧
      |tau j.1.1 - tau i.1.1| ≤ ε * slam i.1.2)
  shift (hm : 0 ≤ m) : Shift b A m .F .F X

/-- Spatial family and completions, with conic agreement. `paired` applies
to order zero principal sandwiches whose touching ends (for the purpose of
the operator composition) are supported in the region `both`, and with
corresponding support on the principal symbols. -/
structure DoubleShot [Fintype I] [Fintype J] [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℝ)
    (k : ℕ) (ε R : ℝ) (X : Hy (COp I J)) (Y : Hy (Bool → COp I J))
    (a : Hy (Bool → SpatialSym I J)) : Prop where
  main : Shot b A m k ε R X (fun q => a (decide (0 ≤ ESU.z q)) q)
  side (s : Bool) : Shot b A m k ε R (Y s) (a s)
  paired {L N : Type} [Fintype L] [Fintype N]
      {Z : Hy (COp J N)} {W : Hy (COp L I)}
      {l : Hy (FSym J N)} {r : Hy (FSym L I)}
      (hl : Principal b 1 0 Z l) (hr : Principal b 1 0 W r)
      (hZ : Ev (∀ j i, Z.get j i ≠ 0 → both (tau i.1.1) (slam i.1.2)))
      (hW : Ev (∀ j i, W.get j i ≠ 0 → both (tau j.1.1) (slam j.1.2)))
      (hl' : Ev (∀ q ζ, 1 < ‖ζ‖ → l q ζ ≠ 0 → both (ζ 0) (rad (space ζ))))
      (hr' : Ev (∀ q ζ, 1 < ‖ζ‖ → r q ζ ≠ 0 → both (ζ 0) (rad (space ζ)))) :
    Sewn b A m .F .F k (Z ⊚ X ⊚ W) (fun s => Z ⊚ Y s ⊚ W) ∧
    ∀ s : Bool, Principal b A m (Z ⊚ Y s ⊚ W) (fun q ζ => l q ζ * a s q (space ζ) * r q ζ)

end Spat

open Spat

class SpatAPI : Prop where
  rollOps : RollOps
  waveOps : WaveOps
  shoot {I J : Type} [Fintype I] [Fintype J] [HPeriod]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ} {a : Hy (Bool → SpatialSym I J)}
      (hk : k = 1 ∨ k = 2) (ha : ∀ s : Bool, SpatialSymbol b A m (a s)) (hmatch : Match k a)
      (ε R : ℝ) (hε : 0 < ε) :
    ∃ (X : Hy (COp I J)) (Y : Hy (Bool → COp I J)), DoubleShot b A m k ε R X Y a

attribute [instance] SpatAPI.rollOps SpatAPI.waveOps

/-! ## Real structure helper -/

theorem LocalTime.cbar [Period] [BaseAPI] [TimeAPI]
    {I J : Type} [Swap I] [Swap J] {X : COp I J} {S} (h : LocalTime X S) :
    LocalTime (cbarMat X) (fun t => scbarMat (S t)) where
  periodic t := congrArg scbarMat (h.periodic t)
  cont j i := by
    simp only [scbarMat_get]
    exact h.bar.cont _ _
  eq := MatOp.ext fun q p => by
    rw [cbarMat_get, h.bar.eq, instantOp_get, instantOp_get]
    simp only [scbarMat_get]
  rowFin := by rw [cbarMat]; exact Signed.bars_rowFin _ _ h.rowFin
  colFin := by rw [cbarMat]; exact Signed.bars_colFin _ _ h.colFin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
