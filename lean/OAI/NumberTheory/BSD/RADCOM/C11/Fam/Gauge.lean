module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Maps
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet C11EC

variable {C : Sheet} [C.Linear KB]

/-- A gauged operator family. -/
structure GaugeOp (W : C.Ob) (I : Type) [Fintype I] extends Op W (mp I) where
  base (t : I → Γ) : toSpot.aff.Fn
  base_spec (t) : toSpot.LFrame (torLine t) (base t)
  /-- Isomorphism on W from evaluation (using base vector). -/
  gauge (t : I → Γ) : W.Endˣ

variable {W V Z : C.Ob} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

namespace GaugeOp

variable (P : GaugeOp W I)

/-- The gauge arrow on W. -/
abbrev arrow (t : I → Γ) : C.Arr := (P.gauge t : W.End).arr

/-- Normalization condition, used on the limit side. -/
structure Normalized : Prop where
  base : P.base 0 = 1
  gauge : P.gauge 0 = 1

/-- Commutation with an endomorphism. -/
structure Comm (p : W.End) : Prop where
  act : P.Centralizes p
  gauge (t) : Commute p (P.gauge t : W.End)

variable (Q : GaugeOp V J)

/-- Compatibility along reindexing. -/
structure Reindex (e : I ≃ J) (f : C.Arr)
    extends Op.Along P.toOp Q.toOp (rename e) f where
  base (t : J → Γ) : Q.base t = toMap.comap (P.base (t ∘ e))
  gauge (t : J → Γ) : f ⊚ P.arrow (t ∘ e) = Q.arrow t ⊚ f

/-- Binary product identification along coordinates. -/
structure Product [C.Tensor] (R : GaugeOp Z K) (e : I ⊕ J ≃ K) (f : C.Arr)
    extends Op.Joins P.toOp Q.toOp R.toOp
      (rename (e ∘ Sum.inl)) (rename (e ∘ Sum.inr)) f where
  base (t : K → Γ) : R.base t =
    left.comap (P.base (t ∘ e ∘ Sum.inl)) * right.comap (Q.base (t ∘ e ∘ Sum.inr))
  gauge (t : K → Γ) :
    f ⊚ (P.arrow (t ∘ e ∘ Sum.inl) * Q.arrow (t ∘ e ∘ Sum.inr)) = R.arrow t ⊚ f

end GaugeOp

/-- Array operator family at torsion points. -/
def piGaugeOp {Ω : Type} (y : Ω → I → Γ)
    (act : (Ω → KB) →ₐ[KB] W.End)
    (gauge : (I → Γ) → W.Endˣ) : GaugeOp W I where
  toOp := piOp (fun ω => torspt (y ω)) act
  base t := piLFrame (fun ω => torspt (y ω)) (torLine t)
  base_spec t := piLFrame_spec (fun ω => torspt (y ω)) (torLine t)
  gauge := gauge

end OAI.NumberTheory.BSD.RADCOM.C11
