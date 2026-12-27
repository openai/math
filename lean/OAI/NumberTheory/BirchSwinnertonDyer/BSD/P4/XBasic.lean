module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Tame

/-!
# Tide with frames and estimates

Longitudinal growth estimates for families (finite widths and tame
changes of cutoff), on the data before choosing Laurent coordinates.
The parameter `u` is for ordinary tameness. The (typically smaller)
parameter `b` specifies the allowed exponential-linear width budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4
universe v u₀

structure XTide {V : Type} [Nontrivial V] (v : V)
    (C : Type u₀) [Category.{v} C] [Preadditive C] extends Tide V C where
  frame (q : ℝ) : (X q).Frame
  port : toTide.Port v
  basis : port.B.Frame

namespace XTide

open Wide

variable {I J V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

/-- Ordinary growth checks (with auxiliaries), also with log-cutoffs varying. -/
structure Test (X : I → XTide v C) : Prop where
  frame {q} (mq : Poly u q) :
    Frame.Test T h u (fun i => (X i).frame (q i))
  inc {q r} (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r) :
    Wide.MapTest T h u (fun i => (X i).inc (hqr i))
  basis : Band.Frame.Test T u (fun i => (X i).basis)
  beta {q} (mq : Poly u q) :
    Band.MapTest T u (fun i => (X i).port.beta (q i))
  inv {q k l} (mq : Poly u q) (mk : Moderate u k) (ml : Moderate u l)
      (len : Poly u fun i => max (l i - k i) 0 / Real.exp (q i)) :
    T.GoodMap u (fun i => inv <| (X i).port.betaBand (q i) (k i) (l i))

/-- Ordinary growth estimates with auxiliaries. -/
def Tame (X : I → XTide v C) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (u ∘ r) → Test T h w (X ∘ r)

/-- Width sharper bound when log-cutoffs vary linearly in the second parameter. -/
def Width (b : I → ℝ) (X : I → XTide v C) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Lin w (b ∘ r) →
    ∀ ⦃q⦄, Lin w q →
    ExpLin w (fun j => ((X (r j)).X (q j)).ceil) ∧
    ExpLin w (fun j => ((X (r j)).X (q j)).floor)

variable {T h u} {b q r : I → ℝ} {X : I → XTide v C}

namespace Tame

theorem here (hX : Tame T h u X) : Test T h u X := hX id (.refl _)

theorem reindex (hX : Tame T h u X) (r : J → I) :
    Tame T h (u ∘ r) (X ∘ r) :=
  fun _ _ s e => hX (r ∘ s) e

theorem mono (hX : Tame T h u X) {w} (e : Poly w u) : Tame T h w X :=
  fun _ _ r d => hX r (d.trans (e.comp _))

theorem point (hX : Tame T h u X) (i : I) : Tame T h (0 : Unit → ℝ) (fun _ => X i) :=
  (hX.reindex (fun _ => i)).mono (.const ..)

theorem frame (hX : Tame T h u X) (mq : Poly u q) :
    Frame.Tame T h u (fun i => (X i).frame (q i)) :=
  fun _ _ r e => (hX r e).frame (e.trans (mq.comp _))

theorem inc (hX : Tame T h u X) (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r) :
    Wide.MapTame T h u (fun i => (X i).inc (hqr i)) :=
  fun _ _ s e => (hX s e).inc (e.trans (mq.comp _)) (e.trans (mr.comp _)) (fun _ => hqr _)

theorem basis (hX : Tame T h u X) : Band.Frame.Tame T u (fun i => (X i).basis) :=
  fun _ _ r e => (hX r e).basis

theorem beta (hX : Tame T h u X) (mq : Poly u q) :
    Band.MapTame T u (fun i => (X i).port.beta (q i)) :=
  fun _ _ r e => (hX r e).beta (e.trans (mq.comp _))

end Tame

namespace Width

theorem here (hX : Width b X) (mq : Lin b q) :
    ExpLin b (fun i => ((X i).X (q i)).ceil) ∧ ExpLin b (fun i => ((X i).X (q i)).floor) :=
  hX id (.refl _) mq

theorem reindex (hX : Width b X) (r : J → I) : Width (b ∘ r) (X ∘ r) :=
  fun _ _ s e => @hX _ _ (r ∘ s) e

theorem mono (hX : Width b X) {w} (e : Lin w b) : Width w X :=
  fun _ _ r d => @hX _ _ r (d.trans (e.comp _))

end Width

/-- Polynomial widths at fixed cutoffs. -/
structure Tight (u : I → ℝ) (X : I → XTide v C) : Prop where
  ceil (q : ℝ) : Poly u (fun i => ((X i).X q).ceil)
  floor (q : ℝ) : Poly u (fun i => ((X i).X q).floor)


theorem Tight.reindex (hX : Tight u X) (r : J → I) : Tight (u ∘ r) (X ∘ r) :=
  ⟨fun q => (hX.ceil q).comp r, fun q => (hX.floor q).comp r⟩

theorem Tight.mono (hX : Tight u X) {w} (e : Poly w u) : Tight w X :=
  ⟨fun q => e.trans (hX.ceil q), fun q => e.trans (hX.floor q)⟩

end XTide
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
