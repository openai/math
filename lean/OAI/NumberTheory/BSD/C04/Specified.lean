module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Direct.Restr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open HeckeWeil.AR Filter Topology

variable {N I γ : Type*} {L : N → Type*} {M : I → Type*}
variable [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]

inductive Specified (u : Filter N) (eval : ∀ n, γ → ShaFiniteness.F (L n)) :
    (∀ n, ShaFiniteness.F (L n)) → Prop where
  | gen (a : γ) : Specified u eval (fun n => eval n a)
  | zero : Specified u eval (fun _ => 0)
  | shift {f} : Specified u eval f → ∀ a : ℝ, Specified u eval (fun n => shift (f n) a)
  | dil {f} : Specified u eval f → ∀ a : ℝ, Specified u eval (fun n => dil a (f n))
  | sup {f g} : Specified u eval f → Specified u eval g → Specified u eval (fun n => f n ⊔ g n)
  | congr {f g} : Specified u eval f → (∀ᶠ n in u, f n = g n) → Specified u eval g

structure RestrictionLow (u : Ultrafilter I) (π : I → N)
    (H : ∀ i, ShaFiniteness.F (L (π i)) → ShaFiniteness.F (M i)) (C : ∀ i, M i) : Prop where
  /-- The negative tail (in our use we control this by prediction on
  polynomially many high levels). -/
  below (f : ∀ n, ShaFiniteness.F (L n)) (a b : ℝ) :
    (∀ᶠ i in u, InCap a b (f (π i))) →
    Tendsto
      (fun i => gap (anchor a) (ShaFiniteness.restr (C i) (H i (f (π i)))) / len (C i))
      u (𝓝 0)
  /-- The two-test inequality, at strike 0 and clipping (in the second
  summand) above at the given common bound. -/
  two (f g : ∀ n, ShaFiniteness.F (L n)) (b : ℝ) (hb : 0 < b) :
    (∀ᶠ i in u, InCap (-b) b (f (π i))) →
    (∀ᶠ i in u, InCap (-b) b (g (π i))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (len (ShaFiniteness.restr (C i) (H i (f (π i))) ⊓ 0)
        + gap (ShaFiniteness.restr (C i) (H i (g (π i))) ⊓ anchor b) 0) / len (C i)
        ≤ len (f (π i) ⊔ g (π i)) + ε

structure RestrictionOK (u : Ultrafilter I) (π : I → N)
    (H : ∀ i, ShaFiniteness.F (L (π i)) → ShaFiniteness.F (M i)) (C : ∀ i, M i)
    (Sp : (∀ n, ShaFiniteness.F (L n)) → Prop) : Prop
    extends RestrictionLow u π H C where
  law (f : ∀ n, ShaFiniteness.F (L n)) (hf : Sp f) (a b t : ℝ) :
    (∀ᶠ i in u, InCap a b (f (π i))) →
    Tendsto
      (fun i => len (ShaFiniteness.restr (C i) (H i (f (π i))) ⊓ anchor t) / len (C i)
        - len (f (π i) ⊓ anchor t))
      u (𝓝 0)
  order (f g : ∀ n, ShaFiniteness.F (L n)) (hf : Sp f) (a b t : ℝ) :
    (∀ᶠ i in u, InCap a b (f (π i))) →
    (∀ᶠ i in u, InCap a b (g (π i))) →
    (∀ᶠ i in u, f (π i) ≤ g (π i)) →
    Tendsto
      (fun i => gap (ShaFiniteness.restr (C i) (H i (f (π i))) ⊓ anchor t)
        (ShaFiniteness.restr (C i) (H i (g (π i)))) / len (C i))
      u (𝓝 0)

end OAI.NumberTheory.BSD.C04
