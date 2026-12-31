module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Berth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Till.Red

/-!
# Wallet for Catalyst sampling
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : ℕ → Type} {R : Type} [Ring R]

/-- High rectangle with polynomial total volume. -/
structure Pocket (p : Panel K) (d : HD I K) : Prop where
  rect : d.2 = 0
  high (i : ℕ) : 0 ≤ (p.bed I).w d i
  mass : POL (uf.cls fun n => ∑ᶠ i, tray p.P p.b (reps d n i))

/-- Currency predicates on critical section modules. -/
structure Wallet (F : Fabric R (HD I K)) where
  cheap (d : HD I K) : Module.End R (F.W d) → Prop
  red (d : HD I K) : Module.End R (F.W d) → Prop
  tiny (d : HD I K) : Module.End R (F.W d) → Prop
  blink (d e : HD I K) : (F.W d →ₗ[R] F.W e) → Prop

/-- A wallet obeys the following rules on high rectangles:
* Currency consists of a bounded class (a subring) and a class of perturbations
  (lying in its Jacobson radical).
* Tiny errors are perturbations even after transport along an admissible chart change.
-/
structure Wallet.Valid {F : Fabric R (HD I K)} (w : Wallet F) (p : Panel K) : Prop where
  till {d} : Pocket p d → Till (w.cheap d) (w.red d)
  red {d} : Pocket p d → ∀ {f}, w.tiny d f → w.red d f
  neg {d e} : Pocket p d → Pocket p e → ∀ {f}, w.blink d e f → w.blink d e (-f)
  tint {d e} : Pocket p d → Pocket p e →
    ∀ {f g h}, w.blink d e f → w.blink e d g → w.tiny e h →
      w.red d (g ∘ₗ h ∘ₗ f)
  fetch {d e t} : Pocket p d → Pocket p e →
    ∀ {x a}, (p.bed I).Drape x a d t → (hed : (p.bed I).Drape x a e t) →
      w.blink e d (F.fetch d t (mark x a) ∘ₗ F.Wup hed.le)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
