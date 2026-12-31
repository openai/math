module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.CargoPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Assembly
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.AcuteAPI

/-!
# Delivery

Receive projected packets (via CX Archive) and test them. They track
solutions at fixed sufficiently deep choices thanks to acuteness
(from the FIN tower analysis).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP FIN _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S}
  {S : Finset VPlace} {tr : Routes c S}

/-- Repackage arrow as a projected parcel (definitionally the depth D output). -/
def Arrow.output {h : A.Sound R} {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr} {b : Board}
    (α : Arrow a f d₀ b) (D) :
    ((d₀.main.gallery A.T a).vial b D).Parcel (f.Folio a c.R) Δ :=
  α D

/-- Projection chain available and gets the exact security receipt
(at all sufficiently deep choices). -/
structure Certified (R : Rates K) : Prop where
  certify : ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {A : Aura K} {e : Court A.S} (z : Zenith R c.χ A e)
    {S : Finset VPlace} (tr : Routes c S) (a : Axes A.b) (f : Orb z.sound c.q S) (d₀ : Dress e tr),
    Header R c → ∀ᶠ b in boards, Presents z tr a f d₀ b ∧
      ∀ α, Gift a f d₀ b α → ∀ᶠ D in atTop,
        Secure (f.gaze a c.R) ((d₀.main.gallery A.T a).vial b D) (α.output D)

theorem Certified.delivery (h : Certified R) : Delivery R True where
  deliver := by
    intro p _ Δ ι d _ _ _ _ _ _ _ _ c A e z S tr a f d₀ header
    filter_upwards [h.certify z tr a f d₀ header] with b hb
    obtain ⟨α, gift⟩ := hb.1.get
    exact Secure.dispatch (p := α.output) (hb.2 α gift)

theorem certify (acute : AcuteAPI K) :
    Certified R where
  certify := by
    intro p _ Δ ι d _ _ _ _ _ _ _ _ c A e z S tr a f d₀ header
    filter_upwards [header.go z tr a f d₀, acute _ (d₀.main.festivity a)] with b hp ht
    refine ⟨hp, fun α gift ↦ ?_⟩
    obtain ⟨raw, _, _, spike⟩ := gift.compares
    have high := spike (by
      filter_upwards [ht] with D hd
      exact hd A.T _ (warmed p).1 (warmed p).2)
    filter_upwards [raw, high] with D lands sharp
    exact Secure.pair (α.output D) (f.look a c.R Δ) (fun d ↦ (⟨a.x, a.hx⟩, d)) (fun d ↦ (⟨a.y, a.hy⟩, d))
      (f.look_ker a c.R Δ _ a.hx) (f.look_ker a c.R Δ _ a.hy) lands sharp

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
