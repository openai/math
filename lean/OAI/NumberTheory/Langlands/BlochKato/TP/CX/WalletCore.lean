module

public import OAI.NumberTheory.Langlands.BlochKato.TP.WalletData
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanTill

/-!
# Core currency validation
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : ℕ → Type} {R : Rates K} {A : Aura K}

theorem wallet_valid (h : A.Shines R) (q : QBatch I)
    (k : ∀ {s u t : HD I K} {s' u'} (ds : A.Tableau s s') (du : A.Tableau u u') {x p},
      (A.hbed I).Drape x p s t →
      POL (uf.cls fun n => ∑ᶠ i, Raw.vol A.P A.b (reps s n i)) →
      ∀ ut : u ≤ t, Loan (h.table q du) (h.table q ds)
        ((A.dust I).X.fetch s t (mark x p) ∘ₗ (A.dust I).X.Wup ut) (N.log ^ 4).exp) :
    (h.wallet q).Valid A.panel where
  till {d} hd := by
    have r : Receipts (fun _ => A.E) (A.plate (reps d)) :=
      hd.tableau.quarto.mono fun _ p => h.ball_plate p
    let w := h.table q hd.tableau
    have c : (h.wallet q).cheap d = (fun f => Loan w w f 1) := by
      funext
      exact propext ⟨fun x => x hd, fun x _ => x⟩
    have e : (h.wallet q).red d = SignalRed w := by
      funext
      exact propext ⟨fun x => x hd, fun x _ => x⟩
    rw [c, e]
    exact r.till w
  red _ _ hp hd := ⟨_, by growth [huge_N], hp hd⟩
  neg _ _ _ hp hd he := (hp hd he).neg
  tint hd he _ _ _ f g h _ :=
    ⟨_, by growth [huge_N], (g he hd).comp ((h he).comp (f hd he))⟩
  fetch _ _ _ _ ks ku hu hs := k hs.tableau hu.tableau ks hs.mass ku.le

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
