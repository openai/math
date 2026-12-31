module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Radio
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Label
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Deck

/-!
# Assemble a Radio from spot tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}
variable (K)
variable (d : Panel p) (W : K.Wing)
variable {V : Type} [AddCommGroup V] (m : Mesh (Torch p) V)

open Scope Filter

variable {d K W m}

theorem broadcast (h : W.Sound.{0}) (A : Atlas m)
    (lit : ∀ i, (A.atSpot i).Lit d)
    {move : (ι → V) → (ι → V) → Prop}
    {hop : (K.Wide → V) → (K.Wide → V) → Prop}
    (ok : ∀ i, (A.atSpot i).Shows d K move)
    (over : ∀ i, (A.atSpot i).Shows d W.over hop) :
    ∃ R : Radio d W m,
      (∀ v t, move v t → R.Clear v t) ∧ (∀ v t, hop v t → R.Clear' v t) := by
  change A.Lit d at lit
  obtain ⟨N,⟨D⟩,⟨G⟩⟩ := ((lit.deck h.under ok).and (lit.deck h.upper over)).exists
  exact ⟨⟨D.rotor,G.rotor,D.link lit h.under,G.link lit h.upper,rfl,
    D.pad_eq G lit h,G.approx lit h⟩,
    fun _ _ => D.clears,fun _ _ => G.clears⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
