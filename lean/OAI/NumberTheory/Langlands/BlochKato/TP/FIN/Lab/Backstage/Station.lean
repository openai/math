module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Backstage
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Label
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Broadcast

/-!
# Setting up the radio with a wing movement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [Ring R] {K : Kit p ι} {J : Finset ℕ} (G : Pilot R K J)

namespace Backstage

variable {G} {B : Backstage G} {d : Panel p} {W : K.Wing} {e : Edge J}

/-- A paid wing transfer supported by spot formulas gives reception
for both kinds of paths into the pilot's paid leaf:
the Kit-valued deep movement and the wing-valued vertex movement. -/
theorem receives (h : W.Sound.{0})
    (A : Atlas (B.paid e)) (lit : ∀ i, (A.atSpot i).Lit d)
    {transfer : (K.Wide → G.P e) → (K.Wide → G.P e) → Prop}
    (over : ∀ i, (A.atSpot i).Shows d W.over transfer)
    (move : ∀ v, transfer (pad (col (B.spend e) v)) (pad (across (G.pay e) (G.move e v))))
    (wy : ∀ v, transfer (col (B.sendY e) v) (G.wy e v)) :
    B.Receives d W e := by
  have ok : ∀ i, (A.atSpot i).Shows d K (fun _ _ => False) :=
    fun _ => Eventually.of_forall fun _ _ _ _ _ => False.elim
  obtain ⟨r,_,good⟩ := broadcast h A lit ok over
  refine ⟨r,fun v => pad_inj (κ := K.Pos) ?_,fun v => good _ _ (wy v)⟩
  rw [pad_col,r.upper,r.count]
  exact good _ _ (move v)

end Backstage

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
