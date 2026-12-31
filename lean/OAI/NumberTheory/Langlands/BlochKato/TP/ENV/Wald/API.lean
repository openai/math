module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Flows
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Upper
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Warren
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord

/-!
# Wald: unary Laurent comparison for coated kits

Assembly specializes to a stage; API quantifies over stages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald


open Studio Local BKF Shader CMP

/-- Wald property of a gleaming collection of warps and an album:
for coated kit staff, coherent meromorphic comparison and wing
identities are available. -/
def Assembly {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Ring R]
    {S : Spools R (Paint K)} (B : Album S.nominal)
    {p : ℕ} [Fact p.Prime] (g : Gleam p (S.warp p) (tack K))
    (D : Finset (Place ℚ)) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    {k : Kit p I} {W : k.Wing} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
    {T : Staff (S.warp p) I} {O : Coat (ofKit k) T},
    W.Sound.{0} → Armor.Sound ρ D → (∀ v, ρ ((base p).galMap v) = k.ρ v) →
    (∀ m, ((W.ink ρ).a m).Action) →
    (∀ m, ((W.ink ρ).l m).Good ((W.ink ρ).a m) (rat p).toPlace) →
    O.Seated ρ D g → O.Warren ρ D g W →
    ∃ (H : River p B T) (U : Upper B k), H.Flows O ρ D ∧ WingFin O W g ρ H U

def API : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {S : Stage K} {p : ℕ} [Fact p.Prime]
    {g : Gleam p (S.spools.warp p) (tack K)} {D}
    {B : Album S.spools.nominal} {A : Affix S.spools.F B},
    S.Primed → (∀ U, (S.F U).Chord) → Armor.Strong S → Armor.Safe p D → g.Vicinal →
    A.Illustrated → B.Operates → Assembly B g D

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
