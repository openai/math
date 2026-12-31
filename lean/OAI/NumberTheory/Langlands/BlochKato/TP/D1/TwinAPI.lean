module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twinned
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Mallet.Valid.Mallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Seated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# High-width Tate synchronization

For two days on the same Stage with a common scalar source.
Also small alignment lemma for using the Tate rotor.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open ENV

lemma rotor_square (K : Type) {p : ℕ} [Fact p.Prime] {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
    (h : ⇑ρ = (Rotor.tate K p Unit 1).P) :
    ρ = Shader.square ℚ p 1 := by
  refine MonoidHom.ext (fun σ => ?_)
  rw [h]
  ext i j
  cases i
  cases j
  simp [Rotor.tate, Rotor.twist, Rotor.trivial, Shader.square_apply]

open Studio Local Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

abbrev morning (S : Stage K) {p : ℕ} [Fact p.Prime] (T : ENV.Staff (S.spools.warp p) Unit) :
    Day K S.E :=
  ⟨p,S.spools.warp p,T⟩

/-- One site's hypotheses. -/
structure Steaming (S : Stage K) (Z : Zoom S.E) (L : Fabric Z.target.R (Paint K))
    (D : Finset (Place ℚ)) (p : ℕ) [Fact p.Prime]
    (T : ENV.Staff (S.spools.warp p) Unit) : Prop where
  safe : Armor.Safe p D
  sound : Armor.Sound (Shader.square ℚ p 1) D
  kit : ∃ (g : Gleam p (S.spools.warp p) (tack K))
    (k : BKF.Kit p Unit) (O : Coat (.ofKit k) T),
    g.Vicinal ∧ Aglow S g ∧ k.Tate ∧ O.Seated (Shader.square ℚ p 1) D g
  linkage : ∃ m : Mallet Z L (morning S T).scalar, m.Valid S.P S.b

variable (K) in
def TwinAPI : Prop :=
  ∀ [Fabric.ForestTheorem] [HaveSpray], Pixel.ReceiptAPI K → Pixel.EraAPI K →
    Fabric.FrostTheorem →
    ∀ {S : Stage K}, S.Ready → Armor.Strong S →
    ∀ {Z : Zoom S.E} {L : Fabric Z.target.R (Paint K)} {D : Finset (Place ℚ)}
      {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {T T'},
      Steaming S Z L D p T → Steaming S Z L D p' T' →
      ∀ y, Twinned Z ⟨S.P,S.b⟩ (morning S T) (morning S T') D y

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
