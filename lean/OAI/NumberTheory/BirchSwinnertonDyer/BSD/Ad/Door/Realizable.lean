module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Kron

/-!
# Arithmetic realizability
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Common.TruncPath VHS

/-- A continuous representation of the track realizing the inverse
path action and the two Galois actions (tangent, auxiliary). -/
def Realizable (L : Latch) (t : Tip L.U) (a : Arc t.base L.one)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Loop t.base →* Matrix ι ι ℤ)
    (gal auxGal : L.G →* Matrix ι ι ℤ_[2]) : Prop :=
  ∃ ρ : Track (L.probe t) →* Matrix ι ι ℤ_[2],
    Continuous ρ ∧
    (∀ γ, ρ (L.spin t γ) = (M γ).map (algebraMap ℤ ℤ_[2])) ∧
    (∀ g, ρ (L.tangent t g) = gal g) ∧
    (∀ g, ρ (L.atAux t a g) = auxGal g)

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Loop t.base →* Matrix ι ι ℤ} {g h : L.G →* Matrix ι ι ℤ_[2]}

lemma Realizable.continuous (u : Realizable L t a M g h) : Continuous g ∧ Continuous h := by
  obtain ⟨_,hc,_,he,hf⟩ := u
  exact ⟨(hc.comp (L.continuous_tangent t)).congr he, (hc.comp (L.continuous_atAux ..)).congr hf⟩

lemma Realizable.unit : Realizable L t a (ι := ι) 1 1 1 :=
  ⟨1,continuous_const,fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm,
    fun _ => rfl, fun _ => rfl⟩

lemma Realizable.tensor
    {M' : Loop t.base →* Matrix κ κ ℤ} {g' h' : L.G →* Matrix κ κ ℤ_[2]}
    (u : Realizable L t a M g h) (v : Realizable L t a M' g' h') :
    Realizable L t a (kronHom.comp (M.prod M')) (kronHom.comp (g.prod g')) (kronHom.comp (h.prod h')) := by
  obtain ⟨ρ,c,w,p,q⟩ := u
  obtain ⟨ρ',c',w',p',q'⟩ := v
  refine ⟨kronHom.comp (ρ.prod ρ'), ?_, fun γ => ?_, fun x => ?_, fun x => ?_⟩
  · apply continuous_matrix
    intro i j
    exact (c.matrix_elem i.1 j.1).mul (c'.matrix_elem i.2 j.2)
  · ext i j
    change ρ (L.spin t γ) i.1 j.1 * ρ' (L.spin t γ) i.2 j.2 =
       (algebraMap ℤ ℤ_[2]) ((M γ) i.1 j.1 * (M' γ) i.2 j.2)
    rw [w,w',map_mul]; rfl
  · simp [p,p']
  · simp [q,q']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
