module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Spigot
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Berth

/-!
# Pricing the singleton rectangle

For either dock endpoint it suffices to identify the shrunken
sections with the original dot. `Square` furnishes that identification
on the light endpoint by pinning and on the scale endpoint via plumb.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spot
open Filter Scale CX Function
open scoped ENNReal Topology Slices

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {w : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra w κ}
variable {U : Raw P b T} {I : Batch}

theorem sticker (bed : (P.hbed I b).OK) (ok : U.OK)
    (hc : Tendsto (fun n => w n * ENNReal.ofReal (U.c n)) uf.f (𝓝 2))
    (hk : ∀ᶠ n in uf.f, Cardinal.mk (ℚ × (E n).M) ≤ κ n)
    {X : Hull T.target I K}
    (c : ∀ d e : HD I K, Spot P b I.first d e → d.2 = 0 → ∀ v,
      Tendsto (fun n => ∑ᶠ i, Raw.vol P b (e.rep n i)) uf.f (𝓝 v) →
      Nonempty ((U.F I).W e ≃ₗ[T.target.R] X.dot ∅ d 0)) :
    Sticker P b X := by
  intro d rect hi f hf v hv
  have hd : (P.hbar I b).High d := ⟨fun _ => by simp [rect], hi⟩
  obtain ⟨e, h⟩ := shrink bed I.first hd
  have hu : Tendsto (fun n => Raw.vol P b (d.rep n (I.first n))) uf.f (𝓝 v) :=
    hv.congr' (hf.eventually.mono fun n hn =>
      congrArg (Raw.vol P b) (hn (I.first n)).symm)
  have hw := c d e h rect v (hu.congr' (EventuallyEq.symm (h.total ok.pos)))
  rw [Raw.eta_W ok h.lower] at hw
  obtain ⟨a⟩ := hw
  let a' := (Submodule.equivMapOfInjective _ Raw.eta_inj _).trans a
  have hl := h.length ok _ (by simp) hc hu
  have st : T.target.Stone (U.w e) :=
    T.stone_sub_of_length hk _ (hl.trans_ne (by finiteness))
  exact ⟨st.of_bijective (T.target.equivar_linearMap a'.symm.toLinearMap) a'.symm.bijective,
    (T.target.length_equiv a').symm.trans hl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spot

