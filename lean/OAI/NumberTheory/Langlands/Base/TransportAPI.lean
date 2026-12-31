module

public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! Closure theorems for validity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open Cardinal

class HaveHome : Prop where
  /-- A small ultrapower admits passage home, in an existentially closed base. -/
  of_ec (B : Base) {Λ} (h : B.R.EC Λ)
    {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    Nonempty (Home B U)
  dense_of_ec (B : Base) {Λ} (h : B.R.EC Λ)
    {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    ∃ r : Home B U, r.p.T.IsDense

class HaveScaled : Prop where
  /-- Validity is preserved by arbitrary scaling; thresholds unchanged. -/
  good {B : Base} {D} (h : B.Good D) (c : {x : ℝ // 0 < x}) :
    (B.scale c).Good D

class HaveRelay : Prop where
  /-- Passage into a valid base (starting from valid bases with common thresholds). -/
  exists_good {I : Type} (U : UFrame I) [U.CI] (A : I → Base) {D}
    (h : ∀ i, (A i).Good D) :
    ∃ B : Base, B.Good D ∧ Nonempty (Relay U A B)
  dense_exists_good {I : Type} (U : UFrame I) [U.CI] (A : I → Base) {D}
    (h : ∀ i, (A i).Good D) :
    ∃ B : Base, B.Good D ∧ ∃ r : Relay U A B, r.p.T.IsDense

theorem Good.scale [HaveScaled] {B : Base} {D} (h : B.Good D) (c : {x : ℝ // 0 < x}) :
    (B.scale c).Good D :=
  HaveScaled.good h c

instance [HaveScaled] (B : Base) [B.Valid] (c : {x : ℝ // 0 < x}) : (B.scale c).Valid := by
  obtain ⟨_, h⟩ := Valid.exists_good (B := B)
  exact (h.scale c).valid

theorem nonempty_home [HaveHome] (B : Base) [B.Valid]
    {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    Nonempty (Home B U) :=
  HaveHome.of_ec _ B.exists_ec.choose_spec U small

theorem exists_dense_home [HaveHome] (B : Base) [B.Valid]
    {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    ∃ r : Home B U, r.p.T.IsDense :=
  HaveHome.dense_of_ec _ B.exists_ec.choose_spec U small

end OAI.NumberTheory.Langlands.Base
