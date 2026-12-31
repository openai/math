module

public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.StorageTransport

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Choosing a drifting bank in the stepped store. -/

open Set Filter

@[expose] def FarBank {Ω T : Store.{0}} (ρ : Ω.Hom T) (core : Ω.Region) : Prop :=
  ∃ d : T.Region, T.Bank d ∧
    (∀ m, Ω.Agree core m 1 → T.Agree d (ρ.move m) 1) ∧
    ∀ r, Ω.Tiny r → ρ.region r ≤ dᶜ

open Slots

variable {κ : Type}

private theorem drift {core : (store κ).Region} (B : (store κ).Bank core) :
    ∃ d : ℕ → (store κ).Region, (∀ n, (store κ).Bank (d n)) ∧ (∀ n, d n ≤ core) ∧
      ∀ r, (store κ).Tiny r → ∀ᶠ n in atTop, r ≤ (d n)ᶜ := by
  obtain ⟨m,h⟩ := B
  change Move κ at m
  let s (n : ℕ) : Move κ := .serial ⟨(n+·),fun _ _ e => Nat.add_left_cancel e⟩
  refine ⟨fun n => (store κ).act (m * s n) ⊤, fun _ => ⟨_,le_rfl⟩,?_,?_⟩
  · rintro n _ ⟨x,-,rfl⟩
    exact h ⟨s n x,trivial,rfl⟩
  · intro r hr
    change Set.Finite r at hr
    obtain ⟨b,hb⟩ := ((hr.preimage m.injective.injOn).image Prod.snd).bddAbove
    filter_upwards [eventually_gt_atTop b] with n hn
    rintro _ hr ⟨x,-,rfl⟩
    have : n + x.2 ≤ b := hb ⟨s n x,hr,rfl⟩
    omega

theorem farBank {core : (store κ).Region} (B : (store κ).Bank core)
    {I : Type} (U : UFrame I) [U.CI]
    (ρ : (store κ).Hom (U.store fun _ => store κ))
    (reg : ∀ r, ρ.region r = U.cls fun _ => r)
    (mov : ∀ m, ρ.move m = U.cls fun _ => m) : FarBank ρ core := by
  obtain ⟨d,v,w,h⟩ := drift B
  obtain ⟨g,z⟩ := UFrame.CI.exists_tendsto U
  refine ⟨U.cls (d ∘ g),(U.store_bank ..).mpr (Eventually.of_forall fun _ => v _),?_,?_⟩
  · intro m e
    rw [mov, ← ρ.one, mov]
    exact (U.store_agree ..).mpr (Eventually.of_forall fun i => e.mono (w _))
  · intro r hr
    rw [reg]
    exact (U.cls_le _ (fun i => (d (g i))ᶜ)).mpr (z.eventually (h _ hr))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
