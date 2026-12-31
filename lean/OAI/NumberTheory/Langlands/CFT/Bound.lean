module

public import OAI.NumberTheory.Langlands.CFT.IsInflation.InfRes
public import Mathlib.GroupTheory.Index

/-! Upper bound and induction by normal subgroups. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {Q B G A : Type} [Group Q] [CommGroup B] [Group G] [CommGroup A]
  (σ : Act Q B) (ρ : Act G A) (φ : G →* Q) (i : B →* A)

/-- H¹ vanishes and H² has order dividing the group order. -/
structure BoundedH : Prop where
  vanH1 : VanH1 ρ
  dvd : Nat.card (H2 ρ) ∣ Nat.card G

theorem vanH1_subsingleton [Subsingleton G] : VanH1 ρ := by
  intro x hx
  exact ⟨1, fun g => by rw [Subsingleton.elim g 1, hx.one, map_one, div_one]⟩

theorem h2_eq_one [Subsingleton G] (x : H2 ρ) : x = 1 := by
  obtain ⟨z, rfl⟩ := H2.mk_surjective ρ x
  rw [H2.mk_eq_one]
  refine ⟨fun _ => z.val 1 1, Subtype.ext ?_⟩
  funext g k
  rw [delta_apply, Subsingleton.elim g 1, Subsingleton.elim k 1, act_one, mul_div_cancel_right]

theorem boundedH_subsingleton [Subsingleton G] : BoundedH ρ := by
  have : Subsingleton (H2 ρ) := ⟨fun x y => by rw [h2_eq_one ρ x, h2_eq_one ρ y]⟩
  exact ⟨vanH1_subsingleton _, by rw [Nat.card_unique]; exact one_dvd _⟩

variable {σ ρ φ i}

theorem BoundedH.finite [Finite G] (h : BoundedH ρ) : Finite (H2 ρ) :=
  (Nat.card_pos_iff.mp (Nat.pos_of_dvd_of_pos h.dvd Nat.card_pos)).2

theorem BoundedH.le [Finite G] (h : BoundedH ρ) :
    Nat.card (H2 ρ) ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos h.dvd

theorem IsInflation.boundedH (h : IsInflation σ ρ φ i)
    (hK : BoundedH (ρ.comp φ.ker.subtype)) (hQ : BoundedH σ) :
    BoundedH ρ := by
  refine ⟨h.vanH1 hK.vanH1 hQ.vanH1, ?_⟩
  let r := H2.pull ρ φ.ker.subtype
  let j := H2.map σ ρ φ i h.equivariant
  have hr : r.ker ≤ j.range := fun c hc => h.mem_range hK.vanH1 c hc
  have hcard : Nat.card Q = φ.ker.index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr h.surjective]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  rw [← r.ker.card_mul_index, ← φ.ker.card_mul_index, mul_comm, Subgroup.index_ker r, ← hcard]
  apply mul_dvd_mul
  · exact dvd_trans r.range.card_subgroup_dvd_card hK.dvd
  · refine dvd_trans (Subgroup.card_dvd_of_le hr) (dvd_trans ?_ hQ.dvd)
    exact Subgroup.card_dvd_of_surjective _ j.rangeRestrict_surjective

theorem IsInflation.of_bijective (he : Equivariant σ ρ φ i)
    (hφ : Bijective φ) (hi : Bijective i) :
    IsInflation σ ρ φ i :=
  ⟨he, hφ.surjective, hi.injective, fun a _ => hi.surjective a⟩

theorem BoundedH.of_iso (h : BoundedH σ) (he : Equivariant σ ρ φ i)
    (hφ : Bijective φ) (hi : Bijective i) : BoundedH ρ := by
  apply (IsInflation.of_bijective he hφ hi).boundedH _ h
  have : Subsingleton φ.ker := ⟨fun a b => Subtype.ext (hφ.injective (a.prop.trans b.prop.symm))⟩
  exact boundedH_subsingleton _


end OAI.NumberTheory.Langlands.CFT
