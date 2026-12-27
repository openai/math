module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
We can enlarge a class to its generator powers by taking powers and closure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

lemma exponents {a h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0) (ha : a.Coprime h) :
    ∃ e f : ℕ, a * e ≡ 1 [MOD h] ∧ e * f ≡ 1 [MOD m] := by
  have : NeZero (h*m) := ⟨mul_ne_zero hh hm⟩
  let d := dvd_mul_right h m
  let x := ZMod.unitOfCoprime _ ha
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective d (x⁻¹)
  let e := u.val.val
  refine ⟨e, u⁻¹.val.val, ?_, Nat.ModEq.of_dvd (dvd_mul_left m h) ?_⟩
  · have he : (e : ZMod h) = x⁻¹.val := by
      rw [← hu, ← map_natCast (ZMod.castHom d (ZMod h)) e,
        show (e : ZMod (h*m)) = u.val from ZMod.natCast_zmod_val _]
      rfl
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, he]
    exact x.val_inv
  · rw [← ZMod.natCast_eq_natCast_iff]
    simp [e]

variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [Group G]

/-- Powers of elements over (the class of) c are dense along the
preimages of generator powers. Work at each finite quotient, i.e.,
a finite-level implementation of exponentiation by profinite units. -/
lemma enlarge [Finite G] {π : Γ →* G} {c : G} {P : Γ → Prop}
    (closed : IsClosed {g | P g}) (base : ∀ g, IsConj (π g) c → ∀ n : ℕ, P (g ^ n))
    {g : Γ} {a : ℕ} (ha : a.Coprime (orderOf c)) (hg : IsConj (π g) (c ^ a)) :
    P g := by
  by_contra hn
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (closed.isOpen_compl.preimage (continuous_const (y := g) |>.mul continuous_id')) (by simpa)
  let q := QuotientGroup.mk' U.toSubgroup
  obtain ⟨e, f, he, hf⟩ := exponents (orderOf_pos c).ne' (orderOf_pos (q g)).ne' ha
  have ce : IsConj (π (g ^ e)) c := by
    have h := hg.pow e
    rwa [← pow_mul, pow_eq_pow_iff_modEq.mpr he, pow_one, ← map_pow] at h
  let x := (g ^ e) ^ f
  have eq : q x = q g := by
    unfold x
    rw [← pow_mul, map_pow, pow_eq_pow_iff_modEq.mpr hf, pow_one]
  have np : ¬ P (g * (g⁻¹ * x)) := hU (QuotientGroup.eq.mp eq.symm)
  exact np (by rw [mul_inv_cancel_left]; exact base _ ce _)

lemma prime_power (hp : (Nat.card G).Prime) {c g : G} (hc : c ≠ 1) (hg : g ≠ 1) :
    ∃ a : ℕ, a.Coprime (orderOf c) ∧ IsConj g (c ^ a) := by
  let : Fact (Nat.card G).Prime := ⟨hp⟩
  obtain ⟨a, rfl⟩ := (Submonoid.mem_powers_iff g c).mp (mem_powers_of_prime_card rfl hc)
  refine ⟨a, ?_, .refl _⟩
  have ho : (orderOf c).Prime := by
    rwa [show orderOf c = Nat.card G from orderOf_eq_prime_iff.mpr ⟨pow_card_eq_one', hc⟩]
  exact (ho.coprime_iff_not_dvd.mpr (mt orderOf_dvd_iff_pow_eq_one.mp hg)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
