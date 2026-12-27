module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

/-- A nonnegative compactly supported BV profile at level `F` —
the cone on which we identify the phase degree. -/
structure Phase (F : Level) (p : Profile) : Prop where
  nonneg : 0 ≤ p
  compact : p.Compact
  level : p.AtLevel F
  bv : p.BV

namespace Phase
variable {F K : Level} {p q : Profile}

theorem mono (hp : p.Phase F) (h : F ≤ K) :
    p.Phase K := ⟨hp.nonneg, hp.compact, hp.level.mono h, hp.bv⟩

theorem mu_nonneg (hp : p.Phase F) : 0 ≤ p.mu := Profile.mu_nonneg hp.nonneg
theorem nu_nonneg (hp : p.Phase F) : 0 ≤ p.nu := Profile.nu_nonneg hp.nonneg

@[simp] theorem zero : Phase F 0 := ⟨le_rfl, .zero, .zero, .zero⟩

theorem add (hp : p.Phase F) (hq : q.Phase F) :
    (p + q).Phase F :=
  ⟨add_nonneg hp.nonneg hq.nonneg, hp.compact.add hq.compact,
    hp.level.add hq.level, hp.bv.add hq.bv⟩

theorem sup (hp : p.Phase F) (hq : q.Phase F) :
    (p ⊔ q).Phase F :=
  ⟨hp.nonneg.trans le_sup_left, hp.compact.sup hq.compact,
    hp.level.sup hq.level, hp.bv.sup hq.bv⟩

theorem inf (hp : p.Phase F) (hq : q.Phase F) :
    (p ⊓ q).Phase F :=
  ⟨le_inf hp.nonneg hq.nonneg, hp.compact.inf hq.compact,
    hp.level.inf hq.level, hp.bv.inf hq.bv⟩

theorem smul (hp : p.Phase F) {c : ℝ} (hc : 0 ≤ c) :
    (c • p).Phase F :=
  ⟨smul_nonneg hc hp.nonneg, hp.compact.smul c, hp.level.smul c, hp.bv.smul c⟩

theorem nsmul (hp : p.Phase F) (n : ℕ) : (n • p).Phase F := by
  simpa [Nat.cast_smul_eq_nsmul] using hp.smul (Nat.cast_nonneg n)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Profile} (h : ∀ i ∈ s, (f i).Phase F) :
    (∑ i ∈ s, f i).Phase F :=
  Finset.sum_induction f (Phase F) (fun _ _ => add) zero h

theorem transpose (hp : p.Phase F) : (p.transpose).Phase F :=
  ⟨(transpose_nonneg ..).mpr hp.nonneg, hp.compact.transpose, hp.level.transpose, hp.bv.transpose⟩

theorem left (hp : p.Phase F) (z) : (p.left z).Phase F :=
  ⟨(left_nonneg ..).mpr hp.nonneg, hp.compact.left z, hp.level.left z, hp.bv.left z⟩

theorem right (hp : p.Phase F) (z) : (p.right z).Phase F :=
  ⟨(right_nonneg ..).mpr hp.nonneg, hp.compact.right z, hp.level.right z, hp.bv.right z⟩

theorem U (hp : p.Phase F) (z) : (p.U z).Phase F :=
  ⟨(U_nonneg ..).mpr hp.nonneg, hp.compact.U z, hp.level.U z, hp.bv.U z⟩

end Phase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
