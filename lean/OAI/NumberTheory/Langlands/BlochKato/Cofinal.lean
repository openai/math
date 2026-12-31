module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Divisor
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gates
import OAI.Analysis.Langlands.Age.Pitch

/-!
# Cofinality on surface divisors

Every fractional family has nominally local support once small families do.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet

open Filter

namespace Surface

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem age_bound (f : Age G) :
    ∀ᶠ n : ℕ in atTop, f ≤ (n:ℝ) • Age.barrier G := by
  obtain ⟨c,-,h⟩ := f.abs_le_barrier
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)]
    with n hn
  exact (le_abs_self f).trans (h.trans (smul_le_smul_of_nonneg_right hn Age.barrier_nonneg))

variable (B : Surface G)

private def coat (n : ℕ) (p : Nat.Primes) : Mask (B.m p) :=
  if p.val ≤ n then Mask.const n else 0

private theorem coat_nonneg (n p) : 0 ≤ coat B n p := by
  unfold coat
  split
  · exact Mask.const.nonneg (Nat.cast_nonneg _)
  · exact le_rfl

private theorem coat_finite (n) : {p | coat B n p ≠ 0}.Finite := by
  apply ((Set.finite_Iic n).preimage (f := (Subtype.val : Nat.Primes → ℕ))
    Subtype.val_injective.injOn).subset
  intro p hp
  by_contra hn
  exact hp (ite_eq_right hn)

private def cloak (n) := B.table (coat B n) (coat_finite B n)

private theorem mask_bound (p : Nat.Primes) (x : Mask (B.m p)) :
    ∀ᶠ n : ℕ in atTop, x ≤ coat B n p := by
  obtain ⟨c,-,h⟩ := x.bounded
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c),
    eventually_ge_atTop p.val] with n hn hp
  rw [coat, ite_eq_left hp]
  exact fun z => (le_abs_self _).trans ((h z).trans hn)

private theorem axis_bound (x : B.Axis) :
    ∀ᶠ n : ℕ in atTop, x ≤ cloak B n := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ B.supp x, B.depth p x ≤ coat B n p :=
    (eventually_all_finset _).mpr fun _ _ => mask_bound ..
  filter_upwards [ev] with n hn
  refine B.axis_le.mpr fun p => ?_
  rw [cloak, depth_table]
  by_cases hp : p ∈ B.supp x
  · exact hn p hp
  · rw [B.mem_supp, not_ne_iff] at hp
    rw [hp]
    exact coat_nonneg B n p

theorem cofinal :
    ∃ u : ℕ → B.D.pr, ∀ d : B.D, ∀ᶠ n in atTop, d ≤ (u n : B.D) := by
  choose u hu using fun n : ℕ =>
    B.D.exists_ge (B.make ((n:ℝ) • Age.barrier G) (fun _ => cloak B n))
  refine ⟨u, fun d => ?_⟩
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i, B.side i d ≤ cloak B n :=
    eventually_all.mpr fun _ => axis_bound ..
  filter_upwards [age_bound (B.age d), ev] with n h g
  refine le_trans ?_ (hu n)
  rw [B.le_iff, age_make]
  exact ⟨h, fun i => by rw [side_make]; exact g i⟩

end Surface

namespace Section.Fam

theorem Focused.localized_cofinal {D : DivSys} {F : Fam D} [Scene F] (h : F.Focused)
    (u : ℕ → D.pr) (hu : ∀ d : D, ∃ n, d ≤ (u n : D)) :
    F.Localized := by
  intro x
  let t n := x ⊓ F.scalar (-(u n : D))
  have recover : ⨆ n, t n = x := by
    apply le_antisymm (iSup_le fun _ => inf_le_left)
    calc
      _ = _ := (F.exhaust_inf x).symm
      _ ≤ _ := by
        refine iSup_le fun p => ?_
        obtain ⟨n,hn⟩ := hu (-(p : D))
        refine le_trans ?_ (le_iSup t n)
        exact inf_le_inf le_rfl (F.scalar_anti (neg_le.mp hn))
  rw [← recover]
  have supp : Supported t :=
    (supported_pi (by simp [Cardinal.aleph0_le_continuum])).mpr fun _ =>
      h ((F.small_scalar _).mono inf_le_right)
  exact supp.map (fun s => ⨆ n, s n) fun g => ((F.ren g).iso.map_iSup t).symm

theorem Focused.localized_surface
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {F : Fam B.D} [Scene F] (h : F.Focused) : F.Localized := by
  obtain ⟨u,hu⟩ := B.cofinal
  exact h.localized_cofinal u fun d => (hu d).exists

end Section.Fam

end OAI.NumberTheory.Langlands.BlochKato
