module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Injectivity at the disc

The unramified Galois group injects into the global Galois group
with all ramification allowed away from the residue characteristic.
Use cyclotomic characters of orders `q^n-1`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

private lemma zhat_eval {G : Type} [Monoid G] [TopologicalSpace G] [DiscreteTopology G]
    (χ : Multiplicative ZHat →ₜ* G) (n : ℕ+) (h : orderOf (χ ZHat.gen) = n.val)
    (z : Multiplicative ZHat) :
    χ z = 1 → ZHat.eval n z.toAdd = 0 := by
  refine ZHat.denseRange_pow_gen.induction_on z ?_ ?_
  · change IsClosed {z | χ z = 1 → ZHat.eval n z.toAdd = 0}
    simp only [imp_iff_not_or, _root_.Set.ofPred_or]
    exact ((isOpen_discrete {1}).preimage χ.continuous).isClosed_compl.union
      (isClosed_eq ((ZHat.continuous_eval n).comp continuous_toAdd) continuous_const)
  · intro k hk
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, h] at hk
    simp [ZHat.gen, ZMod.natCast_eq_zero_iff, hk]


private lemma orderOf_eq {q n : ℕ} (hq : 1 < q) (hn : 0 < n)
    (x : (ZMod (q^n-1))ˣ) (hx : x.val = q) :
    orderOf x = n := by
  have iff (k : ℕ) : x ^ k = 1 ↔ q^n-1 ∣ q^k-1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, hx, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero]
  have hd := orderOf_dvd_of_pow_eq_one ((iff n).mpr (dvd_refl _))
  have ho := Nat.pos_of_dvd_of_pos hd hn
  have hp := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hq ho.ne'))
    ((iff _).mp (pow_orderOf_eq_one x))
  have := one_le_pow₀ hq.le (n := orderOf x)
  refine le_antisymm (Nat.le_of_dvd hn hd) (le_of_not_gt fun hi => ?_)
  have := pow_lt_pow_right₀ hq hi
  omega

/-- Injectivity of the unramified localization for all rational
primes except the residue characteristic allowed. -/
lemma discEmb_injective {K : Type} [Field K] [NumberField K] [Places K]
    (r : Ref K) (v : FPlace K) : Function.Injective (discEmb r v) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  refine Multiplicative.toAdd.injective (ZHat.ext fun n => ?_)
  rw [toAdd_one, map_zero]
  let m := v.q ^ n.val - 1
  have hq := one_lt_pow₀ v.one_lt_q n.pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hq).ne'⟩
  have hm : ¬v.p.val ∣ m := by
    have : v.p.val ∣ v.q := by
      rw [v.q_eq_p_pow]
      exact dvd_pow_self _ (v.inertiaDeg_pos ℚ).ne'
    exact (Nat.dvd_sub_iff_right hq.le (dvd_pow this n.pos.ne')).not.mpr v.p.2.not_dvd_one
  let ψ : GalAbs K →ₜ* (ZMod m)ˣ := ⟨cycMod K m, by
    apply continuous_of_continuousAt_one (cycMod K m)
    rw [ContinuousAt, nhds_discrete (α := (ZMod m)ˣ), map_one, Filter.tendsto_pure]
    exact (cycMod_open_ker K m).mem_nhds (map_one _)⟩
  let χ : GalRam K (discSet v.p) →ₜ* _ := GalRam.lift ψ (fun w hw _ hg =>
    cycMod_inertia w (by rwa [show w.p = v.p from not_not.mp hw]) hg)
  refine zhat_eval (χ.comp (discEmb r v)) n (orderOf_eq v.one_lt_q n.pos _ ?_) z ?_
  · change (χ (discEmb r v ZHat.gen)).val = v.q
    rw [GalRam.unramLoc_gen, GalRam.loc_apply]
    change (cycMod K m (GalAbs.restrict (r (.finite v)) (localFrob v.Completion))).val = v.q
    rw [cycMod_galRestrict]
    exact (cycMod_local_power (norm_nat_one v hm) _ (localFrob_spec v.Completion)).trans
      (congrArg _ v.card_localRes)
  · change χ (discEmb r v z) = _
    rw [hz, map_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
