module
import Mathlib.Topology.Algebra.Group.ContinuousDiv

public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Money

Charges modulo infinitesimals along an ultrafilter. API `mk`, `cast`, `bill`
for internal reals, constants, internal reals with bottom respectively.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter Topology

variable {I : Type*} (U : Ultrafilter I)

private def small : Submodule ℝ (I → ℝ) where
  carrier := {f | Tendsto f U (𝓝 0)}
  add_mem' := by
    intro _ _ hf hg
    change Tendsto _ _ _
    simpa only [zero_add] using! Tendsto.add hf hg
  zero_mem' := tendsto_const_nhds
  smul_mem' := by
    intro c _ hf
    change Tendsto _ _ _
    simpa only [mul_zero] using! Tendsto.const_mul c hf

public section

/-- Real sequences modulo additive infinitesimals. -/
def Money := (I → ℝ) ⧸ small U

namespace Money

@[instance_reducible] def addInst : AddCommGroup (Money U) :=
  inferInstanceAs (AddCommGroup ((I → ℝ) ⧸ small U))

instance : AddCommGroup (Money U) := addInst U

@[instance_reducible] def moduleInst : Module ℝ (Money U) :=
  inferInstanceAs (Module ℝ ((I → ℝ) ⧸ small U))

instance : Module ℝ (Money U) := moduleInst U

def mk : (I → ℝ) →ₗ[ℝ] Money U := (small U).mkQ

@[expose] def cast : ℝ →ₗ[ℝ] Money U :=
  (mk U).comp ({ toFun := fun x _ => x, map_add' := by intros; rfl, map_smul' := by intros; rfl } : ℝ →ₗ[ℝ] (I → ℝ))

theorem mk_const (x : ℝ) : mk U (fun _ => x) = cast U x := rfl

theorem mk_surj : Function.Surjective (mk U) := (small U).mkQ_surjective

variable {U} {f g : I → ℝ}

theorem mk_eq :
    mk U f = mk U g ↔ Tendsto (fun i => f i - g i) U (𝓝 0) :=
  Submodule.Quotient.eq (small U)

theorem mk_zero :
    mk U f = 0 ↔ Tendsto f U (𝓝 0) := by
  rw [← map_zero (mk U), mk_eq]
  simp

theorem mk_congr (h : f =ᶠ[U] g) : mk U f = mk U g :=
  mk_eq.mpr (tendsto_const_nhds.congr' (h.mono fun _ hi => (sub_eq_zero.mpr hi).symm))

theorem mk_cast {r : ℝ} : mk U f = cast U r ↔ Tendsto f U (𝓝 r) := by
  rw [← mk_const, mk_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.add_const r
  · simpa using h.sub_const r

def gap (x y : Money U) : Prop :=
  ∃ f : I → ℝ, (∀ᶠ i in U, 0 ≤ f i) ∧ mk U f = y - x

instance : LE (Money U) where
  le := gap

theorem mk_mono (h : ∀ᶠ i in U, f i ≤ g i) : mk U f ≤ mk U g :=
  ⟨g-f, h.mono (fun _ hi => sub_nonneg.mpr hi), map_sub ..⟩

instance : LinearOrder (Money U) where
  toDecidableLE := Classical.decRel _
  le_refl x := by
    obtain ⟨_, rfl⟩ := mk_surj U x
    exact mk_mono (Eventually.of_forall fun _ => le_rfl)
  le_trans := by
    rintro _ _ _ ⟨a, h, e⟩ ⟨b, k, d⟩
    exact ⟨b+a, (k.and h).mono fun _ w => add_nonneg w.1 w.2,
      by rw [map_add, e, d, sub_add_sub_cancel]⟩
  le_total x y := by
    obtain ⟨_, rfl⟩ := mk_surj U x
    obtain ⟨_, rfl⟩ := mk_surj U y
    exact (Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total ..)).imp
      mk_mono mk_mono
  le_antisymm := by
    rintro _ _ ⟨a, h, e⟩ ⟨b, k, d⟩
    have hab : mk U (a+b) = 0 := by rw [map_add, e, d, sub_add_sub_cancel, sub_self]
    exact sub_eq_zero.mp <| d.symm.trans <| mk_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (mk_zero.mp hab) k
        (h.mono fun _ hi => le_add_of_nonneg_left hi)

instance : IsOrderedAddMonoid (Money U) where
  add_le_add_left := by rintro _ _ ⟨a, h, e⟩ _; exact ⟨a, h, by simp [e]⟩

instance : IsOrderedModule ℝ (Money U) :=
  .of_smul_nonneg (by
    rintro r hr _ ⟨a, h, e⟩
    exact ⟨r • a, h.mono fun _ hi => smul_nonneg hr hi, by rw [map_smul, e, sub_zero, sub_zero]⟩)

theorem cast_strictMono (U : Ultrafilter I) : StrictMono (cast U) := by
  intro r s h
  refine lt_of_le_of_ne (mk_mono (Eventually.of_forall fun _ => h.le)) ?_
  exact fun e => h.ne (tendsto_nhds_unique tendsto_const_nhds (mk_cast.mp e))

@[simp] theorem cast_lt {r s : ℝ} : cast U r < cast U s ↔ r < s := (cast_strictMono U).lt_iff_lt

@[simp] theorem cast_le {r s : ℝ} : cast U r ≤ cast U s ↔ r ≤ s := (cast_strictMono U).le_iff_le

@[simp] theorem cast_inj {r s : ℝ} : cast U r = cast U s ↔ r = s := (cast_strictMono U).injective.eq_iff

theorem eventually_mk_lt (h : mk U f < mk U g) : ∀ᶠ i in U, f i < g i := by
  simpa only [not_le] using Ultrafilter.eventually_not.mpr fun k => h.not_ge (mk_mono k)

theorem st_exists_between {x : Money U} {a b : ℝ} (ha : cast U a ≤ x) (hb : x ≤ cast U b) :
    ∃ r : ℝ, x = cast U r := by
  obtain ⟨f, rfl⟩ := mk_surj U x
  obtain ⟨a', ha'⟩ := exists_lt a
  obtain ⟨b', hb'⟩ := exists_gt b
  have l : ∀ᶠ i in U, a' < f i := eventually_mk_lt ((cast_strictMono U ha').trans_le ha)
  have u : ∀ᶠ i in U, f i < b' := eventually_mk_lt (hb.trans_lt (cast_strictMono U hb'))
  have mf : ∀ᶠ i in U, f i ∈ Set.Icc a' b' := (l.and u).mono fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (U.map f)
    (le_principal_iff.mpr mf)
  exact ⟨r, mk_cast.mpr hr⟩

theorem st_exists {x : Money U} {b : ℝ} (h : |x| ≤ cast U b) : ∃ r : ℝ, x = cast U r := by
  rw [abs_le, ← map_neg] at h
  exact st_exists_between h.1 h.2

theorem cast_pos {a : ℝ} : 0 < cast U a ↔ 0 < a := by rw [← cast_lt (U := U), map_zero]

theorem cast_nonneg {a : ℝ} : 0 ≤ cast U a ↔ 0 ≤ a := by rw [← cast_le (U := U), map_zero]

theorem exists_cast_pos_lt {x : Money U} (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ cast U ε < x := by
  rcases lt_or_ge (cast U 1) x with h|h
  · exact ⟨1, one_pos, h⟩
  obtain ⟨r, rfl⟩ := st_exists_between (a := 0) (by rw [map_zero]; exact hx.le) h
  obtain ⟨ε, hε, he⟩ := exists_between (cast_pos.mp hx)
  exact ⟨ε, hε, cast_strictMono U he⟩

theorem le_of_eps {x y : Money U} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + cast U ε) : x ≤ y := by
  by_contra! k
  obtain ⟨_, he, hε⟩ := exists_cast_pos_lt (sub_pos.mpr k)
  exact (lt_sub_iff_add_lt'.mp hε).not_ge (h _ he)

theorem mk_le :
    mk U f ≤ mk U g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, f i ≤ g i + ε := by
  constructor
  · intro h ε he
    have h' : mk U f < mk U (g + (fun _ => ε)) := by
      rw [map_add, mk_const]
      exact h.trans_lt (lt_add_of_pos_right _ (cast_pos.mpr he))
    exact (eventually_mk_lt h').mono fun _ h => h.le
  · intro h
    exact le_of_eps fun ε he => by rw [← mk_const, ← map_add]; exact mk_mono (h ε he)

instance : IsStrictOrderedModule ℝ (Money U) where
  toPosSMulStrictMono := PosSMulMono.toPosSMulStrictMono
  toSMulPosStrictMono := SMulPosMono.toSMulPosStrictMono

instance : Nontrivial (Money U) := ⟨0, _, (cast_pos.mpr one_pos).ne⟩

instance : DenselyOrdered (Money U) where
  dense x y h := by
    obtain ⟨_, he, hε⟩ := exists_cast_pos_lt (sub_pos.mpr h)
    exact ⟨_, lt_add_of_pos_right _ (cast_pos.mpr he), lt_sub_iff_add_lt'.mp hε⟩

theorem mk_add (f g : I → ℝ) :
    mk U (fun i => f i + g i) = mk U f + mk U g := map_add (mk U) f g

theorem mk_sub (f g : I → ℝ) :
    mk U (fun i => f i - g i) = mk U f - mk U g := map_sub (mk U) f g

theorem mk_mul (a : ℝ) (f : I → ℝ) :
    mk U (fun i => a * f i) = a • mk U f := map_smul (mk U) a f

open Classical in
/-- Send internal charges to `WithBot Money`. -/
def bill (U : Ultrafilter I) (p : I → WithBot ℝ) : WithBot (Money U) :=
  if ∀ᶠ i in U, p i = ⊥ then ⊥ else (mk U (fun i => (p i).unbotD 0))

variable {p q : I → WithBot ℝ}

theorem bill_eq_bot : bill U p = ⊥ ↔ ∀ᶠ i in U, p i = ⊥ := by
  unfold bill
  split <;> simp [*]

theorem bill_ne_bot : bill U p ≠ ⊥ ↔ ∀ᶠ i in U, p i ≠ ⊥ :=
  bill_eq_bot.not.trans Ultrafilter.eventually_not.symm

theorem bill_of_coe (h : ∀ᶠ i in U, p i = (f i : WithBot ℝ)) :
    bill U p = (mk U f : WithBot (Money U)) := by
  have k : ¬∀ᶠ i in U, p i = ⊥ :=
    Ultrafilter.eventually_not.mp (h.mono fun _ hi => by simp [hi])
  rw [bill, ite_eq_right k]
  exact congrArg _ (mk_congr (h.mono fun i hi => show (p i).unbotD 0 = f i by simp [hi]))

theorem bill_coe (U : Ultrafilter I) (f : I → ℝ) :
    bill U (fun i => (f i : WithBot ℝ)) = (mk U f : WithBot (Money U)) :=
  bill_of_coe (Eventually.of_forall fun _ => rfl)

/-- Split into the two eventual cases for an internal charge. -/
theorem cases_bill (U : Ultrafilter I) (p : I → WithBot ℝ) :
    ((∀ᶠ i in U, p i = ⊥) ∧ bill U p = ⊥) ∨
    ∃ f : I → ℝ, (∀ᶠ i in U, p i = (f i : WithBot ℝ)) ∧ bill U p = (mk U f : WithBot (Money U)) := by
  by_cases h : bill U p = ⊥
  · exact .inl ⟨bill_eq_bot.mp h, h⟩
  · have k : ∀ᶠ i in U, p i = (((p i).unbotD 0 : ℝ) : WithBot ℝ) := (bill_ne_bot.mp h).mono (by
      intro i hi
      obtain ⟨_, he⟩ := WithBot.ne_bot_iff_exists.mp hi
      simp [← he])
    exact .inr ⟨_, k, bill_of_coe k⟩

theorem bill_le :
    bill U p ≤ bill U q ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, p i ≤ q i + ε := by
  rcases cases_bill U p with ⟨h,e⟩|⟨f,h,e⟩
  · rw [e]
    exact iff_of_true bot_le (fun _ _ => h.mono fun _ hi => by simp [hi])
  rcases cases_bill U q with ⟨k,d⟩|⟨g,k,d⟩
  · rw [e, d]
    refine iff_of_false (by simp) fun a => ?_
    obtain ⟨i, hi, ki, ai⟩ := (h.and (k.and (a _ one_pos))).exists
    simp [hi, ki] at ai
  rw [e, d, WithBot.coe_le_coe, mk_le]
  refine forall_congr' fun ε => imp_congr_right fun _ => eventually_congr ?_
  exact (h.and k).mono fun _ hik => by simp only [hik.1, hik.2, ← WithBot.coe_add, WithBot.coe_le_coe]

theorem bill_mono (h : ∀ᶠ i in U, p i ≤ q i) : bill U p ≤ bill U q :=
  bill_le.mpr fun _ he => h.mono fun _ hi =>
    hi.trans (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr he.le))

theorem bill_congr (h : p =ᶠ[U] q) : bill U p = bill U q :=
  le_antisymm (bill_mono h.le) (bill_mono h.symm.le)

theorem bill_add (U : Ultrafilter I) (p q : I → WithBot ℝ) :
    bill U (fun i => p i + q i) = bill U p + bill U q := by
  rcases cases_bill U p with ⟨h,e⟩|⟨f,h,e⟩
  · rw [e, WithBot.bot_add, bill_eq_bot]
    exact h.mono fun _ hi => by simp [hi]
  rcases cases_bill U q with ⟨k,d⟩|⟨g,k,d⟩
  · rw [d, WithBot.add_bot, bill_eq_bot]
    exact k.mono fun _ ki => by simp [ki]
  rw [e, d, ← WithBot.coe_add, ← mk_add]
  exact bill_of_coe ((h.and k).mono fun _ hik => by simp [hik.1,hik.2])

end Money
end
end OAI.NumberTheory.BSD.RADCOM
