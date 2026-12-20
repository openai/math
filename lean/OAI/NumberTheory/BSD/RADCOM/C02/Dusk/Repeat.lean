module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Buy
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Stamp

/-! # Repetition cancellation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter Topology OAI.NumberTheory.RankCircuits
variable {S : Scene} {p : Nat.Primes} {α : Type}


def repeatBy (ι : Type) [Fintype ι] : Ledger S p α →+o Ledger S p (ι → α) :=
  Aero.combine fun i => pre (· i)

variable (ι : Type) [Fintype ι]

lemma repeatBy_apply (x : Ledger S p α) :
    repeatBy ι x = ∑ i, pre (· i) x := rfl

@[simp] lemma repeatBy_pack (x : ∀ i : State S p, Aero.Ledger i.market α) :
    repeatBy ι (pack x) = pack (fun i => Aero.repeatBy ι (x i)) := by
  simp only [repeatBy_apply, pre_pack, Aero.repeatBy_apply]
  rw [← pack_sum]

@[simp] lemma repeatBy_cash (c) :
    repeatBy ι (cash c : Ledger S p α) = cash (Fintype.card ι * c) := by
  simp only [repeatBy_apply, pre_cash, Finset.sum_const, Finset.card_univ]
  rw [← map_nsmul, nsmul_eq_mul]

@[simp] lemma repeatBy_stamp [Finite α] [Nonempty α] {X : Type} (s : S.Site)
    (f : α → X) :
    repeatBy ι (stamp S p s f) =
    stamp S p s (fun a i => f (a i)) := by
  simp only [repeatBy_apply, pre_stamp, stamp_sum]
  rfl

instance (x : Ledger S p α) [hx : Token x] : Token (repeatBy ι x) :=
  hx.map _ (repeatBy ι).monotone'


variable [Finite α]

lemma cost_repeatBy (d : Day S p) (x : Ledger S p α) :
    cost d (repeatBy ι x) = Fintype.card ι • cost d x := by
  obtain ⟨x,rfl⟩ := pack_surj x
  rw [repeatBy_pack]
  apply tendsto_nhds_unique (cost_spec ..)
  simp only [Aero.cost_repeatBy, EReal.nsmul_eq_mul, ← EReal.coe_natCast]
  by_cases h : Fintype.card ι = 0
  · simp [h]
  exact (EReal.continuousAt_mul (p:=(((Fintype.card ι:ℝ):EReal), cost d (pack x)))
    (by simp [h]) (by simp [h]) (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (cost_spec d x))

variable [Nonempty ι]

private lemma raw_reflect {T K : Type} [Field K] {P : Aero.Market T K}
    {x y : Aero.Ledger P α} (h : Aero.repeatBy ι x ≤ Aero.repeatBy ι y) : x ≤ y := by
  refine Aero.cost_ext fun r => ?_
  have h' := Aero.cost_mono (add_le_add_right h (Aero.repeatBy ι r))
  simp only [← map_add, Aero.cost_repeatBy, EReal.nsmul_eq_mul, ← EReal.coe_natCast] at h'
  have hp : 0 < (Fintype.card ι : ℝ) := by positivity
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hp.ne', EReal.coe_one,
      one_mul] using mul_le_mul_of_nonneg_left h'
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr hp.le))


lemma repeatBy_le_iff {x y : Ledger S p α} :
    repeatBy ι x ≤ repeatBy ι y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => (repeatBy ι).monotone' h⟩
  obtain ⟨x,rfl⟩ := pack_surj x
  obtain ⟨y,rfl⟩ := pack_surj y
  rw [repeatBy_pack, repeatBy_pack] at h
  refine pack_le.mpr (fun ε hε => ?_)
  have he : 0 < Fintype.card ι * ε := by positivity
  filter_upwards [pack_le.mp h _ he] with i hi
  apply raw_reflect ι
  rw [map_add]
  simpa only [Aero.repeatBy_apply, Aero.pre_coin, Finset.sum_const, Finset.card_univ, ← map_nsmul, nsmul_eq_mul]
    using hi

lemma repeatBy_le_cash_iff {x y : Ledger S p α} {c : ℝ} :
    repeatBy ι x ≤ repeatBy ι y + cash (Fintype.card ι * c) ↔ x ≤ y + cash c := by
  rw [← repeatBy_cash, ← map_add, repeatBy_le_iff]
