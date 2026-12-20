module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Balance
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic

/-!
# Harvest: an estimate on expected rank

The lower estimate uses any fixed cut and the scalar hypograph.
The upper one uses the random cut from balance and some finite pay;
the errors are controlled by the balance error times the number of sites
and degrees, plus an absolute two-degree cost.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Rand OAI.NumberTheory.RankCircuits.Mean Filter

variable {C : Sheet} [C.Linear KB] [C.Length] {V : C.Ob}
  {I Λ ι : Type} [Fintype I] [Fintype ι]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  (F : ι → C.Cut)

local notation "S" => g.sec A x

/-- Expected tested rank. -/
def load (H : Twist) : ℝ :=
  𝖤 (fun b ↦ len ((S H).tests b F))

variable [C.Complete]

lemma le_load (H) {Y c} (h : g.Lower A x Y c) :
    c + H.deg * len Y - ∑ i, gap Y (F i) ≤ g.load A x F H := by
  refine law.ge_const (bdd_len fun _ ↦ tests_le_full ..) fun b ↦ ?_
  rw [sub_le_iff_le_add']
  refine (h.through H).trans ?_
  rw [← sub_le_iff_le_add]
  exact (sub_le_gap ..).trans (((S H).cost_le b F ((S H).through_le_full Y)).trans
    (Finset.sum_le_sum fun i _ ↦ gap_mono_left (map_through ..) _))

omit [Fintype ι] in
lemma bdd_pay (G J) {Y : ι → C.Cut} {Z} (h : ∀ b, Y b ≤ Z) :
    Bounded (fun b ↦ g.pay A x G J (Y b)) :=
  (bdd_len fun _ ↦ via_le_full ..).sub ((bdd_len h).const_mul _)

variable [C.Reg] [Finite Λ] [CodeFacts]
  {H G : Twist}

lemma load_mono (h : H.deg + 2 ≤ G.deg) :
    g.load A x F H ≤ g.load A x F G :=
  law.mono (bdd_len fun _ ↦ tests_le_full ..) (bdd_len fun _ ↦ tests_le_full ..)
    fun b ↦ (g.seen_mono A x F h b 0).2

private lemma harvest (J T : Finset Γ)
    (ht : (T.card : ℤ) = G.deg + Fintype.card ι - H.deg - 2)
    (b : Ω ι) (hb : Function.Injective b) (hd : ∀ i, b i ∉ J)
    (Y : C.Cut) :
    let X := g.seen A x F H b
    len ((S H).tests b F) ≤
      g.pay A x G J Y + (H.deg + 2 : ℝ) * len Y - (∑ i, gap Y (F i)) +
      ((∑ t ∈ T, gap Y (X t)) + (∑ i, gap (X (b i)) Y) + ∑ t ∈ J, gap (X t) Y) := by
  classical
  intro X
  let D := Finset.univ.image b
  let L := G + Twist.divisor D
  have h : H.deg + T.card + 2 ≤ L.deg := by
    simp only [L, Twist.deg_add, Twist.deg_divisor, D, Finset.card_image_of_injective _ hb,
      Finset.card_univ]
    omega
  obtain ⟨Z,hz,gain,e⟩ := g.boost_harvest A x T h ((S H).tests_le_full b F)
  obtain ⟨W,hw,l,o⟩ := g.step_cost A x (G.step_divisor D) hz
  rw [Finset.sum_image hb.injOn] at l
  have atT : (∑ _ ∈ T, len Y) - (∑ t ∈ T, gap Y (X t)) ≤ ∑ t ∈ T, len (X t) :=
    (Finset.sum_sub_distrib ..).symm.trans_le (Finset.sum_le_sum fun _ _ ↦
      sub_le_comm.mp (sub_le_gap ..))
  have atD : ∑ i, len ((S L).valAt Z (b i)) ≤
      ∑ i, (len Y - gap Y (F i) + gap (X (b i)) Y) := by
    refine Finset.sum_le_sum fun i _ ↦ (len_mono (e _)).trans ?_
    change len (X (b i)) ≤ _
    rw [gap_eq Y, sub_sub_cancel, gap_eq, inf_comm (X (b i))]
    have le : len (Y ⊓ X (b i)) ≤ len (Y ⊓ F i) :=
      len_mono (inf_le_inf le_rfl (seen_sample ..))
    linarith only [le]
  have atJ : len W - len ((S G).via J Y) ≤ ∑ t ∈ J, gap (X t) Y := by
    refine (sub_le_gap ..).trans (((S G).via_cost_le J hw Y).trans
      (Finset.sum_le_sum fun t ht ↦ gap_mono_left ((o t ?_).trans (e t)) Y))
    intro hd'
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hd'
    exact hd i ht
  rw [Finset.sum_const, nsmul_eq_mul, ← Int.cast_natCast (R := ℝ), ht] at atT
  push_cast at atT
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at atD
  change _ + (∑ t ∈ T, len (X t)) ≤ _ at gain
  rw [pay]
  linarith only [atT, atD, atJ, gain, l]

variable {g A x F}

lemma Balance.load_le {Y err} (h : g.Balance A x F H Y err)
    (hle : (H.deg : ℝ) + 2 ≤ G.deg + (Fintype.card ι : ℝ)) (J : Finset Γ) :
    g.load A x F H ≤
      𝖤 (fun b ↦ g.pay A x G J (Y b) + (H.deg + 2 : ℝ) * len (Y b)
        - ∑ i, gap (Y b) (F i)) +
      (G.deg + (Fintype.card ι : ℝ) - H.deg - 2 + Fintype.card ι + J.card) * err := by
  have hn : 0 ≤ G.deg + (Fintype.card ι : ℤ) - H.deg - 2 := by
    rw [sub_sub, sub_nonneg]
    exact_mod_cast hle
  obtain ⟨T, -, ht⟩ := (Set.infinite_univ (α := Γ)).exists_subset_card_eq
    (G.deg + (Fintype.card ι : ℤ) - H.deg - 2).toNat
  have ht' := (congrArg Int.ofNat ht).trans (Int.toNat_of_nonneg hn)
  have hd : ∀ᶠ b : Ω ι in sure, ∀ i, b i ∉ J := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [eventually_all.mpr (fun j : J ↦ sure_ne i j)] with b hb
    exact fun hj ↦ hb ⟨_,hj⟩ rfl
  have ae := (sure_injective.and hd).mono fun b hb ↦
    g.harvest A x F J T ht' b hb.1 hb.2 (Y b)
  dsimp only at ae
  refine (avg_mono (bdd_len fun _ ↦ tests_le_full ..) ?_ ae).trans ?_
  · exact (((g.bdd_pay A x _ _ h.le).add ((bdd_len h.le).const_mul _)).sub
      (.sum fun _ _ ↦ bdd_gap h.le)).add
      (((Bounded.sum fun _ _ ↦ bdd_gap h.le).add
        (.sum fun _ _ ↦ bdd_gap fun _ ↦ seen_le_full ..)).add
        (.sum fun _ _ ↦ bdd_gap fun _ ↦ seen_le_full ..))
  rw [law.add]
  refine add_le_add le_rfl ?_
  rw [law.add, law.add, law.sum, law.sum, law.sum]
  refine le_trans (b := (∑ _ ∈ T, err) + (∑ _ : ι, err) + (∑ _ ∈ J, err))
    (add_le_add (add_le_add (Finset.sum_le_sum fun t _ ↦ h.low t)
        (Finset.sum_le_sum fun i _ ↦ h.high (.sample i)))
      (Finset.sum_le_sum fun t _ ↦ h.high (.fixed t))) ?_
  have eq : (T.card : ℝ) = G.deg + (Fintype.card ι : ℝ) - H.deg - 2 := by exact_mod_cast ht'
  simp [eq, add_mul]

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
