module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Patches

/-!
# Counting spikes and separating the other matrices
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

def spike (m : ℕ) (v : ℍ) : Set Wire :=
  {M | M.val.det = m ∧ R M v = 0}

open Auto Hecke

variable {m : ℕ} {v : ℍ}

private theorem match_level (A : Delta m) :
    level A.1 ↔ A.Borel 32 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd ..).symm

private theorem match_live (hm : Key m) (i : Idx m) (γ : SL(2,ℤ)) :
    live (γ • rep i).1 ↔ γ ∈ grp := by
  have o : Odd (m : ℤ) := by rcases hm with rfl|rfl <;> decide
  rw [live,(γ • rep i).2,and_iff_left o,match_level]
  exact (Delta.borel_rep 32 i).smul_iff hm.coprime

private theorem spike_loc [NeZero m] (A : Delta m) :
    R A.1 v = 0 ↔ A.rat.real • cm = v := by
  have k : topRow A.1 = ((A.rat.real • cm : ℍ) : ℂ) * botRow A.1 := by
    simpa [topRow,botRow] using moeb_mul A.rat cm
  rw [R_zero,strain,k,sub_eq_zero,mul_left_inj' (bot_ne _)]
  · exact isEmbedding_coe.injective.eq_iff
  · rw [A.2]
    exact_mod_cast NeZero.ne m

private theorem spike_rep [NeZero m] (i : Idx m) (γ : SL(2,ℤ)) :
    R (γ • rep i).1 v = 0 ↔ γ • nbr i cm = v := by
  rw [spike_loc,Delta.rat_smul,map_mul,mul_smul,GQ.real_int]
  rfl

private def stamp (b : Bool) : SL(2,ℤ) := if b then -1 else 1

private theorem stamp_mem (b) : stamp b ∈ grp := by
  cases b
  · exact grp.one_mem
  · change -1 ∈ grp
    rw [gamma0_iff]
    simp

private theorem stamp_fix (b) (v : ℍ) : stamp b • v = v := by
  cases b
  · exact one_smul _ _
  · change (-1 : SL(2,ℤ)) • v = v
    rw [ModularGroup.SL_neg_smul,one_smul]

private theorem stamp_inj : Function.Injective stamp := by
  intro a b e
  have := congrArg (fun g : SL(2,ℤ) => g 0 0) e
  cases a <;> cases b <;> try rfl
  all_goals norm_num [stamp] at this

private theorem signs {γ δ : SL(2,ℤ)} (hg : γ ∈ grp) (hd : δ ∈ grp)
    (h : γ • v = δ • v) : ∃ b, δ * stamp b = γ := by
  have k := stabilizer (grp.mul_mem (grp.inv_mem hd) hg)
    (z := v) (by rw [mul_smul,h,inv_smul_smul])
  rcases k with e|e
  · exact ⟨false,(inv_mul_eq_iff_eq_mul.mp e).symm⟩
  · exact ⟨true,(inv_mul_eq_iff_eq_mul.mp e).symm⟩

theorem spike_count [NeZero m] (hm : Key m) (v) :
    (spike m v).Finite ∧ Nat.card (spike m v) = 2 * mass m v := by
  let : Fact (Nat.Prime m) := ⟨hm.prime⟩
  let D := {i : Idx m // Lands (nbr i cm) v}
  choose g h k using (fun i : D => i.property)
  let A (p : Bool × D) := (g p.2 * stamp p.1) • rep p.2.1
  have l (p) : live (A p).1 :=
    (match_live hm _ _).mpr (grp.mul_mem (h _) (stamp_mem _))
  have r (p) : R (A p).1 v = 0 := by
    unfold A
    rw [spike_rep,mul_smul,stamp_fix]
    exact k _
  let f (p : Bool × D) : spike m v := ⟨⟨(A p).1,l p⟩,(A p).2,r p⟩
  have fi : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ e
    have e' : A (b,i) = A (c,j) :=
      Subtype.ext (congrArg (fun z : spike m v => z.val.val) e)
    change (g i * stamp b) • rep i.1 = (g j * stamp c) • rep j.1 at e'
    obtain ⟨a,w⟩ := rep_smul_unique e'
    have : i = j := Subtype.ext a
    subst j
    rw [stamp_inj (mul_left_cancel w)]
  have fs : Function.Surjective f := by
    rintro ⟨⟨M,mM⟩,dM,rM⟩
    obtain ⟨i,γ,e⟩ := exists_rep (ℓ := m) ⟨M,dM⟩

    have : M = (γ • rep i).1 := congrArg Subtype.val e
    subst M
    have hγ := (match_live hm i γ).mp mM
    have h' := (spike_rep i γ).mp rM
    let j : D := ⟨i,γ,hγ,h'⟩
    obtain ⟨b,hb⟩ := signs hγ (h j) (h'.trans (k j).symm)
    refine ⟨(b,j),Subtype.ext (Subtype.ext ?_)⟩
    change ((g j * stamp b) • rep i).1 = _
    rw [hb]
  exact ⟨Finite.of_surjective f fs,
    (Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩).symm).trans
      (by rw [Nat.card_prod]; change Nat.card Bool * mass m v = _; simp)⟩

theorem spike_finite (hm : Key m) (v) : (spike m v).Finite := by
  let : NeZero m := ⟨hm.prime.ne_zero⟩
  exact (spike_count hm v).1

theorem no_spike [NeZero m] (hm : Key m) :
    spike m v = ∅ ↔ mass m v = 0 := by
  have := (spike_finite hm v).fintype
  rw [← mul_eq_zero_iff_left (by decide : (2:ℕ) ≠ 0), ← (spike_count hm v).2]
  simp [Set.ncard_eq_zero (spike_finite hm v)]

theorem clear_spike (hm : Key m) (hv : Clear v) : spike m v = ∅ := by
  let : NeZero m := ⟨hm.prime.ne_zero⟩
  exact (no_spike hm).mpr (hv.mass_zero hm)

theorem clear_of_no_spike (h : ∀ m, Key m → spike m v = ∅) : Clear v :=
  ⟨(no_spike (Or.inl rfl)).mp (h _ (Or.inl rfl)),
    (no_spike (Or.inr rfl)).mp (h _ (Or.inr rfl))⟩

variable {ι : Type*}

/-- Gap away from spikes, allowing specified exceptions at each key. -/
def Breaks (x : ι → ℍ) (S : ℕ → Set Wire) : Prop :=
  ∃ ε, 0 < ε ∧ ∀ i m, Key m → ∀ M : Wire, M.val.det = m → M ∉ S m →
    ε * Q M (x i) ≤ R M (x i)

theorem Breaks.spikes {x : ι → ℍ} {S} (h : Breaks x S) (i : ι) (hm : Key m) :
    spike m (x i) ⊆ S m := by
  obtain ⟨ε,hε,g⟩ := h
  rintro M ⟨d,r⟩
  by_contra k
  have := g i m hm M d k
  rw [r] at this
  exact (mul_pos hε (zero_lt_one.trans_le (Q_ge_one _ M.2.2))).not_ge this

theorem Breaks.clear {x : ι → ℍ} (h : Breaks x (fun _ => ∅)) (i : ι) :
    Clear (x i) :=
  clear_of_no_spike (fun _ hm => subset_empty_iff.mp (h.spikes i hm))

theorem Breaks.clear_near {x : ι → ℍ} (h : Breaks x (fun m => spike m v))
    (i : ι) (hne : x i ≠ v) :
    Clear (x i) := by
  refine clear_of_no_spike (fun m hm => eq_empty_iff_forall_notMem.mpr (fun M k => ?_))
  have h₁ := (R_zero ..).mp k.2
  have h₂ := (R_zero ..).mp (h.spikes i hm k).2
  rw [strain,sub_eq_zero] at h₁ h₂
  exact hne (isEmbedding_coe.injective (mul_right_cancel₀ (bot_ne (wire_det _))
    (h₁.symm.trans h₂)))

theorem Breaks.of_clear {x : ι → ℍ} (h : Breaks x (fun m => spike m v)) (hv : Clear v) :
    Breaks x (fun _ => ∅) := by
  obtain ⟨ε,hε,g⟩ := h
  refine ⟨ε,hε,fun i m hm => ?_⟩
  simpa only [clear_spike hm hv] using g i m hm

private theorem gap_large {M : Mat} {ε} (h : 26 ≤ Q M v) (he : ε ≤ 1/4)
    (hm : Key m) (hd : M.det = m) :
    ε * Q M v ≤ R M v := by
  apply (mul_le_mul_of_nonneg_right he (Q_nn ..)).trans
  have k := Q_eq M v
  rw [hd] at k
  rcases hm with rfl|rfl <;> norm_num at k <;> linarith

theorem cusp_gap (γ : SL(2,ℤ)) :
    ∃ a, 0 < a ∧ Breaks (fun y : verticalStrip 32 a => γ • y.val) (fun _ => ∅) := by
  have p := margin_pos
  refine ⟨margin * 26,by positivity, 1/4, by norm_num, fun i m hm M d _ =>
    gap_large ?_ le_rfl hm d⟩
  exact le_of_mul_le_mul_left (i.2.2.trans (high_roll i.1 γ (wire_det M))) p

private theorem large_typical {K : Set ℍ} (hk : IsCompact K) :
    ∀ᶠ M : Wire in cofinite, ∀ y ∈ K, 26 ≤ Q M y := by
  obtain ⟨P,p⟩ := (Playing.compact hk).bill_bound
  have cp : 0 < P 26 + 1 := by positivity
  filter_upwards [weight_sum.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (inv_pos.mpr cp))] with M hm y hy
  by_contra! k
  specialize p (M,⟨y,hy⟩)
  change |bill M| ≤ P |Q M y| at p
  rw [abs_of_pos (bill_pos _),abs_of_nonneg (Q_nn ..)] at p
  have u := p.trans (P.mono k.le)
  have := (inv_lt_inv₀ (bill_pos _) cp).mp hm
  linarith

theorem local_gap (v : ℍ) :
    ∃ K ∈ 𝓝 v, IsCompact K ∧ Breaks (fun i : K => i.val) (fun m => spike m v) := by
  obtain ⟨K,c,n⟩ := exists_compact_mem_nhds v
  let T := {M : Wire | ∀ y ∈ K, 26 ≤ Q M y}
  have f : Tᶜ.Finite := large_typical c
  have h : ∀ᶠ p in 𝓝 (v,(0:ℝ)), ∀ M ∈ Tᶜ, R M v ≠ 0 → p.2 * Q M p.1 ≤ R M p.1 := by
    rw [f.eventually_all]
    intro M _
    by_cases r : R M v = 0
    · exact Eventually.of_forall (fun _ k => (k r).elim)
    have he : (0 : ℝ) * Q M v < R M v := by rw [zero_mul]; exact lt_of_le_of_ne (R_nn ..) (Ne.symm r)
    have hl : ∀ᶠ p in 𝓝 (v,(0:ℝ)), p.2 * Q M p.1 < R M p.1 :=
      (isOpen_lt (continuous_snd.mul ((Q_cont M).comp continuous_fst))
        ((R_cont M).comp continuous_fst)).mem_nhds he
    exact hl.mono (fun _ hp _ => hp.le)
  obtain ⟨A,a,B,b,s⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨C,c',k,u⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem n a))

  have p : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ∈ B ∧ ε ≤ 1/4 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (inter_mem b (ge_mem_nhds (by norm_num))))
  obtain ⟨ε,e,r,l⟩ := p.exists
  refine ⟨C,mem_interior_iff_mem_nhds.mp k,c',ε,e,fun i m hm M d t => ?_⟩
  obtain ⟨ik,ia⟩ := interior_subset (u i.2)
  by_cases mT : M ∈ T
  · exact gap_large (mT i.val ik) l hm d
  · exact s (a := (i.val,ε)) ⟨ia,r⟩ M mT (fun j => t ⟨d,j⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
