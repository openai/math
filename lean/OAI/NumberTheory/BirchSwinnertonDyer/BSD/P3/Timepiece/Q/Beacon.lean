module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.PairHalo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
open Set Filter Topology MeasureTheory
open WeilGroup

variable {p : Nat.Primes}

open P2
variable {U V : Set (WeilGroup p)}

def address (a : TimeAxis × TimeAxis) (j : WeilGroup p) : TimeAxis :=
  a.1 * deck j / a.2

def exposeAt (a : TimeAxis × TimeAxis) (E : Seam) (j : WeilGroup p) : ℝ :=
  Real.exp a.1.t * E (address a j)

lemma density_eq (E : Seam) (z : PhasePair p) :
    E.density z = exposeAt (z.1.rep,z.2.rep) E := by
  ext; simp [Seam.density, exposeAt, Phase.label, address]

variable {a b : TimeAxis × TimeAxis}

private lemma mem_address (a : TimeAxis × TimeAxis) (z) :
    z ∈ address a '' U ↔ a.1⁻¹ * (z * a.2) ∈ deck '' U := by
  simp only [mem_image, address, div_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]

lemma closed_address (hU : IsClosed U) :
    IsClosed {w : (TimeAxis × TimeAxis) × TimeAxis | w.2 ∈ address w.1 '' U} := by
  simp only [mem_address]
  exact (deck_isClosedEmbedding.isClosedMap U hU).preimage (by fun_prop)

lemma closed_addresses (a : TimeAxis × TimeAxis) (hU : IsClosed U) :
    IsClosed (address a '' U) :=
  (closed_address hU).preimage (continuous_const.prodMk continuous_id)

lemma continuous_address : Continuous (fun w : _ × WeilGroup p => address w.1 w.2) :=
  (continuous_fst.fst.mul (deck.continuous.comp continuous_snd)).div' continuous_fst.snd

/-- A physical compact seam towering on V near b, avoiding U near a. -/
lemma beacon (hU : IsClosed U) (hV : IsCompact V)
    (hd : Disjoint (address a '' U) (address b '' V))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ E : Seam, 0 ≤ E ∧ E.Compact ∧ (∀ z, E z ≤ t) ∧
      (∀ᶠ a' in 𝓝 a, ∀ j ∈ U, E (address a' j) = 0) ∧
      (∀ᶠ b' in 𝓝 b, ∀ j ∈ V, E (address b' j) = t) := by
  have hc : IsCompact (address b '' V) :=
    hV.image (continuous_address.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A,O,hA,hO,ha,sub,avoid⟩ := generalized_tube_lemma
    (s:={a}) isCompact_singleton hc (closed_address hU).isOpen_compl (by
      rintro ⟨a',z⟩ ⟨rfl : a' = a,hz⟩ h
      exact disjoint_left.mp hd h hz)
  obtain ⟨K,hK,inside,kO⟩ := exists_compact_between hc hO sub
  obtain ⟨F,f,s,c,supp,one,le⟩ := Profile.exists_bump_one hK hO kO
  refine ⟨⟨_, s.smul t⟩, smul_nonneg ht f, c.smul _, fun z =>
    (mul_le_mul_of_nonneg_left (le z) ht).trans_eq (mul_one _), ?_, ?_⟩
  · filter_upwards [hA.mem_nhds (ha rfl)] with a' ha' j hj
    suffices F (address a' j) = 0 from (congrArg (t * ·) this).trans (mul_zero _)
    by_contra ne
    exact @avoid (a', address a' j) ⟨ha', supp (subset_tsupport _ ne)⟩ ⟨j,hj,rfl⟩
  · obtain ⟨B,W,hB,-,hb,vw,inK⟩ := generalized_tube_lemma
      (s:={b}) isCompact_singleton hV
      (isOpen_interior (s:=K) |>.preimage continuous_address) (by
        rintro ⟨b',j⟩ ⟨rfl : b' = b,hj⟩
        exact inside ⟨_,hj,rfl⟩)
    filter_upwards [hB.mem_nhds (hb rfl)] with b' hb' j hj
    exact (congrArg (t * ·)
      (one _ (interior_subset (@inK (b',j) ⟨hb', vw hj⟩)))).trans (mul_one _)

open Cyc

lemma address_injective (a : TimeAxis × TimeAxis) :
    Function.Injective (address (p:=p) a) := by
  intro i j h
  exact deck_injective (mul_left_cancel (div_left_inj.mp h))

lemma Halo.flash {A : Chart p} {j K} (hV : Halo A j K V)
    {E : Seam} (e₀ : 0 ≤ E) {t c' θ : ℝ} (hc' : 0 ≤ c') (hθ : 0 < θ)
    (eV : ∀ᶠ b' in 𝓝 b, ∀ i ∈ V, E (address b' i) = t / volume.real V)
    (hlt : Real.exp (-b.1.t) * c' / θ < t) :
    ∀ᶠ b' in 𝓝 b, ∀ i, hV.profile c' i ≤ exposeAt b' (θ • E) i := by
  rw [div_lt_iff₀' hθ, Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀' (Real.exp_pos _)] at hlt
  have ev : ∀ᶠ b' in 𝓝 b, c' ≤ Real.exp b'.1.t * (θ*t) :=
    (show Continuous (fun b' : TimeAxis × TimeAxis => Real.exp b'.1.t * (θ*t))
      by fun_prop).continuousAt.eventually (le_mem_nhds hlt)
  filter_upwards [eV, ev] with b' h e i
  rw [exposeAt, Seam.toProfile_smul, Profile.smul_apply]
  by_cases hi : i ∈ V
  · rw [hV.inside hc' hi, h _ hi, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right e hV.pos.le
  · rw [hV.outside hi]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hθ.le (e₀ _))

lemma pair_beacon {A A' : Chart p} {j j' K K'}
    (hU : Halo A j K U) (hV : Halo A' j' K' V)
    (match_ : address b '' V ⊆ address a '' U)
    (vol : volume.real U = volume.real V)
    {c c' θ : ℝ} (hc' : 0 ≤ c') (hθ : 0 < θ)
    (lt : Real.exp (-b.1.t) * c' < θ * (Real.exp (-a.1.t) * c)) :
    ∃ E : Seam, 0 ≤ E ∧ E.Compact ∧
      (∀ᶠ a' in 𝓝 a, ∀ j, exposeAt a' E j ≤ hU.profile c j) ∧
      (∀ᶠ b' in 𝓝 b, ∀ j, hV.profile c' j ≤ exposeAt b' (θ • E) j) := by
  rw [← div_lt_iff₀' hθ] at lt
  obtain ⟨t,h₁,h₂⟩ := exists_between lt
  have ht : 0 < t := lt_of_le_of_lt (by positivity) h₁
  rw [Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀' (Real.exp_pos _)] at h₂
  have hc : 0 < c := lt_trans (by positivity) h₂
  have hd : Disjoint (address a '' Uᶜ) (address b '' V) := by
    apply disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ hb
    exact hi ((address_injective a).mem_set_image.mp (match_ hb))
  obtain ⟨E,e₀,eC,le,eU,eV⟩ := beacon hU.clopen.2.isClosed_compl hV.compact hd
    (div_nonneg ht.le hU.pos.le)
  refine ⟨E,e₀,eC, ?_, ?_⟩
  · have ev : ∀ᶠ a' in 𝓝 a, Real.exp a'.1.t * t ≤ c :=
      (show Continuous (fun a' : TimeAxis × TimeAxis => Real.exp a'.1.t * t)
        by fun_prop).continuousAt.eventually (ge_mem_nhds h₂)
    filter_upwards [eU, ev] with a' h e i
    by_cases hi : i ∈ U
    · rw [hU.inside hc.le hi]
      refine (mul_le_mul_of_nonneg_left (le _) (Real.exp_pos _).le).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right e hU.pos.le
    · rw [hU.outside hi, exposeAt, h _ hi, mul_zero]
  · exact hV.flash e₀ hc' hθ (vol ▸ eV) h₁

private lemma narrow {O : Set (WeilGroup p)} (h : O ∈ 𝓝 1) :
    ∃ A : Chart p, ∀ K, ∃ V ⊆ O, Halo A 1 K V := by
  have : TotallyDisconnectedSpace (WeilGroup p) := by
    have : TotallyDisconnectedSpace (Multiplicative ℤ) :=
      inferInstanceAs (TotallyDisconnectedSpace ℤ)
    exact inferInstanceAs (TotallyDisconnectedSpace
      (↥(weilSubgroup p : Set (GalAbs ℚ_[p] × Multiplicative ℤ))))
  obtain ⟨N,hN : IsClopen N,h1,sub⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp
      (inter_mem h ((isOpen_deg 0).mem_nhds rfl))
  have loc : IsLocallyConstant (· ∈ N) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    by_cases hx : x ∈ N
    · filter_upwards [hN.isOpen.mem_nhds hx] with y hy using propext (iff_of_true hy hx)
    · filter_upwards [hN.compl.isOpen.mem_nhds hx] with y hy using propext (iff_of_false hy hx)
  have comp : IsCompact {i | (i ∈ N) ≠ False} := by
    simpa using (isCompact_deg _).of_isClosed_subset hN.isClosed (sub.trans inter_subset_right)
  obtain ⟨A,stab⟩ := (Chart.eventually_stable loc comp).exists
  refine ⟨A, fun K => ?_⟩
  obtain ⟨V,hv,H⟩ := exists_halo A 1 K
  exact ⟨V ∩ N, fun _ hx => (sub hx.2).1, H.clopen.inter hN, ⟨_,hv,h1⟩,
    fun g hg x => congrArg₂ And (H.stable g hg x) (stab g hg x),
    fun _ hx => H.deg _ hx.1, fun _ hx => H.near _ hx.1⟩

lemma solo_beacon (h : address (p:=p) b 1 ∉ range (address (p:=p) a))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : Chart p, ∀ (K c' : ℝ), 0 ≤ c' →
      ∃ V, ∃ hV : Halo A 1 K V, ∃ E : Seam, 0 ≤ E ∧ E.Compact ∧
        (∀ᶠ a' in 𝓝 a, ∀ j : WeilGroup p, exposeAt a' E j ≤ 0) ∧
        (∀ᶠ b' in 𝓝 b, ∀ j, hV.profile c' j ≤ exposeAt b' (θ • E) j) := by
  rw [← image_univ] at h
  have hb : Continuous (address (p:=p) b) :=
    continuous_address.comp (continuous_const.prodMk continuous_id)
  obtain ⟨A,f⟩ := narrow (hb.continuousAt
    ((closed_addresses a isClosed_univ).isOpen_compl.mem_nhds h))
  refine ⟨A, fun K c' hc => ?_⟩
  obtain ⟨V,sub,hV⟩ := f K
  obtain ⟨t,ht⟩ := exists_gt (Real.exp (-b.1.t) * c' / θ)
  have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht
  obtain ⟨E,e,C,-,eU,eV⟩ := beacon isClosed_univ hV.compact
    (disjoint_right.mpr (image_subset_iff.mpr sub)) (div_nonneg ht'.le hV.pos.le)
  refine ⟨V,hV,E,e,C, ?_, hV.flash e hc hθ eV ht⟩
  filter_upwards [eU] with a' ea j
  rw [exposeAt, ea j trivial, mul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
