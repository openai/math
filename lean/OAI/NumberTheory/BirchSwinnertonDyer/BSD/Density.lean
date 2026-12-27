module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P3 P2 Filter MeasureTheory TopologicalSpace

variable {p : Nat.Primes}

/-- A pair of phases. -/
abbrev P3.PhasePair (p : Nat.Primes) := Phase p × Phase p

namespace P3.Phase

/-- Time and absolute color associated to a Weil label. -/
def label (z : PhasePair p) (w : WeilGroup p) : TimeAxis :=
  z.1.rep * WeilGroup.deck w / z.2.rep

@[simp]
lemma label_t (z : PhasePair p) (w : WeilGroup p) :
    (label z w).t = z.1.time - z.2.time + w.deg * period p := by
  simp [label]; ring

@[simp]
lemma label_g (z : PhasePair p) (w : WeilGroup p) :
    (label z w).g = z.1.rep.g * (ratPlace p).loc (WeilGroup.gal w) / z.2.rep.g := rfl

@[simp] lemma label_smul (z : PhasePair p) (w : WeilGroup p) : label z w • z.2 = z.1 := by
  conv_lhs => rhs; rw [← of_rep z.2]
  rw [smul_of]
  simp [label]

lemma smul_eq_iff_label (z : PhasePair p) (l : TimeAxis) :
    l • z.2 = z.1 ↔ ∃ w, l = label z w := by
  rw [eq_comm]
  nth_rw 1 [← of_rep z.2, ← of_rep z.1]
  rw [smul_of,of_eq]
  simp [label, eq_div_iff_mul_eq']

@[simp] lemma label_swap (z : PhasePair p) (w : WeilGroup p) :
    label z.swap w⁻¹ = (label z w)⁻¹ := by simp [label, div_eq_mul_inv, mul_assoc]

@[fun_prop]
lemma measurable_label {α : Type*} [MeasurableSpace α] {z : α → PhasePair p}
    {w : α → WeilGroup p} (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun i ↦ label (z i) (w i)) := by
  unfold label
  have := WeilGroup.deck.continuous.measurable.comp hw
  fun_prop

end P3.Phase

namespace P2.Seam

/-- Seam profile (as a function). -/
def density (E : Seam) (z : PhasePair p) (w : WeilGroup p) : ℝ :=
  Real.exp z.1.time * E (Phase.label z w)

variable (E : Seam)

@[fun_prop]
lemma measurable_density {α : Type*} [MeasurableSpace α] {z : α → PhasePair p}
    {w : α → WeilGroup p} (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun i ↦ E.density (z i) (w i)) :=
  (Real.measurable_exp.comp (Phase.measurable_time.comp hz.fst)).mul
    (E.measurable.comp (Phase.measurable_label hz hw))

lemma density_nonneg (he : 0 ≤ E) (z : PhasePair p) (w : WeilGroup p) : 0 ≤ E.density z w :=
  mul_nonneg (Real.exp_pos _).le (he _)

lemma density_pos (z : PhasePair p) (w : WeilGroup p) :
    0 < E.density z w ↔ 0 < E (Phase.label z w) := mul_pos_iff_of_pos_left (Real.exp_pos _)

lemma density_mono {E F : Seam} (h : E ≤ F) (z : PhasePair p) (w : WeilGroup p) :
    E.density z w ≤ F.density z w := mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

@[simp] lemma density_zero (z : PhasePair p) (w : WeilGroup p) :
    (0 : Seam).density z w = 0 := mul_zero _

@[simp] lemma density_smul (c : ℝ) (z : PhasePair p) (w : WeilGroup p) :
    (c • E).density z w = c * E.density z w := mul_left_comm ..

lemma density_transpose (z : PhasePair p) (w : WeilGroup p) :
    E.transpose.density z.swap w⁻¹ = (p : ℝ)^w.deg * E.density z w := by
  unfold density
  simp only [Phase.label_swap,toProfile_transpose,Profile.transpose_apply,TimeType.inv_R,
    inv_inv, Prod.fst_swap]
  simp only [TimeType.R, Phase.label_t, Real.exp_add, Phase.period, ← Real.log_zpow,
    Real.exp_log (show 0 < (p : ℝ)^w.deg from zpow_pos (by exact_mod_cast p.2.pos) _),Real.exp_sub]
  field_simp

lemma density_eq {F : Level} (h : E.AtLevel F) (z : PhasePair p) {v w : WeilGroup p}
    (hd : v.deg = w.deg)
    (hg : F.res (WeilGroup.deck v).g = F.res (WeilGroup.deck w).g) :
    E.density z v = E.density z w := by
  unfold density Phase.label
  refine congrArg _ (h ?_)
  have he : F.resTime (WeilGroup.deck v) = F.resTime (WeilGroup.deck w) :=
    TimeType.ext (by simp [hd]) hg
  simp [he]

lemma exists_density_clopen (w : WeilGroup p) :
    ∃ U : Clopens (WeilGroup p), w ∈ U ∧
      ∀ v ∈ U, v.deg = w.deg ∧ ∀ z, E.density z v = E.density z w := by
  obtain ⟨F,h⟩ := E.level
  let f (v : WeilGroup p) := (v.deg, F.res (WeilGroup.deck v).g)
  have hf : Continuous f := WeilGroup.continuous_deg.prodMk
    (F.continuous_res.comp (TimeType.continuous_g.comp WeilGroup.deck.continuous))
  refine ⟨⟨f ⁻¹' {f w}, (isClopen_discrete _).preimage hf⟩, rfl, fun v (e : f v = f w) ↦ ?_⟩
  obtain ⟨hd,hg⟩ := Prod.mk.inj e
  exact ⟨hd,fun z ↦ E.density_eq h z hd hg⟩

lemma density_loc (z : PhasePair p) : IsLocallyConstant (E.density z) := by
  rw [IsLocallyConstant.iff_exists_open]
  exact fun w ↦
    let ⟨U,u,H⟩ := E.exists_density_clopen w
    ⟨U,U.isOpen,u,fun v m ↦ (H v m).2 z⟩

lemma density_loc_all : IsLocallyConstant (fun w : WeilGroup p ↦ (E.density · w)) := by
  rw [IsLocallyConstant.iff_exists_open]
  exact fun w ↦
    let ⟨U,u,H⟩ := E.exists_density_clopen w
    ⟨U,U.isOpen,u,fun v m ↦ funext (H v m).2⟩

lemma density_degrees (p : Nat.Primes) (hc : E.Compact) :
    ∃ D : Finset ℤ, ∀ z : PhasePair p, ∀ w, E.density z w ≠ 0 → w.deg ∈ D := by
  rcases hc with ⟨L,H⟩
  obtain ⟨n,hn⟩ := exists_lt_nsmul (Phase.period_pos p) (L + Phase.period p)
  refine ⟨Finset.Icc (-n) n, fun z w h ↦ Finset.mem_Icc.mpr ?_⟩
  obtain ⟨hx₁,hx₂⟩ := z.1.time_mem
  obtain ⟨hy₁,hy₂⟩ := z.2.time_mem
  have hh := H (Phase.label z w) (right_ne_zero_of_mul (by exact h))
  rw [Phase.label_t, abs_le] at hh
  rw [nsmul_eq_mul] at hn
  suffices -(n : ℝ) ≤ w.deg ∧ (w.deg : ℝ) ≤ n by exact_mod_cast this
  constructor <;> apply le_of_mul_le_mul_right _ (Phase.period_pos p) <;> linarith

lemma density_on_compact (p : Nat.Primes) (hc : E.Compact) :
    ∃ K : Set (WeilGroup p), IsCompact K ∧ ∀ z, Function.support (E.density z) ⊆ K := by
  obtain ⟨D,H⟩ := E.density_degrees p hc
  exact ⟨_, WeilGroup.proper_deg.isCompact_preimage D.finite_toSet.isCompact,
    fun z _ h ↦ H z _ h⟩

lemma isCompact_density (hc : E.Compact) (z : PhasePair p) :
    IsCompact (Function.support (E.density z)) := by
  obtain ⟨K,hK,H⟩ := E.density_on_compact p hc
  exact hK.of_isClosed_subset ((E.density_loc z) {0}).isClosed_compl (H z)

/-- Density bundled as profile. -/
def profile (he : 0 ≤ E) (hc : E.Compact) (z : PhasePair p) : EdgeProfile p :=
  ⟨E.density z, E.density_nonneg he z,E.density_loc z,E.isCompact_density hc z⟩

@[simp] lemma profile_apply (he hc) (z : PhasePair p) (w) :
    E.profile he hc z w = E.density z w := rfl

end P2.Seam

namespace P3.EdgeProfile

/-- A fixed profile covers a seam on an event. -/
def Covers (h : EdgeProfile p) (E : Seam) (s : Set (PhasePair p)) : Prop :=
  ∀ᵐ z, z ∈ s → ∀ w, E.density z w ≤ h w

variable {h k : EdgeProfile p} {E F : Seam} {s t : Set (PhasePair p)}

lemma Covers.mono (H : h.Covers E s) (hle : h ≤ k) : k.Covers E s := by
  filter_upwards [H] with z hz
  exact fun m w ↦ (hz m w).trans (hle w)

lemma Covers.mono_seam (H : h.Covers E s) (hle : F ≤ E) : h.Covers F s := by
  filter_upwards [H] with z hz
  exact fun m w ↦ (Seam.density_mono hle z w).trans (hz m w)

lemma Covers.mono_event (H : h.Covers E s) (hle : t ≤ᵐ[volume] s) : h.Covers E t := by
  filter_upwards [H,hle] with z hz incl
  exact fun m ↦ hz (incl m)

lemma Covers.subset (H : h.Covers E s) (hle : t ⊆ s) : h.Covers E t :=
  H.mono_event (Eventually.of_forall hle)

lemma covers_zero (h : EdgeProfile p) : h.Covers 0 s :=
  Eventually.of_forall (by simp)

lemma covers_empty (h : EdgeProfile p) : h.Covers E ∅ :=
  Eventually.of_forall (by simp)

/-- Largest pointwise event on which `h` covers `E`. -/
def overSet (h : EdgeProfile p) (E : Seam) : Set (PhasePair p) :=
  {z | ∀ w, E.density z w ≤ h w}

lemma covers_iff : h.Covers E s ↔ s ≤ᵐ[volume] h.overSet E := Iff.rfl

lemma measurableSet_all_loc {P : PhasePair p → WeilGroup p → Prop}
    (l : IsLocallyConstant (fun w ↦ (P · w))) (m : ∀ w, MeasurableSet {z | P z w}) :
    MeasurableSet {z | ∀ w, P z w} := by
  obtain ⟨s,hs,H⟩ := isLindelof_univ.elim_countable_subcover _
    (fun v ↦ l { (P · v) }) (fun w _ ↦ Set.mem_iUnion.mpr ⟨w,rfl⟩)
  have e : {z | ∀ w, P z w} = ⋂ w ∈ s, {z | P z w} := by
    ext z
    simp only [_root_.Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h w _ ↦ h w, fun h w ↦ ?_⟩
    obtain ⟨v,m⟩ := Set.mem_iUnion.mp (H (Set.mem_univ w))
    obtain ⟨hv,e⟩ := Set.mem_iUnion.mp m
    rw [congrFun (show (P · w) = (P · v) from e) z]
    exact h v hv
  rw [e]
  exact MeasurableSet.biInter hs fun w _ ↦ m w

lemma measurableSet_overSet (h : EdgeProfile p) (E : Seam) :
    MeasurableSet (h.overSet E) := by
  apply measurableSet_all_loc
  · exact (E.density_loc_all.prodMk h.loc).comp (fun ab z ↦ ab.1 z ≤ ab.2)
  · intro w
    exact measurableSet_le (by fun_prop) measurable_const

lemma covers_overSet (h : EdgeProfile p) (E : Seam) : h.Covers E (h.overSet E) :=
  covers_iff.mpr (Eventually.of_forall fun _ ↦ le_rfl)

end P3.EdgeProfile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
