module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Splitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Catalog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Dense

/-!
# Every open subgroup gives a layer, and is detected by a chart

We pass between P3's chart language (`Cyc.Chart`) and the equivalent
open subgroup indexing. We use both sides of the chart splitting formula:
it pins the valuation at a chart in terms of index, and therefore a norm
to a *putative* level in between will have exactly the value of a
uniformizer; the inequality by norms (index times value) proves it's a
uniformizer. Thus the putative level too is genuine.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

open Filter Topology
open WeilGroup Cyc

variable {p : Nat.Primes}

open Common.Hodge

variable {H K : Level p} {σ : J p}

lemma order_valp {n : ℤ} {x : Tilt p} :
    Order H n x ↔ valp p x = ↑(pitch H * n) := Iff.rfl

/-- As subgroup of the Weil group. -/
def flat (H : Level p) : Subgroup (WeilGroup p) :=
  H.toSubgroup.map (J p).subtype

lemma flat_le_J (H : Level p) : flat H ≤ J p := by
  rintro g ⟨τ,-,rfl⟩
  exact τ.property

lemma mem_flat : σ.val ∈ flat H ↔ σ ∈ H := by
  constructor
  · rintro ⟨τ,h,e⟩
    exact (show τ = σ by exact Subtype.ext e) ▸ h
  · exact fun h => ⟨_,h,rfl⟩

lemma flat_mono (h : H ≤ K) : flat H ≤ flat K :=
  Subgroup.map_mono h

lemma flat_group (H : Level p) :
    (flat H).subgroupOf (J p) = H.toSubgroup := by
  ext; exact mem_flat

lemma flat_idx (H : Level p) :
    (flat H).relIndex (J p) = idx H := by
  rw [Subgroup.relIndex, flat_group]

lemma flat_rel (H K : Level p) :
    (flat K).relIndex (flat H) = rel H K :=
  Subgroup.relIndex_map_map_of_injective _ _ (J p).subtype_injective

lemma stage_mem (H : Level p) (x : TiltInt p) :
    x.val ∈ stage H ↔ x ∈ layer (flat H) := by
  constructor
  · intro h
    exact ⟨h.1, by rintro _ ⟨σ,hσ,rfl⟩; exact Subtype.ext (h.2 σ hσ)⟩
  · intro h
    exact ⟨h.1, fun _ hσ => congrArg Subtype.val (h.2 _ (mem_flat.mpr hσ))⟩

lemma chartOpen (A : Chart p) : IsOpen (A.H.subgroupOf (J p) : Set (J p)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have ht : Tendsto (fun σ : J p => σ.val) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.tendsto _
  filter_upwards [ht.eventually (ev_fix A.sep)] with σ hσ
  exact hσ σ.property

def chartLevel (A : Chart p) : Level p :=
  ⟨_, chartOpen A⟩

lemma mem_chartLevel {A : Chart p} :
    σ ∈ chartLevel A ↔ σ.val ∈ A.H := Iff.rfl

lemma flat_chartLevel (A : Chart p) :
    flat (chartLevel A) = A.H :=
  by
    ext g
    constructor
    · rintro ⟨τ,h,rfl⟩; exact h
    · exact fun h => ⟨⟨g, A.H_le_J h⟩, h, rfl⟩

lemma chartLevel_le {A B : Chart p} :
    chartLevel B ≤ chartLevel A ↔ A ≤ B := by
  refine ⟨fun h => ?_, fun h _ hσ => h hσ⟩
  change B.H ≤ A.H
  rw [← flat_chartLevel, ← flat_chartLevel]
  exact flat_mono h

lemma chartLevel_translate (A : Chart p) (g : WeilGroup p) :
    chartLevel (A.translate g) = turn g (chartLevel A) := by
  ext
  rw [mem_chartLevel, Chart.translate_H, mem_turn, mem_chartLevel, adj_val, inv_inv]

lemma stage_chartLevel (A : Chart p) (x : TiltInt p) :
    x.val ∈ stage (chartLevel A) ↔ x ∈ layer A.S := by
  rw [stage_mem, flat_chartLevel]
  exact ⟨fun hx => layer_mono A.subset_H hx, fun hx => ⟨hx.1, fun _ hg => (A.H_le_fix hx hg).2⟩⟩

lemma eventually_chartLevel_le (H : Level p) :
    ∀ᶠ A : Chart p in atTop, chartLevel A ≤ H := by
  have hu : (H : Set (J p)) ∈ 𝓝 ⟨1, one_mem _⟩ :=
    H.isOpen.mem_nhds (one_mem H)
  rw [nhds_subtype_eq_comap, mem_comap] at hu
  obtain ⟨U, hu, le⟩ := hu
  filter_upwards [Chart.eventually_sub hu] with A hA
  exact fun σ hσ => le (hA hσ)

-- Explicit representatives as in Cyc.exists_reps, here also recording cardinality.
private lemma representatives (S T : Subgroup (WeilGroup p)) (h : 0 < T.relIndex S) :
    ∃ U : Reps S T, Fintype.card U.ι = T.relIndex S := by
  let K := T.subgroupOf S
  have : Finite (S ⧸ K) := Nat.finite_of_card_ne_zero h.ne'
  let := Fintype.ofFinite (S ⧸ K)
  let U : Reps S T :=
    { ι := S ⧸ K
      elt := fun i => i.out.val
      mem := fun i => i.out.property
      inj := by
        intro i j hij
        change i.out⁻¹ * j.out ∈ K at hij
        exact (QuotientGroup.out_eq' i).symm.trans
          ((QuotientGroup.eq.mpr hij).trans (QuotientGroup.out_eq' j))
      perm_err := by
        intro g hg
        let a : S := ⟨g,hg⟩
        refine ⟨MulAction.toPerm a, fun i => ?_⟩
        change (a • i).out⁻¹ * (a * i.out) ∈ K
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        exact congrArg (a • ·) (QuotientGroup.out_eq' i).symm }
  exact ⟨U, show Fintype.card (S ⧸ K) = Nat.card _ from Nat.card_eq_fintype_card.symm⟩

private lemma reps_flat (H : Level p) :
    ∃ U : Reps (J p) (flat H), Fintype.card U.ι = idx H := by
  rw [← flat_idx]
  exact representatives _ _ (by rw [flat_idx]; exact idx_pos H)

lemma discrete_int {x : TiltInt p} (hx : x.val ∈ stage H) (hne : x ≠ 0) :
    ∃ n : ℕ, v x = ↑(n * pitch H) := by
  obtain ⟨U, hU⟩ := reps_flat H
  rw [pitch_eq, ← hU]
  exact Chart.discrete U ((stage_mem H x).mp hx) hne

lemma pitch_chartLevel (A : Chart p) : pitch (chartLevel A) = A.wt := by
  have ex := reps_flat (chartLevel A)
  rw [flat_chartLevel, ← Chart.bot_H] at ex
  obtain ⟨U,hU⟩ := ex
  have e := Chart.wt_split (show (⊥ : Chart p) ≤ A from bot_le) U
  rw [Chart.bot_wt, hU] at e
  have hn : (idx (chartLevel A) : ℝ) ≠ 0 := by exact_mod_cast (idx_pos _).ne'
  rw [pitch_eq, e, mul_div_cancel_left₀ _ hn]

lemma parameter_chartLevel (A : Chart p) :
    A.t.val ∈ stage (chartLevel A) ∧ Order (chartLevel A) 1 A.t.val := by
  rw [stage_chartLevel, order_valp, Int.cast_one, mul_one, pitch_chartLevel]
  exact ⟨A.mem, A.v_t⟩

/-- A norm from a deeper chart hits the lower bound. -/
lemma parameter (H : Level p) : ∃ t ∈ stage H, Order H 1 t := by
  obtain ⟨A,hA⟩ := (eventually_chartLevel_le H).exists
  obtain ⟨U,hU⟩ := representatives (flat H) (flat (chartLevel A))
    (by rw [flat_rel]; exact rel_pos ..)
  have ht := (stage_mem _ _).mp (parameter_chartLevel A).1
  refine ⟨_, (stage_mem _ _).mpr (U.norm_mem ht), ?_⟩
  rw [order_valp, Int.cast_one, mul_one]
  change v (∏ i, _) = ↑(pitch H)
  simp only [v_prod, v_smul, A.v_t, Finset.sum_const, Finset.card_univ, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul, hU, flat_rel, ← pitch_chartLevel]
  rw [mul_comm, pitch_mul_rel hA]

lemma pitch_inj (h : K ≤ H) (e : pitch K = pitch H) : K = H := by
  have hr : (rel H K : ℝ) = 1 :=
    mul_left_cancel₀ (pitch_pos K).ne' (by rw [pitch_mul_rel h, mul_one, e])
  have hrr : rel H K = 1 := by exact_mod_cast hr
  exact le_antisymm h ((Subgroup.relIndex_eq_one (H := K.toSubgroup)).mp hrr)

lemma exists_chart_of_order {x : Tilt p} (hx : x ∈ stage H) (h : Order H 1 x) :
    ∃ A : Chart p, chartLevel A = H ∧ A.S = flat H ∧ A.t.val = x := by
  rw [order_valp, Int.cast_one, mul_one] at h
  let t : TiltInt p := ⟨x, (valp_nonneg p).mp (by rw [h]; exact WithTop.coe_nonneg.mpr (pitch_pos _).le)⟩
  have ht : v t = ↑(pitch H) := h
  let A : Chart p :=
    { S := flat H
      sub := flat_le_J H
      t := t
      mem := (stage_mem H t).mp hx
      wt := pitch H
      v_t := ht
      pos := pitch_pos H
      minimal := by
        intro y hy hv
        by_cases hn : y = 0
        · simp [hn]
        obtain ⟨n,e⟩ := discrete_int ((stage_mem H y).mpr hy) hn
        have hn0 : n ≠ 0 := by rintro rfl; simp [e] at hv
        rw [ht, e, WithTop.coe_le_coe]
        exact le_mul_of_one_le_left (pitch_pos H).le
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) }
  have le : H ≤ chartLevel A := fun _ hσ => A.subset_H (mem_flat.mpr hσ)
  exact ⟨A, (pitch_inj le (pitch_chartLevel A).symm).symm, rfl, rfl⟩

lemma exists_chartLevel (H : Level p) :
    ∃ A : Chart p, chartLevel A = H ∧ A.S = flat H := by
  obtain ⟨_,hx,h⟩ := parameter H
  obtain ⟨A, hA, hs, -⟩ := exists_chart_of_order hx h
  exact ⟨A,hA,hs⟩

lemma order_inv {x : Tilt p} {n : ℤ} (h : Order H n x) : Order H (-n) x⁻¹ := by
  rw [order_valp] at h ⊢
  rw [(valp p).map_inv, h, Int.cast_neg, mul_neg]; rfl

lemma discrete {x : Tilt p} (hx : x ∈ stage H) (hne : x ≠ 0) : ∃ n, Order H n x := by
  have aux (y : Tilt p) (hy : y ∈ stage H) (hn : y ≠ 0) (hi : ‖y‖ ≤ 1) : ∃ n, Order H n y := by
    let z : TiltInt p := ⟨y,hi⟩
    obtain ⟨n, e⟩ := discrete_int (x := z) hy (fun e => hn (congrArg Subtype.val e))
    refine ⟨n, ?_⟩
    rw [order_valp, Int.cast_natCast, mul_comm]
    exact e
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact aux x hx hne h
  · obtain ⟨n, hn⟩ := aux x⁻¹ ((stage H).inv_mem hx) (inv_ne_zero hne)
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le)
    exact ⟨-n, inv_inv x ▸ order_inv hn⟩

lemma cyclotomic (p : Nat.Primes) : (enamel p).Cyclotomic where
  depth := v_param p
  dense := Cyc.dense _
  stable := smul_mem_F
  sepStable := smul_mem_sep
  fixes g := Subtype.ext_iff.symm.trans (fix_epsilon_iff g)
  galois := Cyc.galois
  smooth hx := (Cyc.smooth hx).mono fun _ h he => h (Subtype.ext he)
  residue {x y} hx hy := by
    let a : TiltInt p := ⟨x,hx⟩
    let b : TiltInt p := ⟨y,hy⟩
    change ‖TiltInt.sharp a - TiltInt.sharp b‖ < 1 ↔ ‖a-b‖ < 1
    rw [← TiltInt.res_eq, ← CpInt.res_eq]; rfl
  parameter := Hub.parameter
  discrete _ _ := Hub.discrete

lemma stage_anti : Antitone (stage (p := p)) :=
  fun _ _ h _ hx => ⟨hx.1, fun _ hσ => hx.2 _ (h hσ)⟩

lemma stage_sub (H : Level p) : stage H ≤ L p := fun _ hx => hx.1

lemma const_stage (H : Level p) (a : k0 p) :
    algebraMap _ (Tilt p) a ∈ stage H :=
  (stage_mem H _).mpr (layer_k0 (flat_le_J H) a)

lemma stage_smul (g : WeilGroup p) {x : Tilt p} (hx : x ∈ stage H) :
    gal g • x ∈ stage (turn g H) := by
  refine ⟨smul_mem_sep _ hx.1, fun σ hσ => ?_⟩
  have e := hx.2 _ (mem_turn.mp hσ)
  rwa [adj_val, inv_inv, map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at e

lemma order_smul (g : WeilGroup p) {x : Tilt p} {n : ℤ} (hx : Order H n x) :
    Order (turn g H) n (gal g • x) := by
  rw [order_valp] at hx ⊢
  rw [pitch_turn, ← hx, valp_eq_valp_iff]
  simpa using dist_smul (gal g) x 0

lemma lower_turn (g : WeilGroup p) {b : ℕ} (h : Lower H σ b) :
    Lower (turn g H) (adj g σ) b := by
  obtain ⟨x,hx,ho,hd⟩ := h
  refine ⟨_, stage_smul g hx, order_smul g ho, ?_⟩
  change Order _ _ (gal (adj g σ).val • _ - _)
  rw [adj_val, map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, ← smul_sub]
  exact order_smul g hd

lemma exists_stage {x : Tilt p} (hx : x ∈ L p) : ∃ H, x ∈ stage H := by
  have ht : Tendsto galJ (𝓝 (1 : J p)) (𝓝 1) :=
    map_one galJ ▸ galJ.continuous.tendsto 1
  obtain ⟨N,hN⟩ := exists_below (ht.eventually (Cyc.smooth hx))
  exact ⟨below N,hx,fun σ hσ => hN hσ (epsilon_iff.mpr (mem_J.mp σ.property).2)⟩

/-- Each element of the separable closure has a period under the anchor. -/
lemma eventually_fixed {x : Tilt p} (hx : x ∈ L p) :
    ∀ᶠ m in periods, gal (anchor p ^ m) • x = x := by
  filter_upwards [(tendsto_periods (gal (anchor p))).eventually (Cyc.smooth hx)] with m hm
  rw [← map_pow] at hm
  exact hm (epsilon_iff.mpr (show χ _ = 1 by rw [map_pow, χ_anchor, one_pow]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
