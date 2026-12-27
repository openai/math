module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo

/-!
# Time and colour proximity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

/-- Same colour at a given level, time difference bounded by δ. -/
structure CloseTime (F : Level) (δ : ℝ) (x y : TimeAxis) : Prop where
  time : |x.t - y.t| ≤ δ
  color : F.res x.g = F.res y.g

namespace CloseTime

variable {F F' : Level} {δ ε : ℝ} {x y z w : TimeAxis}

lemma mono (h : CloseTime F δ x y) (hF : F' ≤ F) (he : δ ≤ ε) :
    CloseTime F' ε x y :=
  ⟨h.time.trans he, by simpa only [Level.restr_res] using congrArg (Level.restr hF) h.color⟩

lemma refl (h : 0 ≤ δ) : CloseTime F δ x x := ⟨by simpa, rfl⟩

lemma symm (h : CloseTime F δ x y) : CloseTime F δ y x :=
  ⟨(abs_sub_comm ..).trans_le h.time, h.color.symm⟩

lemma trans (h : CloseTime F δ x y) (h' : CloseTime F ε y z) :
    CloseTime F (δ+ε) x z :=
  ⟨(abs_sub_le ..).trans (add_le_add h.time h'.time), h.color.trans h'.color⟩

lemma mul (h : CloseTime F δ x y) (h' : CloseTime F ε z w) :
    CloseTime F (δ+ε) (x*z) (y*w) where
  time := by
    rw [TimeType.mul_t, TimeType.mul_t, add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add h.time h'.time)
  color := by rw [TimeType.mul_g, TimeType.mul_g, map_mul,map_mul,h.color,h'.color]

lemma inv (h : CloseTime F δ x y) : CloseTime F δ x⁻¹ y⁻¹ where
  time := by simpa only [TimeType.inv_t, neg_sub_neg] using h.symm.time
  color := by rw [TimeType.inv_g, TimeType.inv_g,map_inv,map_inv,h.color]

lemma div (h : CloseTime F δ x y) (h' : CloseTime F ε z w) :
    CloseTime F (δ+ε) (x/z) (y/w) := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

lemma mem_nhds (x : TimeAxis) (F : Level) (hδ : 0 < δ) :
    {y | CloseTime F δ x y} ∈ 𝓝 x := by
  have ht : Continuous (fun y : TimeAxis => |x.t - y.t|) := by fun_prop
  have hc : Continuous (fun y : TimeAxis => F.res y.g) :=
    F.continuous_res.comp TimeType.continuous_g
  filter_upwards [ht.continuousAt (ge_mem_nhds (by simpa : |x.t - x.t| < δ)),
    hc.continuousAt ((isOpen_discrete {F.res x.g}).mem_nhds rfl)] with y hy hy'
  exact ⟨hy, Eq.symm hy'⟩

lemma res_separates {g g' : GQ} (h : ∀ F : Level, F.res g = F.res g') : g = g' := by
  ext x
  obtain ⟨F,hF⟩ := Level.exists_mem x
  let y : F := ⟨x,hF⟩
  exact (Level.coe_res g y).symm.trans (by rw [h F,Level.coe_res])

lemma color_basis {g : GQ} {U : Set GQ} (hU : U ∈ 𝓝 g) :
    ∃ F : Level, ∀ g', F.res g = F.res g' → g' ∈ U := by
  let K := (interior U)ᶜ
  have hk : IsCompact K := isOpen_interior.isClosed_compl.isCompact
  have h : ∃ F : Level, ∀ g' ∈ K, F.res g ≠ F.res g' := by
    apply hk.induction_on (p := fun s => ∃ F : Level, ∀ g' ∈ s, F.res g ≠ F.res g')
    · simp
    · rintro _ _ hh ⟨F,h⟩
      exact ⟨F, fun _ hx => h _ (hh hx)⟩
    · rintro S T ⟨F,h⟩ ⟨E,h'⟩
      refine ⟨F ⊔ E,?_⟩
      rintro g' (hg|hg) he
      · apply h g' hg
        simpa only [Level.restr_res] using congrArg
          (Level.restr (show F ≤ F ⊔ E from le_sup_left)) he
      · apply h' g' hg
        simpa only [Level.restr_res] using congrArg
          (Level.restr (show E ≤ F ⊔ E from le_sup_right)) he
    · intro g' hg'
      have : ∃ F : Level, F.res g ≠ F.res g' := by
        by_contra! he
        exact hg' ((res_separates he) ▸ mem_interior_iff_mem_nhds.mpr hU)
      obtain ⟨F,hF⟩ := this
      have hu := ((isOpen_discrete {c | F.res g ≠ c}).preimage F.continuous_res).mem_nhds hF
      exact ⟨_,mem_nhdsWithin_of_mem_nhds hu,F,fun _ hx => hx⟩
  obtain ⟨F,hF⟩ := h
  exact ⟨F, fun g' he => interior_subset (not_not.mp (fun hn => hF g' hn he))⟩

lemma exists_subset {U : Set TimeAxis} (hU : U ∈ 𝓝 x) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧ {y | CloseTime F δ x y} ⊆ U := by
  have h : (TimeType.homeo.symm ⁻¹' U) ∈ 𝓝 (x.t,x.g) :=
    TimeType.homeo.symm.continuous.continuousAt hU
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  obtain ⟨F,hF⟩ := color_basis hW
  refine ⟨F,δ,hδ,fun y (hy : CloseTime F δ x y) => ?_⟩
  exact h (a := (y.t,y.g)) ⟨hd (by simpa [Real.dist_eq] using hy.symm.time), hF _ hy.color⟩

lemma exists_subset₂ {x : TimeAxis × TimeAxis} {U : Set (TimeAxis × TimeAxis)} (hU : U ∈ 𝓝 x) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧
      {y | CloseTime F δ x.1 y.1 ∧ CloseTime F δ x.2 y.2} ⊆ U := by
  rcases x with ⟨x,z⟩
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨F,δ,hδ,hF⟩ := exists_subset hV
  obtain ⟨E,ε,hε,hE⟩ := exists_subset hW
  exact ⟨F ⊔ E,min δ ε,lt_min hδ hε,fun _ hy => h
    ⟨hF (hy.1.mono le_sup_left (min_le_left ..)),
      hE (hy.2.mono le_sup_right (min_le_right ..))⟩⟩

lemma cell {c : TimeCell} (hx : x ∈ closure c.set) (hy : y ∈ closure c.set) :
    CloseTime c.F c.dur x y := by
  rw [TimeCell.mem_closure_set, mem_Icc] at hx hy
  refine ⟨?_,hx.2.trans hy.2.symm⟩
  rw [abs_le, TimeCell.dur]
  exact ⟨by linarith only [hx.1.1,hy.1.2], sub_le_sub hx.1.2 hy.1.1⟩

lemma exists_cell {U : Set TimeAxis} (hU : U ∈ 𝓝 x) :
    ∃ c : TimeCell, x ∈ interior c.set ∧ closure c.set ⊆ U := by
  obtain ⟨F,δ,hδ,h⟩ := exists_subset hU
  let c : TimeCell := ⟨F,F.res x.g,x.t-δ,x.t+δ,by linarith⟩
  refine ⟨c,(c.mem_interior_set x).mpr
    ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩,rfl⟩, fun y hy => h ?_⟩
  rw [TimeCell.mem_closure_set] at hy
  have ht : y.t ∈ Icc (x.t-δ) (x.t+δ) := hy.1
  exact ⟨by rw [abs_le]; constructor <;> linarith [ht.1,ht.2],hy.2.symm⟩

/-- Compact uniformization of a local condition, monotone under increasing
level and decreasing the radius. -/
lemma uniform_local {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (P : X → Level → ℝ → Prop)
    (mono : ∀ x {F E : Level} {δ ε}, F ≤ E → ε ≤ δ → P x F δ → P x E ε)
    (loc : ∀ x ∈ K, ∃ F δ, 0 < δ ∧ ∀ᶠ y in 𝓝[K] x, P y F δ) :
    ∃ F δ, 0 < δ ∧ ∀ y ∈ K, P y F δ := by
  apply hK.induction_on (p := fun s => ∃ F δ, 0 < δ ∧ ∀ y ∈ s, P y F δ)
  · simp; exact exists_gt _
  · rintro _ _ hs ⟨F,δ,hδ,h⟩
    exact ⟨F,δ,hδ,fun _ hy => h _ (hs hy)⟩
  · rintro _ _ ⟨F,δ,hδ,h⟩ ⟨E,ε,hε,h'⟩
    refine ⟨F ⊔ E,min δ ε,lt_min hδ hε, ?_⟩
    rintro y (hy|hy)
    · exact mono _ le_sup_left (min_le_left ..) (h y hy)
    · exact mono _ le_sup_right (min_le_right ..) (h' y hy)
  · intro x hx
    obtain ⟨F,δ,hδ,h⟩ := loc x hx
    exact ⟨{y | P y F δ},h,F,δ,hδ,fun _ hy => hy⟩

/-- Lebesgue number for witnesses on a compact set of pairs. -/
lemma compact_witness₂ {K : Set (TimeAxis × TimeAxis)}
    (hK : IsCompact K) {I : Type*} {P : I → TimeAxis × TimeAxis → Prop}
    (loc : ∀ x ∈ K, ∃ i, ∀ᶠ y in 𝓝 x, P i y) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧ ∀ x ∈ K, ∃ i, ∀ y,
      CloseTime F δ x.1 y.1 → CloseTime F δ x.2 y.2 → P i y := by
  apply uniform_local hK (fun x F δ => ∃ i, ∀ y,
      CloseTime F δ x.1 y.1 → CloseTime F δ x.2 y.2 → P i y)
  · rintro x F E δ ε hF he ⟨i,h⟩
    exact ⟨i,fun y h₁ h₂ => h y (h₁.mono hF he) (h₂.mono hF he)⟩
  intro x hx
  obtain ⟨i,h⟩ := loc x hx
  obtain ⟨F,δ,hδ,hF⟩ := exists_subset₂ (U := {y | P i y}) h
  refine ⟨F,δ/2,half_pos hδ,?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [continuous_fst.continuousAt (mem_nhds x.1 F (half_pos hδ)),
    continuous_snd.continuousAt (mem_nhds x.2 F (half_pos hδ))] with z hz hz'
  refine ⟨i, fun y h₁ h₂ => hF ⟨?_,?_⟩⟩
  · simpa only [add_halves] using trans hz h₁
  · simpa only [add_halves] using trans hz' h₂

lemma compact_witness {K : Set TimeAxis} (hK : IsCompact K)
    {I : Type*} {P : I → TimeAxis → Prop}
    (loc : ∀ x ∈ K, ∃ i, ∀ᶠ y in 𝓝 x, P i y) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧ ∀ x ∈ K, ∃ i, ∀ y,
      CloseTime F δ x y → P i y := by
  obtain ⟨F,δ,hδ,h⟩ := compact_witness₂ (hK.prod hK)
    (P := fun i y => P i y.1) (fun x hx =>
      let ⟨i,hi⟩ := loc x.1 hx.1
      ⟨i,continuous_fst.continuousAt.eventually hi⟩)
  refine ⟨F,δ,hδ, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h (x,x) ⟨hx,hx⟩
  exact ⟨i,fun y hy => hi (y,y) hy hy⟩

variable {Y : Type*} [PseudoMetricSpace Y]

lemma compact_continuous₂ {K : Set (TimeAxis × TimeAxis)} (hK : IsCompact K)
    {f : TimeAxis × TimeAxis → Y} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧ ∀ x ∈ K, ∀ y,
      CloseTime F δ x.1 y.1 → CloseTime F δ x.2 y.2 → dist (f x) (f y) < ε := by
  obtain ⟨F,δ,hδ,h⟩ := compact_witness₂ hK (P := fun i y => dist (f y) i < ε / 2)
    (fun x _ => ⟨f x, hf.continuousAt (Metric.ball_mem_nhds _ (half_pos hε))⟩)
  refine ⟨F,δ,hδ,fun x hx y h₁ h₂ => ?_⟩
  obtain ⟨i,hi⟩ := h x hx
  exact (dist_triangle_right ..).trans_lt ((add_lt_add
    (hi x (refl hδ.le) (refl hδ.le)) (hi y h₁ h₂)).trans_eq (add_halves ε))

lemma compact_continuous {K : Set TimeAxis} (hK : IsCompact K)
    {f : TimeAxis → Y} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧ ∀ x ∈ K, ∀ y,
      CloseTime F δ x y → dist (f x) (f y) < ε :=
  let ⟨F,δ,hd,h⟩ := compact_continuous₂ (hK.prod hK) (hf.comp continuous_fst) hε
  ⟨F,δ,hd,fun x hx y hy => h (x,x) ⟨hx,hx⟩ (y,y) hy hy⟩

end CloseTime
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
