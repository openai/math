module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.At

/-!
# Fields of points; quantitative closeness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open P2

namespace Surface

variable {X : Surface} {L : Level} {E M : IntermediateField ℚ Qbar} {x y : X.Pt}

/-- Strict closeness at points over a fixed field is quantitative. -/
lemma Close.gap {p : Nat.Primes} {u : Above p} {r : ℝ}
    (h : X.Close u r x y) (hr : r < 1) [NumberField E]
    (hle : X.K.toIntermediateField ≤ E) (hx : X.Over E x) (hy : X.Over E y) :
    X.Close u ((p : ℝ)^(-((u.place E).ramificationIdx ℚ : ℝ)⁻¹)) x y := by
  obtain ⟨z, i, hz, hi⟩ := X.exists_unit u x
  obtain ⟨w, hw, hj⟩ := h.normalize hr hz hi
  apply of_sub hz hw
  exact fun k => u.gap E
    (sub_mem (hz.coords.mem hi hle hx k) (hw.coords.mem hj hle hy k))
    ((h.sub_le hz hw hi hj k).trans_lt hr)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Above.close_act (X : Surface) {p : Nat.Primes}
    (u : Above p) {σ : Gal X.K} (h : σ.val ∈ u.inertia)
    (hle : X.K ≤ L) {x : X.Pt} (hx : X.Over L.toIntermediateField x) :
    X.Close u ((p : ℝ)^(-((Fiber.res L u).finite.ramificationIdx ℚ : ℝ)⁻¹))
      x (X.act σ x) := by
  obtain ⟨r, hr, hc⟩ := inertia_close h x
  rw [← Above.place_level]
  exact hc.symm.gap hr hle hx (hx.act σ)

lemma exists_one (X : Surface) (x : X.Pt) :
    ∃ z, X.Coords x z ∧ ∃ i, z i = 1 := by
  obtain ⟨z, i, h, e⟩ := X.exists_unit (Above.root ⟨2, Nat.prime_two⟩) x
  exact ⟨z, h.coords, i, e⟩

/-- Extend an intermediate field by the affine-chart coordinates of a point. -/
def adjoinPoint (X : Surface) (E : IntermediateField ℚ Qbar) (x : X.Pt) :=
  adjoinTuple E (X.exists_one x).choose

lemma le_adjoinPoint : E ≤ X.adjoinPoint E x := adjoinTuple.le

lemma over_adjoinPoint : X.Over (X.adjoinPoint E x) x :=
  Over.of_coords (X.exists_one x).choose_spec.1 adjoinTuple.mem

instance [FiniteDimensional ℚ E] : FiniteDimensional ℚ (X.adjoinPoint E x) :=
  adjoinTuple.finite

lemma adjoinPoint_le_iff (h : X.K.toIntermediateField ≤ M) :
    X.adjoinPoint E x ≤ M ↔ E ≤ M ∧ X.Over M x := by
  refine ⟨fun e => ⟨le_adjoinPoint.trans e, over_adjoinPoint.mono e⟩, fun e => ?_⟩
  obtain ⟨hz, i, hi⟩ := (X.exists_one x).choose_spec
  exact adjoinTuple.le_iff.mpr ⟨e.1, hz.mem hi h e.2⟩

lemma fixing_adjoinPoint {σ : Gal X.K} :
    σ.val ∈ (X.adjoinPoint E x).fixingSubgroup ↔ σ.val ∈ E.fixingSubgroup ∧ X.act σ x = x :=
  let ⟨hz, _, hi⟩ := (X.exists_one x).choose_spec
  ⟨fun h => ⟨(fixing_le.mpr le_adjoinPoint) h, over_adjoinPoint σ h⟩,
   fun h => adjoinTuple.fixing.mpr ⟨h.1, hz.coord_fixed hi σ h.2⟩⟩

lemma degree_le [FiniteDimensional ℚ E] (h : X.K.toIntermediateField ≤ E)
    {T : Set X.Pt} (ht : T.Finite)
    (hx : ∀ σ : Gal X.K, σ.val ∈ E.fixingSubgroup → X.act σ x ∈ T) :
    Module.finrank ℚ (X.adjoinPoint E x) ≤ Module.finrank ℚ E * T.ncard := by
  let ι := Subgroup.inclusion (fixing_le.mpr h)
  let f (σ) : T := ⟨X.act (ι σ) x, hx _ σ.property⟩
  have := ht.fintype
  rw [← Nat.card_coe_set_eq]
  apply (degree_bound le_adjoinPoint f _).2
  intro σ τ e
  apply (fixing_adjoinPoint (σ := ι σ⁻¹ * ι τ)).mpr
  refine ⟨mul_mem σ⁻¹.property τ.property, ?_⟩
  have he : X.act (ι τ) x = X.act (ι σ) x := congrArg Subtype.val e.symm
  rw [map_inv, act_mul, he, act_inv_act]

lemma orbit_gap {p : Nat.Primes} {u : Above p}
    (h : X.K ≤ L) (hur : u.inertia ≤ Gal L)
    {z : Qbar} (hz : ∀ σ : Gal X.K, σ.val ∈ Gal L → X.act σ x = x → σ.val z = z)
    (hlt : u.abs z < 1) {d : ℕ} (hge : (p : ℝ)⁻¹ ≤ u.abs z ^ d)
    {T : Set X.Pt} (ht : T.Finite)
    (hx : ∀ σ : Gal X.K, σ.val ∈ Gal L → X.act σ x ∈ T) :
    d ≤ T.ncard := by
  have hb := degree_le h ht hx
  let M := X.adjoinPoint L.toIntermediateField x
  have : NumberField M := NumberField.of_module_finite ℚ _
  refine Nat.le_of_mul_le_mul_left ?_ L.degree_pos
  apply le_trans _ hb
  apply u.degree_gap M L le_adjoinPoint ((u.inertia_le_iff L).mp hur) _ hlt hge
  refine mem_field_iff.mpr fun σ hs => ?_
  have hm : σ ∈ Gal L := fixing_le.mpr le_adjoinPoint hs
  exact hz ⟨σ, Gal.antitone h hm⟩ hm (over_adjoinPoint _ hs)

open Filter Topology

lemma eventually_fix (X : Surface) (x : X.Pt) :
    ∀ᶠ σ in 𝓝 (1 : Gal X.K), X.act σ x = x := by
  obtain ⟨L, hL⟩ := (X.eventually_over x).exists
  filter_upwards [((Gal.isOpen L).preimage continuous_subtype_val).mem_nhds
    (show (1 : Gal X.K).val ∈ Gal L from one_mem _) ] with σ h; exact hL σ h

lemma locallyConstant_act (X : Surface) (x : X.Pt) :
    IsLocallyConstant (fun σ => X.act σ x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have : Tendsto (σ⁻¹ * ·) (𝓝 σ) (𝓝 1) := by
    rw [← inv_mul_cancel σ]
    exact ((continuous_const (y := σ⁻¹)).mul continuous_id').tendsto σ
  filter_upwards [this.eventually (X.eventually_fix x)] with τ hτ
  rw [← mul_inv_cancel_left σ τ, act_mul, hτ]

end Surface

open Filter Topology

namespace Above
variable {p : Nat.Primes}

lemma nhds_orbit (u : Above p) (K : Level) :
    ∀ᶠ v in 𝓝 u, ∃ σ ∈ Gal K, σ • u = v := by
  have h := (AbsPlace.continuous_res K).comp
    (continuous_subtype_val (p := fun v => AbsPlace.base v = .finite (ratPlace p)))
  filter_upwards [h.continuousAt (x := u) (((isOpen_discrete {u.val.res K}).mem_nhds rfl))] with v hv
  exact u.exists_smul v (Subtype.ext (Eq.symm hv))

lemma measurableSet_of_stable (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E]
    {s : Set (Above p)} (hs : ∀ u ∈ s, ∀ σ ∈ E.fixingSubgroup, σ • u ∈ s) :
    MeasurableSet s := by
  obtain ⟨K, hK⟩ := exists_ge_level E
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  filter_upwards [nhds_orbit u K]
  rintro v ⟨σ,h,rfl⟩
  exact hs u hu σ (fixing_le.mpr hK h)

lemma locallyConstant_of_eqv {X : Surface} {L : Level}
    {f : Above p → X.Pt} (h : X.K ≤ L)
    (hf : ∀ (u : Above p) (σ : Gal X.K), σ.val ∈ Gal L →
      f (σ.val • u) = X.act σ (f u)) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  obtain ⟨M, hx, hm⟩ := ((X.eventually_over (f u)).and (eventually_ge_atTop L)).exists
  filter_upwards [nhds_orbit u M]
  rintro v ⟨σ,hs,rfl⟩
  exact (hf u ⟨σ, Gal.antitone (h.trans hm) hs⟩ (Gal.antitone hm hs)).trans (hx _ hs)

lemma measurableSet_close {X : Surface} {r : ℝ} {f g : Above p → X.Pt}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    MeasurableSet {u : Above p | X.Close u r (f u) (g u)} := by
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  rw [IsLocallyConstant.iff_eventually_eq] at hf hg
  intro u hu
  obtain ⟨L,hL,hx,hy⟩ := ((eventually_ge_atTop X.K).and
    ((X.eventually_over (f u)).and (X.eventually_over (g u)))).exists
  filter_upwards [hf u,hg u,nhds_orbit u L]
  rintro v hv hw ⟨σ,h,rfl⟩
  let τ : Gal X.K := ⟨σ,Gal.antitone hL h⟩
  have e := Surface.Close.act hu τ
  rw [hx τ h, hy τ h] at e
  change X.Close _ r _ _
  rw [hv, hw]
  exact e

end Above
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
