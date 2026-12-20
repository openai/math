module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.LabelProd
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor

/-!
# Splitting pulls back through group embeddings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Label MeasureTheory

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
  {X : C.Ob}
  {G K : Type*} [Group G] [Group K] [MeasurableSpace G] [MeasurableSpace K]
  [MeasurableMul₂ G] [MeasurableMul₂ K] [MeasurableInv G] [MeasurableInv K]
  [StandardBorelSpace G] [StandardBorelSpace K]

def ratio (U : Label X.End G) : Label (X * X).End G :=
  (U.tensor U).map fun p => p.1⁻¹ * p.2

omit [StandardBorelSpace G] in
private theorem meas : Measurable (fun p : G × G => p.1⁻¹ * p.2) :=
  measurable_fst.inv.mul measurable_snd


theorem ratio_splits (U : Label X.End G) : (ratio U).Splits U := by
  have h := (U.tensor U).isProd_map measurable_fst meas (k := Prod.snd)
    (fun _ => mul_inv_cancel_left ..)
  rw [← Label.fst, ← Label.snd, fst_tensor, snd_tensor] at h
  exact h

theorem splits_ratio (L : Label (X * X).End G) (U : Label X.End G) :
    L.Splits U ↔ L = ratio U := by
  constructor
  · intro h
    obtain ⟨J, hj₁, hj₂, hj⟩ := (splits_iff _ _).mp h
    exact hj.symm.trans (((splits_iff _ _).mp (ratio_splits U)).map_eq hj₁ hj₂)
  · rintro rfl
    exact ratio_splits _

omit [StandardBorelSpace K] in
theorem map_ratio (ψ : G →* K) (m : Measurable ψ) (U : Label X.End G) :
    (ratio U).map ψ = ratio (U.map ψ) := by
  rw [ratio, ratio, ← map_tensor _ _ m m, map_map _ m meas,
    map_map _ meas (m.prodMap m)]
  congr 1
  ext
  simp

theorem ratio_left (a : G) (U : Label X.End G) :
    ratio (U.map (a * ·)) = ratio U := by
  have m : Measurable (a * ·) := measurable_const.mul (f := fun _ => a) measurable_id'
  rw [ratio, ratio, ← map_tensor _ _ m m, map_map _ meas (m.prodMap m)]
  congr 1
  ext
  simp


omit [MeasurableInv G] [MeasurableInv K] [StandardBorelSpace G] [StandardBorelSpace K] in
theorem cocycle_map (ψ : G →* K) (m : Measurable ψ) {L : Label (X * X).End G}
    (h : L.IsCocycle) : (L.map ψ).IsCocycle := by
  rw [IsCocycle, Slot.triangle] at h ⊢
  rw [Slot.lab_map _ _ m, Slot.lab_map _ _ m, Slot.lab_map _ _ m]
  exact h.map m m m fun _ _ => (map_mul ..).symm

theorem of_group_embedding (ψ : G →* K) (e : MeasurableEmbedding ψ)
    (hx : 0 < X.rk) {L : Label (X * X).End G}
    (h : ∃ U, (L.map ψ).Splits U) : ∃ V, L.Splits V := by
  obtain ⟨U, h⟩ := h
  rw [splits_ratio] at h
  have r : ∀ᵐ x ∂(ratio U).law, ∃ y, ψ y = x := by
    rw [← h, L.ae_map_iff e.measurable e.measurableSet_range]
    exact .of_forall fun _ => Set.mem_range_self _
  rw [ratio, ae_map_iff _ meas e.measurableSet_range, law_tensor] at r
  have : (ae U.law).NeBot := ae_neBot.mpr (Measure.measure_univ_ne_zero.mp (by simpa))
  obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod r).exists
  obtain ⟨g, mg, ig⟩ := e.exists_measurable_extend measurable_id (fun _ => inferInstance)
  have m : Measurable (a⁻¹ * ·) := measurable_const.mul measurable_id'
  have d : (U.map (g ∘ (a⁻¹ * ·))).map ψ = U.map (a⁻¹ * ·) := by
    rw [map_map _ e.measurable (mg.comp m)]
    apply map_congr _ (e.measurable.comp (mg.comp m)) m

    filter_upwards [ha] with x hx'
    obtain ⟨y, hy : ψ y = a⁻¹ * x⟩ := hx'
    change ψ (g (a⁻¹ * x)) = a⁻¹ * x
    rw [← hy, show g (ψ y) = y from congrFun ig y]
  use U.map (g ∘ (a⁻¹ * ·))
  rw [splits_ratio]
  apply Label.map_injective e
  beta_reduce
  rw [h, map_ratio ψ e.measurable, d, ratio_left]

end OAI.NumberTheory.BSD.RADCOM.Split
