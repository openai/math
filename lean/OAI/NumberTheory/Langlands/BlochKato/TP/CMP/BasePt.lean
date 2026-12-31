module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.Place.Prolongation
public import OAI.NumberTheory.Langlands.LFieldGroup

/-!
# Colors of pin points

The clopens of the pin fiber can be accessed at finite level.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

variable (v : Place ℚ)

def basePt : PinPoint where
  rational := v
  abv := (IsAbsoluteValue.toAbsoluteValue norm).comp v.loc.bar.injective
  abv_rat x := by
    change ‖v.loc.bar _‖ = _
    rw [v.loc.commutes, v.loc_base, norm_algebraMap', v.norm_algebraMap]

@[simp] lemma basePt_rational : (basePt v).rational = v := rfl
lemma basePt_abv (x) : (basePt v).abv x = ‖v.loc.bar x‖ := rfl

lemma basePt_trans (x : PinPoint) (h : x.rational = v) :
    ∃ g : AbsGal ℚ, g • basePt v = x := by
  obtain ⟨g,hg⟩ := v.exists_gal_abv x.abv (basePt v).abv (fun _ => by rw [x.abv_rat,h]) ((basePt v).abv_rat)
  exact ⟨g⁻¹, PinPoint.ext (by ext; rw [PinPoint.abv_smul, inv_inv,hg])⟩

lemma basePt_fixed (g : AbsGal ℚ) :
    g • basePt v = basePt v ↔ g ∈ Set.range v.loc.galMap := by
  rw [eq_comm, ← inv_smul_eq_iff, v.loc.mem_range_galMap_iff_norm v.denseRange_loc]
  constructor
  · intro h x
    rw [← basePt_abv, ← basePt_abv]
    simpa [PinPoint.abv_smul] using congrArg (fun w : PinPoint => w.abv x) h
  · intro h
    apply PinPoint.ext
    ext x
    rw [PinPoint.abv_smul, inv_inv, basePt_abv, basePt_abv, h]


lemma place_eq_orbit (F : LField) (x y : PinPoint) :
    x.place F = y.place F ↔ ∃ g ∈ F.U, g • y = x := by
  constructor
  · intro h
    let b := F.base.barEquiv F.base.finite
    let a (z : PinPoint) := z.abv.comp b.symm.toRingHom.injective
    have r z u : a z (algebraMap F _ u) = (z.place F).abv u := by
      rw [PinPoint.abv_place, ← F.base_emb F.base.finite]
      rfl
    obtain ⟨σ,e⟩ := (x.place F).exists_gal_abv (a x) (a y) (r x) (h.symm ▸ r y)
    refine ⟨(F.base.galMap σ)⁻¹,F.U.inv_mem ⟨σ,rfl⟩, PinPoint.ext ?_⟩
    ext u
    rw [PinPoint.abv_smul, inv_inv]
    have := e (F.base.bar u)
    rw [← F.base.bar_galMap] at this
    change y.abv ((F.base.barEquiv F.base.finite).symm _) =
      x.abv ((F.base.barEquiv F.base.finite).symm _) at this
    simpa only [ClosureHom.barEquiv_symm_bar] using this
  · rintro ⟨g,m,rfl⟩
    exact Place.ext fun u => by rw [PinPoint.abv_place, PinPoint.abv_smul,
      LField.mem_U.mp (F.U.inv_mem m), PinPoint.abv_place]


open scoped Topology

lemma lc_place (F : LField) (x : PinPoint) :
    IsLocallyConstant fun g : AbsGal ℚ => (g • x).place F := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => ?_)
  have : ∀ᶠ h in 𝓝 g, h * g⁻¹ ∈ F.U :=
    (continuous_id.mul continuous_const).continuousAt.eventually
     (F.U.isOpen.mem_nhds (by simp))
  exact this.mono (fun h m => (place_eq_orbit F _ _).mpr ⟨_,m,by rw [← mul_smul]; simp⟩)

lemma lc_pin (p : Pin) (x : PinPoint) :
    IsLocallyConstant fun g : AbsGal ℚ => p (g • x) := by
  obtain ⟨F,h⟩ := p.eventually_through.exists
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    ((lc_place F x).eventually_eq g).mono (fun _ eq => h eq)


end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
