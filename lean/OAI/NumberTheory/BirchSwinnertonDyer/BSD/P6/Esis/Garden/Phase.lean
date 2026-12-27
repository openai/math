module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Terrace

/-!
# Determinant component of the modular curve

The component character `phase` has Galois action by cyclotomy.
It is realized by a root of unity in the coordinate ring.

We also record here density of each complex component over the rationals.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology
open BSD.Common BSD.Plate BSD.Modular GF
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Matrix GeneralLinearGroup Y

variable {D : ℕ} [Tall D] (r : ℚ →+* ℂ)

/-- The standard root raised to the component label. -/
public def phaseRoot (D : ℕ) [Tall D] : (vine D 0).space.Func :=
  (balcony D).symm (Shore.spoke D)

private lemma eval_root (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    (vine D 0).space.eval (rootPt r M z) (phaseRoot D) =
      root D (GeneralLinearGroup.det M).val := by
  rw [phaseRoot,eval_balcony _ _ hz,Shore.eval_spoke]

private lemma exists_phase (x : (vine D 0).space.pt r) :
    ∃ a : (ZMod D)ˣ, (vine D 0).space.eval x (phaseRoot D) = root D a.val := by
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt r x
  exact ⟨_,eval_root r M hz⟩

/-- Component label, the determinant of a marking. -/
public def phase (x : (vine D 0).space.pt r) : (ZMod D)ˣ :=
  (exists_phase r x).choose

private lemma phase_spec (x : (vine D 0).space.pt r) :
    (vine D 0).space.eval x (phaseRoot D) = root D (phase r x).val :=
  (exists_phase r x).choose_spec

public section

lemma eval_phaseRoot (x : (vine D 0).space.pt r) :
    (vine D 0).space.eval x (phaseRoot D) =
      Complex.exp (2*Real.pi*Complex.I / D) ^ (phase r x).val.val := by
  rw [phase_spec]
  simp [root,qp,Function.Periodic.qParam]

lemma phase_rootPt (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    phase r (rootPt r M z) = GeneralLinearGroup.det M :=
  Units.ext (root_injective D (by rw [← phase_spec,eval_root _ _ hz]))

lemma phase_locallyConstant : IsLocallyConstant (phase (D := D) r) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt r x
  rw [← map_nhds_rootPt _ _ hz,phase_rootPt _ _ hz,eventually_map]
  exact (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
    (fun w hw => phase_rootPt _ _ hw)

lemma phase_down {L} [Tall L] (d : D ∣ L) (x) :
    phase r ((down d 0).hom.app r x) = ZMod.unitsMap d (phase r x) := by
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt r x
  rw [down_rootPt _ _ _ hz,phase_rootPt _ _ hz,phase_rootPt _ _ hz,redLabel_det]

lemma phase_deck (g : Label D) (x) :
    phase r ((deck g 0).hom.app r x) = GeneralLinearGroup.det g * phase r x := by
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt r x
  rw [deck_rootPt _ _ _ hz,phase_rootPt _ _ hz,phase_rootPt _ _ hz,map_mul]

/-- Galois compatibility of the component labels. Stated also when
acting over larger fields and relating two embeddings of the rationals. -/
lemma phase_gal {k : Type} [Field k] [CharZero k]
    (i : AlgebraicClosure k →+* ℂ)
    (σ : ℂ ≃+* ℂ) (g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (h : ∀ a, σ (i a) = i (g a))
    (s : ℚ →+* ℂ) (w : σ.toRingHom.comp r = s) (x) :
    phase (D := D) s ((vine D 0).space.map σ.toRingHom w x) =
      cycMod k D g * phase r x := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) D
  have e : cycMod k D g = GF.cyc D σ :=
    (Units.ext ((cyc_unique D σ (hζ.map_of_injective i.injective) _).mpr
      (by rw [h,cycMod_spec _ hζ.pow_eq_one,map_pow]))).symm
  rw [mul_comm,e]
  refine Units.ext (root_injective D ?_)
  rw [← phase_spec,Sch.eval_map,RingHom.comp_apply,phase_spec,Units.val_mul]
  exact map_root ..

omit [Tall D] in
private lemma tag_det {M N : Label D}
    (e : GeneralLinearGroup.det M = GeneralLinearGroup.det N) :
    ∃ γ : Mob, tag γ M = N := by
  have h : GeneralLinearGroup.det (N⁻¹ * M) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  let a : Step D := ⟨_,show _ from congrArg Units.val h⟩
  obtain ⟨γ,hγ⟩ := red_surjective D a
  refine ⟨γ,?_⟩
  rw [tag,hγ, show incl D a = N⁻¹ * M from Units.ext rfl]
  simp

/-- Every complex point of corresponding phase uses this marking. -/
lemma phase_chart (M : Label D) (x) (e : phase r x = GeneralLinearGroup.det M) :
    ∃ z : ℂ, 0 < z.im ∧ rootPt r M z = x := by
  obtain ⟨N,z,hz,rfl⟩ := onto_rootPt r x
  rw [phase_rootPt _ _ hz] at e
  obtain ⟨γ,rfl⟩ := tag_det e
  exact ⟨_,mz_pos (det_pos γ) hz,rootPt_switch r γ N hz⟩

lemma phase_surjective : Function.Surjective (phase (D := D) r) := by
  intro a
  obtain ⟨M,rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) a
  exact ⟨_,phase_rootPt r M (z := Complex.I) (by simp)⟩

open scoped UpperHalfPlane

lemma joined_rootPt (M : Label D) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Joined (rootPt r M z) (rootPt r M w) := by
  have : Continuous (fun τ : ℍ => rootPt r M τ) :=
    continuous_iff_continuousAt.mpr fun τ =>
      (continuousAt_rootPt r M τ.im_pos).comp UpperHalfPlane.continuous_coe.continuousAt
  exact ⟨(PathConnectedSpace.somePath ⟨z,hz⟩ ⟨w,hw⟩).map this⟩

lemma joined_iff_phase (x y : (vine D 0).space.pt r) :
    Joined x y ↔ phase r x = phase r y := by
  constructor
  · rintro ⟨p⟩
    simpa using ((phase_locallyConstant r).comp_continuous p.continuous)
      |>.apply_eq_of_preconnectedSpace 0 1
  · obtain ⟨M,z,hz,rfl⟩ := onto_rootPt r x
    rw [phase_rootPt _ _ hz]
    intro e
    obtain ⟨w,hw,rfl⟩ := phase_chart r M y e.symm
    exact joined_rootPt r M hz hw

/-- Any nonzero rational function is nonzero on punctured neighborhoods
in every chart. Here the function is globally regular. -/
lemma avoid_rootPt {a : (vine D 0).space.Func} (ha : a ≠ 0)
    (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ w in 𝓝[≠] z, (vine D 0).space.eval (rootPt r M w) a ≠ 0 := by
  let f := Shore.mer M (balcony D a)
  rcases (Mer.meromorphic f ⟨z,hz⟩).eventually_eq_zero_or_eventually_ne_zero with h|h
  · exfalso
    apply ha
    apply (balcony D).injective
    apply Shore.mer_injective M
    rw [map_zero,map_zero]
    exact Mer.eq_of_germ ⟨z,hz⟩ (h.mono fun _ he => he.trans (Mer.zero_apply _).symm)
  · filter_upwards [h,(Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz))
      |>.filter_mono nhdsWithin_le_nhds] with w he hw
    rw [← balcony_eval _ _ hw, Shore.eval_eq]
    exact he

end
end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
