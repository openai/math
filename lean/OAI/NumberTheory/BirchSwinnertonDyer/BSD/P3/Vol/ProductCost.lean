module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi

/-!
# Costs for products in `Ban`

Cost into a sup product is at most the sum of component costs.
Equality holds for diagonal maps by independence.

For a countable family, summability of costs at any one threshold
suffices for mapping into the bounded product. For action of
a diagonal on a bounded product it is also necessary.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {I : Type} [P.Saturated]

namespace Ban

variable {A B A' B' : Ban 𝕜 P}

/-! ## Binary product -/

theorem ocost_prod_le {C : Ban 𝕜 P} (f : C ⟶ A.prod B) (t : ℝ) :
    ocost f t ≤ ocost (f ≫ fst _ _) t + ocost (f ≫ snd _ _) t := by
  rw [ocost_preimage, ocost_preimage, ocost_preimage]
  exact h_inf_le (C.ball 1) ((A.ball (Real.exp t)).preimage (f ≫ fst _ _).hom)
    ((B.ball (Real.exp t)).preimage (f ≫ snd _ _).hom)

theorem ocost_lift_le {C : Ban 𝕜 P} (a : C ⟶ A) (b : C ⟶ B) (t : ℝ) :
    ocost (lift a b) t ≤ ocost a t + ocost b t :=
  ocost_prod_le (lift a b) t

theorem ocost_prodMap (f : A ⟶ A') (g : B ⟶ B') (t : ℝ) :
    ocost (prodMap f g) t = ocost f t + ocost g t := by
  rw [ocost_preimage, ocost_preimage, ocost_preimage, ← h_prod]
  rfl

/-! ## Pi -/

variable {X Y : I → Ban 𝕜 P}

theorem ocost_joint_le [Countable I] (f : A ⟶ B) (g : ∀ i, B ⟶ X i)
    (hb : ∀ r, (⨅ i, ((X i).ball r).preimage (g i).hom) ≤ B.ball r)
    (t : ℝ) :
    ocost f t ≤ ∑' i, ocost (f ≫ g i) t := by
  rw [ocost_eq]
  refine (h_anti_right _ (hb _)).trans ((h_iInf_le ..).trans ?_)
  refine le_of_eq (tsum_congr fun i => ?_)
  rw [ocost_preimage, h_image]
  rfl

omit [P.Saturated] in
theorem pi_ball_eq [Finite I] (X : I → Ban 𝕜 P) (r : ℝ) :
    (pi X).ball r = Part.pi (fun i => (X i).ball r) := by
  ext U x
  rw [pi_ball, Part.pi_apply]

section Finite
variable [Fintype I]

theorem ocost_pi_le (f : A ⟶ pi X) (t : ℝ) :
    ocost f t ≤ ∑ i, ocost (f ≫ π X i) t := by
  simpa only [tsum_fintype] using ocost_joint_le f (π X) (fun r => (pi_ball_eq X r).ge) t

theorem ocost_liftPi_le (f : ∀ i, A ⟶ X i) (t : ℝ) :
    ocost (liftPi f) t ≤ ∑ i, ocost (f i) t :=
  ocost_pi_le (liftPi f) t

theorem ocost_mapPi (f : ∀ i, X i ⟶ Y i) (t : ℝ) :
    ocost (mapPi f) t = ∑ i, ocost (f i) t := by
  have e : ((pi Y).ball (Real.exp t)).preimage (mapPi f).hom =
      Part.pi (fun i => ((Y i).ball (Real.exp t)).preimage (f i).hom) := by
    ext U x
    rw [Part.pi_apply]
    rfl
  simp only [ocost_preimage]
  rw [e, pi_ball_eq, h_pi_finite]

end Finite

/-! ## Bounded product -/

omit [P.Saturated] in
theorem bpi_ball_eq (X : I → Ban 𝕜 P) (r : ℝ) :
    (bpi X).ball r = ⨅ i, ((X i).ball r).preimage (bπ X i).hom := by
  ext U x
  rw [Part.iInf_apply]
  rfl

omit [P.Saturated] in
theorem image_bpi_ball (X : I → Ban 𝕜 P) (r : ℝ) :
    ((bpi X).ball r).image (Bounded.incl (bballs X)) = Part.pi (fun i => (X i).ball r) := by
  ext U x
  rw [Part.image_apply_of_mono, Part.pi_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    exact ⟨Bounded.sectionMk _ x (Bounded.mem_part (bballs X) hx), hx, rfl⟩

variable [Countable I]

theorem ocost_bpi_le (f : A ⟶ bpi X) (t : ℝ) :
    ocost f t ≤ ∑' i, ocost (f ≫ bπ X i) t :=
  ocost_joint_le f (bπ X) (fun r => (bpi_ball_eq X r).ge) t

theorem ocost_bliftPi_le (f : ∀ i, A ⟶ X i) (h : CanLiftPi f) (t : ℝ) :
    ocost (bliftPi f h) t ≤ ∑' i, ocost (f i) t :=
  ocost_bpi_le (bliftPi f h) t

theorem ocost_diagonal (f : ∀ i, X i ⟶ Y i) (F : bpi X ⟶ bpi Y)
    (hf : ∀ i, F ≫ bπ Y i = bπ X i ≫ f i) (t : ℝ) :
    ocost F t = ∑' i, ocost (f i) t := by
  let D := fun i => ((Y i).ball (Real.exp t)).preimage (f i).hom
  have e : ((bpi Y).ball (Real.exp t)).preimage F.hom =
      (Part.pi D).preimage (Bounded.incl (bballs X)) := by
    ext U x
    simp only [Part.preimage_apply, bpi_ball, Part.pi_apply, D]
    apply forall_congr'
    intro i
    exact iff_of_eq (congrArg ((Y i).ball (Real.exp t)).has
      (congr_apply (congrArg Hom.hom (hf i)) x))
  simp only [ocost_preimage]
  rw [e, ← h_image, image_bpi_ball, h_pi]

theorem ocost_diagonal_le (f : ∀ i, X i ⟶ Y i) (F : bpi X ⟶ bpi Y)
    (hf : ∀ i, F ≫ bπ Y i = bπ X i ≫ f i) (t : ℝ) :
    ocost F t ≤ ∑' i, ocost (f i) t :=
  (ocost_diagonal f F hf t).le

theorem ocost_bmapPi (f : ∀ i, X i ⟶ Y i) (h : CanMapPi f) (t : ℝ) :
    ocost (bmapPi f h) t = ∑' i, ocost (f i) t :=
  ocost_diagonal f _ (fun _ => rfl) t

end Ban

theorem tendsto_tsum_zero {J T : Type*} {l : Filter T} {f : J → T → ℝ≥0∞}
    (hf : ∀ i, Tendsto (f i) l (𝓝 0)) {g : J → ℝ≥0∞} (hg : ∑' i, g i ≠ ⊤)
    (h : ∀ᶠ t in l, ∀ i, f i t ≤ g i) :
    Tendsto (fun t => ∑' i, f i t) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hg).eventually
    (gt_mem_nhds hε)).exists
  let c := ∑' i : {i // i ∉ s}, g i
  have ht : Tendsto (fun t => (∑ i ∈ s, f i t) + c) l (𝓝 c) := by
    simpa using (tendsto_finsetSum s fun i _ => hf i).add_const c
  filter_upwards [h, ht.eventually (gt_mem_nhds hs)] with t hfg ht
  rw [← ENNReal.sum_add_tsum_compl s]
  exact le_trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => hfg _)) ht.le

namespace Ban

variable {A : Ban 𝕜 P} {X Y : I → Ban 𝕜 P}

theorem tendsto_tsum_ocost_zero (f : ∀ i, X i ⟶ Y i)
    {t : ℝ} (h : ∑' i, ocost (f i) t ≠ ⊤) :
    Tendsto (fun s => ∑' i, ocost (f i) s) atTop (𝓝 0) :=
  tendsto_tsum_zero (fun i => ocost_tendsto (f i)) h
    ((eventually_ge_atTop t).mono fun _ h i => ocost_mono (f i) h)

omit [P.Saturated] in
/-- To map into bounded products it suffices that the cost of
jointly imposing the component bounds tends to zero at every
input scale. -/
theorem canLiftPi_of_tendsto (f : ∀ i, A ⟶ X i)
    (ht : ∀ r > 0, Tendsto (fun s =>
      h (A.ball r) (⨅ i, ((X i).ball (Real.exp s*r)).preimage (f i).hom))
        atTop (𝓝 0)) :
    CanLiftPi f := by
  let F := piLift fun i => (f i).hom
  let D := (Bounded.part (bballs X)).preimage F
  have hb (r : ℝ) (hr : 0 < r) : A.ball r ≤ D := by
    rw [← h_eq_zero, ← nonpos_iff_eq_zero]
    refine ge_of_tendsto' (ht r hr) fun s => h_anti_right _ ?_
    intro U x hx
    simp only [Part.iInf_apply, Part.preimage_apply] at hx
    exact Bounded.mem_part (bballs X) hx
  intro U x
  have hd : D x := D.of_loc ((A.gauge.loc x).mono (by
    rintro V a ⟨r, hr, hx⟩; exact hb r hr hx))
  refine ((Bounded.part_apply (bballs X) (F x)).mp hd).mono ?_
  rintro V a ⟨r, _, h⟩
  exact ⟨r, fun i => by rw [← (f i).hom.natural]; exact h i⟩

variable [Countable I]

theorem canLiftPi_of_finite (f : ∀ i, A ⟶ X i)
    {t : ℝ} (h : ∑' i, ocost (f i) t ≠ ⊤) : CanLiftPi f := by
  apply canLiftPi_of_tendsto
  intro r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tsum_ocost_zero f h) (fun _ => bot_le) ?_
  intro s
  exact (h_iInf_le ..).trans (ENNReal.tsum_le_tsum fun i =>
    (ocost_scaled_preimage (f i) s hr).ge)

theorem canMapPi_iff (f : ∀ i, X i ⟶ Y i) :
    CanMapPi f ↔ ∃ t, ∑' i, ocost (f i) t ≠ ⊤ := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := ((ocost_tendsto (bmapPi f h)).eventually
      (gt_mem_nhds ENNReal.zero_lt_top)).exists
    rw [ocost_bmapPi] at ht
    exact ⟨t, ht.ne⟩
  · rintro ⟨t, h⟩
    exact canLiftPi_of_finite _ (t := t) (by simpa using h)

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
