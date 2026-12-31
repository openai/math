module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanHopf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spherical integration by rendering

Area, probability and hemisphere measures on zoom spheres are chosen to
agree with the real measures on integrable representatives. Here we prove
existence, and transfer of results for fields using continuous and smooth
representatives.

## Rendering
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KmanCalc

set_option autoImplicit false

noncomputable section

section

open Ultra ZoomCalc MeasureTheory
open scoped ContDiff Matrix

variable [Zoom] {n : ℕ}

section

variable (S : Type) [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]

abbrev auxNorm : NormedAddCommGroup S :=
  let e := (Module.finBasis ℝ S).equivFun
  .induced S _ e e.injective

abbrev auxSpace : letI := auxNorm S; NormedSpace ℝ S :=
  NormedSpace.induced ℝ S _ (Module.finBasis ℝ S).equivFun

end

variable {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]

/-- Reducing symbolic results to the case with normed representatives. -/
public lemma viaNorm (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {S : Type} [Reps B S] {P : Prop}
    (h : ∀ [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
      [FiniteDimensional ℝ S], P) :
    ∀ [AddCommGroup S] [Module ℝ S] [RepsCart B S], P := by
  intro _ _ _
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  let := auxNorm S
  let := auxSpace S
  exact h

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]

section
variable [GenericTheory] [FilterTheory]

lemma spec (s : Set (KSph n)) (m : Measure (sph n)) [IsFiniteMeasure m] (t : Set (sph n))
    (hs : CompactZ s) (hae : ∀ᵐ x ∂m, x ∈ t)
    (ht : ∀ x : Hy (sph n), Ev (x ∈ t) → KSph.of x ∈ s) :
    (KSph.measure s m).Finite ∧ modelsMeasure (KSph.measure s m) (fun [_] => m) := by
  obtain ⟨hd, hf⟩ := FilterTheory.tiny_spec (t := 1) zero_lt_one
    (.of_forall (stepR_pos 1)) ⟨.rfl, .rfl⟩
  have hb := isCompact_univ.totallyBounded.subset (Set.subset_univ t)
  apply MeasureZ.choose_spec (P := KSph.MeasureSpec m)
  obtain ⟨μ, hμ, hfin, hm⟩ := exists_modelsMeasure hs
    (m := fun [_] => m) (.of_forall fun [_] => inferInstance)
    (.const _) (.of_forall hb) (.of_forall hae) hd (by
      intro x y hx _ h
      refine ⟨KSph.of x, ht x hx, KSph.reads_of x, fun i => ?_⟩
      refine (KSph.reads_val_of x i).of_flat (hf.of_bound (.of_abs_le ?_))
      filter_upwards [h] with _ h
      rw [abs_sub_comm]
      exact ((dist_le_pi_dist x.1 y.1 i).trans h.le).trans (le_abs_self _))
  exact ⟨μ, hμ, hfin, @hm⟩

lemma areaSpec (n : ℕ) :
    (kArea n).Finite ∧ modelsMeasure (kArea n) (fun [_] => sph.area n) :=
  spec _ _ Set.univ (compactZ_ksph n) (.of_forall fun _ => Set.mem_univ _) fun _ _ => Set.mem_univ _

lemma probSpec (n : ℕ) :
    (kProb n).Finite ∧ modelsMeasure (kProb n) (fun [_] => sph.prob n) :=
  spec _ _ Set.univ (compactZ_ksph n) (.of_forall fun _ => Set.mem_univ _) fun _ _ => Set.mem_univ _

end

@[expose] public def fold (q : KS3) : KS3 :=
  ⟨packQ (imQ q.1) |reQ q.1|, by rw [dot_packQ, abs_mul_abs_self, ← dot_packQ,
    packQ_imQ_reQ, q.2]⟩

def foldReal (x : S3) : S3 :=
  ⟨packQ (imQ x.1) |reQ x.1|, by rw [dot_packQ, abs_mul_abs_self, ← dot_packQ,
    packQ_imQ_reQ, x.2]⟩

public lemma fold_mem (q : KS3) : fold q ∈ KS3.half := abs_nonneg _

public lemma fold_eq {q} (hq : q ∈ KS3.half) : fold q = q := by
  apply Subtype.ext
  change packQ (imQ q.1) |reQ q.1| = _
  rw [abs_of_nonneg (show 0 ≤ reQ q.1 from hq), packQ_imQ_reQ]

omit [Zoom] in
lemma foldReal_eq {x} (hx : 0 ≤ S3.z x) : foldReal x = x := by
  apply Subtype.ext
  change packQ (imQ x.1) |reQ x.1| = _
  rw [abs_of_nonneg (show 0 ≤ reQ x.1 from hx), packQ_imQ_reQ]

lemma fold_reads {q} {x : Hy S3} (hx : Reads q x) : Reads (fold q) (foldReal x) :=
  hx.ksph_val.imQ.packQ hx.ksph_val.reQ.abs

public lemma fold_lifts : Lifts fold := ⟨_, fun _ _ _ hx => fold_reads hx⟩

lemma fold_reads_of {q} (hq : q ∈ KS3.half) {x : Hy S3} (hx : Reads q x) :
    Reads q (foldReal x) :=
  fold_eq hq ▸ fold_reads hx

abbrev Hemi := {x | 0 ≤ S3.z x}
local notation "halfArea" => (area3.restrict Hemi)

omit [Zoom] in
lemma measHemi : MeasurableSet Hemi :=
  measurableSet_le measurable_const (S3.cm_z (k := 1)).continuous.measurable

section
variable [GenericTheory] [FilterTheory]

lemma halfSpec : kHalf3.Finite ∧ modelsMeasure kHalf3 (fun [_] => halfArea) := by
  have hm (x : Hy S3) (hx : Ev (x ∈ Hemi)) : KSph.of x ∈ KS3.half :=
    (KSph.reads_of x).ks3_z.nonneg hx
  refine spec _ _ Hemi ?_ (ae_restrict_mem measHemi) hm
  exact ⟨Hemi, fun {x} hx => ⟨_, hm x hx, KSph.reads_of x⟩,
    fun {q} hq => ⟨foldReal (rep q), .of_forall (fun [_] => abs_nonneg (reQ (rep q).1)),
      fold_reads_of hq (.rep q)⟩⟩

lemma half_reads {f : KS3 → B} {g : Hy (S3 → S)}
    (hm : ∀ q (x : Hy S3), Reads q x → Ev (0 ≤ S3.z x) → Reads (f q) (g x))
    (hi : Ev (IntegrableOn g Hemi area3)) :
    Reads (integralZ kHalf3 f) (∫ x in Hemi, g x ∂area3) := by
  have hm' : ModelsOn f (g ∘ foldReal) KS3.half :=
    fun q hq _ hx => hm q _ (fold_reads_of hq hx) (.of_forall (abs_nonneg _))
  have he [UIdx] : g ∘ foldReal =ᵐ[halfArea] g :=
    (ae_restrict_mem measHemi).mono fun x hx => congrArg g (foldReal_eq hx)
  exact (halfSpec.2.reads hm' (hi.mono fun i => i.congr he.symm)).congr
    (.of_forall (integral_congr_ae he))

end

lemma cont_model [FilterTheory] {f : KSph n → B} {s} (h : LiftsOn f s) :
    ∃ g : Hy (sph n → S), ModelsOn f g s ∧ Ev (Continuous g) := by
  have he : LiftsOn (f ∘ KSph.toSph) (Subtype.val '' s) := by
    obtain ⟨g, hg⟩ := h
    refine ⟨g ∘ sph.toSph, ?_⟩
    rintro _ ⟨q, hq, rfl⟩ x hx
    exact hg (by rwa [KSph.toSph_val_self]) (hx.toSph (KSph.exactPrice_val _).ne_zero)
  obtain ⟨g, hg, hc⟩ := he.exists_continuous
  refine ⟨g ∘ sph.incl, ?_, hc.mono fun hi => hi.1.comp continuous_subtype_val⟩
  intro q hq x hx
  have hr := hg ⟨_, hq, rfl⟩ hx.ksph_val
  rwa [Function.comp_apply, KSph.toSph_val_self] at hr

lemma prob_eq [FilterTheory] [GenericTheory] {f : KSph n → B} (h : Lifts f) :
    integralZ (kProb n) f = (kArea n).mass⁻¹ • integralZ (kArea n) f := by
  have hm := (areaSpec n).2
  have h1 : ModelsOn (fun _ : KSph n => (1 : K)) (fun _ => (1 : ℝ)) Set.univ :=
    fun _ _ _ _ => .one
  have he : (kArea n).mass = K.real ((sph.area n).real Set.univ) :=
    (hm h1 (.of_forall (integrable_const _))).eq (.real _) (.of_forall (by simp))
  rw [he, ← map_inv₀]
  obtain ⟨g, hg, hc⟩ := cont_model h
  refine ((probSpec n).2.reads hg (hc.mono fun c => c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).eq
    ((Reads.real _).smul (hm.reads hg (hc.mono fun c => c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))) (.of_forall ?_)
  intro
  rw [sph.prob, integral_smul_measure, ENNReal.toReal_inv]
  rfl

-- Wrap a proof for arbitrary normed representatives to fill an API field.

local macro "normed " t:term : term =>
  `(fun [_] {B} _ _ _ _ _ {_} _ => viaNorm B $t)

omit [Zoom] in
public lemma render [FilterTheory] [GenericTheory] : KAreaRender where
  finite_kArea n := (areaSpec n).1
  finite_kProb n := (probSpec n).1
  finite_kHalf3 := halfSpec.1
  reads_kArea := (areaSpec _).2.reads
  reads_kProb := (probSpec _).2.reads
  reads_kHalf3 := half_reads
  continuous_model_ksph := cont_model
  kProb_integral := normed prob_eq

section
variable [KAreaRender]

public lemma areaRead {f : KSph n → B} {g : Hy (sph n → S)}
    (hm : ModelsOn f g Set.univ) (hc : Ev (Continuous g)) :
    Reads (integralZ (kArea n) f) (∫ x, g x ∂sph.area n) :=
  reads_kArea hm (hc.mono fun c => c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

public lemma halfRead {f : KS3 → B} {g : Hy (S3 → S)}
    (hm : ModelsOn f g KS3.half) (hc : Ev (Continuous g)) :
    Reads (integralZ kHalf3 f) (∫ x in {x | 0 ≤ S3.z x}, g x ∂area3) :=
  reads_kHalf3 (fun _ _ hx h => hm (hx.ks3_z.nonneg h) hx)
    (hc.mono fun c => c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end

/-! ### Brackets, integration by parts -/

section

variable {d m : ℕ}
section
variable {X : Type} {M : Mfd d} [Arcs X] [Reps X M] [KClose X]
  (F : FrameBridge X M m) [F.Law] {f : X → B} {s : Set X}

lemma words (hf : SmoothZ f s) :
    ∃ g : Hy (M → S), (∀ is, ModelsOn (F.kDs is f) (frDs M F.fr is g) s) ∧ Ev (Cm M 2 g) := by
  obtain ⟨r, h⟩ := hf
  obtain ⟨g, hm, ht, hc⟩ := F.exists_model h
  exact ⟨g, (fun is _ hx _ hu => ht.reads hm (kBall_subset_kThick hx) hu is),
    .of_forall (fun [_] => hc.of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := 2))))⟩

lemma bracket (i j : Fin m) (c : Fin m → ℝ)
    (hb : ∀ (g : M → S) y, CmAt M 2 g y →
      frD M F.fr i (frD M F.fr j g) y - frD M F.fr j (frD M F.fr i g) y =
        ∑ k, c k • frD M F.fr k g y)
    {x} (hf : SmoothZ f s) (hx : x ∈ s) :
    F.kD i (F.kD j f) x - F.kD j (F.kD i f) x = ∑ k, K.real (c k) • F.kD k f x := by
  obtain ⟨g, hm, hc⟩ := words F hf
  have h is := hm is hx (.rep x)
  have hr : Reads (∑ k, K.real (c k) • F.kD k f x)
      (∑ k, c k • frD M F.fr k g (rep x)) := Reads.sum fun k _ => (Reads.real _).smul (h [k])
  exact ((h [i, j]).sub (h [j, i])).eq hr (hc.mono fun hi => hb g _ (hi _))
end

variable [KAreaRender]

lemma area_ibp (F : FrameBridge (KSph n) (sph n) m) [F.Law] (i : Fin m)
    (hibp : ∀ g : sph n → S, Cm (sph n) 1 g → (∫ x, frD (sph n) F.fr i g x ∂sph.area n) = 0)
    {f : KSph n → B} (hf : SmoothZ f Set.univ) :
    integralZ (kArea n) (F.kD i f) = 0 := by
  obtain ⟨g, hm, hc⟩ := words F hf
  have hd : Ev (Cm (sph n) 1 g) := hc.mono fun hi => hi.of_le (by decide)
  exact (areaRead (hm [i]) (hd.mono fun hi =>
    continuous_iff_continuousAt.mpr fun x => (hi x).continuousAt_frD F.frame i)).eq .zero
    (hd.mono fun hi => hibp g hi)

lemma half_ibp [KFrameTransfer] (i) {f : KS3 → B} (hf : SmoothZ f KS3.half) :
    integralZ kHalf3 (kQderiv i f) = ∫ᶻ u, u.1 i • f (KS3.equator u) ∂kArea2 := by
  obtain ⟨g, hm, hc⟩ := words qBridge hf
  have hd : Ev (Cm S3 1 g) := hc.mono fun hi => hi.of_le (by decide)
  have hr : ModelsOn (fun u : KS2 => u.1 i • f (KS3.equator u))
      (fun x => x.1 i • g (S3.equator x)) Set.univ :=
    fun _ _ _ hx => (hx.ksph_val.apply i).smul (hm [] (show 0 ≤ (0 : K) from le_rfl) hx.equator)
  refine (halfRead (hm [i]) (hd.mono fun hi =>
    continuous_iff_continuousAt.mpr fun x => (hi x).continuousAt_frD S3.isDFrame i)).eq
    (areaRead hr ?_) (hd.mono fun hi => integral_Qderiv_half (fun x _ => hi x) i)
  exact hd.mono fun hi => ((continuous_apply i).comp continuous_subtype_val).smul
    (hi.continuous.comp (S3.cd_equator (k := 0)).continuous)

end

omit [Zoom] in
public lemma ibp [KAreaRender] [KFrameTransfer] : KFrameIBP where
  kQderiv_comm := normed (fun i j =>
    bracket qBridge i j _ (fun _ _ h => Qderiv_bracket h i j))
  kRderiv_comm := normed (fun i j =>
    bracket rBridge i j _ (fun _ _ h => Rderiv_bracket h i j))
  kEderiv_comm := normed (fun i j =>
    bracket eBridge i j _ (fun _ _ h => Ederiv_bracket h i j))
  kArea3_kQderiv := normed (fun i =>
    area_ibp qBridge i (fun _ h => integral_Qderiv_eq_zero h i))
  kArea2_kRderiv := normed (fun i =>
    area_ibp rBridge i (fun _ h => integral_Rderiv_eq_zero h i))
  kHalf3_kQderiv := normed (fun i => half_ibp i)

/-! ### Area symmetries -/

omit [Zoom] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
  [RepsCart B S] in
lemma mp_cont {m r : Measure (sph n)} [IsFiniteMeasure r] {v : sph n → sph n} {g : sph n → S}
    (h : MeasurePreserving v m r) (hc : Continuous g) :
    Integrable (g ∘ v) m ∧ (∫ x, g (v x) ∂m) = ∫ x, g x ∂r := by
  have hi : Integrable g r := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨(h.integrable_comp hi.1).mpr hi, ?_⟩
  have he := integral_map (f := g) h.measurable.aemeasurable (by rw [h.map_eq]; exact hi.1)
  rwa [h.map_eq, eq_comm] at he

section
variable [KAreaRender]

lemma area_mp {f : KSph n → B} {v : KSph n → KSph n} {w : Hy (sph n → sph n)}
    (hf : Lifts f) (hm : ModelsOn v w Set.univ)
    (hp : Ev (MeasurePreserving w (sph.area n) (sph.area n))) :
    (∫ᶻ q, f (v q) ∂kArea n) = integralZ (kArea n) f := by
  obtain ⟨g, hg, hc⟩ := continuous_model_ksph hf
  have he := (hp.and hc).mono fun hi => mp_cont hi.1 hi.2
  exact (reads_kArea (g := g ∘ w) (fun _ hq _ hx => hg (Set.mem_univ _) (hm hq hx)) he.left).eq
    (areaRead hg hc) he.right

lemma half_mp {f : KS3 → B} {v : KS3 → KS3} {w : Hy (S3 → S3)}
    (hf : LiftsOn f KS3.half) (hm : ModelsOn v w Set.univ)
    (hp : Ev (MeasurePreserving w halfArea halfArea)) (hv : ∀ q, KS3.z (v q) = KS3.z q) :
    (∫ᶻ q, f (v q) ∂kHalf3) = integralZ kHalf3 f := by
  obtain ⟨g, hg, hc⟩ := continuous_model_ksph hf
  have he := (hp.and hc).mono fun hi => mp_cont hi.1 hi.2
  refine (reads_kHalf3 ?_ he.left).eq (halfRead hg hc) he.right
  exact fun _ _ hx h => hg (show 0 ≤ _ by rw [hv]; exact hx.ks3_z.nonneg h)
    (hm (Set.mem_univ _) hx)

lemma split {f : KS3 → B} {v : KS3 → KS3} {w : S3 → S3}
    (hf : Lifts f) (hm : ModelsOn v (fun [_] => w) Set.univ)
    (hp : MeasurePreserving w halfArea (area3.restrict {x | S3.z x ≤ 0})) :
    integralZ kArea3 f = integralZ kHalf3 f + ∫ᶻ q, f (v q) ∂kHalf3 := by
  obtain ⟨g, hg, hc⟩ := continuous_model_ksph hf
  have he := hc.mono fun hi => mp_cont hp hi
  have hv : Reads (∫ᶻ q, f (v q) ∂kHalf3) (∫ x, g (w x) ∂halfArea) :=
    reads_kHalf3 (g := g ∘ w) (fun _ _ hx _ =>
      hg (Set.mem_univ _) (hm (Set.mem_univ _) hx)) he.left
  refine (areaRead hg hc).eq ((halfRead (fun _ _ => hg (Set.mem_univ _)) hc).add hv) ?_
  filter_upwards [hc, he.right] with i hc he
  have hi : Integrable g area3 := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [he]
  exact (congrArg (fun m => ∫ x, g x ∂m) S3.area_split).trans
    (integral_add_measure hi.restrict hi.restrict)

end

section

open Matrix

variable (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
  (v : KSph n → KSph n) (hv : ∀ q, (v q).1 = M *ᵥ q.1)
include hv

lemma orth : Mᵀ * M = 1 := by
  have norm (x) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x := by
    rw [← KSph.krad_smul_toSph x, mulVec_smul, ← hv]
    simp only [dotProduct_smul, smul_dotProduct, (v (KSph.toSph x)).2, (KSph.toSph x).2]
  have pin (x y) : (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
    have e := norm (x+y)
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_add,
        add_dotProduct, add_dotProduct, norm, norm, dotProduct_comm (M *ᵥ y) (M *ᵥ x),
        dotProduct_comm y x] at e
    linarith only [e]
  ext i j
  rw [Matrix.one_apply]
  have e := pin (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one, single_dotProduct, one_mul, Pi.single_apply] at e
  exact e

omit hv in
def rawM : Hy (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  Matrix.of fun i j => reprK (M i j)

omit hv in
lemma repr_delta (i j : Fin (n+1)) :
    Ev (reprK (if i=j then 1 else 0) = if i=j then 1 else 0) := by
  by_cases h : i = j
  · simp only [ite_eq_left h]; exact reprK_one
  · simp only [ite_eq_right h]; exact reprK_zero

lemma raw_orth : Ev ((rawM M)ᵀ * rawM M = 1) := by
  suffices Ev (∀ i j, ((rawM M)ᵀ * rawM M) i j = if i=j then 1 else 0) from
    this.mono fun h => Matrix.ext fun i j => (h i j).trans (Matrix.one_apply ..).symm
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  have hs := reprK_sum Finset.univ (fun k => M k i * M k j)
  have e : ∑ k, M k i * M k j = if i=j then 1 else 0 := by
    change (Mᵀ * M) i j = _
    rw [orth M v hv, Matrix.one_apply]
  rw [e] at hs
  have hp : Ev (∀ k, reprK (M k i * M k j) = reprK (M k i) * reprK (M k j)) :=
    Filter.eventually_all.mpr fun k => reprK_mul _ _
  filter_upwards [hs, hp, repr_delta i j] with _ hs hp hd
  simp_rw [hp] at hs
  exact hs.symm.trans hd

omit hv in
def rawV : Hy (sph n → sph n) := fun x => sph.toSph (rawM M *ᵥ x.1)

lemma raw_prop :
    Ev ((∀ x, (rawV M x).1 = rawM M *ᵥ x.1) ∧
      MeasurePreserving (rawV M) (sph.area n) (sph.area n)) := by
  filter_upwards [raw_orth M v hv] with _ h
  have hn (x) : (rawM M *ᵥ x) ⬝ᵥ (rawM M *ᵥ x) = x ⬝ᵥ x := by
    conv_lhs => lhs; rw [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  have he (x) : (rawV M x).1 = rawM M *ᵥ x.1 :=
    congrArg Subtype.val (sph.toSph_incl ⟨_, (hn x.1).trans x.2⟩)
  refine ⟨he, sph.mp_orthogonal (rawM M).mulVecLin (fun x => ?_) he⟩
  exact (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp (by rw [rad_sq, rad_sq]; exact hn x)

lemma matrixModel : ModelsOn v (rawV M) Set.univ := by
  intro q _ x hx
  change Reads (v q).1 (rawV M x).1
  rw [hv]
  exact (show Reads (M *ᵥ q.1) (rawM M *ᵥ x.1) from fun i =>
    (show Reads (M i) (rawM M i) from fun _ => reads_reprK _).kdot hx.ksph_val).congr
    ((raw_prop M v hv).mono fun h => (h.1 x).symm)

end

section
variable [KAreaRender]
open Matrix

lemma matrixFull (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (v : KSph n → KSph n)
    {f : KSph n → B} (hf : Lifts f) (hv : ∀ q, (v q).1 = M *ᵥ q.1) :
    (∫ᶻ q, f (v q) ∂kArea n) = integralZ (kArea n) f :=
  area_mp hf (matrixModel M v hv) (raw_prop M v hv).right

lemma matrixHalf (M : Matrix (Fin 4) (Fin 4) K) (v : KS3 → KS3)
    {f : KS3 → B} (hf : LiftsOn f KS3.half) (hv : ∀ q, (v q).1 = M *ᵥ q.1)
    (hz : ∀ q, KS3.z (v q) = KS3.z q) :
    (∫ᶻ q, f (v q) ∂kHalf3) = integralZ kHalf3 f := by
  refine half_mp hf (matrixModel M v hv) ?_ hz
  have he : Ev (∀ j, rawM M 3 j = if 3=j then 1 else 0) := by
    refine Filter.eventually_all.mpr fun j => ?_
    have h := hz ⟨Pi.single j 1, by rw [single_dotProduct, Pi.single_eq_same, one_mul]⟩
    change (v _).1 3 = (Pi.single j 1 : Fin 4 → K) 3 at h
    rw [hv, mulVec_single_one, Pi.single_apply] at h
    change Ev (reprK (M 3 j) = _)
    rw [show M 3 j = _ from h]
    exact repr_delta _ _
  filter_upwards [raw_prop M v hv, he] with _ h he

  have hpre : rawV M ⁻¹' Hemi = Hemi := by
    ext x
    change 0 ≤ (rawV M x).1 3 ↔ 0 ≤ x.1 3
    rw [h.1]
    simp [Matrix.mulVec, dotProduct, he]
  simpa only [hpre] using h.2.restrict_preimage measHemi

lemma mul_left {f : KS3 → B} (p : KS3) (hf : Lifts f) :
    (∫ᶻ q, f (p * q) ∂kArea3) = integralZ kArea3 f :=
  area_mp (w := (rep p * ·)) hf (fun _ _ _ hx => (Reads.rep p).mul hx)
    (.of_forall (S3.area_mp_mul_left _))

lemma mul_right {f : KS3 → B} (p : KS3) (hf : Lifts f) :
    (∫ᶻ q, f (q * p) ∂kArea3) = integralZ kArea3 f :=
  area_mp (w := (· * rep p)) hf (fun _ _ _ hx => hx.mul (.rep p))
    (.of_forall (S3.area_mp_mul_right _))

lemma invFull {f : KS3 → B} (hf : Lifts f) :
    (∫ᶻ q, f q⁻¹ ∂kArea3) = integralZ kArea3 f :=
  area_mp (w := fun x => x⁻¹) hf (fun _ _ _ hx => hx.ks3_inv)
    (.of_forall S3.area_mp_inv)

lemma invHalf {f : KS3 → B} (hf : LiftsOn f KS3.half) :
    (∫ᶻ q, f q⁻¹ ∂kHalf3) = integralZ kHalf3 f :=
  half_mp (w := fun x => x⁻¹) hf (fun _ _ _ hx => hx.ks3_inv)
    (.of_forall S3.half_mp_inv) (fun _ => rfl)

lemma negFull {f : KSph n → B} (hf : Lifts f) :
    (∫ᶻ q, f (-q) ∂kArea n) = integralZ (kArea n) f :=
  matrixFull (-1) _ hf fun q => by rw [neg_mulVec, one_mulVec]; rfl

end

omit [Zoom] in
public lemma sym [KAreaRender] : KAreaSym where
  kArea_comp_matrix := normed fun M v => matrixFull M v
  kArea3_mul_left := normed mul_left
  kArea3_mul_right := normed mul_right
  kArea3_inv := normed invFull
  kArea3_split := normed fun hf =>
    split hf (fun _ _ _ hx => hx.ks3_mirror) S3.half_mp_mirror
  kArea3_split_neg := normed fun hf =>
    split hf (fun _ _ _ hx => hx.ksph_neg) S3.half_mp_neg
  kHalf3_inv := normed invHalf
  kHalf3_comp_matrix := normed fun M v => matrixHalf M v
  kArea_neg := normed negFull

/-! ## Annulus -/

open Set

variable [RenderIntegrationTheory]

/-- Read interval integral; agreement of integrands only needed on raw interval. -/
public lemma readInt {f : K → B} {g : Hy (ℝ → S)} {a b} {u v : Hy ℝ}
    (ha : Reads a u) (hb : Reads b v) (hle : Ev (u ≤ v))
    (hc : Ev (ContinuousOn g (Icc u v)))
    (h : ∀ r (t : Hy ℝ), Reads r t → Ev (t ∈ Icc u v) → Reads (f r) (g t)) :
    Reads (∫ᶻ r in a..b, f r) (∫ t in u..v, g t) := by
  let G : Hy (ℝ → S) := fun t => g (max u (min v t))
  have hm : ModelsOn f G (boxZ a b).set := by
    rw [boxZ_set_k, uIcc_of_le (ha.le hb hle)]
    intro r hr t ht
    have hx := ha.max (hb.min ht)
    rw [min_eq_right hr.2, max_eq_right hr.1] at hx
    exact h _ _ hx (hle.mono fun hi => ⟨le_max_left .., max_le hi (min_le_left ..)⟩)
  have he : Ev (EqOn G g (uIcc u v)) := by
    filter_upwards [hle] with i hi
    rw [uIcc_of_le hi]
    exact fun t ht => congrArg g (by rw [min_eq_right ht.2, max_eq_right ht.1])
  refine (reads_boxZ_k ha hb hm ?_).congr (he.mono fun h => intervalIntegral.integral_congr h)
  filter_upwards [hle, hc, he] with i hi c e
  rw [← uIcc_of_le hi] at c
  exact (c.congr e).intervalIntegrable

omit [Zoom] [RenderIntegrationTheory] in
lemma ann_mem {a b r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc a b) (x : sph n) :
    rad (r • x.1) ∈ Icc a b := by
  rwa [rad_smul, show rad x.1 = 1 from sph.rad_incl x, mul_one, abs_of_nonneg (ha.trans hr.1)]

variable [KAreaRender]

lemma readAnn {f : (Fin (n+1) → K) → B} {g : Hy (V (n+1) → S)}
    {a b : K} {u v : Hy ℝ} (ha : Reads a u) (hb : Reads b v) (hle : Ev (0 ≤ u ∧ u ≤ v))
    (hc : Ev (ContinuousOn g (rad ⁻¹' Icc u v)))
    (h : ∀ x (y : Hy (V (n+1))), Reads x y → Ev (rad y ∈ Icc u v) → Reads (f x) (g y)) :
    Reads (∫ᶻ r in a..b, r ^ n • ∫ᶻ q, f (r • q.1) ∂kArea n)
      (∫ y in rad ⁻¹' Icc u v, g y) := by
  let G : Hy (ℝ → sph n → S) := fun t x => g (t • x.1)
  have hd : Ev (ContinuousOn (Function.uncurry G) (Icc u v ×ˢ univ)) := by
    filter_upwards [hc, hle.left] with i c p
    exact c.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun _ hx => ann_mem p hx.1 _
  refine (readInt (g := fun t => t ^ n • ∫ x, G t x ∂sph.area n) ha hb hle.right ?_ ?_).congr ?_
  · exact hd.mono fun c => (continuousOn_id.pow _).smul
      (continuousOn_integral_of_compact_support isCompact_univ c fun _ _ _ hx => (hx trivial).elim)
  · intro r t ht het
    refine (ht.pow _).smul (areaRead (fun _ _ x hx => h _ _ (ht.smul hx.ksph_val)
      ((hle.left.and het).mono fun hi => ann_mem hi.1 hi.2 x)) ?_)
    filter_upwards [hd, het] with i c h
    exact c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨h, trivial⟩
  · exact (hle.and hc).mono fun hi => (sph.annulus_integral hi.1.1 hi.1.2
      (hi.2.integrableOn_compact sph.isCompact_annulus)).symm

lemma volAnn [FilterTheory] {f : (Fin (n+1) → K) → B} {b : K}
    (hf : Lifts f) (hb : 0 ≤ b) (h : ∀ x, b ≤ krad x → f x = 0) :
    integralZ volumeZ f = ∫ᶻ r in 0..b, r ^ n • ∫ᶻ q, f (r • q.1) ∂kArea n := by
  classical
  let v : Hy ℝ := reprK b
  have hr : Reads b v := reads_reprK _
  let D : Hy (Set (V (n+1))) := rad ⁻¹' Icc 0 v
  obtain ⟨g, hm, hc⟩ := hf.exists_continuous
  have hi : Ev (Integrable (D.indicator g)) := hc.mono fun c =>
    (c.1.integrable_of_hasCompactSupport c.2).indicator sph.isCompact_annulus.measurableSet
  have hs : ReadableSupport (Fin (n+1) → K) (D.indicator g) := by
    intro y hy
    exact Moderate.exists_norm_value (hr.moderate.of_bound (.of_le (.of_forall (norm_nonneg _))
      (hy.mono fun h => (norm_le_rad _).trans
        (show rad y ∈ Icc 0 v from (show y ∈ D from mem_of_indicator_ne_zero h)).2)))
  have hm' : ModelsOn f (D.indicator g) univ := by
    intro x hx y hy
    rcases ev_or.mp (show Ev (y ∈ D ∨ y ∉ D) from .of_forall (em _)) with hd|hd
    · exact (hm hx hy).congr (hd.mono fun h => (indicator_of_mem h _).symm)
    · have hb := hr.le hy.krad (hd.mono fun H => le_of_not_ge fun h => H ⟨rad_nonneg _, h⟩)
      rw [h x hb]
      exact Reads.zero.congr (hd.mono fun h => (indicator_of_notMem h _).symm)
  exact (reads_volumeZ_pi hm' hs hi).eq
    (readAnn (g := g) .zero hr ((reprK_nonneg.mpr hb).mono fun h => ⟨le_rfl, h⟩)
      (hc.mono fun c => c.1.continuousOn) (fun _ _ hy _ => hm trivial hy))
    (.of_forall (integral_indicator sph.isCompact_annulus.measurableSet))

lemma divAnn [TransferTheory] [FilterTheory]
    {f : (Fin (n+1) → K) → Fin (n+1) → B} {a b : K}
    (hf : SmoothZ f (krad ⁻¹' Icc a b)) (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ᶻ r in a..b, r ^ n • ∫ᶻ q, ∑ i, difZ f (r • q.1) (Pi.single i 1) i ∂kArea n) =
      b ^ n • (∫ᶻ q, ∑ i, q.1 i • f (b • q.1) i ∂kArea n) -
      a ^ n • (∫ᶻ q, ∑ i, q.1 i • f (a • q.1) i ∂kArea n) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  obtain ⟨r, h⟩ := hf
  obtain ⟨g, hm, ht, hc⟩ := h.lifts.exists_smooth (r := r) (fun _ hx =>
    ⟨by
      intro y hy
      obtain ⟨_, hz, hx⟩ := hx
      exact ⟨_, hz, kBall_trans hy hx⟩, h.thick.hol _ hx⟩)
  have hu := reads_reprK a
  have hv := reads_reprK b
  have he := (reprK_nonneg.mpr ha).and (reprK_le.mpr hb)
  have flux {c} {w : Hy ℝ} (hc' : c ∈ Icc a b) (hw : Reads c w) :
      Reads (∫ᶻ q, ∑ i, q.1 i • f (c • q.1) i ∂kArea n)
        (∫ x, ∑ i, x.1 i • g (w • x.1) i ∂sph.area n) := by
    apply areaRead
    · intro q _ x hx
      have hq : krad (c • q.1) ∈ Icc a b := by
        rwa [krad_smul, KSph.krad_val, mul_one, abs_of_nonneg (ha.trans hc'.1)]
      have hr := hm (subset_kThick hq) (hw.smul hx.ksph_val)
      exact Reads.sum fun i _ => (hx.ksph_val.apply i).smul (hr.apply i)
    · refine .of_forall fun [_] => continuous_finsetSum _ (fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).smul
          ((continuous_apply i).comp (hc.1.continuous.comp
            ((continuous_const (y := (w : ℝ))).smul continuous_subtype_val))))
  let d (x) := ∑ i, difZ f x (Pi.single i 1) i
  refine (readAnn (f := d) (g := fun y => ∑ i, fderiv ℝ g y (Pi.single i 1) i) hu hv he ?_ ?_).eq
    (((hv.pow n).smul (flux ⟨hb, le_rfl⟩ hv)).sub ((hu.pow n).smul (flux ⟨le_rfl, hb⟩ hu)))
    (he.mono fun h => sph.annulus_div h.1 h.2 (fun _ _ =>
      (hc.1.of_le (by simp)).contDiffAt))
  · refine .of_forall fun [_] => (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).comp ((hc.1.continuous_fderiv (by simp)).clm_apply
        continuous_const))).continuousOn
  · intro x y hy h
    have hx : krad x ∈ Icc a b := ⟨hu.le hy.krad h.left, hy.krad.le hv h.right⟩
    refine Reads.sum fun i _ => (hm.reads_difZ ht ⟨r, kBall_subset_kThick hx⟩ hy ?_).apply i
    intro j
    simp only [Pi.single_apply]
    by_cases hj : j = i
    · simp only [ite_eq_left hj]; exact .one
    · simp only [ite_eq_right hj]; exact .zero

omit [Zoom] in
public lemma annulus [TransferTheory] [FilterTheory] : KAnnulus where
  reads_kAnnulus := readAnn
  volumeZ_polar := normed volAnn
  kAnnulus_div := normed divAnn

/-! ## Polar formulas -/

open scoped Real

section
omit [Zoom] [KAreaRender] [RenderIntegrationTheory]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma swap_area (m : Measure (sph n)) [IsFiniteMeasure m] {a b : ℝ}
    {g : ℝ → sph n → E} (hg : Continuous (Function.uncurry g)) :
    (∫ t in a..b, ∫ x, g t x ∂m) = ∫ x, ∫ t in a..b, g t x ∂volume ∂m := by
  apply intervalIntegral_integral_swap
  rw [← Measure.restrict_univ (μ := m), Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)).mono_set
    (prod_mono uIoc_subset_uIcc (Subset.rfl (α := sph n)))

public lemma swap_int {a b c d : ℝ} {g : ℝ → ℝ → E} (hg : Continuous (Function.uncurry g)) :
    (∫ t in a..b, ∫ u in c..d, g t u) = ∫ u in c..d, ∫ t in a..b, g t u :=
  intervalIntegral_intervalIntegral_swap
    ((hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

public lemma period_int {g : ℝ → E} {r : ℝ} (h : Function.Periodic g r) (s : ℝ) :
    (∫ t in 0..r, g (t+s)) = ∫ t in 0..r, g t := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm, h.intervalIntegral_add_eq s 0,
    zero_add]

public lemma cos_sin_surj {a b : ℝ} (h : a * a + b * b = 1) :
    ∃ t, Real.cos t = a ∧ Real.sin t = b := by
  let z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [Complex.sq_norm, one_pow]; exact h)
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  refine ⟨z.arg, ?_⟩
  rw [Complex.cos_arg hne, Complex.sin_arg, hn, div_one, div_one]
  exact ⟨rfl, rfl⟩

def circle (t : ℝ) : sph 1 :=
  ⟨arr2 (Real.cos t) (Real.sin t), by
    rw [dotProduct, Fin.sum_univ_two, add_comm]
    change Real.sin t * Real.sin t + Real.cos t * Real.cos t = 1
    simpa only [sq] using Real.sin_sq_add_cos_sq t⟩

lemma circle_cont : Continuous circle :=
  (continuous_pi (by intro i; fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)).subtype_mk _

def R (t : ℝ) : V 2 →ₗ[ℝ] V 2 := Matrix.mulVecLin
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

lemma Rnorm (t x) : R t x ⬝ᵥ R t x = x ⬝ᵥ x := by
  simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t

def rot (t : ℝ) (x : sph 1) : sph 1 := ⟨R t x.1, (Rnorm ..).trans x.2⟩

lemma rot_cont : Continuous (Function.uncurry rot) := by
  unfold Function.uncurry rot
  apply Continuous.subtype_mk
  apply continuous_pi
  have hx i : Continuous (fun p : ℝ × sph 1 => p.2.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  intro i
  fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> fun_prop

lemma rot_surj (x : sph 1) : ∃ s, ∀ t, rot t x = circle (t+s) := by
  have hx := x.2
  rw [dotProduct, Fin.sum_univ_two] at hx
  obtain ⟨s, ha, hb⟩ := cos_sin_surj hx
  refine ⟨s, fun t => Subtype.ext (funext fun i => ?_)⟩
  fin_cases i <;>
    simp [rot, R, dotProduct, Fin.sum_univ_two, circle,
      Real.cos_add, Real.sin_add, ha, hb]
  ring

lemma int_circle {g : sph 1 → E} (hc : Continuous g) [CompleteSpace E] :
    (∫ x, g x ∂sph.area 1) = ∫ t in 0..2 * π, g (circle t) := by
  have hx t : (∫ x, g (rot t x) ∂sph.area 1) = ∫ x, g x ∂sph.area 1 :=
    (mp_cont (sph.mp_orthogonal (R t) (fun _ =>
      (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp (by rw [rad_sq, rad_sq, Rnorm]))
      (fun _ => rfl)) hc).2
  have ht x : (∫ t in 0..2 * π, g (rot t x)) = ∫ t in 0..2 * π, g (circle t) := by
    obtain ⟨s, he⟩ := rot_surj x
    simp_rw [he]
    exact period_int (g := g ∘ circle) (fun t => congrArg g (Subtype.ext (by simp [circle]))) s
  have h := swap_area (sph.area 1) (a := 0) (b := 2 * π) (g := fun t x => g (rot t x))
    (hc.comp rot_cont)
  have hm : (sph.area 1).real univ = 2 * π := by
    rw [measureReal_def, sph.area_univ]
    exact Round.area_two_real
  simp_rw [hx, ht, intervalIntegral.integral_const, integral_const, sub_zero, hm] at h
  exact smul_right_injective E (by positivity : 2 * π ≠ 0) h

end

section
omit [KAreaRender] [RenderIntegrationTheory]

public lemma twoPi : Reads (2 * K.pi) (2 * π) := (Reads.ofNat 2).mul (.real _)

lemma lonReads {a b : K} {x y : Hy ℝ} (hx : Reads a x) (hy : Reads b y) :
    Reads (KS2.longitude a b) (S2.longitude x y) := by
  let q := arr3 (K.sqrt (1-b^2) * a.cos) (K.sqrt (1-b^2) * a.sin) (min 1 (max (-1) b))
  have hr {x y : Hy ℝ} (hx : Reads a x) (hy : Reads b y) : Reads q (S2.longitude x y).1 := by
    intro i
    fin_cases i
    · exact (Reads.one.sub (hy.pow 2)).sqrt.mul hx.cos
    · exact (Reads.one.sub (hy.pow 2)).sqrt.mul hx.sin
    · exact Reads.one.min (Reads.one.neg.max hy)
  have he : (KS2.longitude a b).1 = q := (KSph.reads_val_of _).eq (hr (.rep _) (.rep _)) (.of_forall rfl)
  change Reads (KS2.longitude a b).1 _
  exact he.symm ▸ hr hx hy

end

lemma kcircle [FiniteDimensional ℝ S] {f : KSph 1 → B} (hf : Lifts f) :
    integralZ (kArea 1) f = ∫ᶻ θ in 0..2 * K.pi, f (kCircle θ) := by
  obtain ⟨g, hm, hc⟩ := continuous_model_ksph hf
  refine (areaRead hm hc).eq (readInt (g := g ∘ circle) .zero twoPi
    (.of_forall (fun [_] => by positivity)) (hc.mono fun h => (h.comp circle_cont).continuousOn) ?_)
    (hc.mono fun h => int_circle h)
  refine fun θ x hx _ => hm trivial (show Reads (kCircle θ).1 (circle x).1 from fun i => ?_)
  fin_cases i
  · exact hx.cos
  · exact hx.sin

lemma klon {f : KS2 → B} (hf : Lifts f) :
    integralZ kArea2 f = ∫ᶻ z in -1..1, ∫ᶻ θ in 0..2 * K.pi, f (KS2.longitude θ z) := by
  obtain ⟨g, hm, hc⟩ := continuous_model_ksph hf
  let G : Hy (ℝ → ℝ → S) := fun y x => g (S2.longitude x y)
  have hd : Ev (Continuous (Function.uncurry G)) :=
    hc.mono fun h => h.comp (S2.continuous_longitude.comp continuous_swap)
  refine (areaRead hm hc).eq (readInt (g := fun y => ∫ x in 0..2*π, G y x)
    Reads.one.neg Reads.one (.of_forall (by norm_num)) (hd.mono fun h =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h ..).continuousOn)
    (fun _ y hy _ => readInt .zero twoPi (.of_forall (fun [_] => by positivity))
      (hd.mono fun h => (h.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun _ _ hx _ => hm trivial (lonReads hx hy)))) ?_
  filter_upwards [hc, hd] with _ c h
  rw [swap_int h]
  simpa only [zero_add] using S2.integral_longitude
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) 0

omit [Zoom] [RenderIntegrationTheory] [KAreaRender] in
lemma slice {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y → Z} (h : Continuous (Function.uncurry f)) (x) : Continuous (f x) :=
  h.comp (continuous_const.prodMk continuous_id)

lemma polarRead {f : KS3 → B} {g : Hy (S3 → S)} (hc : Ev (Continuous g))
    {b : K} {v : ℝ} (hb : Reads b v) (hv : 0 ≤ v)
    (hm : ∀ q (x : Hy S3), Reads q x → Ev (∃ r ∈ Icc 0 v, S3.z x = Real.cos r) →
      Reads (f q) (g x)) :
    Reads (∫ᶻ r in 0..b, K.sin r ^ 2 • ∫ᶻ u, f (KS3.polar r u) ∂kArea2)
      (∫ t in 0..v, Real.sin t ^ 2 • ∫ y, g (S3.polar t y) ∂area2) := by
  let G : Hy (ℝ → S2 → S) := fun t y => g (S3.polar t y)
  have hd : Ev (Continuous (Function.uncurry G)) :=
    hc.mono fun h => h.comp (S3.cd_polar_uncurry (k := 0)).continuous
  refine readInt .zero hb (.of_forall hv) (hd.mono fun h =>
    (Real.continuous_sin.continuousOn.pow _).smul
      (continuousOn_integral_of_compact_support isCompact_univ h.continuousOn
        fun _ _ _ hx => (hx trivial).elim)) ?_
  intro r t ht he
  have hmodel : ModelsOn (fun u => f (KS3.polar r u)) (G t) univ :=
    fun u _ y hy => hm _ _ (ht.polar hy) (he.mono fun h => ⟨t, h, S3.z_polar t y⟩)
  have hcont : Ev (Continuous (G t)) :=
    hd.mono fun h => slice h t
  exact (ht.sin.pow 2).smul (areaRead hmodel hcont)

lemma polarFull {f : KS3 → B} (hf : Lifts f) :
    integralZ kArea3 f = ∫ᶻ r in 0..K.pi, K.sin r ^ 2 • ∫ᶻ u, f (KS3.polar r u) ∂kArea2 := by
  obtain ⟨g, hm, hc⟩ := continuous_model_ksph hf
  exact (areaRead hm hc).eq (polarRead hc (.real _) Real.pi_pos.le
    (fun _ _ hx _ => hm trivial hx)) (hc.mono fun h => S3.integral_polar
      (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))

lemma polarHalf {f : KS3 → B} (hf : LiftsOn f KS3.half) :
    integralZ kHalf3 f = ∫ᶻ r in 0..K.pi/2, K.sin r ^ 2 • ∫ᶻ u, f (KS3.polar r u) ∂kArea2 := by
  obtain ⟨g, hm, hc⟩ := continuous_model_ksph hf
  refine (halfRead hm hc).eq (polarRead hc ((Reads.real _).div (.ofNat 2) (by norm_num))
    (by positivity) (fun _ _ hx he => hm (hx.ks3_z.nonneg ?_) hx)) (hc.mono fun h =>
      S3.integral_polar_half
        (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  filter_upwards [he] with _ h
  obtain ⟨r, hr, e⟩ := h
  rw [e]
  exact Real.cos_nonneg_of_mem_Icc ⟨(by linarith [Real.pi_pos] : -(π/2) ≤ 0).trans hr.1, hr.2⟩

lemma stereo {f : KSph n → B} (b : Bool) (p : ℝ) (hf : Lifts f)
    (hl : ∀ q, f q ≠ 0 → Low p (KSph.denom b q)) :
    integralZ (kArea n) f = ∫ᶻ x, KSph.factor x ^ n • f (KSph.unstereo b x) := by
  classical
  obtain ⟨g, hm, hc⟩ := continuous_model_ksph hf
  let D : Hy (Set (sph n)) := {x | stepR (p+1) ≤ |sph.denom b x.1|}
  let G : Hy (sph n → S) := D.indicator g
  let H : Hy (V n → S) := fun y => sph.factor y ^ n • G ((sph.stereo b).symm y)
  have hm' : ModelsOn f G univ := by
    intro q _ x hx
    rcases ev_or.mp (show Ev (x ∈ D ∨ x ∉ D) from .of_forall (em _)) with hd|hd
    · exact (hm trivial hx).congr (hd.mono fun h => (indicator_of_mem h _).symm)
    · have he : f q = 0 := by
        by_contra h
        exact ((hl q h).mon_lt_abs (show p < p+1 by linarith)).not_ge
          ((hx.kdenom b).abs.le (.mon _) (hd.mono fun h => le_of_not_ge h))
      rw [he]
      exact Reads.zero.congr (hd.mono fun h => (indicator_of_notMem h _).symm)
  have hi : Ev (Integrable G (sph.area n)) := by
    filter_upwards [hc] with _ h
    refine (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      (isClosed_le continuous_const ?_).measurableSet
    unfold sph.denom
    exact (continuous_const.add (continuous_const.mul
      ((continuous_apply _).comp continuous_subtype_val))).abs
  refine (reads_kArea hm' hi).eq (reads_volumeZ_pi (g := H)
    (fun _ _ _ hy => (hy.factor.pow n).smul (hm' trivial (hy.unstereo b))) ?_ ?_) ?_
  · intro y hy
    have hx := KSph.reads_of ((sph.stereo b).symm y)
    refine ⟨_, (hx.stereo b (abs_pos.mp ((mon_pos (p+1)).trans_le
      ((Reads.mon _).le (hx.kdenom b).abs ?_)))).congr
        (.of_forall ((sph.stereo b).right_inv trivial))⟩
    exact hy.mono fun h => show (sph.stereo b).symm y ∈ D from
      mem_of_indicator_ne_zero (smul_ne_zero_iff.mp h).2
  · exact hi.mono fun h =>
      integrableOn_univ.mp (((sph.change_stereo' b).integrable G).mp h.restrict)
  · refine .of_forall fun [_] => ?_
    have he := (sph.change_stereo' b).integral G
    rw [Measure.restrict_univ,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := (sph.stereo b).source) (fun x hx =>
        show G x = 0 from indicator_of_notMem (fun hd : x ∈ D => hx (abs_pos.mp
          ((stepR_pos (p+1)).trans_le hd))) g)] at he
    exact he

omit [Zoom] in
public lemma polar : KAreaPolar where
  kArea1_circle := normed kcircle
  kArea2_longitude := normed klon
  kArea3_polar := normed polarFull
  kHalf3_polar := normed polarHalf
  kArea_stereo := normed stereo

/-! ## Volume of a small ball -/

omit [RenderIntegrationTheory]

section
omit [KAreaRender]

lemma factorPrice (x : Fin n → K) : Price 0 (KSph.factor x) := by
  apply (Price.ofNat 2).of_abs_le
  rw [abs_of_pos (KSph.factor_pos _), abs_of_pos (by norm_num : (0:K) < 2),
    KSph.factor, div_le_iff₀ (KSph.one_add_dot_pos _)]
  linarith [show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun _ _ => mul_self_nonneg _]

lemma side (q : KSph n) : ∃ b, Low 0 (KSph.denom b q) := by
  suffices ∃ b, 1 ≤ KSph.denom b q by
    obtain ⟨b, h⟩ := this
    exact ⟨b, (ExactPrice.one (A := K)).2.of_abs_le
      (abs_one.le.trans (h.trans (le_abs_self _)))⟩
  rcases le_total 0 (q.1 (Fin.last n)) with h|h
  · exact ⟨true, by simpa [KSph.denom, KSph.sign]⟩
  · exact ⟨false, by simpa [KSph.denom, KSph.sign]⟩

lemma stereoLift {f : KSph n → B} (hf : Lifts f) (b : Bool) :
    Lifts (fun x => KSph.factor x ^ n • f (KSph.unstereo b x)) := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨fun y => sph.factor y ^ n • g ((sph.stereo b).symm y),
    fun _ _ _ hy => (hy.factor.pow n).smul (hg trivial (hy.unstereo b))⟩

end

section
variable [KGeom] [KAreaPolar] [GenericTheory] [IntegrationTheory]

lemma areaPrice {f : KSph n → B} {q : KSph n} {p r : ℝ}
    (hf : Lifts f) (hp : ∀ x, Price p (f x)) (hs : ∀ x, f x ≠ 0 → kClose r x q) :
    Price (p + n * r) (integralZ (kArea n) f) := by
  rcases le_or_gt r 0 with hr|hr
  · exact (price_integralZ_finite (exactPrice_mass_kArea n).1 hf (fun x _ => hp x)).mono
      (by linarith [mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hr])
  obtain ⟨b, hq⟩ := side q
  let D := KSph.denom (n := n) b
  have hl x (hx : f x ≠ 0) : Low 0 (D x) := by
    have he : High 0 (D x - D q) :=
      (tightZ_denom n b).mapsTo le_rfl q trivial ⟨r, hr, hs x hx⟩
    exact (show D x = D q + (D x - D q) by abel).symm ▸ hq.add he
  let F y := KSph.factor y ^ n • f (KSph.unstereo b y)
  let t := KSph.stereo b q
  let G y := F (y+t)
  have hg : Lifts G :=
    (stereoLift hf b).comp (LiftsOn.id.add (.const t)) (mapsTo_univ ..)
  have hp' y : Price p (G y) := by
    simpa using ((factorPrice (y+t)).pow n).smul (hp (KSph.unstereo b (y+t)))
  have hs' y (hy : G y ≠ 0) : Price r y := by
    have hx := hs _ (smul_ne_zero_iff.mp hy).2
    refine Price.close fun s hs => ?_
    let u := max 0 s
    have he : High u (KSph.stereo b (KSph.unstereo b (y+t)) - t) :=
      (tightZ_stereo n b).mapsTo (le_max_left ..) q hq ⟨r, max_lt hr hs, hx⟩
    rw [KSph.stereo_unstereo, add_sub_cancel_right] at he
    exact he.price.mono (le_max_right ..)
  have he := volumeZ_translate (-t) (integrableZ_volumeZ.mpr
    ⟨hg, r, hs'⟩)
  have eq : integralZ volumeZ F = integralZ volumeZ G := by
    simpa only [G, neg_add_cancel_right] using he
  rw [kArea_stereo b 0 hf hl, eq]
  have hc : Nat.card (Cart.Index (Fin n → K)) = n := by
    change Nat.card (Σ _ : Fin n, Unit) = n
    simp [Nat.card_eq_fintype_card]
  simpa only [hc] using price_volumeZ hg hp' hs'

omit [Zoom] in
public lemma price : KAreaPrice where
  kArea_price := normed areaPrice

end

/-! ## Detection by smooth tests -/

variable [KGeom] [GenericTheory]

section
variable [KAreaPolar] [IntegrationTheory]

lemma areaPos {f : KSph n → K} {q} (hf : Lifts f) (hn : ∀ x, 0 ≤ f x) (hp : 0 < f q) :
    0 < integralZ (kArea n) f := by
  obtain ⟨b, hq⟩ := side q
  let D := KSph.denom (n := n) b
  let g x := min (f x) (max 0 (|D x| - mon 1))
  have hg : Lifts g := hf.min ((LiftsOn.const _).max
    ((tightZ_denom n b).lifts_univ.abs.sub (.const _)))
  have hl x (hx : g x ≠ 0) : Low 1 (D x) := by
    apply (ExactPrice.mon 1).low.of_abs_le
    rw [abs_of_pos (mon_pos _)]
    by_contra! h
    exact hx (by unfold g; rw [max_eq_left (sub_nonpos.mpr h.le), min_eq_right (hn _)])
  refine lt_of_lt_of_le ?_ (integralZ_mono_finite (mass_kArea_pos n).le hg hf
    (fun _ _ => min_le_left ..))
  rw [kArea_stereo b 1 hg hl]
  refine volumeZ_pos (x := KSph.stereo b q) (integrableZ_volumeZ.mpr
    ⟨stereoLift hg b, -1, ?_⟩)
    (fun _ => mul_nonneg (pow_nonneg (KSph.factor_pos _).le _)
      (le_min (hn _) (le_max_left ..))) ?_
  · intro y hy
    let x := KSph.unstereo b y
    rw [← KSph.stereo_unstereo b y]
    have hd := hl x (smul_ne_zero_iff.mp hy).2
    exact fun i => (hd.inv.mul ((KSph.exactPrice_val x).price i.castSucc)).mono (by simp)
  · rw [KSph.unstereo_stereo _ _ hq.ne_zero]
    exact mul_pos (pow_pos (KSph.factor_pos _) _)
      (lt_min hp ((sub_pos.mpr (hq.mon_lt_abs zero_lt_one)).trans_le (le_max_right ..)))

lemma halfPos [KAreaSym] {f : KS3 → K} {q} (hf : LiftsOn f KS3.half)
    (hn : ∀ x ∈ KS3.half, 0 ≤ f x) (hq : q ∈ KS3.half) (hp : 0 < f q) :
    0 < integralZ kHalf3 f := by
  have hg := hf.comp fold_lifts (fun _ _ => fold_mem _)
  have h := areaPos (q := q) hg (fun x => hn _ (fold_mem x)) (by rwa [fold_eq hq])
  have he x : fold (KS3.mirror x) = fold x := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact neg_neg _
    · exact neg_neg _
    · exact neg_neg _
    · exact abs_neg _
  rw [kArea3_split hg] at h
  simp_rw [he] at h
  rw [integralZ_congr (g := f) (fun _ hx => congrArg f (fold_eq hx))] at h
  linarith only [h]

end

section
omit [KAreaRender]

/-- Bump on a kClose ball, cut off to one side of a wall. -/
lemma bump [ElemTheory] (q : KSph n) (r : ℝ) {z : KSph n → K} (hz : SmoothZ z univ)
    (hq : 0 < z q) :
    ∃ h : KSph n → K, SmoothZ h univ ∧ (∀ x, 0 ≤ h x) ∧ h q = 1 ∧
      ∀ x, h x ≠ 0 → kClose r x q ∧ 0 < z x := by
  let d (x : KSph n) := krad (x.1 - q.1) ^ 2
  have hd : SmoothZ d univ := by
    simp only [d, krad_sq, dotProduct, Pi.sub_apply]
    have h := ((tightZ_ksph_val n).smoothZ.sub (.const q.1))
    exact .sum (fun i _ => (h.apply i).mul (h.apply i))
  refine ⟨fun x => K.smoothTransition (1 - d x * (mon r ^ 2)⁻¹) *
    K.smoothTransition (z x * (z q)⁻¹),
    (((SmoothZ.const _).sub (hd.mul (.const _))).smoothTransition (compactZ_ksph n)).mul
      ((hz.mul (.const _)).smoothTransition (compactZ_ksph n)),
    fun _ => mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _),
    by simp [d, hq.ne'], ?_⟩
  intro x hx
  obtain ⟨h, h'⟩ := mul_ne_zero_iff.mp hx
  have hx : d x < mon r ^ 2 := by
    by_contra! he
    refine h (K.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (mon_pos _) _), one_mul]
    exact he
  exact ⟨price_krad_iff.mp ((Price.mon _).of_le (krad_nonneg _)
    ((sq_lt_sq₀ (krad_nonneg _) (mon_pos _).le).mp hx).le),
    lt_of_not_ge fun hn => h' (K.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hn (inv_pos.mpr hq).le))⟩

lemma detect [ElemTheory] (μ : MeasureZ (KSph n)) [μ.Finite]
    (pos : ∀ (g : KSph n → K) (w : KSph n), LiftsOn g μ.set → (∀ x ∈ μ.set, 0 ≤ g x) →
      w ∈ μ.set → 0 < g w → 0 < integralZ μ g)
    {f : KSph n → B} (hf : LiftsOn f μ.set) {z : KSph n → K} (hz : SmoothZ z univ)
    (test : ∀ h : KSph n → K, SmoothZ h univ → (∀ x, z x ≤ 0 → h x = 0) →
      (∫ᶻ x, h x • f x ∂μ) = 0)
    {q} (hq : q ∈ μ.set)
    (dense : ∀ r, ∃ w ∈ μ.set, kClose r w q ∧ 0 < z w) : f q = 0 := by
  by_contra h
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one K h
  have hg := hf.linear L
  obtain ⟨r, hr⟩ := KModel.uniform MeasureZ.Finite.compact_set hg 1
  have hpos x (hx : x ∈ μ.set) (hc : kClose r x q) : 0 < L (f x) := by
    have he : Price 1 (L (f q) - L (f x)) := hr q hq x hx (KClose.symm hc)
    rw [hL] at he
    by_contra! hn
    have hp := he.of_le zero_le_one (by linarith only [hn])
    exact ExactPrice.one.low (hp.high zero_lt_one)
  obtain ⟨w, hw, hc, hzw⟩ := dense r
  obtain ⟨a, ha, hn, he, hs⟩ := bump w r hz hzw
  have ht := congrArg L (test a ha fun x hx =>
    not_ne_iff.mp fun h => (hs x h).2.not_ge hx)
  change (L : B →ₗ[K] K) _ = (L : B →ₗ[K] K) _ at ht
  rw [map_integralZ, map_zero] at ht
  simp_rw [map_smul, smul_eq_mul] at ht
  refine (pos _ w ((ha.liftsOn.mono (subset_univ _)).mul hg) ?_ hw
    (mul_pos (by rw [he]; exact zero_lt_one) (hpos w hw hc))).ne' ht
  intro x hx
  by_cases h : a x = 0
  · rw [h, zero_mul]
  · exact mul_nonneg (hn x) (hpos x hx (KClose.trans (hs x h).1 hc)).le

omit [GenericTheory] in
lemma hemiDensity {q : KS3} (hq : q ∈ KS3.half) (r : ℝ) :
    ∃ w ∈ KS3.half, kClose r w q ∧ 0 < KS3.z w := by
  let t := max 0 r
  let s := t + 1
  let v := q.1 + Pi.single 3 (mon s)
  have hv : v ∈ kBall t q.1 := by
    refine ⟨s, lt_add_of_pos_right _ zero_lt_one, ?_⟩
    change Price s ((q.1 + _) - q.1)
    rw [add_sub_cancel_left]
    intro i
    rw [Pi.single_apply]
    split
    · exact Price.mon _
    · exact Price.zero
  have hw := (tightZ_toSph 3).mapsTo (le_max_left ..) _ (KSph.exactPrice_val q) hv
  rw [KSph.toSph_val_self] at hw
  have hz : 0 < KS3.z (KSph.toSph v) := by
    have he := congrFun (KSph.krad_smul_toSph v) 3
    apply pos_of_mul_pos_right _ (krad_nonneg v)
    change 0 < (krad v • (KSph.toSph v).1) 3
    rw [he]
    simp only [v, Pi.add_apply, Pi.single_eq_same]
    exact add_pos_of_nonneg_of_pos hq (mon_pos s)
  obtain ⟨u, hu, hc⟩ := hw
  exact ⟨_, hz.le, KClose.mono hc ((le_max_right ..).trans hu.le), hz⟩

end

variable [ElemTheory] [KAreaPolar] [IntegrationTheory]

lemma areaDetect {f : KSph n → B} (hf : Lifts f)
    (test : ∀ h : KSph n → K, SmoothZ h univ → (∫ᶻ x, h x • f x ∂kArea n) = 0) :
    f = 0 :=
  funext fun q => detect (kArea n) (fun _ _ hg hn _ => areaPos hg (fun x => hn x trivial)) hf
    (.const 1) (fun h hh _ => test h hh) trivial (fun _ => ⟨q, trivial, KClose.refl .., zero_lt_one⟩)

variable [KAreaSym]

lemma left {f g : KS3 → B} (hf : LiftsOn f KS3.half)
    (test : ∀ h : KS3 → K, SmoothZ h univ →
      (∫ᶻ x, h x • f x ∂kHalf3) + (∫ᶻ x, h (-x) • g x ∂kHalf3) = 0)
    {q} (hq : q ∈ KS3.half) : f q = 0 := by
  refine detect kHalf3 (fun _ _ => halfPos) hf tightZ_ks3_z.smoothZ ?_ hq (hemiDensity hq)
  intro h hh hv
  have he : (∫ᶻ x, h (-x) • g x ∂kHalf3) = 0 :=
    (integralZ_congr (g := fun _ => 0) (fun x hx => by
      rw [hv (-x) (neg_nonpos.mpr hx), zero_smul])).trans (integralZ_zero _)
  simpa only [he, add_zero] using test h hh

lemma halfDetect {f g : KS3 → B} (hf : LiftsOn f KS3.half) (hg : LiftsOn g KS3.half)
    (test : ∀ h : KS3 → K, SmoothZ h univ →
      (∫ᶻ x, h x • f x ∂kHalf3) + (∫ᶻ x, h (-x) • g x ∂kHalf3) = 0)
    (q) (hq : q ∈ KS3.half) : f q = 0 ∧ g q = 0 := by
  refine ⟨left hf test hq, left (g := f) hg ?_ hq⟩
  intro h hh
  rw [add_comm]
  have he := test _ (hh.comp (tightZ_ksph_neg 3).smoothZ (compactZ_ksph _) (mapsTo_univ ..))
  have hn (x : KS3) : - -x = x := Subtype.ext (neg_neg _)
  simpa only [hn] using he

omit [Zoom] in
public lemma detection : KAreaDetect where
  kArea_pos := areaPos
  kHalf3_pos := halfPos
  kArea_detect := normed areaDetect
  kHalf3_detect := normed halfDetect

end

/-! ## Assembly -/

public section

section

open ZoomCalc

theorem makeBridgeTheory [KAreaRender] [KAreaSym] [KAreaPolar] [KAreaPrice]
    [KAreaDetect] [KAnnulus] [KFrameIBP] [KFrameTransfer] [KPeriodize] : KBridgeTheory := by
  constructor <;> assumption

end

/- The projection instances from the bundled contract are useful for
ordinary TI. For assembly use the dedicated tactic; it sees only the
scoped providers (avoid simply opening the scope, which can introduce
TI cycles). -/

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.KmanCalc.render
  SmoothBranching.ADS.KmanCalc.sym
  SmoothBranching.ADS.KmanCalc.polar
  SmoothBranching.ADS.KmanCalc.price
  SmoothBranching.ADS.KmanCalc.detection
  SmoothBranching.ADS.KmanCalc.annulus
  SmoothBranching.ADS.KmanCalc.ibp
  SmoothBranching.ADS.KmanCalc.makeBridgeTheory

end

/-! ## Hopf formulas

Average over an axial subgroup, followed by longitude integration.
-/

section

open MeasureTheory Ultra ZoomCalc Set
open scoped Real Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "τ" => 2 * π

def east : S2 := ⟨arr3 1 0 0, by simp [dotProduct, Fin.sum_univ_three]⟩

def Q (x : S3) : S2 := S2.rotate x⁻¹ east

lemma Qcont : Continuous Q :=
  (S2.cd_spin (k := 0) east).continuous.comp (S3.cd_inv (k := 0)).continuous

lemma Qonto : Function.Surjective Q := by
  intro y
  obtain ⟨x, hx⟩ := S2.exists_rotate east y
  exact ⟨x⁻¹, by rwa [Q, inv_inv]⟩

lemma Qmp : MeasurePreserving Q prob3 prob2 :=
  (S2.prob_mp_spin east).comp S3.prob_mp_inv

-- Coordinate multiplication (definitional, except finite sum).

lemma mul_val (x y : V 4) :
    mulQ x y = arr4
      (x 3 * y 0 + y 3 * x 0 + (x 1 * y 2 - x 2 * y 1))
      (x 3 * y 1 + y 3 * x 1 + (x 2 * y 0 - x 0 * y 2))
      (x 3 * y 2 + y 3 * x 2 + (x 0 * y 1 - x 1 * y 0))
      (x 3 * y 3 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) := by
  rw [mulQ, dotProduct, Fin.sum_univ_three]
  funext i
  fin_cases i <;> rfl

lemma Qval (x : S3) :
    (Q x).1 = arr3
      (x.1 0 ^ 2 - x.1 1 ^ 2 - x.1 2 ^ 2 + x.1 3 ^ 2)
      (2*x.1 0*x.1 1 - 2*x.1 3*x.1 2)
      (2*x.1 0*x.1 2 + 2*x.1 3*x.1 1) := by
  have hi : x⁻¹.1 = arr4 (-x.1 0) (-x.1 1) (-x.1 2) (x.1 3) :=
    funext fun i => by fin_cases i <;> rfl
  have him (a b c d : ℝ) : imQ (arr4 a b c d) = arr3 a b c :=
    funext fun i => by fin_cases i <;> rfl
  change S3.rotate x⁻¹ *ᵥ east.1 = _
  rw [S3.rotate_mulVec, S3.adj, inv_inv, hi, show packQ east.1 0 = arr4 1 0 0 0 by
    funext i; fin_cases i <;> rfl, mul_val, mul_val, him]
  simp only [arr4_0, arr4_1, arr4_2, arr4_3]
  congr 1 <;> ring

def ax (t : ℝ) : S3 := ⟨arr4 (-Real.sin t) 0 0 (Real.cos t), by
  simpa [dotProduct, Fin.sum_univ_four, sq] using Real.sin_sq_add_cos_sq t⟩

lemma ax_cont : Continuous ax := by
  unfold ax
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

lemma ax_add (s t) : ax (s+t) = ax s * ax t := by
  apply Subtype.ext
  rw [S3.val_mul, mul_val]
  simp [ax, Real.sin_add, Real.cos_add]
  congr 1; ring

lemma east_fiber (x : S3) (hx : Q x = east) : ∃ s, x = ax s := by
  have h := congrFun (congrArg Subtype.val hx) 0
  rw [Qval, arr3_0] at h
  change _ = (1 : ℝ) at h
  have hd := x.2
  rw [dotProduct, Fin.sum_univ_four] at hd
  have h0 : x.1 1 ^ 2 + x.1 2 ^ 2 = 0 := by linarith
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
  obtain ⟨s, hc, hs⟩ := cos_sin_surj (a := x.1 3) (b := -x.1 0) (by linarith)
  refine ⟨s, Subtype.ext ?_⟩
  simp only [ax, hc, hs, neg_neg]
  funext i
  fin_cases i
  · rfl
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp h2
  · rfl

lemma fiber (x y : S3) (h : Q x = Q y) : ∃ s, x = ax s * y := by
  unfold Q at h
  obtain ⟨s, hs⟩ := east_fiber (x*y⁻¹) (by
    rw [Q, mul_inv_rev, inv_inv, S2.rotate_mul, h, ← S2.rotate_mul, mul_inv_cancel, S2.rotate_one])
  exact ⟨s, by rw [← hs, inv_mul_cancel_right]⟩

local notation "C" => (2 * π)⁻¹

section

lemma mpInt {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {m : X → Y}
    {f : Y → E} (hm : MeasurePreserving m μ ν) (hf : Continuous f) :
    (∫ y, f y ∂ν) = ∫ x, f (m x) ∂μ := by
  rw [← hm.map_eq]
  exact integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable

lemma contAvg {X : Type} [TopologicalSpace X] {g : X → ℝ → E}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => C • ∫ t in 0..τ, g x t) :=
  continuous_const.smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg ..)

omit [NormedSpace ℝ E] in
lemma flip {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y → E}
    (h : Continuous (Function.uncurry g)) : Continuous (Function.uncurry fun y x => g x y) :=
  h.comp continuous_swap

variable [CompleteSpace E]

lemma descent {f : S3 → E} (hf : Continuous f) :
    ∃ F : S2 → E, Continuous F ∧ (∀ x, F (Q x) = C • ∫ t in 0..τ, f (ax t * x)) ∧
      (∫ x, f x ∂prob3) = ∫ y, F y ∂prob2 := by
  choose r hr using Qonto
  let F y := C • ∫ t in 0..τ, f (ax t * r y)
  have he x : F (Q x) = C • ∫ t in 0..τ, f (ax t * x) := by
    obtain ⟨s, hs⟩ := fiber _ _ (hr (Q x))
    unfold F
    have ha t : ax t * r (Q x) = ax (t+s) * x := by rw [hs, ax_add, mul_assoc]
    simp_rw [ha]
    rw [period_int (g := fun t => f (ax t * x)) (r := τ) (fun t => by simp [ax]) s]
  have hm := (S3.cd_mul (k := 0)).continuous.comp
    (show Continuous (fun p : ℝ × S3 => (ax p.1, p.2)) from
      (ax_cont.comp continuous_fst).prodMk continuous_snd)
  have hf' := hf.comp hm
  have hd : Continuous (Function.uncurry fun t x => f (ax t * x)) := hf'
  have hF : Continuous F := by
    refine (Qcont.isClosedMap.isQuotientMap Qcont Qonto).continuous_iff.mpr ?_
    simp only [Function.comp_def, he]
    exact contAvg (g := fun x t => f (ax t * x)) (flip hd)
  refine ⟨F, hF, he, ?_⟩
  rw [mpInt Qmp hF]
  simp_rw [he]
  rw [integral_smul, ← swap_area _ hd]
  simp_rw [← fun t => mpInt (S3.prob_mp_mul_left (ax t)) hf]
  rw [intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ (by positivity : τ ≠ 0)]

end

def P : V 3 →ₗ[ℝ] V 3 where
  toFun x := arr3 (x 2) (-x 0) (-x 1)
  map_add' x y := funext fun i => by fin_cases i <;> simp <;> exact add_comm ..
  map_smul' r x := funext fun i => by fin_cases i <;> simp

lemma Pnorm x : P x ⬝ᵥ P x = x ⬝ᵥ x := by
  simp [P, dotProduct, Fin.sum_univ_three]
  ring

def turn (y : S2) : S2 := ⟨P y.1, (Pnorm _).trans y.2⟩

lemma turn_cont : Continuous turn :=
  (P.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

lemma turn_area : MeasurePreserving turn area2 area2 :=
  sph.mp_orthogonal P (fun x => by rw [rad, Pnorm]; rfl) (fun _ => rfl)

def pair (θ α β : ℝ) : S3 :=
  ⟨arr4 (-(Real.cos (θ/2) * Real.sin α)) (-(Real.sin (θ/2) * Real.sin β))
    (Real.sin (θ/2) * Real.cos β) (Real.cos (θ/2) * Real.cos α), by
    rw [dotProduct, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3]
    linear_combination Real.cos (θ/2) ^ 2 * Real.sin_sq_add_cos_sq α +
      Real.sin (θ/2) ^ 2 * Real.sin_sq_add_cos_sq β + Real.sin_sq_add_cos_sq (θ/2)⟩

lemma pair_ax θ φ α :
    ax α * pair θ 0 φ = pair θ α (φ-α) := by
  apply Subtype.ext
  rw [S3.val_mul, mul_val]
  simp [ax, pair, Real.cos_sub, Real.sin_sub]
  congr 1 <;> ring

lemma pairQ {θ} (h : θ ∈ Icc 0 π) φ :
    Q (pair θ 0 φ) = turn (S2.longitude φ (Real.cos θ)) := by
  apply Subtype.ext
  rw [Qval]
  have hs : √(1-Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1-Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)]
  have hc := Real.cos_two_mul (θ/2)
  have he := Real.sin_two_mul (θ/2)
  rw [show 2 * (θ/2) = θ by ring] at hc he
  simp [pair, turn, P, S2.longitude, hs, max_eq_right (Real.neg_one_le_cos _),
    min_eq_right (Real.cos_le_one _)]
  rw [hc, he]
  congr 1
  · linear_combination -(Real.sin (θ/2) ^ 2) * Real.sin_sq_add_cos_sq φ -
      Real.sin_sq_add_cos_sq (θ/2)
  all_goals ring

lemma cosInt {g : ℝ → E} (hg : Continuous g) :
    (∫ z in -1..1, g z) = ∫ θ in 0..π, Real.sin θ • g (Real.cos θ) := by
  have h := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := π)
    (fun _ _ => Real.hasDerivAt_cos _) Real.continuous_sin.neg.continuousOn hg
  simp only [neg_smul, Function.comp_apply, Real.cos_zero, Real.cos_pi,
    intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm, ← h, neg_neg]

lemma probTwo {F : S2 → E} (hf : Continuous F) :
    (∫ y, F y ∂prob2) = ∫ θ in 0..π, (Real.sin θ / 2) • C •
        ∫ φ in 0..τ, F (turn (S2.longitude φ (Real.cos θ))) := by
  have he : (∫ y, F y ∂prob2) = (4 * π)⁻¹ • ∫ y, F y ∂area2 := by
    rw [prob2, sph.prob, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      sph.area_two_real]
  let G φ z := F (turn (S2.longitude φ z))
  have hc : Continuous (Function.uncurry G) :=
    (hf.comp turn_cont).comp S2.continuous_longitude
  have hl := S2.integral_longitude ((hf.comp turn_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 0
  simp only [Function.comp_apply, zero_add] at hl
  have hd : Continuous (fun z => ∫ φ in 0..τ, G φ z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (flip hc) ..
  rw [he, mpInt turn_area hf, hl, swap_int hc, cosInt hd, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  rw [smul_smul, smul_smul, show (4 * π)⁻¹ * Real.sin θ = Real.sin θ / 2 * C by ring]

def map (b : Bool) (θ s t : ℝ) := if b then pair θ t (s-t) else pair θ s t

lemma cPair {X : Type} [TopologicalSpace X] {θ s t : X → ℝ}
    (h₁ : Continuous θ) (h₂ : Continuous s) (h₃ : Continuous t) :
    Continuous (fun x => pair (θ x) (s x) (t x)) := by
  unfold pair
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i <;> simp <;> fun_prop

lemma cmap {X : Type} [TopologicalSpace X] {θ s t : X → ℝ} (b)
    (h₁ : Continuous θ) (h₂ : Continuous s) (h₃ : Continuous t) :
    Continuous (fun x => map b (θ x) (s x) (t x)) := by
  cases b
  · exact cPair h₁ h₂ h₃
  · exact cPair h₁ h₃ (h₂.sub h₃)

omit [NormedSpace ℝ E] in
lemma cval {X : Type} [TopologicalSpace X] {θ s t : X → ℝ} (b) {f : S3 → E}
    (hf : Continuous f) (h₁ : Continuous θ) (h₂ : Continuous s) (h₃ : Continuous t) :
    Continuous (fun x => f (map b (θ x) (s x) (t x))) := hf.comp (cmap b h₁ h₂ h₃)

lemma ctwo {g : ℝ → ℝ → ℝ → E}
    (hg : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)) :
    Continuous (Function.uncurry fun x y => C • ∫ z in 0..τ, g x y z) :=
  contAvg (g := fun (p : ℝ × ℝ) z => g p.1 p.2 z) hg

lemma shear (b) {f : S3 → E} (hf : Continuous f) (θ) :
    (∫ s in 0..τ, C • ∫ t in 0..τ, f (pair θ t (s-t))) =
      ∫ s in 0..τ, C • ∫ t in 0..τ, f (map b θ s t) := by
  cases b
  · have hc : Continuous (Function.uncurry fun s t => f (pair θ t (s-t))) :=
      hf.comp (cPair continuous_const continuous_snd (continuous_fst.sub continuous_snd))
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul, swap_int hc]
    refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
    simp only [sub_eq_add_neg]
    exact period_int (g := fun s => f (pair θ t s)) (fun s => by simp [pair]) (-t)
  · rfl

lemma formula [CompleteSpace E] (b) {f : S3 → E} (hf : Continuous f) :
    (∫ x, f x ∂prob3) = ∫ θ in 0..π, (Real.sin θ / 2) • C •
      ∫ s in 0..τ, C • ∫ t in 0..τ, f (map b θ s t) := by
  obtain ⟨F, hF, he, hi⟩ := descent hf
  rw [hi, probTwo hF]
  refine intervalIntegral.integral_congr (fun θ h => ?_)
  rw [uIcc_of_le Real.pi_pos.le] at h
  have he' s : F (turn (S2.longitude s (Real.cos θ))) =
      C • ∫ t in 0..τ, f (pair θ t (s-t)) := by
    rw [← pairQ h, he]
    exact congrArg _ (intervalIntegral.integral_congr fun t _ => congrArg f (pair_ax θ s t))
  simp_rw [he']
  rw [shear b hf]

variable [Zoom]

def kmap (b : Bool) (θ s t : K) := if b then kHopf θ s t else kHopfPair θ s t

lemma pairRead {a b c : K} {x y z : Hy ℝ} (h : Reads a x) (i : Reads b y) (j : Reads c z) :
    Reads (kHopfPair a b c) (pair x y z) := by
  have r := h.div (.ofNat 2) (by norm_num)
  intro k
  fin_cases k
  · exact (r.cos.mul i.sin).neg
  · exact (r.sin.mul j.sin).neg
  · exact r.sin.mul j.cos
  · exact r.cos.mul i.cos

lemma mapRead {a b c : K} {x y z : Hy ℝ} (m)
    (h : Reads a x) (i : Reads b y) (j : Reads c z) :
    Reads (kmap m a b c) (map m x y z) := by
  cases m
  · exact pairRead h i j
  · exact pairRead h j (i.sub j)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B E] [RepsCart B E] [RenderIntegrationTheory]

local notation "κ" => (2 * K.pi)⁻¹

lemma avgRead {f : K → B} {g : Hy (ℝ → E)} (hm : ModelsOn f g univ)
    (hc : Ev (Continuous g)) :
    Reads (κ • ∫ᶻ t in 0..2 * K.pi, f t) (C • ∫ t in 0..τ, g t) :=
  (twoPi.inv (mul_pos (by norm_num) K.pi_pos).ne').smul
    (readInt .zero twoPi (.of_forall (fun [_] => by positivity))
      (hc.mono fun h => h.continuousOn) (fun _ _ hx _ => hm trivial hx))

variable [KBridgeTheory]

lemma hopf [FiniteDimensional ℝ E] (m) {f : KS3 → B} (hf : Lifts f) :
    integralZ kProb3 f = ∫ᶻ θ in 0..K.pi, (K.sin θ / 2) • κ •
      ∫ᶻ s in 0..2*K.pi, κ • ∫ᶻ t in 0..2*K.pi, f (kmap m θ s t) := by
  obtain ⟨g, hm, hc⟩ := continuous_model_ksph hf
  let G : Hy (ℝ → ℝ → ℝ → E) := fun x y z => g (map m x y z)
  let H : Hy (ℝ → ℝ → E) := fun x y => C • ∫ z in 0..τ, G x y z
  refine (reads_kProb hm (hc.mono fun h => h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).eq (readInt
      (g := fun x => (Real.sin x / 2) • C • ∫ y in 0..τ, H x y)
      .zero (.real _) (.of_forall Real.pi_pos.le) ?_ ?_) (hc.mono fun h => formula m h)
  · filter_upwards [hc] with _ h
    have hd : Continuous (Function.uncurry H) :=
      ctwo (g := G) (cval m h (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd)
    exact ((Real.continuous_sin.div_const _).smul (contAvg hd)).continuousOn
  · intro θ x hx _
    refine (hx.sin.div (.ofNat 2) (by norm_num)).smul (avgRead (g := H x) ?_ ?_)
    · intro s _ y hy
      exact avgRead (g := G x y) (fun _ _ _ hz => hm trivial (mapRead m hx hy hz))
        (hc.mono fun h => cval m h (continuous_const (y := x)) (continuous_const (y := y)) continuous_id)
    · exact hc.mono fun h => contAvg (g := G x)
        (cval m h (continuous_const (y := x)) continuous_fst continuous_snd)

omit [Zoom] in
public theorem makeHopfTheory : KHopfTheory where
  kProb_hopfPair := fun [_] {B} _ _ _ _ _ {_} _ => viaNorm B (hopf false)
  kProb_hopf := fun [_] {B} _ _ _ _ _ {_} _ => viaNorm B (hopf true)

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KmanCalc.makeHopfTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KmanCalc
