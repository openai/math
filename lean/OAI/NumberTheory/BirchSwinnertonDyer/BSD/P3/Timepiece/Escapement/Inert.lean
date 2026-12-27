module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import Mathlib.Topology.LocallyConstant.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory
open scoped ENNReal

namespace BSD.P3.Timepiece.Escapement
open P2
variable {p : Nat.Primes}

open WeilGroup

/-- Degree-zero slice of the local Weil group. -/
def inert (p : Nat.Primes) : Subgroup (WeilGroup p) :=
  degree.ker

instance : SecondCountableTopology (WeilGroup p) :=
  deck_isClosedEmbedding.isEmbedding.secondCountableTopology

namespace inert

lemma mem {w : WeilGroup p} : w ∈ inert p ↔ w.deg = 0 :=
  Iff.rfl

@[simp] lemma deg_val (σ : inert p) : σ.val.deg = 0 := σ.2

instance : (inert p).Normal := by unfold inert; infer_instance

lemma isOpen : IsOpen (inert p : Set (WeilGroup p)) := isOpen_deg 0

instance : CompactSpace (inert p) := isCompact_iff_compactSpace.mp (isCompact_deg 0)

/-- Local Galois projection on the degree-zero slice. -/
def gal : inert p →ₜ* GalAbs ℚ_[p] :=
  WeilGroup.gal.comp ⟨(inert p).subtype, continuous_subtype_val⟩

lemma gal_injective : Function.Injective (gal (p := p)) := fun _ _ h =>
  Subtype.ext <| WeilGroup.ext h (by simp)

lemma gal_range : (gal (p := p)).range = localInertia ℚ_[p] := by
  ext g
  constructor
  · rintro ⟨σ,rfl⟩
    exact gal_mem _ σ.2
  · exact fun h => ⟨⟨ofInertia ⟨g,h⟩,rfl⟩,rfl⟩

/-- Pullback of upper numbering; constant on the tame range (-∞,0]. -/
def upper (p : Nat.Primes) (u : ℝ) : Subgroup (inert p) :=
  (localUpper ℚ_[p] u).comap gal.toMonoidHom

lemma map_upper (p : Nat.Primes) (u : ℝ) :
    (upper p u).map gal.toMonoidHom = localUpper ℚ_[p] u := by
  apply Subgroup.map_comap_eq_self
  rw [gal_range]
  exact localUpper_le_inertia _ _

lemma upper_nonpos {u : ℝ} (hu : u ≤ 0) : upper p u = ⊤ := by
  rw [upper, localUpper_nonpos _ hu, ← gal_range]
  exact top_unique fun x _ => ⟨x,rfl⟩

lemma upper_anti (p : Nat.Primes) : Antitone (upper p) :=
  fun _ _ h => Subgroup.comap_mono (antitone_localUpper _ h)

instance (u : ℝ) : (upper p u).Normal := by
  unfold upper
  infer_instance

open scoped LocalNorm in
instance (u : ℝ) : CompactSpace (upper p u) := by
  have h : IsClosed (localUpper ℚ_[p] u : Set (GalAbs ℚ_[p])) := by
    rw [localUpper, Subgroup.coe_iInf]
    exact isClosed_iInter fun L =>
      (toFinite (localUpperOver ℚ_[p] L u : Set Gal(L/ℚ_[p]))).isClosed.preimage
        (GalAbs.quotient L.val).continuous
  exact isCompact_iff_compactSpace.mp (h.preimage gal.continuous).isCompact

end inert

/-- Deck color of inertia at one global level. -/
def color (p : Nat.Primes) (F : Level) : inert p →ₜ* F.G where
  toFun σ := F.res (deck σ.val).g
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun := F.continuous_res.comp <| TimeType.continuous_g.comp
    (deck.continuous.comp continuous_subtype_val)

lemma color_apply (F : Level) (σ : inert p) : color p F σ = F.res (deck σ.val).g := rfl

lemma map_color (p : Nat.Primes) (F : Level) (u : ℝ) :
    (inert.upper p u).map (color p F).toMonoidHom =
      ((ratPlace p).over F.toIntermediateField.val).upper ℚ u := by
  have : (color p F).toMonoidHom = (GalAbs.quotient F.toIntermediateField.val).toMonoidHom.comp
      ((ratPlace p).loc.toMonoidHom.comp inert.gal.toMonoidHom) := by
    ext σ x
    exact (Level.coe_res _ x).trans (GalAbs.quotient_apply F.toIntermediateField.val (deck σ.val).g x).symm
  refine Eq.trans ?_ (FPlace.map_absUpper (ratPlace p) F.toIntermediateField.val u)
  erw [this, FPlace.absUpper, ← inert.map_upper p u, Subgroup.map_map, Subgroup.map_map]
  rfl

lemma map_conj_color (p : Nat.Primes) (F : Level) (y : F.G) (u : ℝ) :
    (inert.upper p u).map ((MulAut.conj y).toMonoidHom.comp (color p F).toMonoidHom) =
      (y • (ratPlace p).over F.toIntermediateField.val).upper ℚ u := by
  rw [FPlace.upper_smul, ← Subgroup.map_map, map_color]

lemma color_isUpper (p : Nat.Primes) (F : Level) :
    Common.Herbrand.IsUpper (fun u => (inert.upper p u).map (color p F).toMonoidHom) := by
  simp_rw [map_color]
  exact FPlace.isUpper _ _

lemma color_ext {σ τ : inert p} (h : ∀ F, color p F σ = color p F τ) : σ = τ := by
  refine Subtype.ext <| deck_injective <| TimeType.ext (by simp) ?_
  ext x
  obtain ⟨F,hx⟩ := Level.exists_mem x
  let y : F := ⟨x,hx⟩
  have he : F.res (deck σ.val).g = F.res (deck τ.val).g := h F
  exact (Level.coe_res _ y).symm.trans (by rw [he, Level.coe_res])

lemma color_eq_of_le {F L : Level} (h : F ≤ L)
    {σ τ : inert p} (e : color p L σ = color p L τ) :
    color p F σ = color p F τ := by
  simpa only [color_apply, Level.restr_res] using congrArg (Level.restr h) e

abbrev Prof (p : Nat.Primes) := LocallyConstant (inert p) ℝ

variable {A : Type*}

/-- A function on inertia is resolved if it depends only on color at this level. -/
def resolved (F : Level) (f : inert p → A) : Prop :=
  ∀ σ τ, color p F σ = color p F τ → f σ = f τ

lemma resolved.mono {f : inert p → A} {F L : Level} (hf : resolved F f) (h : F ≤ L) :
    resolved L f := fun σ τ e => hf σ τ (color_eq_of_le h e)

lemma resolved.exists_eq {f : inert p → A} {F : Level}
    (hf : resolved F f) : ∃ g : F.G → A, ∀ σ, f σ = g (color p F σ) := by
  refine ⟨fun t => f (Function.invFun (color p F) t), fun σ => hf _ _ ?_⟩
  exact (Function.invFun_eq ⟨σ,rfl⟩).symm

lemma resolved.isLocallyConstant {f : inert p → A} {F : Level}
    (hf : resolved F f) : IsLocallyConstant f := by
  obtain ⟨g,hg⟩ := hf.exists_eq
  rw [funext hg]
  exact fun S => (isOpen_discrete (g ⁻¹' S)).preimage (color p F).continuous

lemma eventually_resolved_of_lc {f : inert p → A} (hf : IsLocallyConstant f) :
    ∀ᶠ F in atTop, resolved F f := by
  suffices ∃ F, resolved F f by
    obtain ⟨F,h⟩ := this
    exact (eventually_ge_atTop F).mono fun _ => h.mono
  by_contra! h
  let S (F : Level) := {x : inert p × inert p |
    color p F x.1 = color p F x.2 ∧ f x.1 ≠ f x.2}
  suffices ∃ x, ∀ F, x ∈ S F by
    obtain ⟨⟨σ,τ⟩,hστ⟩ := this
    have : σ = τ := color_ext fun F => (hστ F).1
    exact (hστ (Classical.ofNonempty)).2 (congrArg f this)
  refine compact_exists S ?_ ?_ ?_
  · intro F
    have hop := (hf.comp_continuous continuous_fst).prodMk
      (hf.comp_continuous continuous_snd) {y | y.1 = y.2}
    have hcl := isClosed_eq ((color p F).continuous.comp continuous_fst)
      ((color p F).continuous.comp continuous_snd)
    exact hcl.inter hop.isClosed_compl
  · exact fun _ _ h _ hx => ⟨color_eq_of_le h hx.1, hx.2⟩
  · unfold resolved at h
    push Not at h
    intro F
    obtain ⟨σ,τ,hστ⟩ := h F
    exact ⟨(σ,τ), hστ⟩

lemma eventually_resolved (f : Prof p) : ∀ᶠ F in atTop, resolved F f :=
  eventually_resolved_of_lc f.isLocallyConstant

lemma inert.upper_isUpper {G : Type*} [Group G] (φ : inert p →* G)
    (hφ : IsLocallyConstant φ) :
    Common.Herbrand.IsUpper (fun u => (upper p u).map φ) := by
  obtain ⟨F,hF⟩ := (eventually_resolved_of_lc hφ).exists
  let π := (color p F).toMonoidHom
  have mono {H K : Subgroup (inert p)} (h : H.map π ≤ K.map π) :
      H.map φ ≤ K.map φ := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨k,hk,e⟩ := h ⟨g,hg,rfl⟩
    exact ⟨k,hk,hF _ _ e⟩
  refine ⟨fun _ _ h => Subgroup.map_mono (upper_anti p h), ?_, ?_, ?_⟩
  · intro r hr
    rw [upper_nonpos hr, upper_nonpos le_rfl]
  · intro r
    obtain ⟨t,h,ht⟩ := (color_isUpper p F).locally_left r
    exact ⟨t,h,fun s hs => le_antisymm (mono (ht s hs).le) (mono (ht s hs).ge)⟩
  · filter_upwards [(color_isUpper p F).eventually_bot] with r hr
    exact bot_unique <| (mono (hr.le.trans bot_le) (K := ⊥)).trans (by simp)

open TimeType (haarProb) in
lemma inert.comap_volume :
    Measure.comap (fun σ : inert p => σ.val) volume = haarProb _ := by
  have h : Topology.IsOpenEmbedding (inert p).subtype := isOpen.isOpenEmbedding_subtypeVal
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) volume h
  have : IsProbabilityMeasure (Measure.comap (inert p).subtype volume) := by
    constructor
    rw [h.measurableEmbedding.comap_apply, image_univ]
    change volume (range (Subtype.val : ↥(inert p : Set (WeilGroup p)) → _)) = 1
    rw [Subtype.range_coe]
    exact volume_deg_zero
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (Measure.comap (inert p).subtype volume) _

open TimeType (haarProb) in
lemma inert.lintegral_veil (f : WeilGroup p → ℝ≥0∞) (hf : ∀ w, w ∉ inert p → f w = 0) :
    ∫⁻ w, f w = ∫⁻ σ : inert p, f σ.val ∂haarProb _ := by
  symm
  rw [← comap_volume]
  exact (lintegral_subtype_comap isOpen.measurableSet f).trans
    (setLIntegral_eq_of_support_subset fun w h => by
      by_contra h'
      exact h (hf w h'))

namespace Prof

instance : DistribLattice (Prof p) :=
  letI := PartialOrder.lift (fun f : Prof p => (f : inert p → ℝ)) DFunLike.coe_injective
  letI : Max (Prof p) := ⟨fun f g => ⟨_, (f.isLocallyConstant.prodMk g.isLocallyConstant).comp
    (fun x => max x.1 x.2)⟩⟩
  letI : Min (Prof p) := ⟨fun f g => ⟨_, (f.isLocallyConstant.prodMk g.isLocallyConstant).comp
    (fun x => min x.1 x.2)⟩⟩
  Function.Injective.distribLattice _ DFunLike.coe_injective Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def {f g : Prof p} : f ≤ g ↔ ∀ σ, f σ ≤ g σ := Iff.rfl

@[simp] lemma sup_apply (f g : Prof p) (σ : inert p) : (f ⊔ g) σ = max (f σ) (g σ) := rfl
@[simp] lemma inf_apply (f g : Prof p) (σ : inert p) : (f ⊓ g) σ = min (f σ) (g σ) := rfl

instance : IsOrderedAddMonoid (Prof p) where
  add_le_add_left _ _ h _ σ := add_le_add_left (h σ) _

instance : PosSMulMono ℝ (Prof p) :=
  ⟨fun _ ha _ _ h σ => smul_le_smul_of_nonneg_left (h σ) ha⟩

end Prof

open scoped Classical in
/-- Extend by zero to the whole Weil group. -/
def outProf (f : Prof p) (w : WeilGroup p) : ℝ :=
  if h : w ∈ inert p then f ⟨w,h⟩ else 0

lemma outProf_of_mem (f : Prof p) {w : WeilGroup p} (hw : w ∈ inert p) :
    outProf f w = f ⟨w,hw⟩ := _root_.dite_eq_left hw

@[simp] lemma outProf_val (f : Prof p) (σ : inert p) : outProf f σ = f σ :=
  outProf_of_mem f σ.2

lemma outProf_of_notMem (f : Prof p) {w : WeilGroup p} (hw : w ∉ inert p) : outProf f w = 0 :=
  _root_.dite_eq_right hw

@[simp] lemma outProf_add (f g : Prof p) (w : WeilGroup p) :
    outProf (f+g) w = outProf f w + outProf g w := by
  simp only [outProf]
  split <;> simp

@[simp] lemma outProf_smul (a : ℝ) (f : Prof p) (w : WeilGroup p) :
    outProf (a • f) w = a * outProf f w := by
  simp only [outProf]
  split <;> simp

@[simp] lemma outProf_zero (w : WeilGroup p) : outProf 0 w = 0 := by simp [outProf]

lemma outProf_mono {f g : Prof p} (h : f ≤ g) (w : WeilGroup p) :
    outProf f w ≤ outProf g w := by
  simp only [outProf]
  split
  · exact h _
  · exact le_rfl

lemma outProf_nonneg {f : Prof p} (h : 0 ≤ f) (w : WeilGroup p) : 0 ≤ outProf f w := by
  simpa using outProf_mono h w

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
