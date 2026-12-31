module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirror.Fan
public import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import Mathlib.FieldTheory.Galois.Infinite

/-!
Reading Hodge labels on smooth period fibers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Mirror

open _root_.Matrix Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

variable {X : FRep (QpBar p) G} (r : Mirror p G)
variable {I : Type} [Fintype I] [DecidableEq I]
variable (b : Module.Basis I (QpBar p) X) (σ : Gp p)

def see : QpBar p →+* BdR p := (algebraMap _ _).comp σ.toAlgHom.toRingHom

def showAt : G →* Sq p I := (see σ).mapMatrix.toMonoidHom.comp (X.toMatrix b)

open scoped TensorProduct

def seeVec : PT ℚ_[p] (QpBar p) X (BdR p) →+ (I → BdR p) where
  toFun x i := barEval (BdR p) σ (PT.coords b x i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def spot : fixedBase r.i →ₐ[ℚ_[p]] QpBar p := σ.symm.toAlgHom.comp (fixedBase r.i).val

section
omit [TopologicalSpace G] [DecidableEq I]

lemma seeVec_def (x) (i) :
    seeVec b σ x i = barEval (BdR p) σ (PT.coords b x i) := rfl

lemma seeVec_rmul (a : BdR p) (x) :
    seeVec b σ (PT.rmul ℚ_[p] _ X a x) = a • seeVec b σ x := by
  funext i
  rw [seeVec_def, PT.coords_rmul, map_mul, barEval_tmul, map_one, map_one, one_mul]
  rfl

lemma seeVec_smul (a : QpBar p) (x) :
    seeVec b σ (a • x) = see σ a • seeVec b σ x := by
  have h : PT.coords b (a • x) = a • PT.coords b x :=
    map_smul ((PT.coords b).restrictScalars (QpBar p)) _ _
  funext i
  rw [seeVec_def, h, Pi.smul_apply, barEval_smul]
  rfl

lemma seeVec_surjective : Function.Surjective (seeVec b σ) := by
  intro v
  obtain ⟨x, h⟩ := (PT.coords b).surjective (fun i => (1 : QpBar p) ⊗ₜ[ℚ_[p]] v i)
  exact ⟨x, funext fun i => by rw [seeVec_def, h, barEval_tmul, map_one, map_one, one_mul]⟩

end

omit [DecidableEq I] in
/-- Off-spot components vanish. -/
lemma unlit {τ : fixedBase r.i→ₐ[ℚ_[p]]QpBar p} (hne : τ ≠ r.spot σ)
    {x} (hx : x ∈ X.DdRFiber r.i τ) :
    seeVec b σ x = 0 := by
  by_contra hn
  apply hne
  ext c
  have he : PT.rmul ℚ_[p] (QpBar p) X (BdR.base r.i c) x = τ c • x := hx.2 c
  apply (see σ).injective
  rw [← smul_left_inj hn, ← seeVec_smul, ← he, seeVec_rmul]
  rw [show see σ (r.spot σ c) = BdR.base r.i c from
    congrArg (algebraMap _ (BdR p)) (σ.apply_symm_apply c.val)]

variable [PeriodRingFacts]

lemma move (g : G) (x : QpBar p ⊗[ℚ_[p]] BdR p) :
    barEval (BdR p) (r.i g * σ) (((BdR.rep r.i) g).baseChange (QpBar p) x)
      = r.op g (barEval (BdR p) σ x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, barEval_tmul, barEval_tmul, map_mul]
    change _ = (r.i g • algebraMap _ (BdR p) (σ a)) * _
    rw [BdR.smul_bar]
    rfl

lemma moveVec (g : G) {x} (hx : x ∈ X.DdR r.i) :
    showAt b (r.i g * σ) g *ᵥ (r.op g ∘ seeVec b σ x) = seeVec b (r.i g * σ) x := by
  funext i
  nth_rw 2 [← hx g]
  rw [seeVec_def, X.coords_diag, mulVec, mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, r.move, map_apply, barEval_algebraMap]
  rfl

omit [PeriodRingFacts] in
lemma seeLC (x : QpBar p ⊗[ℚ_[p]] BdR p) :
    ∀ᶠ s in 𝓝 σ, barEval (BdR p) s x = barEval (BdR p) σ x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => filter_upwards [ih, jh]; intros; rw [map_add, map_add]; congr 1
  | tmul a b =>
    filter_upwards [(continuous_const.mul continuous_id).tendsto σ
      ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) a).mem_nhds (show σ⁻¹ * σ ∈ _ from by
        rw [inv_mul_cancel]; exact one_smul _ _))] with s hs
    rw [barEval_tmul, barEval_tmul]
    have h : σ.symm (s a) = a := hs
    rw [σ.symm_apply_eq] at h
    rw [h]

lemma calmVec {x} (hx : x ∈ X.DdR r.i) :
    ∀ᶠ g in 𝓝 1, showAt b σ g *ᵥ (r.op g ∘ seeVec b σ x) = seeVec b σ x := by
  have h : Tendsto (fun g => (r.i g)⁻¹ * σ) (𝓝 1) (𝓝 σ) := by
    simpa using! (r.continuous.inv.mul (continuous_const (y := σ))).tendsto 1
  have he : ∀ᶠ s in 𝓝 σ, seeVec b s x = seeVec b σ x :=
    (eventually_all.mpr (fun j => seeLC σ (PT.coords b x j))).mono fun _ hs => funext hs
  filter_upwards [h.eventually he] with g hg
  have := r.moveVec b ((r.i g)⁻¹ * σ) g hx
  rwa [mul_inv_cancel_left, hg] at this

omit [PeriodRings] [PeriodRingFacts] in
private lemma orbit (s : Gp p) (h : r.spot σ = r.spot s) :
    ∃ g, s = r.i g * σ := by
  have hm : s * σ⁻¹ ∈ (fixedBase r.i).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h' : σ.symm x = s.symm x := DFunLike.congr_fun h ⟨x, hx⟩
    exact (congrArg s h').trans (s.apply_symm_apply _)
  have eq : (fixedBase r.i).fixingSubgroup = r.i.range :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨r.i.range, r.i.range.isClosed_of_isOpen r.isOpen.isOpen_range⟩
  rw [eq] at hm
  obtain ⟨g, e⟩ := hm
  exact ⟨g, by rw [e, inv_mul_cancel_right]⟩

omit [TopologicalSpace G] [PeriodRingFacts] in
lemma showAt_level (g : G) : Level (showAt b σ g) 0 := fun _ _ => BdR.bar_mem_fil _

lemma fiber_fil {x} (hx : x ∈ X.DdRFiber r.i (r.spot σ)) (n : ℤ) :
    x ∈ PT.fil p (QpBar p) X n ↔ ∀ j, seeVec b σ x j ∈ BdR.fil p n := by
  rw [PT.mem_fil_eval b]
  refine ⟨fun h j => h j σ, fun h j s => ?_⟩
  change seeVec b s x j ∈ _
  by_cases he : r.spot σ = r.spot s
  · obtain ⟨g, rfl⟩ := r.orbit σ s he
    rw [← r.moveVec b σ g hx.1]
    refine Submodule.sum_mem _ fun k _ => ?_
    simpa only [zero_add] using! BdR.mul_mem_fil (showAt_level b (r.i g * σ) g j k)
      (BdR.smul_mem_fil (r.i g) (h k))
  · rw [r.unlit b s he hx]; exact Submodule.zero_mem _

omit [DecidableEq I] in
lemma fiber_gens (h : X.DRAdmissible r.i) (P : Submodule (BdR p) (I → BdR p))
    (hP : ∀ x ∈ X.DdRFiber r.i (r.spot σ), seeVec b σ x ∈ P)
    (v : I → BdR p) : v ∈ P := by
  obtain ⟨x, rfl⟩ := seeVec_surjective b σ v
  have hi := r.isOpen.isOpen_range
  have := fixedBase.finite hi
  change X.Admissible (BdR.rep r.i) at h
  induction x using h.induction with
  | add _ _ ih jh => rw [map_add]; exact P.add_mem ih jh
  | period a y hy =>
    rw [seeVec_rmul]
    apply P.smul_mem
    rw [← PT.sum_project (BdR.base r.i) y, map_sum]
    refine P.sum_mem fun τ _ => ?_
    have hm : PT.project (BdR.base r.i) τ y ∈ X.DdRFiber r.i τ := by
      refine ⟨?_, PT.project_mem (BdR.base r.i) τ y⟩
      exact PT.project_mem_of_stable (BdR.base r.i)
        (h.comparison (BdR.regular hi)).const τ hy
    by_cases e : τ = r.spot σ
    · subst τ; exact hP _ hm
    · rw [r.unlit b σ e hm]; exact P.zero_mem

lemma smooth_basis (h : X.DRAdmissible r.i) :
    ∃ (Y : Sq p I) (d : I → ℤ), IsUnit Y ∧ r.Calm (showAt b σ) Y ∧
      X.htLabels r.i (r.spot σ) = Finset.univ.val.map d ∧
      ∀ j n, (∀ k, Y k j ∈ BdR.fil p n) ↔ d j ≤ -n := by
  classical
  obtain ⟨c, d, hd, labels⟩ := h.fitted r.isOpen.isOpen_range (r.spot σ) b
  let Y : Sq p I := of fun i j => seeVec b σ (c j) i
  refine ⟨Y, _, ?_, ?_, labels, ?_⟩
  · refine Matrix.mulVec_surjective_iff_isUnit.mp (r.fiber_gens b σ h Y.mulVecLin.range ?_)
    rintro x hx
    change seeVec b σ ((⟨x, hx⟩ : X.DdRFiber r.i (r.spot σ)).val) ∈ _
    rw [← c.sum_repr ⟨x, hx⟩, Submodule.coe_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Submodule.coe_smul_of_tower, seeVec_smul]
    exact Submodule.smul_mem _ _ ⟨_, mulVec_single_one Y j⟩
  · filter_upwards [eventually_all.mpr fun j => r.calmVec b σ (c j).property.1] with g hg
    exact Matrix.ext fun i j => congrFun (hg j) i
  · intro j n
    change (∀ k, seeVec b σ (c j) k ∈ BdR.fil p n) ↔ _
    rw [← r.fiber_fil b σ (c j).property, neg_le_neg_iff]
    refine ⟨fun hj => ?_, fun hle => PT.fil_anti hle (hd.mem j)⟩
    by_contra! hn
    simpa using hd.vanishing (c j) hj j hn

lemma clear_of_dr (h : X.DRAdmissible r.i) : r.Clear (showAt b σ) := by
  obtain ⟨_, _, u, c, _⟩ := r.smooth_basis b σ h
  exact ⟨_, u, c⟩

def Top (m : Multiset ℤ) : Prop := 0 ∈ m ∧ ∀ i ∈ m, i ≤ 0

lemma sharp_of_top (h : X.DRAdmissible r.i)
    (ht : Top (X.htLabels r.i (r.spot σ))) : r.Sharp (showAt b σ) := by
  obtain ⟨Y, d, u, c, e, pole⟩ := r.smooth_basis b σ h
  refine ⟨Y, u, c, ?_⟩
  rw [e] at ht
  refine ⟨fun i j => (pole j 0).mpr (by simpa using ht.2 (d j) (by simp)) i, fun hn => ?_⟩
  obtain ⟨j, _, he⟩ := Multiset.mem_map.mp ht.1
  have := (pole j 1).mp (fun k => hn k j)
  omega

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.GCC
