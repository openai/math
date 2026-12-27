module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS

/-!
# Peter–Weyl from coefficient density

* Topology of conjugacy classes.
* Averaging over conjugacy classes. For irreducibles, coefficients
  average to multiples of the character by Schur.
* If coefficients of a family of semisimple representations span
  a dense space then: every irreducible occurs; characters span
  densely on conjugacy classes and separate classes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace Separate

open MeasureTheory TopologicalSpace Topology Module
open scoped RepNotation

variable {G : Type} [Group G] [TopologicalSpace G]

lemma class_quot : IsQuotientMap (ConjClasses.mk : G → _) :=
  ⟨⟨rfl⟩, ConjClasses.mk_surjective⟩

scoped instance [CompactSpace G] : CompactSpace (ConjClasses G) :=
  ConjClasses.mk_surjective.compactSpace class_quot.continuous

scoped instance : BorelSpace (ConjClasses G) := ⟨rfl⟩

variable [IsTopologicalGroup G]

lemma class_open : IsOpenQuotientMap (ConjClasses.mk : G → _) := by
  refine ⟨class_quot.surjective, class_quot.continuous, fun s hs => class_quot.isOpen_preimage.mp ?_⟩
  have : ConjClasses.mk ⁻¹' (ConjClasses.mk '' s) =
      ⋃ g : G, (fun x => g * x * g⁻¹) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    simp [eq_comm (b := ConjClasses.mk x), ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  rw [this]
  exact isOpen_iUnion fun _ => hs.preimage (by fun_prop)

scoped instance [SecondCountableTopology G] : SecondCountableTopology (ConjClasses G) :=
  class_open.secondCountableTopology

variable [CompactSpace G]

scoped instance [T2Space G] : T2Space (ConjClasses G) := by
  rw [t2Space_iff_of_isOpenQuotientMap class_open]
  convert (isCompact_range
    (f := fun p : G × G => (p.1, p.2 * p.1 * p.2⁻¹)) (by fun_prop)).isClosed using 1
  ext ⟨_, _⟩
  simp [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]

def classLift (f : C(G, ℂ)) (h : ∀ g x, f (g*x*g⁻¹) = f x) :
    C(ConjClasses G, ℂ) where
  toFun := Quotient.lift f (fun a b (e : IsConj a b) => by
    obtain ⟨g, rfl⟩ := isConj_iff.mp e
    exact (h g a).symm)
  continuous_toFun := class_quot.continuous_iff.mpr f.continuous

variable [MeasurableSpace G] [BorelSpace G]

private lemma integ (f : C(G, ℂ)) : Integrable f (haarProb G) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma norm_integ (f : C(G, ℂ)) : ‖∫ x, f x ∂haarProb G‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := haarProb G)
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

private def haarIntegral : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
  { toFun := fun f => ∫ x, f x ∂haarProb G
    map_add' := fun f g => integral_add (integ f) (integ g)
    map_smul' := fun z f => integral_smul z (⇑f) }
  1 (fun f => (norm_integ f).trans_eq (one_mul _).symm)

private def orbit (f : C(G, ℂ)) : C(G, C(G, ℂ)) :=
  ContinuousMap.curry ⟨fun p => f (p.2 * p.1 * p.2⁻¹), by fun_prop⟩

private def ave (f : C(G, ℂ)) : C(ConjClasses G, ℂ) :=
  classLift ⟨fun x => haarIntegral (orbit f x), haarIntegral.continuous.comp (orbit f).continuous⟩
    (fun g x => by
      change (∫ y, f (y * (g*x*g⁻¹) * y⁻¹) ∂haarProb G)
          = ∫ y, f (y * x * y⁻¹) ∂haarProb G
      simpa [mul_assoc] using integral_mul_right_eq_self (μ := haarProb G)
        (fun y => f (y * x * y⁻¹)) g)

private def avg : C(G, ℂ) →L[ℂ] C(ConjClasses G, ℂ) := LinearMap.mkContinuous
  { toFun := ave
    map_add' f g := by
      ext x
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective x
      exact map_add haarIntegral (orbit f x) (orbit g x)
    map_smul' z f := by
      ext x
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective x
      exact map_smul haarIntegral z (orbit f x) }
  1 (fun f => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective x
    exact (norm_integ (orbit f x)).trans
      ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => f.norm_coe_le_norm _)))

private lemma avg_mk (f : C(G, ℂ)) (x) :
    avg f (ConjClasses.mk x) = ∫ g, f (g * x * g⁻¹) ∂haarProb G := rfl

private lemma surj_avg : Function.Surjective (avg (G := G)) := by
  intro f
  refine ⟨⟨_, f.continuous.comp class_quot.continuous⟩, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective x
  rw [avg_mk]
  have e (g : G) : ConjClasses.mk (g * x * g⁻¹) = ConjClasses.mk x :=
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm
  simp [e]

def ContinuousCoeff (V : Rho G) : Prop :=
  ∀ (x : V) (e : Dual ℂ V), Continuous (fun g => e (V.ρ g x))

variable {V W : Rho G}

def coefficient (h : ContinuousCoeff V) (x : V) (e : Dual ℂ V) : C(G, ℂ) :=
  ⟨_, h x e⟩

def character (h : ContinuousCoeff V) : C(ConjClasses G, ℂ) :=
  classLift ⟨_, V.continuous_char_of_coeff h⟩ V.char_conj

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma ContinuousCoeff.linHom (hv : ContinuousCoeff V) (hw : ContinuousCoeff W) :
    ContinuousCoeff (.of (V.ρ.linHom W.ρ)) := by
  let b := finBasis ℂ V
  intro x e
  change V →ₗ[ℂ] W at x
  change Dual ℂ (V →ₗ[ℂ] W) at e
  let F (g : G) := W.ρ g ∘ₗ x ∘ₗ V.ρ g⁻¹
  have cont (v : V) (w : Dual ℂ W) : Continuous fun g => w (F g v) := by
    refine (continuous_finsetSum Finset.univ (fun j _ =>
      ((hv v (b.coord j)).comp continuous_inv).smul (hw (x (b j)) w))).congr fun g => ?_
    simp only [Basis.coord_apply, Pi.smul_apply', Function.comp_apply, ← map_smul, ← map_sum,
      b.sum_repr]
    rfl
  refine (continuous_finsetSum Finset.univ fun j _ =>
    cont (b j) (e.comp (LinearMap.smulRightₗ (b.coord j)))).congr fun g => ?_
  change ∑ j, e (LinearMap.smulRightₗ (b.coord j) (F g (b j))) = e (F g)
  rw [← map_sum]
  congr 1
  ext v
  rw [LinearMap.sum_apply]
  change ∑ j, b.repr v j • F g (b j) = F g v
  simp_rw [← map_smul, ← map_sum, b.sum_repr]

private lemma orthogonal (hv : ContinuousCoeff V) (hw : ContinuousCoeff W) :
    (∫ g : G, V.char g⁻¹ * W.char g ∂haarProb G) = V.homDim W := by
  let H := Rho.of (V.ρ.linHom W.ρ)
  simp_rw [show ∀ g, V.char g⁻¹ * W.char g = H.char g from fun g =>
    (V.ρ.char_linHom W.ρ g).symm]
  have : H.invDim = V.homDim W :=
    (Representation.invariantsEquivIntertwiningMap _ _).finrank_eq
  rw [H.integral_char _ (hv.linHom hw), this]

private lemma avg_coefficient (hv : ContinuousCoeff V) (hi : V.Irred)
    (x : V) (e : Dual ℂ V) :
    avg (coefficient hv x e) = (e x / V.dim) • character hv := by
  let H := Rho.of (V.ρ.linHom V.ρ)
  obtain ⟨P, -, hp⟩ := H.exists_haar_projector (haarProb G) (hv.linHom hv)
  ext y
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective y
  have : V.ρ.IsIrreducible := hi
  obtain ⟨c, hc⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
      (Representation.invariantsEquivIntertwiningMap V.ρ V.ρ (P (V.ρ g)))
  have hc' : (P (V.ρ g)).val = (c • LinearMap.id : End ℂ V) :=
    congrArg Representation.IntertwiningMap.toLinearMap hc.symm
  have proj (d : Dual ℂ (End ℂ V)) :
      (∫ h, d (V.ρ (h*g*h⁻¹)) ∂haarProb G) = c * d LinearMap.id := by
    have : ∀ h, V.ρ (h*g*h⁻¹) = H.ρ h (V.ρ g) := by
      intro h
      rw [map_mul, map_mul]
      rfl
    simp_rw [this]
    exact (hp _ _).trans ((congrArg d hc').trans (map_smul _ _ _))
  have tr : V.char g = c * V.dim := by
    have := proj (LinearMap.trace ℂ V)
    rw [LinearMap.trace_id] at this
    change (∫ h, V.char (h*g*h⁻¹) ∂haarProb G) = _ at this
    simpa [Rho.dim, V.char_conj] using this
  rw [avg_mk]
  have hn : (V.dim : ℂ) ≠ 0 := by exact_mod_cast hi.pos_dim.ne'
  refine (proj (e.comp (LinearMap.applyₗ x))).trans ?_
  change c * e x = e x / V.dim * V.char g
  rw [tr]
  field_simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma span_irred (V : Rho G) (h : V.Semisimple)
    (p : V → Prop) (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (irr : ∀ (W : Rho G), W.Irred → ∀ i : W.ρ →ᵣ V.ρ, Function.Injective i → ∀ x, p (i x)) :
    ∀ x, p x := by
  induction V using (measure fun W : Rho G => W.dim).wf.induction with
  | h V ih =>
    by_cases h' : V.Irred
    · exact irr V h' (.id _) Function.injective_id
    rcases subsingleton_or_nontrivial V with _|_
    · exact fun x => Subsingleton.elim 0 x ▸ zero
    have : Nontrivial (Subrepresentation V.ρ) := ⟨⊤, ⊥, fun e =>
      top_ne_bot (congrArg Subrepresentation.toSubmodule e)⟩
    obtain ⟨P, hp₁, hp₂⟩ : ∃ P : Subrepresentation V.ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
      by_contra! hn
      exact h' ⟨fun x => or_iff_not_imp_left.mpr (hn x)⟩
    have rec' (Q : Subrepresentation V.ρ) (hq : Q ≠ ⊤) : ∀ x, p (Q.subtype x) := by
      have lt : (V.sub Q).dim < V.dim := Submodule.finrank_lt (s := Q.toSubmodule)
        (fun e => hq (Subrepresentation.toSubmodule_injective e))
      exact ih (V.sub Q) lt (h.sub Q) (fun x => p (Q.subtype x)) zero
        (fun _ _ => add _ _)
        (fun W h i hi => irr W h (Q.subtype.comp i) (Subtype.val_injective.comp hi))
    obtain ⟨Q, hPQ⟩ := Representation.IsSemisimpleRepresentation.complement h P
    have hq : Q ≠ ⊤ := by
      rintro rfl
      exact hp₁ (Subrepresentation.toSubmodule_injective
        ((inf_top_eq (a := P.toSubmodule)).symm.trans hPQ.inf_eq_bot))
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (show x ∈ _ from by
      rw [hPQ.sup_eq_top]; exact Submodule.mem_top)
    exact add _ _ (rec' P hp₂ ⟨a, ha⟩) (rec' Q hq ⟨b, hb⟩)

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma ContinuousCoeff.sub (hv : ContinuousCoeff V) (i : W.ρ →ᵣ V.ρ)
    (hi : Function.Injective i) : ContinuousCoeff W := by
  obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  intro x e
  exact (hv (i x) (e.comp p)).congr fun g => congrArg e
    ((congrArg p (i.comm g x).symm).trans (DFunLike.congr_fun hp _))

structure Peter (V : ℕ → Rho G) : Prop where
  cont d : ContinuousCoeff (V d)
  ss d : (V d).Semisimple
  dense : Dense (Submodule.span ℂ {f : C(G, ℂ) | ∃ d x e, f = coefficient (cont d) x e}
    : Set C(G, ℂ))

namespace Peter

variable {L : ℕ → Rho G}
private lemma chars (pw : Peter L) (P : Submodule ℂ C(ConjClasses G, ℂ))
    (h : ∀ (W : Rho G) (hw : ContinuousCoeff W), W.Irred →
      ∀ d (i : W.ρ →ᵣ (L d).ρ), Function.Injective i → character hw ∈ P) :
    Dense (P : Set C(ConjClasses G, ℂ)) := by
  refine (surj_avg.denseRange.dense_image avg.continuous pw.dense).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  change f ∈ P.comap avg.toLinearMap
  refine (Submodule.span_le.mpr ?_) hf
  rintro f ⟨d, x, e, rfl⟩
  let hv := pw.cont d
  refine span_irred (L d) (pw.ss d) (fun x => avg (coefficient hv x e) ∈ P) ?_ ?_ ?_ x
  · rw [show coefficient hv 0 e = 0 from ContinuousMap.ext fun _ => by simp [coefficient],
      map_zero]
    exact P.zero_mem
  · intro x y hx hy
    rw [show coefficient hv (x+y) e = coefficient hv x e + coefficient hv y e from
      ContinuousMap.ext fun _ => by simp [coefficient], map_add]
    exact P.add_mem hx hy
  · intro W hi i inj x
    rw [show coefficient hv (i x) e = coefficient (hv.sub i inj) x (e.comp i.toLinearMap)
      from ContinuousMap.ext fun g => congrArg e (i.comm g x).symm, avg_coefficient _ hi]
    exact P.smul_mem _ (h W _ hi d i inj)

lemma occurs (pw : Peter L) (hi : V.Irred) (hv : ContinuousCoeff V) :
    ∃ (d : ℕ) (i : V.ρ →ᵣ (L d).ρ), Function.Injective i := by
  let f : C(G, ℂ) := ⟨_, (V.continuous_char_of_coeff hv).comp continuous_inv⟩
  let r : C(ConjClasses G, ℂ) →L[ℂ] ℂ :=
    haarIntegral ∘L ContinuousLinearMap.mul ℂ _ f ∘L
      ContinuousMap.compCLM ℂ ℂ ⟨_, class_quot.continuous⟩
  by_contra! hn
  have hd : Dense (r.ker : Set C(ConjClasses G, ℂ)) := by
    refine pw.chars _ fun W hw hW d i inj => show r (character hw) = 0 from
      (orthogonal hv hw).trans ?_
    have ne : ¬ V.Iso W := fun ⟨e⟩ =>
      hn d (i.comp e.toIntertwiningMap) (inj.comp e.toLinearEquiv.injective)
    rw [hi.homDim hW, _root_.ite_eq_right ne, Nat.cast_zero]
  have hz : r (character hv) = 0 := closure_minimal Set.Subset.rfl
    r.isClosed_ker (hd _)
  rw [show r (character hv) = _ from orthogonal hv hv, hi.homDim_self] at hz
  simp at hz

lemma dense_of_chars (pw : Peter L) (P : Submodule ℂ C(ConjClasses G, ℂ))
    (h : ∀ (W : Rho G) (hw : ContinuousCoeff W), W.Irred → character hw ∈ P) :
    Dense (P : Set C(ConjClasses G, ℂ)) :=
  pw.chars P (fun _ _ hw _ _ _ => h _ _ hw)

lemma conj [T2Space G] (pw : Peter L) (x y : G)
    (h : ∀ W : Rho G, W.Irred → ContinuousCoeff W → W.char x = W.char y) :
    IsConj x y := by
  let r : C(ConjClasses G, ℂ) →L[ℂ] ℂ :=
    ContinuousMap.evalCLM ℂ (ConjClasses.mk x) - ContinuousMap.evalCLM ℂ (ConjClasses.mk y)
  have hd := pw.dense_of_chars r.ker (fun W hw hi => sub_eq_zero.mpr (h W hi hw))
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  by_contra! hn
  obtain ⟨f, hx, hy, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hn)
  have : (f (ConjClasses.mk x) : ℂ) - (f (ConjClasses.mk y) : ℂ) = 0 :=
    closure_minimal Set.Subset.rfl r.isClosed_ker
      (hd ⟨_, Complex.continuous_ofReal.comp f.continuous⟩)
  simp [hx rfl, hy rfl] at this

end Peter
end Separate
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
