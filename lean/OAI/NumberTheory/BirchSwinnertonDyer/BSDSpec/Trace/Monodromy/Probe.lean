module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Capsule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Moments of algebraic representations

Consider a family of tests — traces of algebraic representations —
on the compact form. Closed under products and conjugation.
If they see the identity, every nonzero continuous representation
maps nontrivially to one of the tests, by a positive bump and moments.
This also lets us extend to an algebraic representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P7.MON Filter Topology
open MeasureTheory Function
open scoped RepNotation

/-- Multiplicative, conjugation-stable family of continuous tests. -/
structure Probe {X : Type*} [TopologicalSpace X] {ι : Type*}
    (p : ι → X → ℂ) : Prop where
  cont (i : ι) : Continuous (p i)
  one : ∃ i, ∀ x, p i x = 1
  mul (i j : ι) : ∃ l, ∀ x, p l x = p i x * p j x
  star' (i : ι) : ∃ l, ∀ x, p l x = star (p i x)

namespace Probe

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {ι : Type*}
variable {p : ι → X → ℂ}

private lemma zero_of_separates (hp : Probe p)
    (hs : ∀ x y, x ≠ y → ∃ i, p i x ≠ p i y)
    (L : C(X, ℂ) →L[ℂ] ℂ) (h : ∀ i, L ⟨p i, hp.cont i⟩ = 0) (g : C(X, ℂ)) :
    L g = 0 := by
  let f (i : ι) : C(X, ℂ) := ⟨p i, hp.cont i⟩
  let S := Submodule.span ℂ (Set.range f)
  have gen (i) : f i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have h1 : 1 ∈ S := by
    obtain ⟨i, hi⟩ := hp.one
    exact (ContinuousMap.ext hi : f i = 1) ▸ gen i
  let A : StarSubalgebra ℂ C(X, ℂ) := {
    S with
    one_mem' := h1
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem c h1
    mul_mem' := by
      intro a b ha hb
      change a * b ∈ S
      refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ S)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
      · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        obtain ⟨l, hl⟩ := hp.mul i j
        exact (ContinuousMap.ext hl : f l = f i * f j) ▸ gen l
      · simp
      · simp
      · intro _ _ _ _ _ _ h₁ h₂; rw [add_mul]; exact S.add_mem h₁ h₂
      · intro _ _ _ _ _ _ h₁ h₂; rw [mul_add]; exact S.add_mem h₁ h₂
      · intro _ _ _ _ _ h₁; rw [smul_mul_assoc]; exact S.smul_mem _ h₁
      · intro _ _ _ _ _ h₁; rw [mul_smul_comm]; exact S.smul_mem _ h₁
    star_mem' := by
      intro a ha
      refine Submodule.span_induction (p := fun a _ => star a ∈ S) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, rfl⟩
        obtain ⟨l, hl⟩ := hp.star' i
        exact (ContinuousMap.ext hl : f l = star (f i)) ▸ gen l
      · simp
      · intro _ _ _ _ h₁ h₂; rw [star_add]; exact S.add_mem h₁ h₂
      · intro _ _ _ h₁; rw [star_smul]; exact S.smul_mem _ h₁
  }
  have hc : g ∈ closure (A : Set C(X, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A]
    · trivial
    · intro x y hxy
      obtain ⟨i, hi⟩ := hs x y hxy
      exact ⟨_, ⟨f i, gen i, rfl⟩, hi⟩
  have hz : S ≤ L.ker := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact closure_minimal hz L.isClosed_ker hc

/-- A continuous linear functional vanishing on tests vanishes on every
continuous function constant on the fibers. -/
lemma zero (hp : Probe p)
    (L : C(X, ℂ) →L[ℂ] ℂ) (h : ∀ i, L ⟨p i, hp.cont i⟩ = 0) (g : C(X, ℂ))
    (hg : ∀ x y, (∀ i, p i x = p i y) → g x = g y) :
    L g = 0 := by
  let f (x : X) (i : ι) := p i x
  have hf := continuous_pi hp.cont
  let q : C(X, Set.range f) := ⟨Set.rangeFactorization f, hf.subtype_mk _⟩
  have hq := q.continuous.isClosedMap.isQuotientMap q.continuous Set.rangeFactorization_surjective
  have : CompactSpace (Set.range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  let p' (i : ι) (x : Set.range f) := x.val i
  have hp' : Probe p' := {
    cont := fun i => (continuous_apply i).comp continuous_subtype_val
    one := hp.one.imp fun _ hi => hq.surjective.forall.mpr hi
    mul := fun i j => (hp.mul i j).imp fun _ hi => hq.surjective.forall.mpr hi
    star' := fun i => (hp.star' i).imp fun _ hi => hq.surjective.forall.mpr hi
  }
  have hs : ∀ x y, x ≠ y → ∃ i, p' i x ≠ p' i y :=
    fun _ _ hxy => not_forall.mp fun h => hxy (Subtype.ext (funext h))
  have fact : FactorsThrough g q := fun {x y} h => hg x y fun i => congrArg (p' i) h
  rw [← hq.lift_comp g fact]
  exact hp'.zero_of_separates hs (L.comp (q.compCLM ℂ ℂ)) (fun i => h i) _

end Probe

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

lemma average_int (f : C(X, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Integral for a probability on a compact space. -/
def average : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun f := ∫ x, f x ∂μ
    map_add' f g := integral_add (average_int μ f) (average_int μ g)
    map_smul' c f := integral_smul c (⇑f)
  } 1 fun f => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall f.norm_coe_le_norm)

lemma average_apply (f : C(X, ℂ)) : average μ f = ∫ x, f x ∂μ := rfl

/-- Test near a singleton fiber, via a positive bump. -/
lemma Probe.detect {ι : Type*} {p : ι → X → ℂ} (hp : Probe p) [μ.IsOpenPosMeasure]
    (o : X) (hs : ∀ x : X, (∀ i, p i x = p i o) → x = o)
    (f : C(X, ℂ)) (hpos : 0 < (f o).re) :
    ∃ i, (∫ x, f x * p i x ∂μ) ≠ 0 := by
  let q (x : X) (i : ι) := p i x
  let r := Set.rangeFactorization q
  have hq := continuous_pi hp.cont
  have hr : Continuous r := hq.subtype_mk _
  have : CompactSpace (Set.range q) := isCompact_iff_compactSpace.mp (isCompact_range hq)
  let s := {x | (f x).re ≤ 0}
  have hclosed : IsClosed s := isClosed_le (Complex.continuous_re.comp f.continuous) continuous_const
  have hd : Disjoint (r '' s) {r o} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨x, hx, he⟩
    obtain rfl := hs x (fun i => congrArg (fun y => y.val i) he)
    exact not_le_of_gt hpos hx
  obtain ⟨u, hu, ho, hn⟩ := exists_continuous_zero_one_of_isClosed
    (hr.isClosedMap _ hclosed) isClosed_singleton hd
  let g : C(X, ℂ) := ⟨_, Complex.continuous_ofReal.comp (u.continuous.comp hr)⟩
  let L := (average μ).comp (ContinuousLinearMap.mul ℂ _ f)
  by_contra! h0
  have hz : ∫ x, (f * g) x ∂μ = 0 :=
    hp.zero L (fun i => h0 i) g (fun _ _ h => congrArg (fun y => (u y : ℂ))
      (Subtype.ext (funext h)))
  have hr' (x) : ((f * g) x).re = (f x).re * u (r x) := by
    simp [g]
  have hp' : 0 < ∫ x, Complex.reCLM ((f * g) x) ∂μ := by
    have hc := Complex.reCLM.continuous.comp (f * g).continuous
    refine integral_pos_of_integrable_nonneg_nonzero (x := o) hc
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_ ?_
    · intro x
      change 0 ≤ ((f * g) x).re
      rw [hr']
      by_cases hx : (f x).re ≤ 0
      · have : u (r x) = 0 := hu ⟨x, hx, rfl⟩
        simp [this]
      · exact mul_nonneg (not_le.mp hx).le (hn _).1
    · change ((f * g) o).re ≠ 0
      rw [hr', show u (r o) = 1 from ho rfl, mul_one]
      exact hpos.ne'
  rw [ContinuousLinearMap.integral_comp_comm _ (average_int _ _), hz, map_zero] at hp'
  exact lt_irrefl _ hp'

end

section
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Continuity for topological (here compact) representations. -/
def Live (V : Rho G) : Prop := ∀ (x : V) (e : Module.Dual ℂ V), Continuous (fun g => e (V.ρ g x))

namespace Live
variable {V W : Rho G}

lemma sub (h : Live V) (P : Subrepresentation V.ρ) : Live (V.sub P) := by
  intro x e
  obtain ⟨f, hf⟩ := LinearMap.exists_extend e
  exact (h x f).congr fun g => LinearMap.congr_fun hf ((V.sub P).ρ g x)

lemma dual [IsTopologicalGroup G] (h : Live V) : Live V.dual := by
  intro e f
  obtain ⟨x, rfl⟩ := (Module.evalEquiv ℂ V).surjective f
  exact (h x e).comp continuous_inv

open scoped TensorProduct in
lemma tprod (h : Live V) (h' : Live W) : Live (V.tprod W) := by
  -- Like `Soft.tprod` with the complex topology.
  intro x e
  change V ⊗[ℂ] W at x
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [map_add]; exact hx.add hy
  | tmul v w =>
    let b := Module.finBasis ℂ V
    refine (continuous_finsetSum Finset.univ fun i _ =>
      (h v (b.coord i)).mul (h' w (e ∘ₗ TensorProduct.mk _ _ _ (b i)))).congr fun g => ?_
    change ∑ i, b.repr (V.ρ g v) i • e (b i ⊗ₜ[ℂ] W.ρ g w) = _
    simp_rw [← map_smul e, ← map_sum, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul,
      b.sum_repr]
    rw [show (V.tprod W).ρ g = TensorProduct.map (V.ρ g) (W.ρ g) from rfl]
    rw [TensorProduct.map_tmul]

lemma semisimple [CompactSpace G] [IsTopologicalGroup G] (h : Live V) :
    V.Semisimple := by
  let b := Module.finBasis ℂ V
  have hc : Continuous (fun g => (V.toGL b g).val) :=
    continuous_matrix fun i j => by
      simp_rw [Rho.toGL_apply, LinearMap.toMatrix_apply]
      exact h (b j) (b.coord i)
  have hh : Continuous (V.toGL b) := by
    rw [Units.continuous_iff]
    refine ⟨hc, ?_⟩
    simp_rw [← map_inv]
    exact hc.comp continuous_inv
  exact (Rho.semisimple_ofGL_of_compact _ (isCompact_range hh)).congr (V.iso_toGL b).symm

lemma conj_char [CompactSpace G] (h : Live V) (g : G) :
    V.dual.char g = star (V.char g) := by
  rw [← Rho.sum_roots, ← Rho.sum_roots, Rho.roots_dual, ← starRingEnd_apply,
    map_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun x hx => ?_
  exact Complex.inv_eq_conj (Rho.norm_root_of_compact h hx)

lemma line (χ : G →ₜ* ℂ) : Live (Rho.line χ.toMonoidHom) := by
  intro x e
  exact (χ.continuous.mul (continuous_const (y := e x))).congr fun g =>
    (e.map_smul (χ g) x).symm

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

lemma integral (h : Live V) (hw : Live W) :
    (∫ g, V.dual.char g * W.char g ∂(haarProb G)) = (V.homDim W : ℂ) := by
  simp_rw [← Rho.char_tprod]
  rw [Rho.homDim_eq_invDim]
  exact Rho.integral_char _ _ (h.dual.tprod hw)

end Live

end

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Capsule

variable {M : Subgroup (GL n ℂ)} (C : Capsule M)

lemma live {V : Rho M} (h : V.Regular) : Live (V.pull C.incl) :=
  (h.pull C.regular).continuous

/-- Algebraic-representation tests whose traces detect identity. -/
structure Probes {ι : Type*} (t : ι → Rho M) : Prop where
  regular (i : ι) : (t i).Regular
  good : Probe (fun i => ((t i).pull C.incl).char)
  isolates (x : C.K) : (∀ i, (t i).char (C.incl x) = (t i).char (C.incl 1)) → x = 1

namespace Probes

variable {C} {ι : Type*} {t : ι → Rho M} {V : Rho C.K}

lemma hit (hp : C.Probes t) (h : Live V) [Nontrivial V] :
    ∃ i, ∃ f : V.ρ →ᵣ ((t i).pull C.incl).ρ, f ≠ 0 := by
  borelize (↥C.K)
  have pos : 0 < (V.dual.char 1).re := by
    have : 0 < V.dim := Module.finrank_pos
    simpa only [Rho.char_one, Rho.dim_dual, Complex.natCast_re, Nat.cast_pos] using this
  obtain ⟨i, hi⟩ := hp.good.detect (haarProb C.K) 1 hp.isolates
    ⟨V.dual.char, V.dual.continuous_char_of_coeff h.dual⟩ pos
  change (∫ g, V.dual.char g * _ ∂(haarProb C.K)) ≠ 0 at hi
  rw [h.integral (C.live (hp.regular i))] at hi
  have hm : 0 < V.homDim ((t i).pull C.incl) :=
    Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hi)
  have := Module.finrank_pos_iff.mp hm
  exact ⟨i, exists_ne 0⟩

/-- Algebraize a representation by embedding it in one that's already algebraic. -/
lemma algebraize (hp : C.Probes t) (h : Live V) :
    ∃ σ : Representation ℂ M V, (Rho.of σ).Regular ∧ σ.comp C.incl = V.ρ := by
  -- Find a map with minimal kernel.
  let s := {P : Submodule ℂ V | ∃ W : Rho M, W.Regular ∧
    ∃ f : V.ρ →ᵣ (W.pull C.incl).ρ, f.toLinearMap.ker = P}
  obtain ⟨_, ⟨W, hw, f, rfl⟩, hmin⟩ := wellFounded_lt.has_min s
    ⟨_, .triv _, Rho.regular_triv _, 0, rfl⟩
  let P := f.ker _ _
  have inj : Injective f.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have : Nontrivial (V.sub P) := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨i, g, hg⟩ := hp.hit (h.sub P)
    obtain ⟨p, he⟩ := Representation.IsSemisimpleRepresentation.leftInverse h.semisimple
      P.subtype Subtype.val_injective
    let δ : V.ρ →ᵣ ((W.prod (t i)).pull C.incl).ρ := f.prod (g.comp p)
    apply hmin _ ⟨_, hw.prod (hp.regular i), δ, rfl⟩
    refine lt_of_le_not_ge (fun x hx => ?_) (fun hge => hg ?_)
    · exact congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    · refine DFunLike.ext _ _ fun x => ?_
      have hd := LinearMap.mem_ker.mp (hge x.property)
      change g x = 0
      rw [← he x]
      exact congrArg Prod.snd hd
  obtain ⟨σ, hs, eq, _⟩ := hw.lift C.dense V f.toLinearMap inj (fun x v => f.comm x v)
  exact ⟨σ, hs, eq⟩

end Probes
end Capsule

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
