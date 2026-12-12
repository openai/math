import OAI.CategoryTheory.BigradedDG.Morita.GradedRestriction
import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.Geometry.ExoticSphere.VertexCharge.LocalizedSums

/-!
Central Laurent monomials give a direct-sum decomposition test that can be checked on generators.
-/

/-!
## Laurent test implies returns

For a functor F, indexed by any free abelian exponent group (we use a function lattice).
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Function

variable {S T : Morita.BundledCategory}

/-- Target coefficients. -/
structure Laurent (I : Type) (F : S ⥤ₕ T) where
  monomial : (I → ℤ) → T.Center
  zero : monomial 0 = 1
  add (i j) : monomial (i+j) = monomial i * monomial j

namespace Laurent
variable {I : Type} {F : S ⥤ₕ T} (w : Laurent I F) {x y z : S}

abbrev term (i : I → ℤ) : S.cohomology x y →ₗ[ℂ] T.cohomology (F.obj x) (F.obj y) :=
  (T.underlying.mul ((w.monomial i).cls _)).comp F.mapCohomology.toLinearMap

lemma gr_term (i) {d} {a : S.cohomology x y} (g : Morita.Homogeneous d a) :
    Morita.Homogeneous d (w.term i a) := by
  have e := ((w.monomial i).gr _).mul (F.mapCohomology.map_degree g)
  rw [zero_add] at e
  exact e

/-- Expansion map. -/
def expand : ((I → ℤ) →₀ S.cohomology x y) →ₗ[ℂ] T.cohomology (F.obj x) (F.obj y) :=
  Finsupp.lsum ℂ w.term

def BijectiveExpansion (x y) := Bijective (w.expand (x := x) (y := y))

lemma single (i) (a : S.cohomology x y) : w.expand (.single i a) = w.term i a :=
  Finsupp.lsum_single ..

lemma term_apply (i) (a : S.cohomology x y) :
    w.term i a = (w.monomial i).cls _ ⋄ F.mapCohomology a := rfl

lemma term_zero (a : S.cohomology x y) : w.term 0 a = F.mapCohomology a := by
  rw [term_apply, w.zero]; exact Morita.id_cohomComp _

lemma term_comp (i j) (a : S.cohomology y z) (b : S.cohomology x y) :
    w.term i a ⋄ w.term j b = w.term (i+j) (a ⋄ b) := by
  rw [term_apply, term_apply, term_apply, F.h_mul, w.add]
  conv_lhs => rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (F.mapCohomology a), ← Center.nat, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc]
  rfl

lemma term_post (i) (a : S.cohomology y z) (b : S.cohomology x y) :
    w.term i (a ⋄ b) = F.mapCohomology a ⋄ w.term i b := by
  rw [← term_zero, term_comp, zero_add]

lemma term_pre (i) (a : S.cohomology y z) (b : S.cohomology x y) :
    w.term i (a ⋄ b) = w.term i a ⋄ F.mapCohomology b := by
  rw [← term_zero, term_comp, add_zero]

def Full : Prop := ∀ x y, w.BijectiveExpansion x y

namespace Full
variable {w} (h : w.Full)

def equivalence : ((I → ℤ) →₀ S.cohomology x y) ≃ₗ[ℂ] T.cohomology (F.obj x) (F.obj y) :=
  LinearEquiv.ofBijective w.expand (h x y)

abbrev coeff : T.cohomology (F.obj x) (F.obj y) →ₗ[ℂ] ((I → ℤ) →₀ S.cohomology x y) :=
  h.equivalence.symm.toLinearMap

lemma coeff_term (i) (a : S.cohomology x y) :
    h.coeff (w.term i a) = .single i a := by
  rw [← single]
  exact h.equivalence.symm_apply_apply _

include h in
lemma span (f : T.cohomology (F.obj x) (F.obj y))
    {P : T.cohomology (F.obj x) (F.obj y) → Prop}
    (atom : ∀ i a, P (w.term i a))
    (add : ∀ a b, P a → P b → P (a+b)) : P f := by
  obtain ⟨v, rfl⟩ := (h x y).2 f
  induction v using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using atom 0 0
  | single => rw [single]; apply atom
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›

include h in
lemma homogeneous_induction {d} {f : T.cohomology (F.obj x) (F.obj y)} (g : Morita.Homogeneous d f)
    {P : T.cohomology (F.obj x) (F.obj y) → Prop}
    (atom : ∀ i a, Morita.Homogeneous d a → P (w.term i a))
    (add : ∀ a b, P a → P b → P (a+b)) : P f := by
  let c := (S.homComplex x y).coh.cx
  let t := (T.homComplex (F.obj x) (F.obj y)).coh.cx
  rw [←t.mem_component.mp g]
  refine h.span (P := fun a => P (t.proj d a)) f ?_ ?_
  · intro i a
    rw [← c.map_proj t.toGrading (w.term i) (fun _ _ => w.gr_term i)]
    exact atom _ _ (c.mem_component.mpr (c.proj_idempotent ..))
  · intro a b ha hb; rw [map_add]; exact add _ _ ha hb

/-- Evaluate all variables at one. -/
def constantCoeff : T.cohomology (F.obj x) (F.obj y) →ₗ[ℂ] S.cohomology x y :=
  (Finsupp.lsum ℂ (fun _ => LinearMap.id)).comp h.coeff

lemma constantCoeff_term (i) (a : S.cohomology x y) : h.constantCoeff (w.term i a) = a := by
  rw [constantCoeff, LinearMap.comp_apply, coeff_term, Finsupp.lsum_single]
  rfl

lemma constantCoeff_h (a : S.cohomology x y) : h.constantCoeff (F.mapCohomology a) = a := by
  rw [← term_zero, constantCoeff_term]

lemma constantCoeff_gr {d} {f : T.cohomology (F.obj x) (F.obj y)} (g : Morita.Homogeneous d f) :
    Morita.Homogeneous d (h.constantCoeff f) := by
  refine h.homogeneous_induction (P := fun f => Morita.Homogeneous d (h.constantCoeff f)) g ?_ ?_
  · intro i a ga; rw [constantCoeff_term]; exact ga
  · intro a b ha hb; rw [map_add]; exact ha.add hb

lemma constantCoeff_comp (f : T.cohomology (F.obj y) (F.obj z))
    (g : T.cohomology (F.obj x) (F.obj y)) :
    h.constantCoeff (f ⋄ g) = h.constantCoeff f ⋄ h.constantCoeff g := by
  induction f using h.span with
  | atom i a =>
    induction g using h.span with
    | atom j b => rw [term_comp, constantCoeff_term, constantCoeff_term, constantCoeff_term]
    | add _ _ ha hb => simp only [map_add, ha,hb]
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha,hb]

include h in
lemma reflects_homSupport {d} (s : T.SupportsHom (F.obj x) (F.obj y) d) : S.SupportsHom x y d := by
  by_contra k
  obtain ⟨f, g, n⟩ := s
  apply n
  refine h.homogeneous_induction (P := fun f => f = 0) g ?_ ?_
  · intro i a ga
    rw [show a = 0 from Classical.byContradiction fun hz => k ⟨a, ga, hz⟩, map_zero]
  · rintro _ _ rfl rfl; rw [add_zero]

/-- Euler derivation. -/
def D (k : I) : T.cohomology (F.obj x) (F.obj y) →ₗ[ℂ] T.cohomology (F.obj x) (F.obj y) :=
  (Finsupp.lsum ℂ (fun i : I → ℤ => (i k : ℂ) • w.term i)).comp h.coeff

lemma D_term (k i) (a : S.cohomology x y) :
    h.D k (w.term i a) = (i k : ℂ) • w.term i a := by
  rw [D, LinearMap.comp_apply, coeff_term, Finsupp.lsum_single, LinearMap.smul_apply]

lemma D_comp (k) (f : T.cohomology (F.obj y) (F.obj z)) (g : T.cohomology (F.obj x) (F.obj y)) :
    h.D k (f ⋄ g) = h.D k f ⋄ g + f ⋄ h.D k g := by
  induction f using h.span with
  | atom i a =>
    induction g using h.span with
    | atom j b =>
      simp only [term_comp, D_term, map_smul, LinearMap.smul_apply,
        Pi.add_apply, Int.cast_add, add_smul]
    | add _ _ ha hb => simp only [map_add, ha,hb]; abel
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha,hb]; abel

lemma D_gr (k) {d} {f : T.cohomology (F.obj x) (F.obj y)} (g : Morita.Homogeneous d f) :
    Morita.Homogeneous d (h.D k f) := by
  refine h.homogeneous_induction (P := fun f => Morita.Homogeneous d (h.D k f)) g ?_ ?_
  · intro i a ga; rw [D_term]; exact (w.gr_term i ga).smul _
  · intro a b ha hb; rw [map_add]; exact ha.add hb

lemma D_coeff (k) (f : T.cohomology (F.obj x) (F.obj y)) (i) :
    h.coeff (h.D k f) i = (i k : ℂ) • (h.coeff f i) := by
  induction f using h.span with
  | atom j a =>
    rw [D_term, map_smul, coeff_term, Finsupp.smul_apply]
    by_cases e : i = j
    · subst i; rfl
    · simp [e]
  | add _ _ ha hb => simp only [map_add, Finsupp.add_apply, smul_add, ha,hb]

lemma D_zero (f : T.cohomology (F.obj x) (F.obj y)) (hz : ∀ k, h.D k f = 0) :
    F.mapCohomology (h.constantCoeff f) = f := by
  have eq : w.term 0 (h.coeff f 0) = f := by
    have inj : Injective (h.coeff (x := x) (y := y)) := h.equivalence.symm.injective
    apply inj
    rw [coeff_term]
    ext i
    by_cases e : i = 0
    · subst i; rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne e]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp e
    have q := h.D_coeff k f i
    rw [hz, map_zero, Finsupp.zero_apply] at q
    exact ((smul_eq_zero.mp q.symm).resolve_left (by exact_mod_cast hk)).symm
  rw [← eq, constantCoeff_term, term_zero]

lemma constantCoeff_proj (a : T.cohomology (F.obj x) (F.obj x)) (gr : Morita.Homogeneous 0 a)
    (idem : a ⋄ a = a)
    (center : ∀ b, Morita.Homogeneous 0 b → a ⋄ b = b ⋄ a) :
    F.mapCohomology (h.constantCoeff a) = a := by
  apply h.D_zero
  intro k
  have e := h.D_comp k a a
  rw [idem, ← center _ (h.D_gr k gr)] at e
  have z : a ⋄ h.D k a = 0 := by
    have q : a ⋄ h.D k a = a ⋄ (a ⋄ h.D k a + a ⋄ h.D k a) :=
      congrArg _ e
    rwa [map_add, ← Morita.cohomComp_assoc, idem, left_eq_add] at q
  rwa [z, add_zero] at e

def retraction : F.HomRetraction where
  retractMap := h.constantCoeff
  retractMap_comp := h.constantCoeff_comp
  retractMap_h := h.constantCoeff_h
  retractMap_gr := h.constantCoeff_gr
  supportsHom_back := h.reflects_homSupport
  retractMap_proj := h.constantCoeff_proj

end Full
end Laurent
end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! ## Laurent monomials and transport across `FullyFaithful` natural squares -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge.Laurent
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Function

variable {I : Type} {S T : Morita.BundledCategory} {F : S ⥤ₕ T}

lemma mul_cls (w : Laurent I F) (i j x) :
    (w.monomial (i+j)).cls x = (w.monomial i).cls x ⋄ (w.monomial j).cls x := by
  rw [w.add]; rfl

lemma zero_cls (w : Laurent I F) (x) : (w.monomial 0).cls x = T.underlying.one x := by
  rw [w.zero]; rfl

lemma cancel (w : Laurent I F) (i) {x y} (a : T.cohomology x y) :
    (w.monomial (-i)).cls _ ⋄ (w.monomial i).cls _ ⋄ a = a := by
  rw [← Morita.cohomComp_assoc, ← w.mul_cls, neg_add_cancel, zero_cls, Morita.id_cohomComp]

lemma cancel_neg (w : Laurent I F) (i) {x y} (a : T.cohomology x y) :
    (w.monomial i).cls _ ⋄ (w.monomial (-i)).cls _ ⋄ a = a := by
  rw [← Morita.cohomComp_assoc, ← w.mul_cls, add_neg_cancel, zero_cls, Morita.id_cohomComp]

section Lattice

/-- Standard basis vector. -/
def axis (i : I) : I → ℤ := by classical exact Pi.single i 1

lemma axis_def [DecidableEq I] (i : I) :
    axis i = (Pi.single i 1 : I → ℤ) := by
  unfold axis; congr; exact Subsingleton.elim ..

lemma axes [Finite I] (P : (I → ℤ) → Prop) (zero : P 0)
    (pos : ∀ i v, P v → P (axis i + v))
    (neg : ∀ i v, P v → P (-axis i + v)) (v) : P v := by
  classical
  let := Fintype.ofFinite I
  have step (i x) (hx : P x) (n : ℤ) : P (n • axis i + x) := by
    induction n using Int.induction_on with
    | zero => rwa [zero_smul,zero_add]
    | succ n ih => rw [add_comm _ (1:ℤ),add_smul,one_smul,add_assoc]; exact pos _ _ ih
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), add_smul, neg_smul, one_smul, add_assoc]
      exact neg _ _ ih
  have all (s : Finset I) : P (∑ i ∈ s, (v i) • axis i) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | insert i s h ih => rw [Finset.sum_insert h]; exact step i _ ih _
  have e : ∑ i, (v i) • axis i = v := by
    ext j
    simp [Finset.sum_apply, axis_def, Pi.single_apply]
  rw [← e]
  exact all _

variable [Fintype I]

/-- Coefficients multiplicatively generated by the given units. -/
def generate (F : S ⥤ₕ T) (u : I → T.Centerˣ) : Laurent I F where
  monomial v := ↑(∏ i, (u i)^(v i))
  zero := by simp
  add a b := by simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

lemma generate_axis (u : I → T.Centerˣ) (i) :
    (generate F u).monomial (axis i) = u i := by
  classical
  change (∏ j, (u j)^(axis i j)).val = _
  rw [Finset.prod_eq_single i, axis_def, Pi.single_eq_same, zpow_one]
  · intro _ _ h; rw [axis_def, Pi.single_eq_of_ne h, zpow_zero]
  · simp

end Lattice

variable {U V : Morita.BundledCategory} {F' : U ⥤ₕ V}
variable {p : S ⥤ₕ U} {q : T ⥤ₕ V} {w : Laurent I F} {w' : Laurent I F'}

def PreservesMonomials (w : Laurent I F) (w' : Laurent I F') (q : T ⥤ₕ V) : Prop :=
  ∀ v x, q.mapCohomology ((w.monomial v).cls x) = (w'.monomial v).cls (q.obj x)

lemma preservesMonomials [Finite I]
    (f : ∀ i x, q.mapCohomology ((w.monomial (axis i)).cls x) = (w'.monomial (axis i)).cls
        (q.obj x)) :
    w.PreservesMonomials w' q := by
  intro v x
  induction v using axes with
  | zero => rw [zero_cls,zero_cls, q.h_one]
  | pos i v ih => rw [mul_cls,mul_cls,q.h_mul, f, ih]
  | neg i v ih =>
    rw [← w'.cancel (axis i) (q.mapCohomology _), ← f i x, ← q.h_mul, ← w.mul_cls,
      ← add_assoc, add_neg_cancel, zero_add, ih, ← w'.mul_cls]

lemma PreservesMonomials.bijectiveExpansion (f : w.PreservesMonomials w' q)
    (k : CohomologyNatIso (F'.after p) (q.after F)) {x y}
    (i : p.underlying.FullyFaithful) (j : q.underlying.FullyFaithful)
    (h : w.BijectiveExpansion x y) : w'.BijectiveExpansion (p.obj x) (p.obj y) := by
  have c (b : (I → ℤ) →₀ S.cohomology x y) :
      (k.app x).transportHom (k.app y)
        (w'.expand (Finsupp.mapRange.linearMap p.mapCohomology.toLinearMap b)) =
          q.mapCohomology (w.expand b) := by
    induction b using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | single v a =>
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        single, single, term_apply, term_apply, q.h_mul, f]
      apply (Morita.CohomologyIso.transportHom_eq ..).mpr
      refine ((w'.monomial v).square (k.app y)).mul ?_
      have r := k.naturality a
      rw [QuasiFunctor.after_h, QuasiFunctor.after_h] at r
      exact r
  have ip : Bijective (Finsupp.mapRange.linearMap (α := I → ℤ)
      (p.mapCohomology (x := x) (y := y)).toLinearMap) :=
    (Finsupp.mapRange.linearEquiv
      (LinearEquiv.ofBijective p.mapCohomology.toLinearMap (i x y))).bijective
  unfold BijectiveExpansion
  rw [← Bijective.of_comp_iff _ ip, ← Bijective.of_comp_iff' ((k.app x).transportHom_bijective
        (k.app y))]
  rw [comp_def, comp_def, funext c]
  exact (j _ _).comp h

end VertexCharge.Laurent

end

end OAI.Geometry.ExoticSphere

/-!
## Laurent test by rotation

We have a decomposition into pieces indexed by exponents. The zero component is our map
along F. If each variable advances the output to the next component, the Laurent expansion
is bijective.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge.Laurent
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Function

variable {I : Type} {S T : Morita.BundledCategory} {F : S ⥤ₕ T} {x y : S}
variable {A : (I → ℤ) → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]

lemma rotate [Finite I] (w : Laurent I F)
    {f : ∀ i, A i →ₗ[ℂ] T.cohomology (F.obj x) (F.obj y)}
    (h : DirectSumDecomposition f)
    (inj : Injective (F.mapCohomology (x := x) (y := y)))
    (zero : Set.range (f 0) = Set.range (F.mapCohomology (x := x) (y := y)))
    (advance : ∀ i v a, (w.monomial (axis i)).cls _ ⋄ f v a ∈ Set.range (f (axis i + v))) :
    w.BijectiveExpansion x y := by
  let B := T.cohomology (F.obj x) (F.obj y)
  have step (i v) (b : B) :
      (w.monomial (axis i)).cls _ ⋄ b ∈ Set.range (f (axis i + v)) ↔ b ∈ Set.range (f v) :=
    h.moves _ (Function.LeftInverse.injective (w.cancel (axis i)))
      (axis i + ·) (add_right_injective _) (advance i) _ _
  have step0 (v) (b : B) :
      (w.monomial v).cls _ ⋄ b ∈ Set.range (f v) ↔ b ∈ Set.range (F.mapCohomology (x := x) (y := y)) := by
    induction v using axes with
    | zero => rw [zero_cls,Morita.id_cohomComp,zero]
    | pos i v ih => rw [mul_cls,Morita.cohomComp_assoc,step,ih]
    | neg i v ih =>
      rw [← step i, ← Morita.cohomComp_assoc, ← mul_cls, ← add_assoc, add_neg_cancel, zero_add, ih]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c e
    change c.sum (fun i a => w.term i a) = 0 at e
    change ∑ i ∈ c.support, w.term i (c i) = 0 at e
    have k (i) : ∃ a, f i a = w.term i (c i) := (step0 ..).mpr ⟨_, rfl⟩
    choose a ha using k
    simp_rw [← ha] at e
    ext i
    change c i = 0
    by_contra n
    have t : w.term i (c i) = 0 := by
      rw [← ha, h.alone _ _ e i (Finsupp.mem_support_iff.mpr n), map_zero]
    rw [term_apply] at t
    exact n (inj (by rw [map_zero, ← w.cancel i (F.mapCohomology _), t, map_zero]))
  · exact h.span _ (by
      intro i a
      obtain ⟨d, e⟩ := (step0 i ((w.monomial (-i)).cls _ ⋄ f i a)).mp
        (by rw [w.cancel_neg]; exact ⟨_, rfl⟩)
      exact ⟨.single i d, by rw [single,term_apply,e,w.cancel_neg]⟩)
      ⟨_, map_zero _⟩
      (by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨_, map_add ..⟩)

end VertexCharge.Laurent

end

end OAI.Geometry.ExoticSphere
