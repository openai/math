import OAI.Geometry.ExoticSphere.Annulus.EquivariantRetracts
import OAI.Geometry.ExoticSphere.Annulus.SimpleObjects

/-!
Characters identify the irreducible representations in a tensor power and the morphisms between
their realized summands.
-/

/-! ## Simple and power characters -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2 Module
open scoped TensorProduct

variable {h : PhaseMode}
namespace HighestWeight

def weightLabel (i : SimpleObjects.HighestWeight h) : WeightLabel h :=
  ⟨⟨i.symmetricDegree, i.detExponent⟩, fun e => i.charge_eq.symm.trans (by cases e; rfl)⟩

lemma weightLabel_n (i : SimpleObjects.HighestWeight h) :
    i.weightLabel.val.degree = i.symmetricDegree := rfl

lemma weightLabel_charge (i : SimpleObjects.HighestWeight h) :
    i.weightLabel.val.centralWeight = i.charge :=
  i.charge_eq.symm

lemma weightLabel_inj : Function.Injective (weightLabel (h := h)) := by
  intro i j e
  exact HighestWeight.ext (by rw [← weightLabel_n, e, weightLabel_n])
    (by rw [← weightLabel_charge, e, weightLabel_charge])

lemma weightLabel_surj : Function.Surjective (weightLabel (h := h)) := by
  cases h
  · rintro ⟨⟨n, k⟩, _⟩
    exact ⟨(n, k), rfl⟩
  · rintro ⟨⟨n, k⟩, hn⟩
    have h : (n : ℤ)+2*k = 0 := hn rfl
    refine ⟨lit (n/2), Subtype.ext ?_⟩
    change HighestWeight.mk (2*(n/2)) (-((n/2 : ℕ) : ℤ)) = _
    rw [show 2*(n/2) = n by omega, show -((n/2 : ℕ) : ℤ) = k by omega]

abbrev simpleRep (i : SimpleObjects.HighestWeight h) := simple i.weightLabel

end HighestWeight

variable {U V : Type}
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def HasCharacter (i : SimpleObjects.HighestWeight h) (ρ : RationalRep (wordCoordinates h) U) :
    Prop :=
  ∀ z t, ρ.char (center z * torus t) =
    (z : ℂ)^i.charge * ((t : ℂ)+(t : ℂ)⁻¹)^i.symmetricDegree

namespace HasCharacter

variable {i j : SimpleObjects.HighestWeight h} {ρ : RationalRep (wordCoordinates h) U}
  {σ : RationalRep (wordCoordinates h) V}

lemma equiv (k : HasCharacter i ρ) (l : HasCharacter i σ) :
    ∃ e : U ≃ₗ[ℂ] V, ρ.Intertwines σ e.toLinearMap :=
  exists_equiv _ _ (fun z t => (k z t).trans (l z t).symm)

lemma tensor (k : HasCharacter i ρ) (l : HasCharacter j σ) :
    HasCharacter (i.join j) (ρ.tensor σ) := by
  intro z t
  rw [RationalRep.char_tensor, k z t, l z t, HighestWeight.n_join, HighestWeight.charge_join,
      pow_add, zpow_add₀ z.ne_zero,
    mul_mul_mul_comm]

lemma ofWord (x : Word h) : HasCharacter x.weightLabel (word x) := fun z t => by
  rw [char_word, x.weightLabel_charge, x.weightLabel_n]

lemma determinant (k : ℤ) : HasCharacter (.bare 0 k) (HighestWeight.bare 0 k).simpleRep := by
  intro z t
  rw [char_simple, HighestWeight.weightLabel_charge]
  congr 1
  change ∑ i : Fin 1, (t : ℂ) ^ ((0 : ℕ) - 2*(i.val : ℤ)) = _ ^ (0 : ℕ)
  simp

lemma finrank (k : HasCharacter i ρ) (j : SimpleObjects.HighestWeight h) :
    Module.finrank ℂ (j.simpleRep.hom ρ) = i.copies j := by
  apply Nat.cast_injective (R := ℂ)
  rw [← extract_char, extract_power _ _ _ _ k, HighestWeight.weightLabel_charge,
      HighestWeight.weightLabel_n, HighestWeight.copies]
  split
  next e =>
    have := i.n_mod
    have := j.n_mod
    exact coeffDifference_power _ _ _ (by omega)
  rw [Nat.cast_zero]

def basis (k : HasCharacter i ρ) (j : SimpleObjects.HighestWeight h) :
    Basis (Fin (i.copies j)) ℂ (j.simpleRep.hom ρ) :=
  (finBasis ℂ (j.simpleRep.hom ρ)).reindex (finCongr (k.finrank j))

def summand (k : HasCharacter i ρ) (c : i.Summand) : EquivariantRetract c.tag.simpleRep ρ where
  inc := (k.basis c.tag c.ix).val
  incM := RationalRep.maps_hom _
  pr := (weyl (h = .lifted)).detect ρ c.tag.weightLabel ((k.basis c.tag).coord c.ix)
  prM := (weyl (h = .lifted)).maps_detect ρ _ _
  cancel := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, (weyl (h = .lifted)).detect_multiplicity, Basis.coord_apply,
        Basis.repr_self,
      Finsupp.single_eq_same, one_smul, LinearMap.id_apply]

lemma disjoint (k : HasCharacter i ρ) (c d : i.Summand) (ne : c ≠ d) :
    (k.summand c).pr ∘ₗ (k.summand d).inc = 0 := by
  rcases c with ⟨a, p⟩
  rcases d with ⟨b, q⟩
  refine LinearMap.ext fun v => ?_
  change (weyl (h = .lifted)).detect ρ a.weightLabel ((k.basis a).coord p) ((k.basis b q).val v) = 0
  by_cases e : a = b
  · cases e
    have m : q ≠ p := by rintro rfl; contradiction
    rw [(weyl (h = .lifted)).detect_multiplicity, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne m.symm, zero_smul]
  · exact (weyl (h = .lifted)).detect_multiplicity_ne ρ (HighestWeight.weightLabel_inj.ne e) _ _ _

omit [FiniteDimensional ℂ V] in
lemma ext (k : HasCharacter i ρ) (f g : U →ₗ[ℂ] V)
    (test : ∀ c, f ∘ₗ (k.summand c).inc = g ∘ₗ (k.summand c).inc) : f = g := by
  apply (weyl (h = .lifted)).ext_linear ρ
  intro s
  obtain ⟨j, rfl⟩ := HighestWeight.weightLabel_surj s
  intro a
  have p :
      f ∘ₗ (weyl (h = .lifted)).includeBlock ρ j.weightLabel a =
        g ∘ₗ (weyl (h = .lifted)).includeBlock ρ j.weightLabel a := by
    apply (k.basis j).ext
    intro r
    exact LinearMap.congr_fun (test ⟨j, r⟩) _
  exact LinearMap.congr_fun p

lemma sum_eq_id (k : HasCharacter i ρ) :
    ∑ c, (k.summand c).inc ∘ₗ (k.summand c).pr = LinearMap.id := by
  apply k.ext
  intro c
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_eq_single c]
  · rw [← LinearMap.comp_apply, LinearMap.comp_assoc, EquivariantRetract.cancel, LinearMap.comp_id,
        LinearMap.id_comp]
  · intro d _ ne
    rw [← LinearMap.comp_apply, LinearMap.comp_assoc, k.disjoint d c ne, LinearMap.comp_zero,
      LinearMap.zero_apply]
  · simp

lemma continuous_char (ρ : RationalRep (wordCoordinates h) U) (z : ℂˣ) :
    Continuous (fun t => ρ.char (center z * torus t)) := by
  rw [(weyl _).char_sum ρ _ (fun _ h => h)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
  change Continuous (fun t => (simple s).char (center z * torus t))
  simp only [char_simple]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    Units.continuous_val.zpow₀ _ fun t => .inl t.ne_zero)

lemma dense : Dense {t : ℂˣ | (t:ℂ)+(t:ℂ)⁻¹ ≠ 0} := by
  have d := (Set.countable_singleton (-Complex.I)).insert Complex.I |>.dense_compl ℂ
  apply (d.preimage Units.isOpenEmbedding_val.isOpenMap).mono
  intro t h e
  have e' : ((t : ℂ)-Complex.I)*((t : ℂ)+Complex.I) = 0 := by
    linear_combination
      (t : ℂ)*e - mul_inv_cancel₀ t.ne_zero - Complex.I_mul_I
  apply h
  rcases mul_eq_zero.mp e' with a|a
  · exact .inl (sub_eq_zero.mp a)
  · exact .inr (eq_neg_of_add_eq_zero_left a)

lemma cancel (k : HasCharacter (i.join j) (ρ.tensor σ)) (l : HasCharacter j σ) :
    HasCharacter i ρ := by
  intro z t
  let f := fun a : ℂˣ => (z : ℂ)^i.charge * ((a : ℂ)+(a : ℂ)⁻¹)^i.symmetricDegree
  have c : Continuous f := continuous_const.mul
    ((Units.continuous_val.add (Units.continuous_val.inv₀ Units.ne_zero)).pow _)
  refine congrFun (Continuous.ext_on dense (continuous_char ρ z) c ?_) t
  intro a ne
  have e := k z a
  rw [RationalRep.char_tensor, l z a, HighestWeight.n_join, HighestWeight.charge_join, pow_add,
      zpow_add₀ z.ne_zero,
    mul_mul_mul_comm] at e
  exact mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero _ z.ne_zero) (pow_ne_zero _ ne)) e

end HasCharacter

/-- A power packaged as a summand of a word. -/
structure IrreducibleModel (i : SimpleObjects.HighestWeight h) where
  space : Type
  [ac : AddCommGroup space]
  [module : Module ℂ space]
  [fin : FiniteDimensional ℂ space]
  rep : RationalRep (wordCoordinates h) space
  hasCharacter : HasCharacter i rep
  x : Word h
  equivariantRetract : EquivariantRetract rep (word x)

attribute [instance] IrreducibleModel.ac IrreducibleModel.module IrreducibleModel.fin

lemma exists_irreducibleModel (i : SimpleObjects.HighestWeight h) :
    Nonempty (IrreducibleModel i) := by
  cases h
  case lifted =>
    obtain ⟨x, rfl⟩ := HighestWeight.exists_word_lit i
    exact ⟨⟨_, word x, HasCharacter.ofWord x, x, .refl _⟩⟩
  rcases i with ⟨n, k⟩
  obtain ⟨x, xw, xn⟩ := exists_word_bits (h := .bare) n 0 (by intro; contradiction)
  have xi : x.weightLabel = HighestWeight.bare n 0 :=
    HighestWeight.ext (by rw [x.weightLabel_n, xn]; rfl)
      (by rw [x.weightLabel_charge, xw]; simp [HighestWeight.charge])
  have e : x.weightLabel.join (HighestWeight.bare 0 k) = (n,k) := by simp [xi,HighestWeight.join,HighestWeight.bare]
  rw [← e]
  obtain ⟨y, ⟨b⟩⟩ := some_word (HighestWeight.bare 0 k).weightLabel
  exact ⟨⟨_, _, (HasCharacter.ofWord x).tensor (HasCharacter.determinant k), x.append y,
    ((EquivariantRetract.refl (word x)).tensor b).trans (.ofEquiv (maps_fuse_word x y))⟩⟩

end Annulus.SimpleObjects

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2

variable {S : Morita.BundledCategory} {h : PhaseMode} {obj : Word h → S}
  {r : Representation (fun w => w) obj}
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A summand of a word and the summand representing it. -/
structure RealizedSummand (r : Representation (fun w => w) obj) (x : S)
    (ρ : RationalRep (wordCoordinates h) U) where
  w : Word h
  b : EquivariantRetract ρ (word w)
  retract : S.Retract x (obj w)
  matchUp : r.lin retract.idem = b.inc ∘ₗ b.pr

namespace RealizedSummand
variable {x y z : S} {ρ : RationalRep (wordCoordinates h) U} {σ : RationalRep (wordCoordinates h) V}
  {τ : RationalRep (wordCoordinates h) W}

def direct (r : Representation (fun w => w) obj) (w : Word h) :
    RealizedSummand r (obj w) (word w) where
  w := w
  b := .refl _
  retract := .refl ..
  matchUp := by
    change r.lin (S.one _ ⋄ S.one _) = LinearMap.id
    rw [Morita.id_cohomComp, r.lin_one]

variable (g : RealizedSummand r x ρ) (k : RealizedSummand r y σ) (l : RealizedSummand r z τ)

def inflate (g : RealizedSummand r x ρ) (k : RealizedSummand r y σ) :
    Morita.CohomologyMap (S.homComplex x y) (S.homComplex (obj g.w) (obj k.w)) :=
  (Morita.CohomologyMap.atLeft (S.underlying.compPair ..) k.retract.deg_inl).comp
    (Morita.CohomologyMap.atRight (S.underlying.compPair ..) g.retract.deg_out)

lemma inflate_apply (u : S.cohomology x y) :
    g.inflate k u = k.retract.inl ⋄ u ⋄ g.retract.out := rfl

lemma inflate_one : g.inflate g (S.one x) = g.retract.idem := by
  rw [inflate_apply, Morita.id_cohomComp]; rfl

lemma inflate_mul (v : S.cohomology y z) (u : S.cohomology x y) :
    k.inflate l v ⋄ g.inflate k u = g.inflate l (v ⋄ u) := by
  rw [inflate_apply, inflate_apply, inflate_apply, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
    ← Morita.cohomComp_assoc k.retract.out, k.retract.id, Morita.id_cohomComp, Morita.cohomComp_assoc v]

lemma inflate_left (u : S.cohomology x y) :
    k.retract.idem ⋄ g.inflate k u = g.inflate k u := by
  rw [← inflate_one, inflate_mul, Morita.id_cohomComp]

lemma inflate_right (u : S.cohomology x y) :
    g.inflate k u ⋄ g.retract.idem = g.inflate k u := by
  rw [← inflate_one, inflate_mul, Morita.cohomComp_id]

lemma inflate_inverse (u : S.cohomology x y) :
    k.retract.out ⋄ g.inflate k u ⋄ g.retract.inl = u := by
  rw [inflate_apply, Morita.cohomComp_assoc, Morita.cohomComp_assoc, g.retract.id,
      Morita.cohomComp_id, ← Morita.cohomComp_assoc, k.retract.id, Morita.id_cohomComp]

lemma inflate_ext : Function.Injective (g.inflate k) :=
  (Function.LeftInverse.injective (g := fun v => k.retract.out ⋄ v ⋄ g.retract.inl)
    (g.inflate_inverse k))

def read (g : RealizedSummand r x ρ) (k : RealizedSummand r y σ) :
    S.cohomology x y →ₗ[ℂ] U →ₗ[ℂ] V where
  toFun u := k.b.pr ∘ₗ r.lin (g.inflate k u) ∘ₗ g.b.inc
  map_add' _ _ := by rw [map_add,map_add,LinearMap.add_comp,LinearMap.comp_add]
  map_smul' _ _ := by rw [map_smul,map_smul,LinearMap.smul_comp,LinearMap.comp_smul,RingHom.id_apply]

lemma read_apply (u : S.cohomology x y) :
    g.read k u = k.b.pr ∘ₗ r.lin (g.inflate k u) ∘ₗ g.b.inc := rfl

lemma maps (u : S.cohomology x y) : ρ.Intertwines σ (g.read k u) :=
  k.b.prM.comp ((r.lin_maps _).comp g.b.incM)

lemma expand (u : S.cohomology x y) :
    k.b.inc ∘ₗ g.read k u ∘ₗ g.b.pr = r.lin (g.inflate k u) := by
  rw [read_apply, LinearMap.comp_assoc, LinearMap.comp_assoc,
    ← g.matchUp, ← r.lin_mul, inflate_right,
    ← LinearMap.comp_assoc, ← k.matchUp, ← r.lin_mul, inflate_left]

lemma read_one : g.read g (S.one x) = LinearMap.id := by
  rw [read_apply, inflate_one, matchUp, LinearMap.comp_assoc, g.b.cancel,
    LinearMap.comp_id, g.b.cancel]

lemma read_mul (v : S.cohomology y z) (u : S.cohomology x y) :
    g.read l (v ⋄ u) = k.read l v ∘ₗ g.read k u := by
  rw [read_apply, ← g.inflate_mul k, r.lin_mul, read_apply, read_apply]
  symm
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (g := k.b.pr), ← k.matchUp,
    ← LinearMap.comp_assoc (g := r.lin (g.inflate k u)),
    ← r.lin_mul, inflate_left, LinearMap.comp_assoc]

lemma ext {u v : S.cohomology x y} (hu : Morita.Homogeneous 0 u) (hv : Morita.Homogeneous 0 v)
    (e : g.read k u = g.read k v) : u = v := by
  apply g.inflate_ext k
  apply r.lin_ext ((g.inflate k).map_degree hu) ((g.inflate k).map_degree hv)
  rw [← expand, ← expand, e]

lemma deflate (v : S.cohomology (obj g.w) (obj k.w)) :
    g.read k (k.retract.out ⋄ v ⋄ g.retract.inl) =
      k.b.pr ∘ₗ r.lin v ∘ₗ g.b.inc := by
  rw [read_apply, inflate_apply, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
      ← Morita.cohomComp_assoc,
    ← Morita.BundledCategory.Retract.idem, ← Morita.BundledCategory.Retract.idem, r.lin_mul, r.lin_mul,
    matchUp, matchUp]
  simp only [LinearMap.comp_assoc, g.b.cancel, LinearMap.comp_id]
  rw [← LinearMap.comp_assoc, k.b.cancel, LinearMap.id_comp]

lemma full {a : U →ₗ[ℂ] V} (ha : ρ.Intertwines σ a) :
    ∃ u, Morita.Homogeneous 0 u ∧ g.read k u = a := by
  obtain ⟨v, hv, e⟩ := r.lin_full (k.b.incM.comp (ha.comp g.b.prM))
  refine ⟨k.retract.out ⋄ v ⋄
      g.retract.inl, by simpa using k.retract.deg_out.mul (hv.mul g.retract.deg_inl), ?_⟩
  rw [deflate, e]
  simp only [LinearMap.comp_assoc, g.b.cancel, LinearMap.comp_id]
  rw [← LinearMap.comp_assoc, k.b.cancel, LinearMap.id_comp]

include g k in
lemma equivalent_of_iso {e : U ≃ₗ[ℂ] V} (he : ρ.Intertwines σ e.toLinearMap) :
    S.Isomorphic x y := by
  obtain ⟨u, hu, f⟩ := g.full k he
  obtain ⟨v, hv, p⟩ := k.full g he.symm
  refine ⟨⟨u, hu, v, hv, k.ext k (by simpa using hu.mul hv) (S.underlying.one_degree _) ?_,
    g.ext g (by simpa using hv.mul hu) (S.underlying.one_degree _) ?_⟩⟩
  · rw [k.read_mul g, f, p, k.read_one]
    exact LinearMap.ext e.apply_symm_apply
  · rw [g.read_mul k, f, p, g.read_one]
    exact LinearMap.ext e.symm_apply_apply

include g k in
lemma equiv_of_like (e : S.Isomorphic x y) :
    ∃ f : U ≃ₗ[ℂ] V, ρ.Intertwines σ f.toLinearMap := by
  obtain ⟨a⟩ := e
  refine ⟨LinearEquiv.ofLinearMap (g.read k a.val) (k.read g a.inv) ?_ ?_, g.maps k _⟩
  · rw [← k.read_mul g, a.inverse_laws.1, k.read_one]
  · rw [← g.read_mul k, a.inverse_laws.2, g.read_one]

lemma exists_rep (r : Representation (fun w => w) obj) (d : S.IsComplete) (w : Word h)
    (b : EquivariantRetract ρ (word w)) : ∃ x, Nonempty (RealizedSummand r x ρ) := by
  obtain ⟨u, hu, e⟩ := r.lin_full (b.incM.comp b.prM)
  have id : u ⋄ u = u := by
    apply r.lin_ext (by simpa using hu.mul hu) hu
    rw [r.lin_mul, e, LinearMap.comp_assoc, ← LinearMap.comp_assoc (g := b.inc),
      b.cancel, LinearMap.id_comp]
  obtain ⟨x, t, m⟩ := d.split _ _ hu id
  exact ⟨x, ⟨w, b, t, by rw [Morita.BundledCategory.Retract.idem, m, e]⟩⟩

def ofLike (g : RealizedSummand r x ρ) (e : S.Iso y x) : RealizedSummand r y ρ where
  w := g.w
  b := g.b
  retract := e.retract.trans g.retract
  matchUp := by
    change r.lin ((g.retract.inl ⋄ e.val) ⋄ e.inv ⋄ g.retract.out) = _
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc e.val, e.inverse_laws.1,
        Morita.id_cohomComp]
    exact g.matchUp

lemma exists_realizedSummand (r : Representation (fun w => w) obj) {x} (w : Word h)
    (a : S.Retract x (obj w)) :
    ∃ T : Submodule ℂ (Col w), ∃ ρ : RationalRep (wordCoordinates h) T,
      Nonempty (RealizedSummand r x ρ) := by
  let e := r.lin a.idem
  have he := r.lin_maps a.idem
  have ee : e ∘ₗ e = e := by
    unfold e
    rw [← r.lin_mul, a.mul_idem]
  let b : EquivariantRetract ((word w).sub e.range he.range) (word w) :=
    ⟨e.range.subtype, e.rangeRestrict, (word w).maps_sub _ _,
      fun g v => Subtype.ext (he g v), LinearMap.ext (fun ⟨_, v, rfl⟩ =>
        Subtype.ext (LinearMap.congr_fun ee v))⟩
  exact ⟨e.range, _, ⟨w, b, a, rfl⟩⟩

lemma read_retract (b : EquivariantRetract ρ σ) :
    ∃ a : S.Retract x y, g.read k a.inl = b.inc ∧ k.read g a.out = b.pr := by
  obtain ⟨u, hu, e⟩ := g.full k b.incM
  obtain ⟨v, hv, f⟩ := k.full g b.prM
  refine ⟨⟨u, v, hu, hv, g.ext g (by simpa using hv.mul hu) (S.underlying.one_degree _) ?_⟩, e, f⟩
  rw [g.read_mul k, f, e, b.cancel, g.read_one]

end RealizedSummand

end Annulus.SimpleObjects

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2

variable {S : Morita.BundledCategory} {h : PhaseMode} {obj : Word h → S}
  {r : Representation (fun w => w) obj}

namespace Annulus.SimpleObjects

def IdentifiesSimples (r : Representation (fun w => w) obj) (v : SimpleDecomposition obj) : Prop :=
  (∀ i, Nonempty (RealizedSummand r (v.simple i) i.simpleRep)) ∧
  (∀ i (p : IrreducibleModel i), Nonempty (RealizedSummand r (v.power i) p.rep))

namespace RealizedSummand
variable {top : SimpleObjects.HighestWeight h → S} (gt : ∀ i, RealizedSummand r (top i) i.simpleRep)

lemma exists_simple (r : Representation (fun w => w) obj) (d : S.IsComplete)
    (i : SimpleObjects.HighestWeight h) :
    ∃ x, Nonempty (RealizedSummand r x i.simpleRep) := by
  obtain ⟨w, ⟨b⟩⟩ := some_word i.weightLabel
  exact exists_rep r d w b

lemma exists_power (r : Representation (fun w => w) obj) (d : S.IsComplete)
    (i : SimpleObjects.HighestWeight h) :
    ∃ x, ∀ p : IrreducibleModel i, Nonempty (RealizedSummand r x p.rep) := by
  obtain ⟨p⟩ := exists_irreducibleModel i
  obtain ⟨x, ⟨g⟩⟩ := exists_rep r d _ p.equivariantRetract
  refine ⟨x, fun q => ?_⟩
  obtain ⟨_, ⟨k⟩⟩ := exists_rep r d _ q.equivariantRetract
  obtain ⟨_, e⟩ := p.hasCharacter.equiv q.hasCharacter
  exact ⟨k.ofLike (g.equivalent_of_iso k e).some⟩

include gt

lemma nonzero (i) : S.one (top i) ≠ 0 := by
  intro h
  have e := (gt i).read_one
  rw [h, map_zero] at e
  exact one_ne_zero <| (congrFun
    (LinearMap.congr_fun e (fun _ => (1 : ℂ))) (0 : Fin (i.symmetricDegree+1))).symm

lemma scalar (i) (u : S.cohomology (top i) (top i)) (hu : Morita.Homogeneous 0 u) :
    ∃ a : ℂ, u = a • S.one _ := by
  obtain ⟨a, e⟩ := (weyl _).schur ((gt i).maps (gt i) u)
  exact ⟨a, (gt i).ext (gt i) hu ((S.underlying.one_degree _).smul a)
    (by rw [map_smul,(gt i).read_one]; exact e)⟩

lemma orthogonal {i j} (u : S.cohomology (top i) (top j)) (hu : Morita.Homogeneous 0 u)
    (ne : i ≠ j) :
    u = 0 := by
  have e := (weyl _).schur_ne (HighestWeight.weightLabel_inj.ne ne) ((gt i).maps (gt j) u)
  exact (gt i).ext (gt j) hu .zero (by rw [map_zero]; exact e)

lemma biproduct (i : SimpleObjects.HighestWeight h) {x} (p : IrreducibleModel i)
    (g : RealizedSummand r x p.rep) :
    Nonempty (S.Biproduct (fun c : i.Summand => top c.tag) x) := by
  choose a inc pr using fun c : i.Summand =>
    (gt c.tag).read_retract g (p.hasCharacter.summand c)
  refine ⟨⟨a, fun c d ne => ?_, ?_⟩⟩
  · apply (gt d.tag).ext (gt c.tag)
      (by simpa using (a c).deg_out.mul (a d).deg_inl) .zero
    rw [(gt d.tag).read_mul g, pr, inc, p.hasCharacter.disjoint c d ne, map_zero]
  · refine g.ext g ?_ (S.underlying.one_degree _) ?_
    · exact Submodule.sum_mem _ (fun c _ => (a c).gr_idem)
    rw [g.read_one, map_sum, ← p.hasCharacter.sum_eq_id]
    exact Finset.sum_congr rfl (fun c _ => by rw [g.read_mul (gt c.tag), inc, pr])

end RealizedSummand
end Annulus.SimpleObjects

namespace AnnularWords.Representation
open Annulus.SimpleObjects

theorem exists_simpleSystem (r : Representation id obj) (d : S.IsComplete) (gen : S.Generates obj) :
    ∃ v, IdentifiesSimples r v := by
  choose t tops using RealizedSummand.exists_simple r d
  choose c cakes using RealizedSummand.exists_power r d
  let gt := fun i => (tops i).some
  refine ⟨⟨d, gen, fun u hu ne => (r.degreeBound _ _ _ u hu ne).1,
    t, c, fun x => ?_, fun i => ?_, RealizedSummand.nonzero gt, RealizedSummand.scalar gt, RealizedSummand.orthogonal gt⟩, tops, cakes⟩
  · obtain ⟨p⟩ := exists_irreducibleModel x.weightLabel
    obtain ⟨_, e⟩ := p.hasCharacter.equiv (HasCharacter.ofWord x)
    exact (cakes _ p).some.equivalent_of_iso (RealizedSummand.direct _ _) e
  · exact (RealizedSummand.biproduct gt i _ (cakes i (exists_irreducibleModel i).some).some).some

def simpleSystem (r : Representation id obj) (d : S.IsComplete) (gen : S.Generates obj) :
    SimpleDecomposition obj :=
  (r.exists_simpleSystem d gen).choose

theorem realizes_simples (r : Representation id obj) (d : S.IsComplete) (gen : S.Generates obj) :
    IdentifiesSimples r (r.simpleSystem d gen) :=
  (r.exists_simpleSystem d gen).choose_spec

end AnnularWords.Representation

end

end OAI.Geometry.ExoticSphere
