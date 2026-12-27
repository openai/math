module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Rational

/-!
# Norms for cyclic characters

For a finite-order Galois character, we describe its global and local
norm subgroups in terms of any realization of the cyclic extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Module GalAbs Multiplicative

abbrev QZ := Multiplicative (AddCircle (1 : ℚ))

namespace QZ

private lemma exists_inj : ∃ f : QZ →* ℂ, Function.Injective f := by
  let g : ℚ →+ Additive ℂ :=
    ⟨⟨fun x => Additive.ofMul (wave x), by simp [wave]⟩, fun x y => by simp [wave_add]⟩
  have ker (x) : g x = 0 ↔ x ∈ AddSubgroup.zmultiples (1:ℚ) := by
    change wave x = 1 ↔ ∃ z : ℤ, z • (1:ℚ) = x
    rw [wave_one]
    simp_rw [zsmul_eq_mul,mul_one]
    exact exists_congr fun z => by rw [eq_comm]; norm_cast
  let l := QuotientAddGroup.lift _ g (fun x hx => (ker x).mpr hx)
  let f : QZ →* ℂ := ⟨⟨fun x => (l x.toAdd).toMul, map_zero l⟩,
    fun x y => map_add l _ _⟩
  refine ⟨f,(injective_iff_map_eq_one f).mpr (fun x h => ?_)⟩
  change l x.toAdd = 0 at h
  suffices x.toAdd = 0 from this
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective x.toAdd
  rw [← hy] at h ⊢
  exact (QuotientAddGroup.eq_zero_iff y).mpr ((ker y).mp h)

@[no_expose] def e : QZ →* ℂ := exists_inj.choose
lemma inj : Function.Injective e := exists_inj.choose_spec

lemma lift {n : ℕ} (p : 0 < n) (x : ℂ) (h : x^n = 1) : ∃ z, e z = x := by
  let y : QZ := ofAdd ((1/(n:ℚ) : ℚ) : AddCircle (1 : ℚ))
  have u : IsPrimitiveRoot (e y) n := by
    rw [IsPrimitiveRoot.iff_orderOf,orderOf_injective _ inj]
    exact AddCircle.addOrderOf_period_div p
  have : NeZero n := ⟨p.ne'⟩
  obtain ⟨i,_,hi⟩ := u.eq_pow_of_pow_eq_one h
  exact ⟨y^i, by rw [map_pow,hi]⟩

lemma lift_hom {G : Type} [Group G] (f : G →* ℂ) (h : ∀ g, ∃ n : ℕ, 0 < n ∧ f g ^ n = 1) :
    ∃ u : G →* QZ, ∀ g, e (u g) = f g := by
  have ex (g) : ∃ z, e z = f g := let ⟨_,p,hg⟩ := h g; lift p _ hg
  choose z hz using ex
  exact ⟨⟨⟨z,inj (by rw [hz,map_one,map_one])⟩,fun _ _ => inj (by rw [hz,map_mul,map_mul,hz,hz])⟩,hz⟩

end QZ

structure GChar (F : Type) [Field F] where
  χ : GalAbs F →* QZ
  small : IsOpen (χ.ker : Set (GalAbs F))

namespace GChar

section field

variable {F : Type} [Field F] (m : GChar F)

def order := Nat.card m.χ.range

def fixed := IntermediateField.fixedField m.χ.ker

def norms : Subgroup Fˣ := (Units.map (Algebra.norm F (S := m.fixed))).range

variable [CharZero F]

def Cuts (E : Type) [Field E] [Algebra F E] [Normal F E] : Prop :=
  ∀ a : E →ₐ[F] AlgebraicClosure F, (quotient a).ker = m.χ.ker

lemma realized : ∃ L : FiniteGaloisIntermediateField F (AlgebraicClosure F), m.Cuts L := by
  obtain ⟨L,h⟩ := exists_quotient_ker_eq m.χ.ker m.small
  exact ⟨L,fun a => (quotient_ker_eq a L.val).trans h⟩

namespace Cuts

variable {m} {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (h : m.Cuts E)

include h

omit [CharZero F] [FiniteDimensional F E] in
lemma factors (a : E →ₐ[F] AlgebraicClosure F) :
    ∃ f : Gal(E/F) →* QZ, Function.Injective f ∧ ∀ σ, m.χ σ = f (quotient a σ) := by
  obtain ⟨f,e⟩ := exists_factor_of_surjective (quotient a).toMonoidHom
    (quotient_surjective a) m.χ (h a).le
  refine ⟨f,(injective_iff_map_eq_one f).mpr ?_,fun σ => DFunLike.congr_fun e σ⟩
  intro σ
  obtain ⟨g,rfl⟩ := quotient_surjective a σ
  intro b
  exact (h a).ge (show g ∈ m.χ.ker from (DFunLike.congr_fun e g).trans b)

lemma cyclic : IsCyclic Gal(E/F) := by
  obtain ⟨f,i,_⟩ := h.factors IsAlgClosed.lift
  exact isCyclic_of_injective_ringHom (QZ.e.comp f) (QZ.inj.comp i)

lemma degree : finrank F E = m.order := by
  let a : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  rw [← IsGalois.card_aut_eq_finrank, order]
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange m.χ).toEquiv]
  rw [← h a]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (quotient a).toMonoidHom (quotient_surjective a)).toEquiv).symm

omit h in
lemma norms {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (h : m.Cuts E) : m.norms = (Units.map (Algebra.norm F (S := E))).range := by
  let a : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have k : a.fieldRange.fixingSubgroup = m.χ.ker := by
    rw [← h a]
    ext g
    rw [mem_quotient_ker]
    refine ⟨fun hg x => hg ⟨a x,x,rfl⟩,?_⟩
    rintro p ⟨_,x,rfl⟩; exact p x
  have eq : m.fixed = a.fieldRange := by
    rw [fixed,← k,InfiniteGalois.fixedField_fixingSubgroup]
  let i := a.equivFieldRange.trans (IntermediateField.equivOfEq eq.symm)
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨Units.map i.symm.toMonoidHom y,Units.ext (Algebra.norm_eq_of_algEquiv _ _)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨Units.map i.toMonoidHom y,Units.ext (Algebra.norm_eq_of_algEquiv _ _)⟩

end Cuts

lemma pos : 0 < m.order := by
  obtain ⟨_,h⟩ := m.realized
  exact h.degree ▸ finrank_pos

omit [CharZero F] in
lemma pow_order (σ) : m.χ σ ^ m.order = 1 :=
  congrArg Subtype.val (show (⟨_,σ,rfl⟩ : m.χ.range) ^ m.order = 1 from pow_card_eq_one')

lemma pow_norm (x : Fˣ) : x ^ m.order ∈ m.norms := by
  obtain ⟨L,h⟩ := m.realized
  rw [h.norms,← h.degree]
  exact ⟨Units.map (algebraMap F L).toMonoidHom x,Units.ext (Algebra.norm_algebraMap ..)⟩

end field

variable {K : Type} [Field K] [NumberField K] [Places K]

variable (m : GChar K)

def atV (v : Place K) : GChar v.Completion where
  χ := m.χ.comp v.loc.toMonoidHom
  small := m.small.preimage v.loc.continuous

def N (v : Place K) : Subgroup v.Completionˣ := (m.atV v).norms

def unr (v : FPlace K) := v.inertia ≤ m.χ.ker

namespace Cuts
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable [IsGalois K L] {m} (h : m.Cuts L)
include h

section
variable {v : Place K} {w : Place L} [NormedAlgebra v.Completion w.Completion]
  (t : v.IsCompletionTower w)

include t

lemma loc [Normal v.Completion w.Completion] : (m.atV v).Cuts w.Completion := by
  obtain ⟨a,ha⟩ := v.exists_over t.below
  obtain ⟨b,e⟩ := t.exists_embedding_of_over a ha
  intro b'
  rw [quotient_ker_eq b' b]
  ext σ
  change quotient b σ = 1 ↔ v.loc σ ∈ m.χ.ker
  rw [← h a]
  change _ ↔ quotient a _ = 1
  rw [t.quotient_loc a b e]
  simp

lemma N_eq :
    m.N v = (Units.map (Algebra.norm v.Completion (S := w.Completion))).range := by
  have := t.isGalois
  have := t.finiteDimensional
  exact (h.loc t).norms

lemma relDegree : w.relDegree K = (m.atV v).order := by
  have := t.isGalois
  have := t.finiteDimensional
  rw [← t.finrank]
  exact (h.loc t).degree

lemma stab_degree : Nat.card (w.decompOver K) = (m.atV v).order := by
  rw [t.card_decompOver,t.finrank,h.relDegree t]

end

lemma ram {v : FPlace K} {w : FPlace L} (e : w.below K = v) :
    m.unr v ↔ w.ramificationIdx K = 1 := by
  obtain ⟨a,rfl⟩ := v.exists_over e
  rw [unr,← h a,v.inertia_le_ker_iff]

end Cuts

lemma tail : ∀ᶠ v in cofinite, m.unr v := FPlace.eventually_inertia_le m.small

lemma frob_order {v : FPlace K} (h : m.unr v) :
    orderOf (m.χ v.arithFrob) = (m.atV (.finite v)).order := by
  let Z := Subgroup.zpowers (m.χ v.arithFrob)
  let t : GChar v.Completion := m.atV (.finite v)
  suffices e : t.χ.range = Z by
    change _ = Nat.card t.χ.range
    rw [e,Nat.card_zpowers]
  let U := Z.comap t.χ
  have o : IsOpen (U : Set (GalAbs v.Completion)) := U.isOpen_of_mem_nhds
    (mem_of_superset (t.small.mem_nhds t.χ.ker.one_mem) (fun ⦃x⦄ hx => show t.χ x ∈ Z from by
      rw [show t.χ x = 1 from hx]; exact Z.one_mem))
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨localFrob v.Completion,rfl⟩)
  rintro _ ⟨σ,rfl⟩
  change σ ∈ U
  refine local_induction σ (fun τ hτ => ?_) (Subgroup.mem_zpowers _) (fun _ _ => U.mul_mem)
    (U.isClosed_of_isOpen o)
  change m.χ (v.loc τ) ∈ Z
  rw [show m.χ (v.loc τ) = 1 from h ⟨τ,hτ,rfl⟩]
  exact Z.one_mem

end GChar

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

def normTo (K : Type) [Field K] {E : Type} [Field E] [Algebra K E] : Eˣ →* Kˣ :=
  Units.map (Algebra.norm K)

open scoped FiberAlg

lemma norm_prod (x : Lˣ) (v : Place K) :
    ∏ w : Fiber L v, normTo v.Completion (atPlace w.1 x) = atPlace v (normTo K x) := by
  apply Units.ext
  change Units.coeHom _ _ = _
  rw [map_prod]
  exact Block.norm_d v x.val

namespace GChar

variable [IsGalois K L] {m : GChar K}

lemma Cuts.norm_local (h : m.Cuts L) (x : Lˣ) (v : Place K) :
    atPlace v (normTo K x) ∈ m.N v := by
  rw [← norm_prod]
  refine Subgroup.prod_mem _ (fun w _ => ?_)
  rw [h.N_eq (fiberTower w)]
  exact ⟨_,rfl⟩

end GChar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
