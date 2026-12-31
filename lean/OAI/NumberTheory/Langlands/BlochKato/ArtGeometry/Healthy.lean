module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Rule
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.RulePolar
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-!
# Verification of common-field inputs from single-term laws
-/

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

/-!
## Trace compatibility for projectors
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

namespace Rule

open Filter Poly

variable {F : Type} [Field F] [NumberField F]
variable [Cohomology] [FiniteDimensionality]
variable {ι E : Type} [Finite ι] {x : ι → Piece F}
variable (R : Rule F) (p : ℕ) [Fact p.Prime]

def cycleTrace (a b : Edge E x) (g : AbsGal F) : ℚ_[p] :=
  LinearMap.trace ℚ_[p] (total p x) (R.block p b * R.block p a * (total p x).ρ g)

lemma cycleTrace_eq (a b : Edge E x) (g : AbsGal F) :
    R.cycleTrace p a b g =
      LinearMap.trace ℚ_[p] ((x b.t).rep p)
        (R.act p b.wire ∘ₗ proj p x b.s ∘ₗ insert p x a.t ∘ₗ R.act p a.wire ∘ₗ
          proj p x a.s ∘ₗ (total p x).ρ g ∘ₗ insert p x b.t) := by
  let f := R.act p b.wire ∘ₗ proj p x b.s ∘ₗ insert p x a.t ∘ₗ R.act p a.wire ∘ₗ
    proj p x a.s ∘ₗ (total p x).ρ g
  change LinearMap.trace _ _ (insert _ _ _ ∘ₗ f) = _
  rw [LinearMap.trace_comp_comm']
  rfl

lemma cycleTrace_zero {a b : Edge E x} (h : ¬ (a.s = b.t ∧ b.s = a.t)) (g : AbsGal F) :
    R.cycleTrace p a b g = 0 := by
  rw [cycleTrace_eq]
  refine Eq.trans (congrArg (LinearMap.trace _ _) ?_) (map_zero _)
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,rho_insert]
  by_cases ha : a.s = b.t
  · rw [proj_insert_ne _ _ (show b.s ≠ a.t from fun hb => h ⟨ha,hb⟩), map_zero]
  · rw [proj_insert_ne _ _ ha]
    simp

lemma cycleTrace_trace {i j} (w : Wire (x i) (x j)) (u : Wire (x j) (x i))
    (a b : E) (g : AbsGal F) :
    R.cycleTrace p ⟨i,j,w,a⟩ ⟨j,i,u,b⟩ g = R.trace p w u g := by
  rw [cycleTrace_eq]
  unfold trace
  dsimp only
  refine congrArg (LinearMap.trace _ _) (LinearMap.ext fun z => ?_)
  simp [rho_insert]

variable {R}

lemma Compatible.cycleTrace (h : R.Compatible) (p' : ℕ) [Fact p'.Prime]
    (a b : Edge E x) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ r : ℚ,
      R.cycleTrace p a b (v.gFrob ^ n) = r ∧ R.cycleTrace p' a b (v.gFrob ^ n) = r := by
  by_cases h' : a.s = b.t ∧ b.s = a.t
  · cases a; cases b; dsimp only at h'; obtain ⟨rfl,rfl⟩ := h'
    simp only [cycleTrace_trace]
    exact h ..
  · exact Eventually.of_forall fun _ _ _ => ⟨0,by simp [cycleTrace_zero _ _ h']⟩

variable (R) [Field E] [NumberField E]

def matrixTrace (u : View E) (a b : Matrices E x) (g : AbsGal F) : ℂ :=
  u.cast (LinearMap.trace _ _ (R.eval u.v b * R.eval u.v a * (ambient u.v x).ρ g))

lemma matrixTrace_single (u : View E) (a b : Edge E x) (g : AbsGal F) :
    R.matrixTrace u [a] [b] g =
      u.foot b.coeff * (u.foot a.coeff *
        u.cast (algebraMap _ _ (R.cycleTrace u.v.p.val a b g))) := by
  have h : R.eval u.v [b] * R.eval u.v [a] * (ambient u.v x).ρ g =
      algebraMap E u.v.Comp b.coeff • algebraMap E u.v.Comp a.coeff •
        (R.block _ b * R.block _ a * (total u.v.p.val x).ρ g).baseChange u.v.Comp := by
    simp only [eval_cons,eval_nil,add_zero,smul_mul_assoc,mul_smul_comm]
    rw [Module.End.mul_eq_comp _ ((total _ _).ρ g), LinearMap.baseChange_comp]
    rw [Module.End.mul_eq_comp (R.block _ b), LinearMap.baseChange_comp]
    exact smul_comm ..
  unfold matrixTrace
  rw [h,map_smul,smul_eq_mul,map_smul,smul_eq_mul,map_mul,map_mul]
  erw [LinearMap.trace_baseChange]
  rfl

lemma matrixTrace_left (u : View E) (a : Edge E x) (m n : Matrices E x) (g) :
    R.matrixTrace u (a::m) n g = R.matrixTrace u [a] n g + R.matrixTrace u m n g := by
  simp [matrixTrace,eval_cons,eval_nil,mul_add,add_mul]

lemma matrixTrace_right (u : View E) (a : Edge E x) (m n : Matrices E x) (g) :
    R.matrixTrace u m (a::n) g = R.matrixTrace u m [a] g + R.matrixTrace u m n g := by
  simp [matrixTrace,eval_cons,eval_nil,add_mul]

variable {R}

lemma Compatible.matrixTrace (h : R.Compatible) (u u' : View E) (e : u.foot = u'.foot)
    (m n : Matrices E x) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ r : ℕ, 0 < r →
      R.matrixTrace u m n (v.gFrob ^ r) = R.matrixTrace u' m n (v.gFrob ^ r) := by
  have single (a : Edge E x) :
      ∀ᶠ v : FinPlace F in cofinite, ∀ r : ℕ, 0 < r →
        R.matrixTrace u [a] n (v.gFrob ^ r) = R.matrixTrace u' [a] n (v.gFrob ^ r) := by
    induction n with
    | nil => simp [Rule.matrixTrace,eval_nil]
    | cons b n ih =>
      filter_upwards [ih,h.cycleTrace u.v.p.val u'.v.p.val a b] with v iv hv
      intro r hr
      obtain ⟨t,h₁,h₂⟩ := hv r hr
      rw [matrixTrace_right,matrixTrace_right R u',iv r hr,matrixTrace_single,matrixTrace_single,
        h₁,h₂,e]
      simp

  induction m with
  | nil => simp [Rule.matrixTrace,eval_nil]
  | cons a m ih =>
    filter_upwards [ih,single a] with v iv hv
    intro r hr
    rw [matrixTrace_left,matrixTrace_left R u',iv r hr,hv r hr]

theorem Compatible.family_trace (h : R.Compatible) (hc : R.Commutes)
    {H : Type} [Group H] [Finite H] {M : SystemData E H x} (hp : R.Projector M)
    (u u' : View E) (e : u.foot = u'.foot) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ (b : H) (r : ℕ), 0 < r →
      u.cast (((family hc hp).M u.v).char (b,v.gFrob ^ r)) =
      u'.cast (((family hc hp).M u'.v).char (b,v.gFrob ^ r)) := by
  refine eventually_all.mpr fun b => ?_
  filter_upwards [h.matrixTrace u u' e (M.op b) M.e] with v hv
  intro r hr
  unfold family
  dsimp only
  rw [Cut.Projector.trace,Cut.Projector.trace]
  exact hv r hr

end Rule

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

/-!
## Weight and geometricity of projector summands
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Filter FRep Poly

variable {F : Type} [Field F] [NumberField F]
variable (p : ℕ) [Fact p.Prime]

lemma eventually_away :
    ∀ᶠ v : FinPlace F in cofinite, v.p.val ≠ p := by
  rw [eventually_cofinite]
  exact (FinPlace.finite_over F ⟨p, Fact.out⟩).subset
    (fun v hv => Subtype.ext (not_ne_iff.mp hv))

lemma cyclo_frob {v : FinPlace F} (hv : v.p.val ≠ p) :
    cycloQ F p v.gFrob = (v.q : ℚ_[p])⁻¹ := by
  rw [FinPlace.gFrob, cycloQ_galMap, cycloQ_gFrob, FinPlace.resCard_comp]
  rwa [FinPlace.resChar_comp]

variable (σ : QpBar p ≃+* ℂ)

lemma tate_weight (n : ℤ) :
    (tateLine F p n).HasWeight σ (-2*n) := by
  filter_upwards [eventually_away p] with v hv
  intro z hz
  unfold gFrobRoots tateLine at hz
  rw [roots_line, Multiset.mem_singleton] at hz
  rw [hz, cycloPowOver_apply', cyclo_frob p hv,
    show ((↑(-2*n) : ℝ) / 2) = ((-n : ℤ) : ℝ) by push_cast; ring,
    Real.rpow_intCast]
  simp

variable [Cohomology] [FiniteDimensionality]

lemma Piece.iso_tate (x : Piece F) :
    ((x.rep p).baseChange (QpBar p)).Iso
      ((x.var.rep p x.i).tate x.j) := by
  unfold rep
  refine (baseChange_twist ..).trans ?_
  have h : (algebraMap ℚ_[p] (QpBar p)).toMonoidHom.comp
      (cycloPowOver F p ℚ_[p] x.j) = cycloPow F p x.j := by
    ext g
    simp [cycloPow, cycloPowOver_apply']
  rw [h]
  exact .refl _

variable {ι : Type} [Finite ι]

namespace Rule

lemma total_geo [PeriodRings] [GeoAPI] [GlobalGeometric] (x : ι → Piece F) :
    ((total p x).baseChange (QpBar p)).Geometric := by
  rw [(baseChange_pi ..).geometric_iff, geometric_pi_iff]
  intro i
  exact ((x i).iso_tate p).geometric_iff.mpr ((GlobalGeometric.geometric ..).tate _)

lemma total_weight [GlobalPure] (x : ι → Piece F) :
    ((total p x).baseChange (QpBar p)).HasWeight σ (-1) := by
  rw [(baseChange_pi ..).hasWeight_iff, hasWeight_pi]
  intro i
  rw [((x i).iso_tate p).hasWeight_iff, ← (tensor_tateLine ..).hasWeight_iff,
    show (-1 : ℤ) = (x i).i + (-2*(x i).j) by have := (x i).eq; omega]
  refine HasWeight.tensor ?_ (tate_weight ..)
  filter_upwards [GlobalPure.pure (x i).var p (x i).i] with v hv
  simpa using hv σ

variable {E H : Type} [Field E] [NumberField E] [Group H]
variable {R : Rule F} (hc : R.Commutes)
variable {x : ι → Piece F} {M : SystemData E H x} (hp : R.Projector M)

lemma family_embeds (u : View E) :
    ((family hc hp).S u).Embeds
      ((total u.v.p.val x).baseChange (QpBar u.v.p.val)) := by
  have e := (hp u.v).embeds (hc.cut u.v M)
  have t : u.τ.val.comp (algebraMap ℚ_[u.v.p.val] u.v.Comp) =
      algebraMap _ _ :=
    RingHom.ext (PEmbedding.algHomEquiv u.τ).commutes
  have z := (total u.v.p.val x).map_map
    (algebraMap ℚ_[u.v.p.val] u.v.Comp) u.τ.val
  rw [t, map_algebraMap, map_algebraMap] at z
  exact (e.map u.τ.val).trans z.embeds

lemma family_geom [PeriodRings] [GeoAPI] [GlobalGeometric] (u : View E) :
    ((family hc hp).S u).Geometric :=
  (total_geo _ _).of_embeds (family_embeds hc hp u)

lemma family_weight [GlobalPure] (u : View E) :
    ((family hc hp).S u).HasWeight u.ι (-1) :=
  (total_weight ..).of_embeds (family_embeds hc hp u)

end Rule
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

/-!
## From single wires to the arithmetic input
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Poly

namespace Rule

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable [Cohomology] [FiniteDimensionality]
variable {R : Rule F}

omit [Cohomology] [FiniteDimensionality] in
lemma exists_embedding_real (u : E →+* ℝ) (v : FinPlace E) :
    ∃ f : v.Comp →+* ℂ, ∀ a : E, starRingEnd ℂ (f (algebraMap _ _ a)) =
      f (algebraMap _ _ a) := by
  obtain ⟨τ⟩ : Nonempty (PEmbedding v.p.val v.Comp) :=
    PEmbedding.nonempty_iff.mpr (by rw [v.resChar_comp])
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  obtain ⟨i,hi⟩ := exists_padic_complex_comparison
    (τ.val.comp (algebraMap _ _)) ((algebraMap ℝ ℂ).comp u)
  refine ⟨i.toRingHom.comp τ.val, fun a => ?_⟩
  have eq : (i.toRingHom.comp τ.val) (algebraMap _ _ a) = (u a : ℂ) := hi a
  rw [eq,Complex.conj_ofReal]

theorem healthy [PeriodRings] [GeoAPI] [GlobalGeometric] [GlobalPure]
    {ι : Type} [Finite ι] {x : ι → Piece F}
    {H : Type} [Group H] [Finite H] {M : SystemData E H x}
    (h : R.Laws) (hp : R.Projector M) : (family h.commutes hp).Healthy where
  geometric := family_geom h.commutes hp
  weight := family_weight h.commutes hp
  compat := h.compatible.family_trace h.commutes hp

  real u v := by
    obtain ⟨f,hf⟩ := exists_embedding_real u v
    let := f.toAlgebra
    let := (f.comp (algebraMap ℚ_[v.p.val] _)).toAlgebra
    have : IsScalarTower ℚ_[v.p.val] v.Comp ℂ := .of_algebraMap_eq (fun _ => rfl)
    let := Fintype.ofFinite ι
    obtain ⟨b,hb⟩ := eval_polar v x h.polarized hf
    exact (hp v).hasAlt (h.commutes.cut v M) b (hb M.e) (fun g => hb (M.op g))

end Rule
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
