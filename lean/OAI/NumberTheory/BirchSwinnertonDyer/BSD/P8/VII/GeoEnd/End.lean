module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.TowerAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.EvenSigns.Even
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.GeoEnd

set_option autoImplicit false
open BSD.Common BSDSpec.P8.VII CategoryTheory EvenSigns

/-! ### The identity -/

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

theorem traceless_square (X : Mat) (h : X.trace = 0) :
    X ^ 2 = (-X.det) • (1 : Mat) := by
  have h11 : X 1 1 = -(X 0 0) := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    simpa [Matrix.trace,Fin.sum_univ_two] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,h11,
      Matrix.det_fin_two] <;> ring

theorem mat_pi (a b c : Mat) :
    (a*b - b*a)^2 * c = c * (a*b - b*a)^2 := by
  rw [traceless_square]
  · simp
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm,sub_self]

section

variable {K : Type} [Field K] (G : GS K)

def analytic (i : K →+* ℂ) : End G →+* Module.End ℂ (G.bc i).Lie where
  toFun φ := ((show G ⟶ G from φ).bc i).lie
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable [G.IsAV]

theorem faithful (i : K →+* ℂ) : Function.Injective (analytic G i) := by
  intro (φ : G ⟶ G) (ψ : G ⟶ G) h
  change (φ.bc i).lie = (ψ.bc i).lie at h
  refine GS.hom_ext_ac (a := i) fun x => ?_
  obtain ⟨y,rfl⟩ := (G.bc i).surjective_exp_complex x
  rw [φ.app_exp_bc,ψ.app_exp_bc,h]

theorem end_pi (i : K →+* ℂ) (hg : G.dim = 2) (a b c : End G) :
    (a*b - b*a)^2 * c = c * (a*b - b*a)^2 := by
  apply faithful G i
  have hr : Module.finrank ℂ (G.bc i).Lie = 2 := by simp [GS.finrank_lie,hg]
  apply (LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq ℂ _ hr)).injective
  simp only [map_mul,map_pow,map_sub]
  exact mat_pi ..

end

/-! ### Even signs and conjugation -/

abbrev K := AlgebraicClosure ℚ
abbrev f := algebraMap ℚ K
abbrev G := J.toGS.bc f
abbrev E := End G
abbrev T := ntors (J.pts K) 2

def index : I ≃ Branch K := (Fintype.equivFinOfCardEq (Branch.card K)).symm

def sign : T →+ V where
  toFun x := ⟨fun i => J.descent.sign f x (index i),
    (index.sum_comp _).trans ((J.descent.sign_image _ _).mp ⟨x,rfl⟩)⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem sign_val (x : T) (i : I) :
    (sign x).val i = J.descent.sign f x (index i) := rfl

theorem bijective : Function.Bijective sign := by
  constructor
  · intro x y e
    refine J.descent.sign_injective f (funext fun θ => ?_)
    obtain ⟨i,rfl⟩ := index.surjective θ
    rw [← sign_val,← sign_val,e]
  · intro y
    obtain ⟨x,hx⟩ := (J.descent.sign_image f (fun θ => y.val (index.symm θ))).mpr
      ((index.symm.sum_comp _).trans (sum_eq y))
    exact ⟨x,by ext; simp [hx]⟩

def preimage := (AddEquiv.ofBijective _ bijective).symm

theorem pre_sign (x : T) : preimage (sign x) = x := preimage.apply_symm_apply _

def operate (φ : E) : T →+ T := ntors.map 2 (show G ⟶ G from φ).onBase

def reprFun (φ : E) : M :=
  (sign.comp ((operate φ).comp preimage.toAddMonoidHom)).toZModLinearMap 2

theorem reprFun_sign (φ : E) (x : T) :
    reprFun φ (sign x) = sign (operate φ x) := by
  change sign (operate φ (preimage _)) = _
  rw [pre_sign]

theorem on_sign {A B : M} (h : ∀ x, A (sign x) = B (sign x)) : A = B :=
  LinearMap.ext (fun y => by obtain ⟨x,rfl⟩ := bijective.2 y; exact h x)

def rep : E →+* M where
  toFun := reprFun
  map_one' := on_sign fun x => by rw [reprFun_sign]; rfl
  map_zero' := on_sign fun x => by
    rw [reprFun_sign, LinearMap.zero_apply,← map_zero sign]; rfl
  map_mul' a b := on_sign fun x => by
    rw [Module.End.mul_apply, reprFun_sign,reprFun_sign,reprFun_sign]; rfl
  map_add' a b := on_sign fun x => by
    rw [LinearMap.add_apply, reprFun_sign,reprFun_sign,reprFun_sign,← map_add]; rfl

theorem rep_sign (φ : E) (x : T) :
    rep φ (sign x) = sign (operate φ x) := reprFun_sign ..

theorem conjugation (σ : Equiv.Perm I) (φ : E) :
    ∃ ψ : E, ∀ x, rep ψ (act σ x) = act σ (rep φ x) := by
  obtain ⟨g,hg⟩ := branch_perm (index.symm.trans (σ.trans index))
  let t := g.toRingEquiv.toRingHom
  have hi (i : I) : Branch.map t (index i) = index (σ i) := by simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using hg (index i)
  have h : t.comp f = f := Subsingleton.elim _ _
  let a : T →+ T := ntors.map 2 (J.toGS.map t h)
  have act_sign (x : T) : act σ (sign x) = sign (a x) := by
    ext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    rw [act_val,sign_val,sign_val,← hi]
    exact (J.descent.sign_map t h _ _).symm
  let φ' : G ⟶ G := φ
  refine ⟨φ'.bcMap t h,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := bijective.2 x
  rw [act_sign,rep_sign,rep_sign,act_sign]
  exact congrArg sign (Subtype.ext (φ'.bcMap_naturality t h x.val))

def closure_into {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L] :
    AlgebraicClosure K →+* L :=
  (IsAlgClosed.lift (R := K)).toRingHom

theorem constraint : Constraint rep.range where
  identity := by
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    let i : K →+* ℂ := closure_into
    have hg : G.dim = 2 := (GS.dim_bc _ _).trans J.dim_eq
    simpa only [map_mul,map_pow,map_sub] using congrArg rep (end_pi _ i hg a b c)
  symm := by
    rintro σ _ ⟨φ,rfl⟩
    obtain ⟨ψ,h⟩ := conjugation σ φ
    exact ⟨_,⟨ψ,rfl⟩,h⟩

theorem scalar (φ : E) : rep φ = 0 ∨ rep φ = 1 :=
  constraint.scalar ⟨_,rfl⟩

theorem divides (φ : E) (h : rep φ = 0) : ∃ ψ : E, 2 • ψ = φ := by
  refine (GS.exists_divisor_ac (by norm_num) (show G ⟶ G from φ) (.id K)).mpr ?_
  intro x hx
  have e : operate φ ⟨x,hx⟩ = 0 := by
    apply bijective.1
    rw [← rep_sign,h,LinearMap.zero_apply,map_zero]
  exact congrArg Subtype.val e

/-! ### Integral conclusion -/

theorem integral_with_basis {ι : Type*} (b : Module.Basis ι ℤ E) (x : E) :
    ∃ n : ℤ, x = n • (1 : E) := by
  classical
  -- Anything with a unit coordinate must map to one.
  have aux (i : ι) (y : E) (hy : b.repr y i = 1) : rep y ≠ 0 := by
    intro h
    obtain ⟨z,rfl⟩ := divides y h
    simp only [two_nsmul,map_add,Finsupp.add_apply] at hy
    omega
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨0,b.repr.injective (by ext j; exact isEmptyElim j)⟩
  obtain ⟨i⟩ := h
  have one (j) : rep (b j) = 1 := (scalar _).resolve_left (aux j _ (by simp))
  have hi (j : ι) : i = j := by
    by_contra ne
    exact aux i (b i - b j) (by simp [Ne.symm ne]) (by simp [one])
  -- Now on the rank-one group, every left multiplication is an integer.
  have eq (y : E) : y = (b.repr y i) • b i := by
    apply b.repr.injective
    ext j
    obtain rfl := hi j
    rw [map_smul, b.repr_self, Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  refine ⟨b.repr (x * b i) i,?_⟩
  conv_lhs => rw [← mul_one x,eq 1,mul_smul_comm,eq (x * _)]
  conv_rhs => rhs; rw [eq 1]
  exact smul_comm ..

public theorem integral (φ : End (J.toGS.bc (algebraMap ℚ (AlgebraicClosure ℚ)))) :
    ∃ n : ℤ, φ = n • 𝟙 _ := by
  have : Module.Finite ℤ E := GS.hom_finite ..
  have : IsAddTorsionFree E := GS.hom_isAddTorsionFree ..
  exact integral_with_basis (Module.Free.chooseBasis ℤ E) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.GeoEnd
