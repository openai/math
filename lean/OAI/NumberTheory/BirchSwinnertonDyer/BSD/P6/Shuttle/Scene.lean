module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Compass.LawLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Supply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.TwillDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Scene: primitive lattice with its integral deck representation
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 64000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Patch _root_.Matrix Matrix Comparator.Kato
open Module hiding Finite
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {e : ℤ} {y : E.cofShape → ℤ}
variable {T O I : Type} [CommRing O] [Algebra ℤ_[p] O] [Fintype I] [DecidableEq I]

local notation "Z" => ℤ_[p]

section

open BirchSwinnertonDyer.BSDSpec.Kato (Deck)
open Compass

variable {n : ℕ}

lemma index_apply (p : Primes) (n : ℕ) (g) : index p n g = cycMod ℚ (p.val ^ n) g :=
  Units.ext (cyc_toZModPow g p n)

/-- Deck representation viewed as a global representation. -/
abbrev onGal (r : Deck p n →* Matrix I I ℤ) : RepMat Γ I ℤ :=
  r.comp (index p n)

/-- Lattice action agrees with the diagonal family of characters. -/
def Reed (χ : T → Γ →* O) (B : Basis I Z (T → O)) (ρ : RepMat Γ I ℤ) : Prop :=
  ∀ g, (ρ g).castInt Z = Algebra.leftMulMatrix B (fun t => χ t g)

/-- The scene for the period calculation. -/
structure Scene (E : EC ℚ) (S : Finset Primes) (y : E.cofShape → ℤ) (e : ℤ)
    (r : Deck p n →* Matrix I I ℤ)
    (v : Basis I ℂ (I → ℂ)) (ν : I → Deck p n →* ℂ) : Prop where
  loom : Twill.Loom E p S (onGal r) y e v (fun i => (ν i).comp (index p n))
  ne : ∀ i, E.twS S (fun q => ν i (index p n (ratPlace q).arithFrob)) ≠ 0

lemma index_surjective : Function.Surjective (index p n) := by
  intro a
  obtain ⟨g,rfl⟩ := Brand.cycMod_surjective _ a
  exact ⟨g,index_apply ..⟩

namespace Scene

variable {r : Deck p n →* Matrix I I ℤ}
    {v : Basis I ℂ (I → ℂ)} {ν : I → Deck p n →* ℂ}
    (s : Scene E S y e r v ν)
include s

lemma eigen (i a) : (r a).castInt ℂ *ᵥ v i = ν i a • v i := by
  obtain ⟨g,rfl⟩ := index_surjective a
  exact s.loom.eigen i g

lemma sign (i) : ν i (-1) = e := by
  rw [← cycMod_qbarConj,← index_apply]
  apply smul_left_injective ℂ (v.ne_zero i)
  dsimp only
  rw [← s.eigen]
  change (onGal r qbarConj).castInt ℂ *ᵥ v i = _
  rw [s.loom.conj,show (e : Matrix I I ℤ).castInt ℂ = e from
    map_intCast ((Int.castRingHom ℂ).mapMatrix (m := I)) e, intCast_mulVec]

end Scene

private lemma deck_ready (r : Deck p n →* Matrix I I ℤ) (hp : p ∈ S) :
    Ready S (onGal r) where
  quiet q hq g hg := by
    have ne : q ≠ p := fun h => hq (h.symm ▸ hp)
    change r (index p n g) = _
    rw [index,MonoidHom.comp_apply,cyc_inertia (ratPlace q) ne hg,map_one,map_one]
  continuous := by
    suffices Continuous (cycMod ℚ (p.val ^ n)) by
      change Continuous (fun g => r (index p n g))
      simp_rw [index_apply]
      exact continuous_of_discreteTopology.comp this
    apply continuous_of_continuousAt_one
    rw [ContinuousAt,map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(cycMod_open_ker ℚ (p.val ^ n)).mem_nhds (map_one _)] with g hg
    exact Eq.symm hg

open Brand (Λ)
open PowerSeries (X)

/-- Family of finite characters. -/
def fieldChar (τ : T → Lane p e) (f : T → Λ p →ₐ[Z] O) (t : T) : Γ →* O :=
  pushC (f t).toRingHom (wind (τ t).val)

variable {τ : T → Lane p e} {f : T → Λ p →ₐ[ℤ_[p]] O}

private lemma make_rep
    (h : Harp Z (fun g t => fieldChar τ f t g))
    (θ : T → Deck p n →* O)
    (pack : ∀ t g, θ t (index p n g) = fieldChar τ f t g) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (B : Basis I Z (T → O)) (r : Deck p n →* Matrix I I ℤ),
      Reed (fieldChar τ f) B (onGal r) ∧
      ∃ H : Matrix I I ℤ, IsUnit H.det ∧ Hᵀ = H ∧
        ∀ g, (onGal r g)ᵀ * H * onGal r g = H := by
  obtain ⟨I,t,d,B,H,det,sy,act⟩ := h
  have rep (a) : ∃ M : Matrix I I ℤ,
      M.castInt Z = Algebra.leftMulMatrix B (fun t => θ t a) ∧ Mᵀ * H * M = H := by
    obtain ⟨g,rfl⟩ := index_surjective a
    obtain ⟨M,hm,good⟩ := act g
    simp_rw [pack]
    exact ⟨M,hm.symm,good⟩
  choose r hr gr using rep
  refine ⟨I,t,d,B, ⟨⟨r,?_⟩,?_⟩,?_,H,det,sy,fun g => gr _⟩
  · apply castInt_injective Z
    rw [hr,castInt_one,← map_one (Algebra.leftMulMatrix B)]
    congr 1; ext; simp
  · intro x y
    change r _ = r x * r y
    apply castInt_injective Z
    rw [castInt_mul,hr,hr,hr,← map_mul]
    congr 1; ext; simp
  intro g
  change (r (index p n g)).castInt Z = _
  rw [hr]
  simp_rw [pack]

private lemma Reed.conj {B : Basis I Z (T → O)} {ρ : RepMat Γ I ℤ}
    (s : Reed (fieldChar τ f) B ρ) :
    ρ qbarConj = (e : Matrix I I ℤ) := by
  have m : (fun t => fieldChar τ f t qbarConj) = (e : T → O) := by
    funext t
    change f t (wind (τ t).val qbarConj) = _
    rw [wind_conj,(τ t).property,map_intCast,Pi.intCast_apply]
  apply castInt_injective Z
  rw [s,m,map_intCast]
  exact (map_intCast ((Int.castRingHom Z).mapMatrix (m := I)) e).symm

variable {j : ℕ}

/-- Level of the primitive tests. -/
abbrev layer (p : Primes) (j : ℕ) := Brand.rad p + j

theorem scene
    [Fintype T] [IsDomain O]
    (hS : E.Eligible p S) (hy : E.Vane e y)
    (hj : 0 < j) (H : High E p S j)
    {ζ : O} (h : Halo p j ζ)
    (prim : ∀ t, IsPrimitiveRoot (f t (1 + X)) (p.val ^ j))
    (harp : Harp Z (fun g t => fieldChar τ f t g)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (B : Basis I Z (T → O)) (r : Deck p (layer p j) →* Matrix I I ℤ)
      (v : Basis I ℂ (I → ℂ)) (ν : I → Deck p (layer p j) →* ℂ),
      Reed (fieldChar τ f) B (onGal r) ∧ Scene E S y e r v ν := by
  let n := layer p j
  have pack (t) : ∃ θ : Deck p n →* O, ∀ g, θ (index p n g) = fieldChar τ f t g := by
    obtain ⟨χ,_,eq⟩ := Brand.gal_primitive (τ t).val (f t).toRingHom hj (prim t)
    exact ⟨χ.toMonoidHom.comp (Units.coeHom _), fun g => by rw [index_apply]; exact (eq g).symm⟩
  choose θ pack using pack
  obtain ⟨I,i,d,B,r,s,w⟩ := make_rep harp θ pack
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (Warp p))
  let k := w₀.base.comp (algebraMap Z ℚ_[p])
  obtain ⟨v,l,φ,_,_,eig⟩ := h.eye B k
  let ν i := (φ (l i).2).toMonoidHom.comp (θ (l i).1)
  have matchEq i g : ν i (index p n g) = φ (l i).2 (fieldChar τ f (l i).1 g) :=
    congrArg _ (pack _ _)
  refine ⟨I,i,d,B,r,v,ν,s,⟨hS,hy,deck_ready r hS.mem,s.conj,w,?_⟩,?_⟩
  · intro i g
    have m : (onGal r g).castInt ℂ = ((onGal r g).castInt Z).map k := by
      ext a b
      exact (map_intCast k _).symm
    rw [m,s,eig,MonoidHom.comp_apply,matchEq]
  · intro i
    change E.twS S (fun q => ν i (index p n (ratPlace q).arithFrob)) ≠ 0
    simp_rw [matchEq]
    exact H.ne _ (prim _) _

end

/-!
## Building cocycle columns

Given relative cocycles in each branch (over O, already evaluated),
build the integral columns in the tensor representation over ℤp.
Column i simply scales the family of cocycles by the i-th basis vector.
Likewise for boundary columns. This is the basis-change relation needed
for the Mag computation.

-/

section

variable {χ : T → Γ →* O}
variable {B : Basis I ℤ_[p] (T → O)} {ρ : RepMat Γ I ℤ}

local notation "A" => Twill.tensor E p ρ

/-- Identification with families on parity branches, twice each. -/
def spread (E : EC ℚ) (B : Basis I Z (T → O)) :
    (I × E.cofShape → Z) ≃ₗ[Z] (T → E.cofShape → O) where
  toFun x t k := B.equivFun.symm (fun i => x (i,k)) t
  invFun u ik := B.equivFun (fun t => u t ik.2) ik.1
  left_inv x := funext fun ⟨i,k⟩ => congrFun (B.equivFun.apply_symm_apply (fun i => x (i,k))) i
  right_inv u := funext fun t => funext fun k =>
    congrFun (B.equivFun.symm_apply_apply (fun t => u t k)) t
  map_add' x y := funext fun t => funext fun k =>
    congrFun (map_add B.equivFun.symm (fun i => x (i,k)) (fun i => y (i,k))) t
  map_smul' c x := funext fun t => funext fun k =>
    congrFun (map_smul B.equivFun.symm c (fun i => x (i,k))) t

omit [DecidableEq I] in
lemma spread_symm (u : T → E.cofShape → O) (i k) :
    (spread E B).symm u (i,k) = B.repr (fun t => u t k) i := rfl

lemma tensor_eq (g) :
    A g = kronecker ((ρ g).castInt Z) (E.cof.act p g) := rfl

lemma Reed.spread_act (r : Reed χ B ρ)
    (g x t) :
    spread E B (act (A g) x) t =
      act (E.gear p (χ t) g) (spread E B x t) := by
  obtain ⟨u,rfl⟩ := (spread E B).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  let y := fun t => act (E.gear p (χ t) g) (u t)
  change _ = y t
  refine congrFun ((spread E B).eq_symm_apply.mp ?_) t
  funext ⟨i,k⟩
  rw [act_eq, tensor_eq, r, mulVec, dotProduct, Fintype.sum_prod_type_right, spread_symm]
  let m := fun t => χ t g
  have : (fun t => y t k) = ∑ l, E.cof.act p g k l • (m * (fun t => u t l)) := by
    funext v
    unfold y
    rw [act_eq, EC.gear_apply, mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, map_apply, Pi.smul_apply, Algebra.smul_def, Pi.mul_apply]
    rw [_root_.mul_assoc, mul_left_comm]
  rw [this, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Finsupp.smul_apply, ← congrFun
    (Algebra.leftMulMatrix_mulVec_repr B m (fun t => u t l)) i]
  rw [mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kronecker, kronecker_apply, spread_symm, _root_.mul_assoc, mul_left_comm]

variable {z : T → Γ → E.cofShape → O}

/-- Columns in tensor coordinates. -/
def col (E : EC ℚ) (B : Basis I Z (T → O)) (z : T → Γ → E.cofShape → O) :
    I → Γ → I × E.cofShape → Z :=
  fun i g => (spread E B).symm (fun t => B i t • z t g)

omit [DecidableEq I] in
lemma spread_col (i g) :
    spread E B (col E B z i g) = fun t => B i t • z t g :=
  LinearEquiv.apply_symm_apply _ _

lemma col_entry (i g j k) : col E B z i g (j,k) =
    Algebra.leftMulMatrix B (fun t => z t g k) j i := by
  rw [col, spread_symm, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
  rfl

omit [DecidableEq I] in
lemma col_of_zero {g} (h : ∀ t, z t g = 0) (i) :
    col E B z i g = 0 := by
  apply (spread E B).injective
  rw [spread_col, map_zero]
  ext t : 1
  rw [h,smul_zero]
  rfl

lemma Reed.col_rel [Finite T] [TopologicalSpace O] [IsTopologicalRing O]
    [IsModuleTopology ℤ_[p] O]
    (r : Reed χ B ρ)
    (rel : ∀ t, Relative S (E.gear p (χ t)) (z t)) (i) :
    Relative S A (col E B z i) where
  law g k := by
    apply (spread E B).injective
    funext t
    rw [map_add, Pi.add_apply, r.spread_act, spread_col, spread_col, spread_col]
    dsimp only
    rw [(rel _).law, smul_add, act_smul]
  continuous := by
    have c : Continuous (spread E B).symm :=
      IsModuleTopology.continuous_of_linearMap (spread E B).symm.toLinearMap
    apply c.comp
    exact continuous_pi fun t => (rel t).continuous.const_smul (B i t)
  quiet q hq g hg := col_of_zero (fun t => (rel t).quiet q hq g hg) i
  arch := col_of_zero (fun t => (rel t).arch) i

/-- Boundary family downstairs. -/
def hem (E : EC ℚ) (p : Primes) {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    (y : E.cofShape → ℤ) (χ : T → Γ →* O) (t : T) :
    Γ → E.cofShape → O :=
  post (E.gear p (χ t)) (fun k => (y k : O))

lemma Reed.col_hem (r : Reed χ B ρ)
    (y : E.cofShape → ℤ) (i) :
    col E B (hem E p y χ) i =
      post A (fun jk => if jk.1 = i then (y jk.2 : Z) else 0) := by
  let x : I × E.cofShape → Z := fun jk => if jk.1 = i then (y jk.2 : Z) else 0
  let y' : E.cofShape → O := fun k => y k
  have sx (t) : spread E B x t = B i t • y' := by
    funext k
    change B.equivFun.symm (fun j => if j = i then (y k : Z) else 0) t = _ * (y k : O)
    rw [Basis.equivFun_symm_apply]
    simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp [Algebra.smul_def, mul_comm]
  funext g
  change _ = post A x g
  apply (spread E B).injective
  funext t
  rw [spread_col, post, map_sub, Pi.sub_apply, r.spread_act, sx, act_smul, ← smul_sub]
  rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
