module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ProofsCharacter
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
Structure of commutative affine groups over an algebraically closed field II:
for a smooth connected finite type group in positive characteristic,
a high p-power has image a split torus.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TensorProduct CategoryTheory AlgebraicGeometry

namespace BSD.Common.GS.AffCoalgebra

variable {K : Type} [Field K]
variable (G : GS K) [G.Aff]

lemma ft_func [G.FiniteType] : Algebra.FiniteType K G.Func := by
  have h : LocallyOfFiniteType (spMap (algebraMap K G.Func)) :=
    (G.space.prop_func @LocallyOfFiniteType).mp (inferInstanceAs (LocallyOfFiniteType G.scheme.hom))
  unfold spMap at h
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
  exact RingHom.finiteType_algebraMap.mp h

omit [G.Aff] in
lemma domain [G.IsSmooth] [G.GeomConnected] : IsDomain G.Func := by
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left := G.integral_of_smooth_conn
  exact Function.Injective.isDomain G.space.funcGamma G.space.funcGamma.injective

omit [G.Aff] in
lemma func_ext [IsAlgClosed K] [G.IsSmooth] [G.GeomConnected] [G.FiniteType] {x y : G.Func}
    (h : ∀ z : G.pts K, G.evalPts z x = G.evalPts z y) : x = y := by
  let f (x : G.Func) : G.space ⟶ (Ga K).space := {
    app := fun _ z => G.eval z x
    naturality := fun i w z => eval_map_apply i w z x
  }
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left := G.integral_of_smooth_conn
  have he : f x = f y := Sch.hom_ext_ac h
  exact GS.func_ext (fun z => congrArg (fun a => a.app _ z) he)

def M : Subgroup G.Funcˣ where
  carrier := {u | Like G (u : G.Func)}
  one_mem' := ⟨map_one _,map_one _⟩
  mul_mem' := by
    rintro u v ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    exact ⟨by rw [Units.val_mul, map_mul,h₁,h₃,one_mul],
           by rw [Units.val_mul,map_mul,h₂,h₄,Algebra.TensorProduct.tmul_mul_tmul]⟩
  inv_mem' := by
    rintro u ⟨he,hd⟩
    constructor
    · have := congrArg (eps G) (Units.inv_mul u)
      rwa [map_mul,he,mul_one,map_one] at this
    · apply (u.isUnit.map (delta G)).mul_left_cancel
      rw [← map_mul, Units.mul_inv, map_one, hd, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv]
      rfl

def val : M G →* G.Func := (Units.coeHom _).comp (M G).subtype

variable {G}

lemma like (u : M G) : Like G (val G u) := u.property

variable (G)

lemma injective_val : Function.Injective (val G) := fun _ _ h => Subtype.ext (Units.ext h)

lemma li_val : LinearIndependent K (val G) := by
  let := coord G
  let f (u : M G) : GroupLike K G.Func := ⟨_, (like u).one, (like u).tmul⟩
  exact linearIndep_groupLikeVal.comp f fun _ _ h => injective_val G (congrArg GroupLike.val h)

local instance [G.IsSmooth] [G.GeomConnected] : IsMulTorsionFree (M G) := by
  have := domain G
  refine ⟨fun n hn x y he => ?_⟩
  change x ^ n = y ^ n at he
  rw [← div_eq_one]
  apply injective_val G
  rw [map_one, ← sub_eq_zero]
  have hi : _root_.IsIntegral K (val G (x/y)) := .of_pow (Nat.pos_of_ne_zero hn) (by
    rw [← map_pow, div_pow, he, div_self', map_one]; exact isIntegral_one)
  by_contra hne
  exact (((hi.sub isIntegral_one).isUnit hne).map (eps G)).ne_zero
    (by rw [map_sub, (like _).one, map_one, sub_self])

abbrev kM := MonoidAlgebra K (M G)

def of : M G →* kM G := MonoidAlgebra.of K _

def embed (q : ℕ) : kM G →ₐ[K] G.Func :=
  MonoidAlgebra.lift K _ _ ((val G).comp (powMonoidHom q))

lemma span_of : Submodule.span K (Set.range (of G)) = ⊤ := by
  have he : ⇑(of G) = ⇑(MonoidAlgebra.basis (M G) K) := by
    funext u; rw [MonoidAlgebra.basis_apply]; rfl
  rw [he,Module.Basis.span_eq]

lemma embed_of (q : ℕ) (u) : embed G q (of G u) = val G u ^ q := by
  rw [← map_pow]; exact MonoidAlgebra.lift_of _ _

lemma injective_embed [G.IsSmooth] [G.GeomConnected] {q : ℕ} (hq : q ≠ 0) :
    Function.Injective (embed G q) := by
  refine LinearMap.injective_of_linearIndependent (f := (embed G q).toLinearMap) (span_of G) ?_
  refine Eq.mp (congrArg (fun x => LinearIndependent K x) ?_) ((li_val G).comp _ (pow_left_injective hq))
  funext u
  exact (map_pow (val G) u q).trans (embed_of G q u).symm

variable {R : Type} [CommRing R] {i : K →+* R}

def pull (q : ℕ) : G.Func →ₐ[K] G.Func := (q • 𝟙 G : G ⟶ G).pullFun

omit [G.Aff] in
lemma eval_pull (q : ℕ) (x) (z : G.pt i) :
    G.eval z (pull G q x) = G.eval (q • z) x := eval_pullFun _ _ _

lemma pull_val (q : ℕ) (u : M G) : pull G q (val G u) = val G u ^ q := by
  apply GS.func_ext
  intro R _ i z
  rw [eval_pull,map_pow]
  exact congrArg (fun (x : (Gm K).pt i) => x.toMul.val) (map_nsmul ((like u).hom.app i) q z)

structure Factor (q : ℕ) where
  l : G.Func →ₐ[K] kM G
  embed_l (x) : embed G q (l x) = pull G q x
  l_val (u) : l (val G u) = of G u

section

variable [G.IsSmooth] [G.GeomConnected] [G.FiniteType] [IsAlgClosed K]

lemma high_pow (p : ℕ) [Fact p.Prime] [CharP K p] (x : G.Func) :
    ∃ d, ∀ m : ℕ, d ≤ p ^ m → pull G (p ^ m) x ∈ (embed G (p ^ m)).range := by
  obtain ⟨W,hfin,hx,hw⟩ := stable G x
  refine ⟨Module.finrank K W, fun m hm => ?_⟩
  let q := p ^ m
  let P := (embed G q).range.comap (pull G q)
  refine joint_mem_le _ (commute_T G) p m P.toSubmodule W hw hm ?_ hx
  intro y f a hne hy hf
  obtain ⟨u,hu,ha⟩ := like_of_eigen G y a hne hy
  let v : M G := ⟨hu.isUnit.unit, hu⟩
  refine ⟨eps G f • of G v, ?_⟩
  change embed G q (eps G f • of G v) = pull G q f
  rw [map_smul, embed_of]
  refine func_ext G fun z => ?_
  rw [map_smul, map_pow]
  change _ = G.eval z (pull G q f)
  rw [eval_pull]
  change (eps G f) * (δ G z u ^ (p ^ m)) = δ G ((p ^ m) • z) f
  rw [← eps_T _ _ f, T_δ_nsmul, hf, ha, map_smul, smul_eq_mul,mul_comm]

lemma factor (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∃ m : ℕ, Nonempty (Factor G (p ^ m)) := by
  obtain ⟨s,hs⟩ := (ft_func G).out
  choose d hd using high_pow G p
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (s.sup d) hp.out.one_lt
  let q := p ^ m
  have inj := injective_embed G (q := q) (pow_ne_zero _ hp.out.ne_zero)
  have le : ⊤ ≤ (embed G q).range.comap (pull G q) := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun x hx => hd x m ((Finset.le_sup hx).trans hm.le)
  let r := (pull G q).codRestrict (embed G q).range (fun x => le (x := x) Algebra.mem_top)
  let e := AlgEquiv.ofInjective _ inj
  let l := e.symm.toAlgHom.comp r
  have hl (x) : embed G q (l x) = pull G q x :=
    congrArg Subtype.val (e.apply_symm_apply (r x))
  refine ⟨m,⟨l,hl,fun u => inj ?_⟩⟩
  rw [hl,pull_val,embed_of]

end

variable {G} {q : ℕ}

/-- The factor exhibits k[M] as a quotient; hence M is finitely generated. -/
lemma Factor.fg [G.FiniteType] (f : Factor G q) : Group.FG (M G) := by
  have := ft_func G
  have le : ⊤ ≤ f.l.range.toSubmodule := by
    rw [← span_of]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun u => ⟨_, f.l_val u⟩)
  exact MonoidAlgebra.finiteType_iff_group_fg.mp
    (Algebra.FiniteType.of_surjective f.l (fun x => le (Submodule.mem_top (x := x))))

variable {n : ℕ}
abbrev HasBasis (G : GS K) [G.Aff] (n : ℕ) :=
  Module.Basis (Fin n) ℤ (Additive (M G))

lemma Factor.hasBasis [G.IsSmooth] [G.GeomConnected] [G.FiniteType] (f : Factor G q) :
    ∃ n, Nonempty (HasBasis G n) := by
  have := f.fg
  have : Module.Finite ℤ (Additive (M G)) := by infer_instance
  have : Module.IsTorsionFree ℤ (Additive (M G)) := by infer_instance
  exact ⟨_,⟨Module.finBasis _ _⟩⟩

variable (b : HasBasis G n)

local notation "D" => splitTorus K (Fin n)

def pi : G ⟶ D := piLift fun j => (like (b j).toMul).hom

section

variable [Algebra K R]

lemma algHom_ext {g h : kM G →ₐ[K] R}
    (e : ∀ j, g (of G (b j).toMul) = h (of G (b j).toMul)) : g = h := by
  let l := (MonoidAlgebra.lift K R (M G)).symm
  let a (g : kM G →ₐ[K] R) : Additive (M G) →ₗ[ℤ] Additive Rˣ :=
    (MonoidHom.toAdditive (l g).toHomUnits).toIntLinearMap
  have eq : a g = a h := b.ext fun j => Units.ext (e j)
  exact l.injective (MonoidHom.ext fun x =>
    congrArg (fun (u : Additive Rˣ) => u.toMul.val) (DFunLike.congr_fun eq (Additive.ofMul x)))

def ev (t : (D).pts R) : kM G →ₐ[K] R :=
  MonoidAlgebra.lift K _ _ ((Units.coeHom R).comp (MonoidHom.toAdditive.symm
    (b.constr ℤ (t : Fin n → Additive Rˣ)).toAddMonoidHom))

lemma ev_basis (t : (D).pts R) (j) :
    ev b t (of G (b j).toMul) = (t j).toMul.val := by
  rw [ev, of, MonoidAlgebra.lift_of]
  exact congrArg (fun (u : Additive Rˣ) => u.toMul.val)
    (b.constr_basis ℤ (t : Fin n → Additive Rˣ) j)

variable (f : Factor G q)

def s (t : (D).pts R) : G.pts R := asPt G ((ev b t).comp f.l)

lemma eval_s (t : (D).pts R) (x) :
    G.evalPts (s b f t) x = ev b t (f.l x) :=
  DFunLike.congr_fun ((G.ptsEquiv R).apply_symm_apply _) x

lemma pi_s (t : (D).pts R) : (pi b).onPts R (s b f t) = t := by
  funext j
  exact Units.ext <| show G.evalPts (s b f t) (val G (b j).toMul) = _ by
    rw [eval_s, f.l_val, ev_basis]; rfl

lemma s_q_pi (x : G.pts R) : s b f (q • (pi b).onPts R x) = q • x := by
  have he : ev b (q • (pi b).onPts R x) = (G.evalPts x).comp (embed G q) :=
    algHom_ext b fun j => by rw [ev_basis, AlgHom.comp_apply, embed_of, map_pow]; rfl
  refine (G.ptsEquiv R).injective (AlgHom.ext fun y => ?_)
  change G.evalPts (s b f _) y = _
  rw [eval_s, he, AlgHom.comp_apply, f.embed_l]
  exact eval_pull G q y x

lemma s_map {S : Type} [CommRing S] [Algebra K S] (g : R →ₐ[K] S) (t : (D).pts R) :
    s b f ((D).mapPts g t) = G.mapPts g (s b f t) := by
  have he : ev b ((D).mapPts g t) = g.comp (ev b t) :=
    algHom_ext b fun j => by rw [ev_basis, AlgHom.comp_apply, ev_basis]; rfl
  rw [s, he, AlgHom.comp_assoc, asPt_comp]
  rfl

end

variable (f : Factor G q)

def σ : (D).space ⟶ G.space where
  app i := letI := i.toAlgebra; s b f
  naturality := by
    intro R S _ _ i j g h t
    let := i.toAlgebra
    let := j.toAlgebra
    exact s_map b f { g with commutes' := DFunLike.congr_fun h } t

lemma pi_σ (t : (D).pt i) : (pi b).app i (spaceApp (σ b f) i t) = t :=
  letI := i.toAlgebra
  pi_s b f t

lemma σ_q_pi (x : G.pt i) :
    spaceApp (σ b f) i (q • (pi b).app i x) = q • x :=
  letI := i.toAlgebra
  s_q_pi b f x

-- p^m bijective on torus geometric points.
lemma bij_q_torus [IsAlgClosed K] (p m : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Bijective (fun z : (D).pts K => p ^ m • z) := by
  let e := Units.mapEquiv (iterateFrobeniusEquiv K p m).toMulEquiv
  let E : (D).pts K ≃ (D).pts K :=
    Equiv.piCongrRight fun _ => e.toEquiv
  have : ⇑E = fun z => p ^ m • z := by
    funext z j
    exact Units.ext (show (iterateFrobeniusEquiv K p m) (z j).toMul.val = (z j).toMul.val ^ (p ^ m) from rfl)
  rw [← this]
  exact E.bijective

lemma σ_add_q (x y : (D).pt i) :
    spaceApp (σ b f) i (q • x + q • y) =
      spaceApp (σ b f) i (q • x) + spaceApp (σ b f) i (q • y) := by
  rw [← pi_σ b f x, ← pi_σ b f y,
    ← smul_add, ← map_add, σ_q_pi, σ_q_pi, σ_q_pi, smul_add]

variable [IsAlgClosed K] [G.FiniteType]

def plus (H : GS K) : (H.prod H).space ⟶ H.space := (prodFst H H + prodSnd H H).space

lemma σ_add (surj : Function.Surjective (fun z : (D).pts K => q • z)) (x y : (D).pt i) :
    spaceApp (σ b f) i (x + y) =
      spaceApp (σ b f) i x + spaceApp (σ b f) i y := by
  suffices h : plus D ≫ σ b f = Sch.prodLift ((prodFst D D).space ≫ σ b f)
    ((prodSnd D D).space ≫ σ b f) ≫ plus G from
    congrArg (fun u => u.app i (x,y)) h
  have : AlgebraicGeometry.IsIntegral ((D).prod D).space.scheme.left :=
    integral_of_smooth_conn ((D).prod D)
  have : IsAffine G.space.scheme.left := (Sch.aff_iff_model _).mp (by infer_instance)
  apply Sch.hom_ext_ac
  rintro ⟨z,w⟩
  obtain ⟨t,rfl⟩ := surj z
  obtain ⟨u,rfl⟩ := surj w
  exact σ_add_q b f t u

end BSD.Common.GS.AffCoalgebra

namespace BSD.Common.GS.AffCoalgebra

public lemma split_high {K : Type} [Field K] [IsAlgClosed K]
    (G : GS K) [G.Aff] [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (m n : ℕ) (a : G ⟶ splitTorus K (Fin n)) (s : splitTorus K (Fin n) ⟶ G),
      s ≫ a = 𝟙 _ ∧
      p ^ m • (a ≫ s) = p ^ m • 𝟙 G ∧
      Function.Bijective (fun z : (splitTorus K (Fin n)).pts K => p ^ m • z) := by
  obtain ⟨m,⟨f⟩⟩ := factor G p
  obtain ⟨n,⟨b⟩⟩ := f.hasBasis
  have bij := bij_q_torus (K := K) (n := n) p m
  let s := homOfAdd (σ b f) (fun _ => σ_add b f bij.surjective)
  refine ⟨m,n,pi b,s,hom_ext (fun _ x => pi_σ b f x), hom_ext ?_,bij⟩
  intro R _ i x
  change p ^ m • s.app i ((pi b).app i x) = p ^ m • x
  rw [← map_nsmul]
  exact σ_q_pi b f x

end BSD.Common.GS.AffCoalgebra

end OAI.NumberTheory.BirchSwinnertonDyer
