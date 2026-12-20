module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Character
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.CartierAlg
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.CoordRank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Cartier dual for finite flat commutative group schemes

We give an affine classification scheme of characters; API in Character.
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry WithConv
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp

namespace Covector

attribute [local instance] bialg cocomm
variable {S T : Scheme.{0}} {K : AGp S} {u : T ⟶ S} {H : AGp T}
local notation "R" => Reg S

-- Product of functions.
def func (a : Cart u H K) :
    O K ⊗[R] Coord u →+* Γ(H.alg.X, ⊤) :=
  (ev (map a.alg.hom a.alg.pb.w) (map H.alg.π rfl)).toRingHom

lemma func_tmul (a : Cart u H K) (x : O K) (y : Coord u) :
    func a (x ⊗ₜ y) = a.alg.hom.appTop x * H.alg.π.appTop y := by
  simp [func,ev]; rfl

variable [IsAffine S] [IsAffine K.alg.X] [IsAffine T]

lemma bijective (a : Cart u H K) : Function.Bijective (func a) := by
  have p := CommRingCat.isPushout_tensorProduct R (O K) (Coord u)
  have q : IsPushout (CommRingCat.ofHom (algebraMap R (O K)))
      (CommRingCat.ofHom (algebraMap R (Coord u))) (CommRingCat.ofHom (map a.alg.hom a.alg.pb.w).toRingHom)
      (CommRingCat.ofHom (map H.alg.π rfl).toRingHom) := isPushout_appTop_of_isPullback a.alg.pb
  let e := p.isoIsPushout _ _ q
  have h : CommRingCat.ofHom (ev (map a.alg.hom a.alg.pb.w)
      (map H.alg.π rfl)).toRingHom = e.hom := by
    apply p.hom_ext <;> simp [e] <;> ext <;> simp [ev]
  exact (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom
    (ev (map a.alg.hom a.alg.pb.w) (map H.alg.π rfl)).toRingHom)).mp (by rw [h]; infer_instance)

variable (a : Cart u H K)

omit [IsAffine T] in
lemma eval_func {D : Type} [CommRing D] [Algebra R D]
    (t : T.pt D) (h : u.pt t = sp S D) (x : H.pt t)
    (r : O K ⊗[R] Coord u) :
    x.val.evalΓ (func a r) = ev (evalMul K (a.pt h x)).ofConv (evalAlg ⟨t,h⟩) r := by
  induction r using TensorProduct.inductionOn with
  | add _ _ i j => simp [i,j]
  | tmul y z =>
    rw [func_tmul, map_mul]
    change (a.alg.hom.pt x.val).evalΓ y * (H.alg.π.pt x.val).evalΓ z = _
    rw [show H.alg.π.pt x.val = t from x.prop]
    rw [ev, Algebra.TensorProduct.lift_tmul]; rfl

omit [IsAffine T] in
lemma char_of {r : O K ⊗[R] Coord u} (hr : GroupLike r) : IsChar H (func a r) where
  zero {D _} t := by
    let : Algebra R D := (u.pt t).evalΓ.toAlgebra
    have h : u.pt t = sp S D := eval_bijective.injective sp_evalΓ.symm
    rw [eval_func a t h, map_zero, evalMul_zero, hr.one]
  add {D _ t} x y := by
    let : Algebra R D := (u.pt t).evalΓ.toAlgebra
    have h : u.pt t = sp S D := eval_bijective.injective sp_evalΓ.symm
    rw [eval_func a t h, eval_func a t h x, eval_func a t h y, map_add, evalMul_add, hr.mul]

lemma char_inv {r : O K ⊗[R] Coord u} (hr : IsChar H (func a r)) : GroupLike r where
  one z := by
    obtain ⟨⟨t,h⟩,rfl⟩ := evalAlg_bijective.surjective z
    have := hr.zero t
    rw [eval_func a t h, map_zero, evalMul_zero] at this
    exact this
  mul x y z := by
    obtain ⟨⟨t,h⟩,rfl⟩ := evalAlg_bijective.surjective z
    obtain ⟨x,rfl⟩ := (evalMul K).surjective x
    obtain ⟨x,rfl⟩ := (a.pt h).surjective x
    obtain ⟨y,rfl⟩ := (evalMul K).surjective y
    obtain ⟨y,rfl⟩ := (a.pt h).surjective y
    rw [← evalMul_add, ← map_add, ← eval_func, ← eval_func, ← eval_func, hr.add]

def vec := (Equiv.ofBijective _ (bijective a)).symm

lemma func_vec (c) : func a (vec a c) = c := (vec a).symm_apply_apply _

lemma char_vec {c} (h : IsChar H c) : GroupLike (vec a c) := char_inv a (by rwa [func_vec])

lemma vec_natural {V : Scheme} [IsAffine V] {v : V ⟶ S} {L : AGp V}
    (b : Cart v L K) (f : V ⟶ T) (e : f ≫ u = v)
    (l : Cart f L H) (w : l.alg.hom ≫ a.alg.hom = b.alg.hom)
    (c : Γ(H.alg.X, ⊤)) :
    Algebra.TensorProduct.map (AlgHom.id R (O K)) (map f e) (vec a c) =
      vec b (l.alg.hom.appTop c) := by
  apply (bijective b).injective
  rw [func_vec]
  obtain ⟨r, hr⟩ := (bijective a).surjective c
  rw [show vec a c = r from (bijective a).injective ((func_vec ..).trans hr.symm), ← hr]
  clear hr
  induction r using TensorProduct.inductionOn with
  | add _ _ h k => simp [h,k]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, func_tmul, func_tmul, map_mul,
      ← Scheme.Hom.comp_appTop_apply l.alg.hom a.alg.hom x,
      ← Scheme.Hom.comp_appTop_apply l.alg.hom H.alg.π y, w, l.alg.pb.w]
    rfl

section spπ

variable (A : Type) [CommRing A] [Algebra (Reg S) A]

def spπ : Sp A ⟶ S := Sp.map (algebraMap R A) ≫ inv S.toSpecΓ

omit [IsAffine T] in
lemma over_iff (f : T ⟶ Sp A) :
    f ≫ spπ A = u ↔ ∀ x, Sp.adj f (algebraMap R A x) = u.appTop x := by
  rw [← cancel_mono S.toSpecΓ, spπ, Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, ← (Sp.adj («R» := _)).injective.eq_iff,
    DFunLike.ext_iff]
  simp only [Sp.adj_map, Sp.adj_comp, Sp.adj_toSpecΓ]
  rfl

end spπ

variable [Module.Finite (Reg S) (O K)] [Module.Projective (Reg S) (O K)]

def maps (c : Γ(H.alg.X, ⊤)) (h : IsChar H c) : Dual R (O K) →ₐ[R] Coord u :=
  classify _ (char_vec a h)

def arrow (c : Γ(H.alg.X, ⊤)) (h : IsChar H c) : T ⟶ Sp (Dual R (O K)) :=
  Sp.adj.symm (maps a c h).toRingHom

lemma adj_arrow (c : Γ(H.alg.X, ⊤)) (h : IsChar H c) (x) :
    Sp.adj (arrow a c h) x = maps a c h x :=
  DFunLike.congr_fun (Sp.adj.apply_symm_apply _) x

lemma maps_surj (f : Dual R (O K) →ₐ[R] Coord u) :
    ∃ c h, maps a c h = f := by
  obtain ⟨t,h,rfl⟩ := classify_surjective f
  obtain ⟨c,rfl⟩ := (vec a).surjective t
  exact ⟨c, by simpa only [func_vec] using char_of a h,rfl⟩

def classifier : Classifier K where
  X := Sp (Dual R (O K))
  π := spπ _
  morph a c h := arrow a c h
  over b c h := (over_iff ..).mpr fun x => by rw [adj_arrow, AlgHom.commutes]; rfl
  inj {_ _ _ _} b {c d h k} eqn := by
    have he : maps b c h = maps b d k := AlgHom.ext fun x =>
      (adj_arrow ..).symm.trans (by rw [eqn,adj_arrow])
    exact (vec b).injective (classify_injective he)
  surj b f hf := by
    obtain ⟨c,h,e⟩ := maps_surj b
      { toRingHom := Sp.adj f, commutes' := (over_iff ..).mp hf }
    exact ⟨c,h,Sp.adj.injective (RingHom.ext fun x => by rw [adj_arrow,e]; rfl)⟩
  natural {_ _ _ _ _ _ _ _} a b f ef l w {c d h k} ed := by
    apply Sp.adj.injective
    refine RingHom.ext fun x => ?_
    rw [Sp.adj_comp,adj_arrow,adj_arrow]
    change map f ef (contract (vec a c) x) = contract (vec b d) x
    rw [← contract_map, vec_natural a b f ef l w, ed]

lemma rank_linear (B M N : Type) [CommRing B]
    [AddCommGroup M] [Module B M] [Module.FinitePresentation B M] [Module.Projective B M]
    [AddCommGroup N] [Module B N] [Module.Finite B N] [Module.Projective B N]
    (p : PrimeSpectrum B) :
    Module.rankAtStalk (M →ₗ[B] N) p = Module.rankAtStalk M p * Module.rankAtStalk N p := by
  let e := (Module.FinitePresentation.linearEquivMapExtendScalars
    (M := M) (N := N) p.asIdeal.primeCompl).extendScalarsOfIsLocalization
    p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  unfold Module.rankAtStalk
  have : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl N) := by
    apply Module.free_of_flat_of_isLocalRing
  have : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) := by
    apply Module.free_of_flat_of_isLocalRing
  rw [e.finrank_eq, Module.finrank_linearMap]

lemma rank_dual (B M : Type) [CommRing B]
    [AddCommGroup M] [Module B M] [Module.Finite B M] [Module.Projective B M]
    (p : PrimeSpectrum B) :
    Module.rankAtStalk (Dual B M) p = Module.rankAtStalk M p := by
  have := Module.finitePresentation_of_projective B M
  have : Nontrivial B := p.nontrivial
  rw [Module.rankAtStalk_eq_of_equiv (WithConv.linearEquiv B (M →ₗ[B] B)), rank_linear,
    Module.rankAtStalk_self, Pi.one_apply, mul_one]

lemma final : ∃ C : Classifier K, IsFinite C.π ∧ Flat C.π ∧
      LocallyOfFinitePresentation C.π ∧ C.π.finrank = K.alg.π.finrank := by
  have d : Module.Finite R (Module.Dual R (O K)) := inferInstance
  have e : Dual R (O K) ≃ₗ[R] Module.Dual R (O K) := WithConv.linearEquiv ..
  have := Module.Finite.equiv e.symm
  have := Module.Projective.of_equiv e.symm
  obtain ⟨h,i,j,r⟩ := finitePB (spπ (S := S) (Dual R (O K))) (Dual R (O K)) (𝟙 _) <|
    .of_horiz_isIso ⟨by simp [spπ]⟩
  refine ⟨classifier,h,i,j,funext fun x => (r x).trans ?_⟩
  exact (rank_dual R (O K) (S.toSpecΓ x)).trans (coord_rank ..).symm
end Covector

open Covector

/-- Cartier dual: characters are represented on affines by a finite locally free scheme
of the same rank. -/
public lemma exists_classifier {S : Scheme.{0}} [IsAffine S] (K : AGp S)
    [IsFinite K.alg.π] [Flat K.alg.π] [LocallyOfFinitePresentation K.alg.π] :
    ∃ C : Classifier K, IsFinite C.π ∧ Flat C.π ∧
      LocallyOfFinitePresentation C.π ∧ C.π.finrank = K.alg.π.finrank := by
  have : IsAffine K.alg.X := isAffine_of_isAffineHom K.alg.π
  exact Covector.final

end OAI.NumberTheory.Transcendence.AGp
