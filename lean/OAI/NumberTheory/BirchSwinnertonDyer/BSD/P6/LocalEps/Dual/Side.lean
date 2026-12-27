module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Generic cube and its top dual

Identify the top dual with "bare" functionals satisfying two relations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
open Box

variable (p : Nat.Primes)

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]

private theorem continuous_pull
    {A B M : Type}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [AddCommGroup M]
    [Module R A] [Module R B] [Module R M]
    [NormedSpace ℚ_[p] A] [NormedSpace ℚ_[p] B]
    [IsScalarTower ℚ_[p] R A] [IsScalarTower ℚ_[p] R B]
    [CompleteSpace A] [CompleteSpace B]
    [FiniteDimensional ℚ_[p] R] [Module.Finite R M]
    (d : A →L[R] B) (q : B →ₗ[R] M) (hq : Function.Surjective q)
    (ex : ∀ x, q x = 0 ↔ ∃ y, d y = x) (l : M →ₗ[R] R) :
    Continuous (fun x => l (q x)) := by
  have := FiniteDimensional.complete ℚ_[p] R
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s,rfl⟩ := Module.projective_lifting_property q f hq
  let D := (d.restrictScalars ℚ_[p]).coprod (s.restrictScalars ℚ_[p]).toContinuousLinearMap
  have hs : Function.Surjective D := by
    intro b
    obtain ⟨x,hx⟩ := hf (q b)
    obtain ⟨y,hy⟩ := (ex (b-s x)).mp ((map_sub q ..).trans (sub_eq_zero.mpr hx.symm))
    exact ⟨(y,x),eq_sub_iff_add_eq.mp hy⟩
  apply (D.isQuotientMap hs).continuous_iff.mpr
  refine (((l.comp (q.comp s)).restrictScalars ℚ_[p]).continuous_of_finiteDimensional.comp
    continuous_snd).congr ?_
  intro t
  change l (q (s t.2)) = l (q (d t.1 + s t.2))
  rw [map_add q,(ex _).mpr ⟨_,rfl⟩, zero_add]

variable (X Z : Type)
  [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]

structure Side where
  res : X →L[ℚ_[p]] Z
  phi : X →L[ℚ_[p]] Z
  gam : X →L[ℚ_[p]] X
  gal : Z →L[ℚ_[p]] Z
  res_gam : ∀ x, res (gam x) = gal (res x)
  phi_gam : ∀ x, phi (gam x) = gal (phi x)

namespace Side

variable {p X Z} (s : Side p X Z) (a : R)
local notation "K" => ℚ_[p]

def Func : Submodule R (Z →L[K] R) where
  carrier := {L | (∀ x, L (s.res x) = a * L (s.phi x)) ∧ ∀ z, L (s.gal z) = L z}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {L M} h k := ⟨by simp [h.1,k.1,mul_add], by simp [h.2,k.2]⟩
  smul_mem' r L h := ⟨by simp [h.1,mul_left_comm], by simp [h.2]⟩

variable [IsUltrametricDist R]

def u : Box R X →L[R] Box R Z :=
  a • right p R s.phi - right p R s.res

variable (R) in
def v (g : X →L[K] X) : Box R X →L[R] Box R X :=
  (1+(0:R)) • right p R g - .id _ _

lemma u_v (x) : s.u a (v R s.gam x) = v R s.gal (s.u a x) := by
  simp [v,u,map_sub,right_square p s.phi_gam,right_square p s.res_gam,smul_sub]
  abel

abbrev cube : Trio R where
  X0 := Box R X
  X1 := Box R X × Box R Z
  X2 := Box R Z
  d0 := (v R s.gam).toLinearMap.prod (s.u a).toLinearMap
  d1 := (s.u a).toLinearMap.comp (LinearMap.fst ..) -
    (v R s.gal).toLinearMap.comp (LinearMap.snd ..)
  sq x := sub_eq_zero.mpr (s.u_v a x)

lemma cycle_iff (x : Box R X) :
    (s.cube a).d0 x = 0 ↔
      a • right p R s.phi x = right p R s.res x ∧ right p R s.gam x = x := by
  change (v R s.gam x,s.u a x) = (0,0) ↔ _
  simp [u,v,sub_eq_zero,and_comm]

private def bare (F : Box R Z →L[R] R) : Z →L[K] R :=
  (F.restrictScalars K).comp (single p)

include p in
private lemma test (f : Box R X →L[R] R) :
    (∀ x, f x = 0) ↔ ∀ x, f (tmul 1 x) = 0 :=
  ⟨fun h _ => h _, fun h x => DFunLike.congr_fun (ext_R p f 0 h) x⟩

private lemma factors_iff (F : Box R Z →L[R] R) :
    (∀ x, F ((s.cube a).d1 x) = 0) ↔ bare (p := p) F ∈ s.Func a := by
  have : (∀ x, F ((s.cube a).d1 x) = 0) ↔
      (∀ x, F.comp (s.u a) x = 0) ∧ ∀ z, F.comp (v R s.gal) z = 0 := by
    change (∀ x : Box R X × Box R Z, F (s.u a x.1 - v R s.gal x.2) = 0) ↔ _
    simp only [Prod.forall,map_sub,sub_eq_zero,ContinuousLinearMap.comp_apply]
    exact ⟨fun h => ⟨fun x => by simpa using h x 0,fun z => by simpa using (h 0 z).symm⟩,
      fun h x z => (h.1 x).trans (h.2 z).symm⟩
  rw [this,test (p := p),test (p := p)]
  change _ ↔ (∀ x, F (tmul 1 (s.res x)) = a * F (tmul 1 (s.phi x))) ∧
    ∀ z, F (tmul 1 (s.gal z)) = F (tmul 1 z)
  refine and_congr (forall_congr' fun _ => ?_) (forall_congr' fun _ => ?_)
  · simpa [u,sub_eq_zero] using (eq_comm (a := a * F _) (b := F _))
  · simp [v,sub_eq_zero]

variable [FiniteDimensional ℚ_[p] R] [Module.Finite R (s.cube a).H2]

private def up (l : Module.Dual R (s.cube a).H2) : Box R Z →L[R] R :=
  ⟨l.comp (s.cube a).q2,
    continuous_pull p
      (show Box R X × Box R Z →L[R] Box R Z from
        ⟨(s.cube a).d1, ((s.u a).continuous.comp continuous_fst).sub
          ((v R s.gal).continuous.comp continuous_snd)⟩)
      (s.cube a).q2 (s.cube a).q2_surjective (fun _ => (s.cube a).q2_eq_zero) l⟩

private def pass : Module.Dual R (s.cube a).H2 →ₗ[R] s.Func a where
  toFun l := ⟨bare (s.up a l), (factors_iff ..).mp (fun x =>
    (congrArg l ((s.cube a).q2_d1 x)).trans (map_zero _))⟩
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

theorem top_dual : Nonempty (Module.Dual R (s.cube a).H2 ≃ₗ[R] s.Func a) := by
  refine ⟨LinearEquiv.ofBijective (s.pass a) ⟨?_,?_⟩⟩
  · intro f g e
    have h : s.up a f = s.up a g :=
      ext_R p _ _ fun x => DFunLike.congr_fun (congrArg Subtype.val e) x
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (s.cube a).q2_surjective y
    exact DFunLike.congr_fun h x
  · intro l
    have := FiniteDimensional.complete K R
    let F : Box R Z →L[R] R := extend p l.val
    have h : bare F = l.val := ContinuousLinearMap.ext fun z =>
      (extend_tmul p l.val (1:R) z).trans (one_smul _ _)
    exact ⟨(s.cube a).lift2 F.toLinearMap ((factors_iff s a F).mpr (h.symm ▸ l.property)),
      Subtype.ext h⟩

end Side
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
