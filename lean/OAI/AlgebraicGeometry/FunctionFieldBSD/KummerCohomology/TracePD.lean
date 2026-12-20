module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Components

/-!
# PD and polarized endomorphisms
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace TracePD

open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

variable {k E : Type} [Field k] [Field E]

section LinearAlgebra

variable {V : Type v} {W : Type w} [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [Module.Finite E W]


private lemma trace_dual (g : Module.End E W) :
    LinearMap.trace E _ g.dualMap = LinearMap.trace E _ g := by
  let b := Module.finBasis E W
  change LinearMap.trace E _ (Module.Dual.transpose g) = _
  rw [LinearMap.trace_eq_matrix_trace _ b.dualBasis, LinearMap.trace_eq_matrix_trace _ b,
    LinearMap.toMatrix_transpose, Matrix.trace_transpose]

private lemma trace_adjoint (P : V →ₗ[E] W →ₗ[E] E) (hp : Bijective P)
    (f : Module.End E V) (g g' : Module.End E W)
    (inv : ∀ y, g (g' y) = y)
    (a : E) (sim : ∀ x y, P (f x) (g y) = a * P x y) :
    LinearMap.trace E _ f = a * LinearMap.trace E _ g' := by
  let e := LinearEquiv.ofBijective P hp
  have h : e.conj f = a • g'.dualMap := by
    ext x y
    obtain ⟨x,rfl⟩ := e.surjective x
    change P (f (e.symm (e x))) y = a * P x (g' y)
    rw [e.symm_apply_apply]
    simpa only [inv] using sim x (g' y)
  rw [← LinearMap.trace_conj' f e, h, map_smul, trace_dual, smul_eq_mul]

end LinearAlgebra

variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace} (s : H.Strong c t)
  {X : SchFT k} (P : Parts X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)

include s hd

private lemma volume [CharZero E] {L : X.X.Line} (hL : L.IsVeryAmple X.π)
    (a : P.ι) :
    let v := H.pow X (c X L) d (mul_comm _ _)
    ∃ ν : H.g (P.U a) (2*d) →ₗ[E] E,
      Bijective ν ∧ ν (H.pull (P.f a) _ v) = 1 := by
  intro v
  let x := H.pull (P.f a) (2*d) v
  let f := t (P.U a) ∘ₗ H.incl _ (2*d)
  have hf : Bijective f :=
    s.toTheory.trace_top (P.good a) inferInstance (dim_of_open hd (P.f a))
  have ne : f x ≠ 0 := by
    have i := hL.pull_immersion (P.f a).hom
    rw [(P.f a).over] at i
    obtain ⟨n,hn,e⟩ := s.hyper_pow (P.good a) inferInstance (dim_of_open hd (P.f a)) _ i
    unfold f x v
    rw [s.pull_pow (P.good a) P.sp, s.pull (P.good a) P.sp, LinearMap.comp_apply, H.incl_pow,
      ← Coh.cTotal, e]
    exact Nat.cast_ne_zero.mpr hn.ne'
  exact ⟨(f x)⁻¹ • f,
    (mulLeft_bijective₀ _ (inv_ne_zero ne)).comp hf, inv_mul_cancel₀ ne⟩

private lemma perfect {i j : ℤ} (h : i + j = 2*d)
    (ν : ∀ a, H.g (P.U a) (2*d) →ₗ[E] E) (hν : ∀ a, Bijective (ν a)) :
    Bijective ((H.cup X h).compr₂ (∑ a, ν a ∘ₗ H.pull (P.f a) _)) := by
  classical
  have pd := s.toTheory.toDuality
  have := pd.finite_g P.sp i
  have := pd.finite_g P.sp j
  suffices inj : Injective ((H.cup X h).compr₂ (∑ a, ν a ∘ₗ H.pull (P.f a) _)) from
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofBijective _ (pd.perfect_g P.sp hd h)).finrank_eq).mp inj⟩
  have part := s.partition P.sp P.good P.f P.part
  rw [injective_iff_map_eq_zero]
  intro x e
  apply (part i).1
  funext a
  dsimp
  rw [map_zero]
  apply (pd.perfect_g (P.good a) (dim_of_open hd (P.f a)) h).1
  rw [map_zero]
  ext y
  simp only [LinearMap.compr₂_apply, LinearMap.zero_apply]
  suffices H.cup (P.U a) h (H.pull (P.f a) i x) y = 0 by rw [this, map_zero]
  obtain ⟨z,hz⟩ := (part j).2 (Pi.single a y)
  have e' := LinearMap.congr_fun e z
  simp only [LinearMap.compr₂_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at e'

  have step (b) : H.pull (P.f b) j z = (Pi.single a y : ∀ c, H.g (P.U c) j) b := congrFun hz b
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
    s.pull_cup (P.good a) P.sp, step, Pi.single_eq_same] at e'
  · exact (hν a).1 (e'.trans (map_zero _).symm)
  · intro b _ ne
    rw [s.pull_cup (P.good b) P.sp, step, Pi.single_eq_of_ne ne, map_zero, map_zero]

omit hd in
private lemma scale (f : X ⟶ X) (hf : Function.Surjective f.hom)
    (v : H.g X (2*d)) (c₀ : E) (hv : H.pull f _ v = c₀ • v)
    (ν : ∀ a, H.g (P.U a) (2*d) →ₗ[E] E) (hν : ∀ a, Bijective (ν a))
    (he : ∀ a, ν a (H.pull (P.f a) _ v) = 1) (x : H.g X (2*d)) :
    let T := ∑ a, ν a ∘ₗ H.pull (P.f a) _
    T (H.pull f _ x) = c₀ * T x := by
  choose r g comm using fun a => P.factor inferInstance (P.f a ≫ f)
  have rs : Function.Surjective r := by
    intro b
    obtain ⟨y⟩ : Nonempty (P.U b).X := inferInstance
    obtain ⟨z,hz⟩ := hf ((P.f b).hom y)
    obtain ⟨a,w,rfl⟩ := P.part.covers z
    refine ⟨a, ?_⟩
    change (P.f a ≫ f).hom w = _ at hz
    rw [← comm] at hz
    by_contra ne
    exact P.part.disj b y ne ⟨(g a).hom w, hz⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Finset.mul_sum]
  refine Fintype.sum_bijective r ⟨Finite.injective_iff_surjective.mpr rs, rs⟩ _ _ fun a => ?_
  have restr (w) : H.pull (P.f a) (2*d) (H.pull f _ w) =
      H.pull (g a) _ (H.pull (P.f (r a)) _ w) := by
    rw [← LinearMap.comp_apply, ← s.pull_comp (P.good a) P.sp P.sp, ← comm,
      s.pull_comp (P.good a) (P.good _) P.sp, LinearMap.comp_apply]
  let b := ν (r a) (H.pull (P.f (r a)) _ x)
  have u : H.pull (P.f (r a)) _ x = b • H.pull (P.f (r a)) _ v :=
    (hν _).1 (by rw [map_smul, he, smul_eq_mul, mul_one])
  change _ = c₀ * b
  rw [restr, u, map_smul, ← restr, hv, map_smul, map_smul, map_smul, he,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- A polarized surjection gives complementary trace identities by PD.

The perfect pairing is taken using the trace normalized so the volume
class has trace one on each connected component. Then the endomorphism
acts by similitude: it permutes components and scales volume. -/
public lemma trace [CharZero E] (hX : SP X) (f : X ⟶ X)
    (hf : Function.Surjective f.hom)
    {L : X.X.Line} (hL : L.IsVeryAmple X.π)
    (q : E) (hL' : H.pull f 2 (c X L) = q • c X L)
    {i j : ℤ} (h : i+j=2*d)
    (g : Module.End E (H.g X j)) (inv : ∀ y, H.pull f j (g y) = y) :
    LinearMap.trace E _ (H.pull f i) = q^d * LinearMap.trace E _ g := by
  let v := H.pow X (c X L) d (mul_comm _ _)
  have hv : H.pull f _ v = q^d • v := by
    apply H.incl_injective
    unfold v
    rw [s.pull_pow hX hX, hL', H.incl_pow, map_smul, smul_pow, map_smul, H.incl_pow]
  let P := hX.parts
  choose ν hν he using volume s P hd hL
  have := s.toTheory.toDuality.finite_g hX j
  refine trace_adjoint _ (perfect s P hd h ν hν) _ _ _ inv _ (fun x y => ?_)
  simp only [LinearMap.compr₂_apply, ← s.pull_cup hX hX]
  exact scale s P f hf v _ hv ν hν he _

end TracePD
end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
