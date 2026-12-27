module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Lotus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
import OAI.NumberTheory.BirchSwinnertonDyer.TopImpl
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cone spanning: proof

* Algebra of the affine cone slice and its cyclic action.
* The cone's period functional on regular functions, and how it
  intertwines.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen

open Common Plate MvPolynomial CategoryTheory

variable {d : ℕ} (p : Specimen d ℂ)

namespace Gust

public local instance : p.T.space.Aff := ⟨inferInstance⟩

abbrev Reg := p.T.space.Func

abbrev ray : Fin (d+1) → Reg p := p.T.space.gpt.val

abbrev Pow (d : ℕ) := Fin (d+1) →₀ ℕ

def flake (e : Pow d) : Reg p := ∏ i, ray p i ^ (e i)

theorem read_ray {S : Type} [CommRing S] {a : ℂ →+* S} (x : p.T.space.pt a)
    (i : Fin (d+1)) : p.T.space.eval x (ray p i) = x.val i :=
  congr($(Sch.map_eval_gpt x).val i)

theorem turn_ray (ζ : ℂ) (hz : ζ ^ branchDegree d = 1) (i : Fin (d+1)) :
    (p.spin ζ hz).hom.pullFun (ray p i) = ζ • ray p i := by
  apply Sch.func_ext
  intros
  rw [Sch.eval_pullFun,read_ray,Algebra.smul_def,map_mul,read_ray,Sch.eval_algebraMap]
  rfl

theorem turn_flake (ζ : ℂ) (hz : ζ ^ branchDegree d = 1) (e : Pow d) :
    (p.spin ζ hz).hom.pullFun (flake p e) = ζ ^ (Finsupp.degree e) • flake p e := by
  have he : Finsupp.degree e = ∑ i, e i := Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)
  simp only [flake,map_prod,map_pow,turn_ray,Algebra.smul_def,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,he]

theorem rays_surj : Function.Surjective
    (aeval (R := ℂ) (ray p)) := by
  let A := (aeval (R := ℂ) (ray p)).range
  let z : Fin (d+1) → A := fun i => ⟨ray p i, X i, aeval_X _ _⟩
  let f := A.val.toRingHom
  have fc : f.comp (algebraMap ℂ A) = algebraMap ℂ (Reg p) := rfl
  let x : p.T.space.pts A := ⟨z, by
    apply_fun f
    · rw [Wall.evaluate _ _ _ fc,map_one]
      exact p.T.space.gpt.property
    · exact Subtype.val_injective⟩
  intro a
  have e : f (p.T.space.eval x a) = a := by
    rw [← Sch.eval_map_apply _ fc, show p.T.space.map f fc x = p.T.space.gpt from rfl,Sch.eval_gpt]
    rfl
  exact e ▸ (p.T.space.eval x a).property

theorem flakes_all (S : Submodule ℂ (Reg p)) (h : ∀ e, flake p e ∈ S) (x : Reg p) : x ∈ S := by
  obtain ⟨f,rfl⟩ := rays_surj p x
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Algebra.smul_def]
    exact S.smul_mem a (h e)
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg

theorem zeta (d : ℕ) :
    ∃ ζ : ℂ, ζ ^ (d+1) = -1 ∧ IsPrimitiveRoot ζ (branchDegree d) := by
  obtain ⟨ζ,h⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (branchDegree d) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (branchDegree_pos d).ne'⟩
  refine ⟨ζ,?_,h⟩
  have sq : (ζ^(d+1))^2 = (1:ℂ)^2 := by
    rw [sq,← pow_add,one_pow]
    exact h.pow_eq_one
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left
  intro e
  have := Nat.le_of_dvd (Nat.succ_pos _) ((h.pow_eq_one_iff_dvd _).mp e)
  simp only [branchDegree] at this
  omega

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def sweep (s : Module.End ℂ V) (n : ℕ) : Module.End ℂ V :=
  ∑ i ∈ Finset.range n, (-s)^i

theorem sweep_weight (s : Module.End ℂ V) (n : ℕ) (x : V) (a : ℂ)
    (h : s x = -(a • x)) :
    sweep s n x = (∑ i ∈ Finset.range n, a^i) • x := by
  rw [sweep,LinearMap.sum_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi; clear hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Module.End.mul_apply,LinearMap.neg_apply,h,neg_neg,map_smul,ih,smul_smul,pow_succ']

/-- Keep only degree divisible by the covering exponent, on the minus-part. -/
theorem minus_span (ℓ : Reg p →ₗ[ℂ] V)
    (ζ : ℂ) (hz : ζ^(d+1) = -1) (hp : IsPrimitiveRoot ζ (branchDegree d))
    (s : Module.End ℂ V)
    (inter : ∀ f, s (ℓ f) = -ℓ ((p.spin ζ (branch_root hz)).hom.pullFun f))
    (x : V) (minus : s x = -x) (hx : ∃ f, ℓ f = x) :
    x ∈ Submodule.span ℂ (Set.range fun e : {e : Pow d // branchDegree d ∣ Finsupp.degree e} =>
      ℓ (flake p e)) := by
  set S : Submodule ℂ V := Submodule.span ℂ _
  suffices sweep s (branchDegree d) x ∈ S by
    have nz : (branchDegree d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (branchDegree_pos _).ne'
    rw [sweep_weight _ _ _ 1 (by simpa),
      show (∑ i ∈ Finset.range (branchDegree d), (1:ℂ)^i) = branchDegree d by simp] at this
    exact (S.smul_mem_iff nz).mp this
  obtain ⟨f,rfl⟩ := hx
  apply flakes_all p (S.comap ((sweep s _).comp ℓ)) _ f
  intro e
  rw [Submodule.mem_comap,LinearMap.comp_apply,sweep_weight _ _ _ (ζ ^ Finsupp.degree e)
    (by rw [inter,turn_flake,map_smul])]
  by_cases h : branchDegree d ∣ Finsupp.degree e
  · exact S.smul_mem _ (Submodule.subset_span ⟨⟨e,h⟩,rfl⟩)
  · rw [geom_sum_eq (mt (hp.pow_eq_one_iff_dvd _).mp h),pow_right_comm,hp.pow_eq_one,one_pow,
      sub_self,zero_div,zero_smul]
    exact S.zero_mem

open Sing

variable {p} (h : p.Good)

local notation "here" => RingHom.id ℂ

theorem span_cover (ℓ : Reg p →ₗ[ℂ] Betti (p.T.pt here) ℂ)
    (lift : ∀ x, (Betti (p.T.pt here) ℂ).Deg d x → ∃ f, ℓ f = x)
    (inter : ∀ (ζ : ℂ) (hz : ζ^(d+1) = -1), ∀ f,
      bPull ((p.spin ζ (branch_root hz)).pt here).hom.continuous ℂ (ℓ f)
        = -ℓ ((p.spin ζ (branch_root hz)).hom.pullFun f))
    (x : Betti (h.Y.pt here) ℂ) (anti : bPull (h.deck.pt here).hom.continuous ℂ x = -x) :
    bPull (h.cover.pt here).hom.continuous ℂ x ∈
      Submodule.span ℂ (Set.range fun e : {e : Pow d // branchDegree d ∣ Finsupp.degree e} =>
        ℓ (flake p e)) := by
  obtain ⟨ζ,hz,hp⟩ := zeta d
  refine minus_span p ℓ ζ hz hp
    ((bPull_linear ((p.spin ζ (branch_root hz)).pt here).hom.continuous ℂ ℂ).map)
    (inter ζ hz) _ ?_ (lift _ ((bPull _ ℂ).deg₀ (h.anti_deg ℂ anti)))
  rw [DG.Hom.Semilinear.map_apply,bPull_bPull, ← map_neg, ← anti,bPull_bPull]
  refine DFunLike.congr_fun (bPull_congr _ _ ℂ ?_) x
  intro y
  exact congrArg (fun f => f.pt here y) (h.spin_cover hz)

open scoped Common.Analytic

theorem mist_rep (p : Specimen d ℂ) :
    ∃ v : p.T.space.DExpr d, p.mist = p.T.ink here v := by
  refine ⟨Rim.haloExpr _ (ray p), ?_⟩
  rw [← Rim.halo_ink _ _ (ray p), show (fun y i => p.T.space.eval y (ray p i)) =
    (fun y : p.T.pt here => y.val) from funext fun _ => funext fun _ => read_ray ..]
  rfl

def spun (f : Reg p) : p.Tstage.Form :=
  (fun y : p.T.pt here => p.T.space.eval y f) • p.mist

include h in
theorem spin_pull {ζ : ℂ} (hz : ζ^(d+1) = -1) (f : Reg p) :
    let u := p.spin ζ (branch_root hz)
    p.Tstage.pull p.Tstage (u.pt here) (spun f) = -spun (u.hom.pullFun f) := by
  intro u
  rw [spun,Stage.pull_smul_fn,h.mist_spin hz,smul_neg,spun]
  congr 2
  funext y
  rw [Sch.eval_pullFun]
  rfl

public theorem hail (ℓ : p.T.space.Func →ₗ[ℂ] Betti (p.T.pt here) ℂ)
    (eqn : ∀ f, ℓ f = p.Tstage.period (fun y => p.T.space.eval y f • p.mist y))
    (good : ∀ f, p.Tstage.Holds (fun y => p.T.space.eval y f • p.mist y))
    {x : Betti (h.Y.pt here) ℂ}
    (anti : bPull (h.deck.pt here).hom.continuous ℂ x = -x) :
    bPull (h.cover.pt here).hom.continuous ℂ x ∈
      Submodule.span ℂ (Set.range fun e : {e : Fin (d+1) →₀ ℕ // branchDegree d ∣ e.degree} =>
        ℓ (∏ i, p.T.space.gpt.val i ^ e.val i)) := by
  refine span_cover h ℓ ?_ ?_ x anti
  · intro v hv
    have : AlgebraicGeometry.SmoothOfRelativeDimension d p.T.space.scheme.hom := p.T_dim
    obtain ⟨f, hf⟩ := p.T.volume_span p.mist (mist_rep p) h.mist_ne v hv
    exact ⟨f, (eqn f).trans hf⟩
  · intro ζ hz f
    let u := p.spin ζ (branch_root hz)
    have a : p.Tstage.Smooth p.Tstage (u.pt here) := (u.hol_pt here).smooth
    change ∀ f, ℓ f = p.Tstage.period (spun f) at eqn
    have g : p.Tstage.Holds (spun f) := good f
    erw [eqn,eqn,← p.Tstage.period_pull _ g a,spin_pull h hz,map_neg]

end Gust
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
