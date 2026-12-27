module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Sequence

/-!
# Cohomology of inertia for compact coefficients

Limit passage via `Spool`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia

open Common CRep Modular Function Patch
open BirchSwinnertonDyer.CategoryTheory
open _root_.CategoryTheory hiding Injective

variable {q : Nat.Primes} {R : Type} [CommRing R]
variable {M N : CRep R (Gq q)}


/-- Arithmetic Frobenius minus q on coinvariants. -/
def weir (M : CRep R (Gq q)) : Module.End R (M ⧸ M.soot) :=
  M.ash (Fq q) - (q.val : R) • 1

/-- Restrict H¹ to inertia and identify with coinvariants. -/
def neck (M : CRep R (Gq q)) : M.H 1 →ₗ[R] M ⧸ M.soot :=
  (eval M).comp (M.restH (incl q) 1).hom

private lemma sep [TopologicalSpace R] [Tight R]
    (M : CRep R (Gq q)) [Module.Finite R M] [IsModuleTopology R M] (x y : M)
    (h : ∀ i, let s := M.layerSpool
      (s.obj i).soot.mkQ (s.f i x) = (s.obj i).soot.mkQ (s.f i y)) :
    M.soot.mkQ x = M.soot.mkQ y := by
  apply sub_eq_zero.mp
  apply Tight.zero_of_mem R
  intro i
  let s := M.layerSpool
  let f := s.f i
  have le : (s.obj i).soot ≤ M.soot.map f.hom := (s.obj i).soot_le (fun g hg z => by
    obtain ⟨z,rfl⟩ := s.onto i z
    exact ⟨_, M.mem_soot hg z, by rw [map_sub, f.comm]⟩)
  obtain ⟨a,ha,e⟩ := le ((Submodule.Quotient.eq _).mp (h i))
  have hx : x-y-a ∈ Tight.layer R M i := (Submodule.Quotient.mk_eq_zero _).mp
    (show f (x-y-a) = 0 by rw [map_sub,map_sub,e,sub_self])
  rw [← map_sub, ← sub_zero (M.soot.mkQ (x-y)),
    ← show M.soot.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha, ← map_sub]
  suffices (Tight.layer R M i).map M.soot.mkQ ≤ Tight.layer _ _ i from this ⟨_,hx,rfl⟩
  unfold Tight.layer
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

variable (M) (u : IsUnit (q.val : R))
include u

private lemma cop [Finite M] : ¬ q.val ∣ Nat.card M := by
  let := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  intro h
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card q.val h
  have e : x = 0 := u.smul_eq_zero.mp (by
    simpa only [Nat.cast_smul_eq_nsmul, hx] using addOrderOf_nsmul_eq_zero x)
  exact q.property.ne_one (by rw [← hx,e]; simp)

private lemma fin [Finite M] [DiscreteTopology M] (n : ℕ) : Finite ((res M).H n) := by
  match n with
  | 0 =>
    have : Finite (res M) := ‹Finite M›
    exact Finite.of_injective _ (res M).h0Equiv.injective
  | 1 =>
    have := Finite.of_surjective _ M.soot.mkQ_surjective
    exact Finite.of_injective _ (bijective_eval M (cop M u)).1
  | n+2 =>
    have := high M (cop M u) n
    infer_instance

private lemma lim [CompactSpace M] (s : M.Spool) (n : ℕ) :
    let t := s.res (incl q)
    IsTowerLimit (fun i => (t.t i).H ↑(n+1)) (fun i => (t.f i).H ↑(n+1)) := by
  have := s.finite
  have := s.disc
  have : CompactSpace (M.res (incl q)) := ‹CompactSpace M›
  apply (s.res (incl q)).hLimit
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact fun i => fin (s.obj i) u n

variable [TopologicalSpace R] [Tight R] [Module.Finite R M] [IsModuleTopology R M]

theorem tight_high (n : ℕ) : Subsingleton ((res M).H ↑(n+2)) := by
  let s := M.layerSpool
  have := Tight.compact_module R M
  have := s.finite
  have := s.disc
  exact ⟨fun _ _ => (lim M u s (n+1)).ext fun i => (high (s.obj i) (cop _ u) n).allEq ..⟩

theorem tight_eval : Bijective (eval M) := by
  let s := M.layerSpool
  have := Tight.compact_module R M
  have := s.finite
  have := s.disc
  have b (i) := bijective_eval (s.obj i) (cop _ u)
  have l := lim M u s 0
  constructor
  · intro x y h
    obtain ⟨z,e⟩ := M.soot.mkQ_surjective (eval M y)
    exact l.ext fun i => (b i).1 ((eval_naturality (s.f i) x z (h.trans e.symm)).trans
      (eval_naturality (s.f i) y z e.symm).symm)
  intro x
  obtain ⟨z,rfl⟩ := M.soot.mkQ_surjective x
  choose y hy using fun i => (b i).2 ((s.obj i).soot.mkQ (s.f i z))
  obtain ⟨x,hx⟩ := l.exists_lift y (fun i => (b i).1
    ((eval_naturality (s.t i) _ _ (hy _)).trans (by rw [s.step,hy])))
  refine ⟨x,?_⟩
  obtain ⟨w,e⟩ := M.soot.mkQ_surjective (eval M x)
  exact e.symm.trans (sep M _ _ fun i => (eval_naturality (s.f i) x w e.symm).symm.trans
    ((congrArg (eval _) (hx i)).trans (hy i)))

theorem tight_diff (x : I M) :
    (q.val : R) • eval M (diff M x) = weir M (eval M x) := by
  obtain ⟨a,ha⟩ := M.soot.mkQ_surjective (eval M x)
  obtain ⟨b,hb⟩ := M.soot.mkQ_surjective (eval M (diff M x))
  rw [← ha, ← hb,weir,LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    ash_mkQ, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, ← map_nsmul, ← map_sub]
  let s := M.layerSpool
  have := s.finite
  have := s.disc
  apply sep
  intro i
  dsimp only
  rw [map_nsmul,map_nsmul,map_sub,map_sub, (s.f i).comm,map_nsmul,map_nsmul,← ash_mkQ,
    ← eval_naturality _ _ _ ha.symm, ← eval_naturality _ _ _ hb.symm, ← diff_naturality]
  exact eval_diff (s.obj i) (cop _ u) _

/-- Five arrows of the Frobenius sequence after evaluation on inertia H¹. -/
theorem tight_sequence :
    ∃ (a : V M →ₗ[R] M.H 1) (b : (M ⧸ M.soot) →ₗ[R] M.H 2),
      Exact (first M) a ∧ Exact a (neck M) ∧ Exact (neck M) (weir M) ∧
      Exact (weir M) b ∧ Surjective b := by
  have := Tight.compact_module R M
  have := Tight.t2_module R M
  let s := M.layerSpool
  obtain ⟨a,b,h,k,l,m,n⟩ := sequence M
    ⟨s.obj,s.f,s.finite,s.disc,@s.sep⟩ (tight_high M u 0)
  let e := LinearEquiv.ofBijective _ (tight_eval M u)
  let d := e.trans (LinearEquiv.smulOfUnit u.unit)
  have sq (x) : d (diff M x) = weir M (e x) := tight_diff M u x
  refine ⟨a,b.comp d.symm.toLinearMap,h,fun x => e.map_eq_zero_iff.trans (k x),
    fun x => ?_, fun x => ?_, n.comp d.symm.surjective⟩
  · obtain ⟨x,rfl⟩ := e.surjective x
    rw [← sq,d.map_eq_zero_iff,l]
    exact exists_congr fun _ => e.injective.eq_iff.symm
  · change b (d.symm x) = 0 ↔ _
    rw [m]
    constructor
    · rintro ⟨y,h⟩
      exact ⟨e y,by rw [← sq,h,d.apply_symm_apply]⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := e.surjective z
      exact ⟨y,by rw [← sq,d.symm_apply_apply]⟩

theorem top_iso :
    Nonempty ((M.H 2) ≃ₗ[R] (M ⧸ M.soot) ⧸ LinearMap.range (weir M)) := by
  obtain ⟨_,_,_,_,_,m,n⟩ := tight_sequence M u
  exact ⟨(m.linearEquivOfSurjective n).symm⟩

/-- If the differential on inertia H¹ has zero kernel, all classes
are unramified. -/
theorem rest_zero (h : Injective (weir M)) (x : M.H 1) : M.restH (incl q) 1 x = 0 := by
  obtain ⟨_,_,_,_,l,_⟩ := tight_sequence M u
  apply (tight_eval M u).1
  apply h
  rw [map_zero,map_zero]
  exact (l _).mpr ⟨x,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia
