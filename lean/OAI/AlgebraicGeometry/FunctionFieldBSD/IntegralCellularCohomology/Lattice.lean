module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Rat
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ZTrace
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Lattices in tower form

Criterion from coefficient sequences, and convenient integral coordinates for
finite-level trace and length calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ATower

open Function OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A tower is a lattice if the limit is finite free and level n is
its reduction modulo ℓ^n. -/
structure IsLattice (A : ATower ℓ) : Prop where
  finite : Module.Finite ℤ_[ℓ] A.Lim
  free : Module.Free ℤ_[ℓ] A.Lim
  strict : A.Strict
  surj (n : ℕ) : Surjective (A.proj n)

namespace IsLattice

variable {A : ATower ℓ}

/-- Criterion by coefficient exact sequences
`A n → A (n+m) → A m`. -/
lemma of_ses [∀ n, Finite (A n)]
    (ses : ∀ n m : ℕ, ∃ i : A n →+ A (n+m),
      Injective i ∧ Exact i (A.map (Nat.le_add_left ..)) ∧
      Surjective (A.map (Nat.le_add_left m n)) ∧
      ∀ x, i (A.map (Nat.le_add_right ..) x) = ℓ^m • x) :
    A.IsLattice := by
  have surjective {m k} (le : m ≤ k) : Surjective (A.map le) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨_, _, _, s, _⟩ := ses n m
    exact s
  have strict : A.Strict := by
    apply strict_of_exact
    intro n m
    obtain ⟨i, _, ex, _, e⟩ := ses n m
    refine ⟨i, ex, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := surjective (Nat.le_add_right n m) x
    rw [e, map_nsmul]
  have fin := strict.finite
  refine ⟨fin, ?_, strict, fun _ x => (mem_range_proj x).mpr fun _ le => surjective le x⟩
  have reg (m : ℕ) : IsSMulRegular A.Lim ((ℓ:ℤ_[ℓ])^m) := by
    rw [← Nat.cast_pow]
    intro x y e
    simp only [Nat.cast_smul_eq_nsmul] at e
    refine Lim.ext fun n => ?_
    obtain ⟨i, inj, _, _, scale⟩ := ses n m
    apply inj
    rw [← x.compat (Nat.le_add_right n m), ← y.compat (Nat.le_add_right n m), scale, scale]
    exact congrArg (fun z : A.Lim => z (n+m)) e
  have : Module.IsTorsionFree ℤ_[ℓ] A.Lim := by
    constructor
    intro r hr
    rw [PadicInt.unitCoeff_spec hr.ne_zero]
    exact ((Units.isUnit _).isSMulRegular _).mul (reg _)
  infer_instance

lemma finite_rat (h : A.IsLattice) : Module.Finite ℚ_[ℓ] A.Rat := by
  have := h.finite
  infer_instance

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ_[ℓ] A.Lim)

/-- Reducing integral coordinates gives coordinates at every level. -/
lemma exists_coord (h : A.IsLattice) (n : ℕ) :
    ∃ e : A n ≃+ (ι → ZMod (ℓ^n)), ∀ x : A.Lim,
      e (x n) = PadicInt.toZModPow n ∘ b.equivFun x := by
  let r : ℤ_[ℓ] →+* ZMod (ℓ^n) := PadicInt.toZModPow n
  let g : A.Lim →+ (ι → ZMod (ℓ^n)) :=
    (AddMonoidHom.pi fun i => r.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)).comp
      b.equivFun.toAddMonoidHom
  have sg : Surjective g :=
    (Surjective.piMap fun _ => ZMod.ringHom_surjective r).comp b.equivFun.surjective
  let f := (A.proj n).toAddMonoidHom
  have hk : f.ker ≤ g.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := h.strict n x hx
    rw [AddMonoidHom.mem_ker, map_nsmul, kill_of_module]
  let u := f.liftOfSurjective (h.surj n) ⟨g, hk⟩
  have eq (x) : u (f x) = g x := by simp [u]
  refine ⟨AddEquiv.ofBijective u ⟨(injective_iff_map_eq_zero u).2 ?_, ?_⟩, eq⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := (show Surjective f from h.surj n) z
    rw [eq] at hz
    have div (i) : ∃ a, b.equivFun x i = ℓ^n • a := by
      have : b.equivFun x i ∈ RingHom.ker (PadicInt.toZModPow n) := congrFun hz i
      simpa only [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, nsmul_eq_mul, Nat.cast_pow]
        using! this
    choose w hw using div
    obtain ⟨y, rfl⟩ := b.equivFun.surjective w
    rw [show x = ℓ^n • y from b.equivFun.injective (by rw [map_nsmul]; exact funext hw),
      map_nsmul, A.kill]
  · intro z
    obtain ⟨x, rfl⟩ := sg z
    exact ⟨_, eq x⟩

def coord (h : A.IsLattice) (n : ℕ) : A n ≃+ (ι → ZMod (ℓ^n)) :=
  (h.exists_coord b n).choose

lemma coord_proj (h : A.IsLattice) (n : ℕ) (x : A.Lim) :
    h.coord b n (x n) = PadicInt.toZModPow n ∘ b.equivFun x :=
  (h.exists_coord b n).choose_spec x

lemma coord_hom [DecidableEq ι] (h : A.IsLattice) (f : A.Hom A) (n : ℕ) (x : A n) :
    h.coord b n (f.f n x) =
      ((LinearMap.toMatrix b b f.lim).map (PadicInt.toZModPow n)).mulVec (h.coord b n x) := by
  obtain ⟨y, rfl⟩ := h.surj n x
  change h.coord b n (f.lim y n) = Matrix.mulVec _ (h.coord b n (y n))
  rw [coord_proj, coord_proj]
  refine (congrArg ((PadicInt.toZModPow n) ∘ ·)
    (LinearMap.toMatrix_mulVec_repr b b f.lim y).symm).trans ?_
  exact funext ((PadicInt.toZModPow n).map_mulVec _ _)

lemma zfree (h : A.IsLattice) (n : ℕ) : ZFree (ℓ^n) (A n) := by
  have := h.finite
  have := h.free
  exact (zfree_pi _ _).of_equiv (h.coord (Module.Free.chooseBasis _ _) n).symm

lemma ztr_eq (h : A.IsLattice) (f : A.Hom A) (n : ℕ) :
    ztr (ℓ^n) (f.f n) = PadicInt.toZModPow n (LinearMap.trace ℤ_[ℓ] _ f.lim) := by
  classical
  have := h.finite
  have := h.free
  let b := Module.Free.chooseBasis ℤ_[ℓ] A.Lim
  let M := (LinearMap.toMatrix b b f.lim).map (PadicInt.toZModPow n)
  rw [LinearMap.trace_eq_matrix_trace _ b]
  refine (ztr_conj (h.zfree n) (e := (h.coord b n).toAddMonoidHom) (g := M.toLin'.toAddMonoidHom)
    (h.coord b n).bijective (h.coord_hom b f n)).trans ?_
  rw [ztr_pi]
  simp [Matrix.trace, M]

lemma trace_rat (h : A.IsLattice) (f : A.Hom A) :
    LinearMap.trace ℚ_[ℓ] _ f.rat = (LinearMap.trace ℤ_[ℓ] _ f.lim : ℤ_[ℓ]) := by
  have := h.finite
  have := h.free
  exact LinearMap.trace_baseChange f.lim _

end IsLattice
end OAI.NumberTheory.Transcendence.Deep.ATower
