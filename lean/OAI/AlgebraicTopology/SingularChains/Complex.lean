module

public import Mathlib.Algebra.Exact.Basic

namespace OAI

@[expose] public section
/-!
# Linear language for singular chains

Unnormalized singular chains will be in nonnegative degrees. We use elementwise homological
algebra because subsequent calculations in the homology theory of the 4-manifold will directly
manipulate cycles, also away from sets in coordinate charts.
-/
namespace AlgebraicTopology.SingularChains
open Function
noncomputable section
universe u
variable (R : Type*) [CommRing R]

structure ChainComplex where
 M : ℕ → Type u
 [addC : ∀ n, AddCommGroup (M n)]
 [moduleC : ∀ n, Module R (M n)]
 d : ∀ n, M (n+1) →ₗ[R] M n
 sq : ∀ n x, d n (d (n+1) x) = 0

attribute [instance] ChainComplex.addC ChainComplex.moduleC
variable {R}
namespace ChainComplex
variable (A B C : ChainComplex R)

/-- Kernel of degree -1 differential. -/
def Z : ∀ n, Submodule R (A.M n)
| 0 => ⊤
| n+1 => LinearMap.ker (A.d n)
abbrev boundarySubmodule (n) := LinearMap.range (A.d n)

@[simp] lemma cycle_zero (x) : x ∈ A.Z 0 := Submodule.mem_top
lemma cycle_succ_iff (n x) : x ∈ A.Z (n+1) ↔ A.d n x = 0 := Iff.rfl
@[simp] lemma bound_cycle (n x) : A.d n x ∈ A.Z n := by
 cases n with
 | zero => simp
 | succ n => exact A.sq n x
lemma boundaries_le_cycles (n) :
    A.boundarySubmodule n ≤ A.Z n := by rintro _ ⟨x, rfl⟩; exact A.bound_cycle n x

/-- quotient relation `z₁-z₂=∂w`. -/
def boundariesInCycles (n) := (A.boundarySubmodule n).comap (A.Z n).subtype
abbrev H (n) := A.Z n ⧸ (A.boundariesInCycles n)
def classMap (n) : A.Z n →ₗ[R] A.H n := (A.boundariesInCycles n).mkQ
def cl {n} (x) (hx : x ∈ A.Z n) : A.H n := A.classMap n ⟨x, hx⟩
lemma exists_representative (n) (x : A.H n) : ∃ c h, A.cl c h = x := by
 obtain ⟨⟨c, h⟩, rfl⟩ := (A.boundariesInCycles n).mkQ_surjective x; exact ⟨c, h, rfl⟩

/-- Construction of maps on homology will be entirely by these classes. -/
lemma class_eq_iff {n : ℕ} {x y} (hx : x ∈ A.Z n) (hy : y ∈ A.Z n) :
    A.cl x hx = A.cl y hy ↔ x-y ∈ A.boundarySubmodule n :=
     Submodule.Quotient.eq _
lemma class_eq_zero_iff {n x} (hx : x ∈ A.Z n) : A.cl x hx = 0 ↔ x ∈ A.boundarySubmodule n :=
    Submodule.Quotient.mk_eq_zero _
@[simp] lemma cl_zero (n) (h) : A.cl (n := n) 0 h = 0 := map_zero _
lemma add_cl {n x y} (hx : x ∈ A.Z n) (hy : y ∈ A.Z n) : A.cl (x+y)
    (Submodule.add_mem _ hx hy) = A.cl x hx + A.cl y hy := map_add (A.classMap n) ⟨x, hx⟩ ⟨y, hy⟩
lemma sub_cl {n x y} (hx : x ∈ A.Z n) (hy : y ∈ A.Z n) : A.cl (x-y)
    (Submodule.sub_mem _ hx hy) = A.cl x hx - A.cl y hy := map_sub (A.classMap n) ⟨x, hx⟩ ⟨y, hy⟩
lemma sc_cl {n x} (r : R) (hx : x ∈ A.Z n) : A.cl (r • x)
    (Submodule.smul_mem _ _ hx) = r • A.cl x hx := map_smul (A.classMap n) r ⟨x, hx⟩
lemma void_iff (n) : Subsingleton (A.H n) ↔ A.Z n ≤ A.boundarySubmodule n := by
 constructor
 · intro k _ x; exact (A.class_eq_zero_iff x).mp (Subsingleton.elim ..)
 intro h; refine ⟨fun x y =>?_⟩; obtain ⟨x, v, rfl⟩ := A.exists_representative n x; obtain ⟨y, t, rfl⟩ := A.exists_representative n y
 exact (A.class_eq_iff v t).mpr (h ((A.Z n).sub_mem v t))
end ChainComplex
open ChainComplex
variable {A B C : ChainComplex R}

@[ext] structure ChainMap (A B : ChainComplex R) where
 f : ∀ n, A.M n →ₗ[R] B.M n
 comm (n) x : f n (A.d n x) = B.d n (f (n+1) x)

namespace ChainMap
variable (g : ChainMap B C) (f l : ChainMap A B)
lemma cycles {n x} (h : x ∈ A.Z n) : f.f n x ∈ B.Z n := by
 cases n with
 | zero => simp
 | succ n => rw [B.cycle_succ_iff,← f.comm, (A.cycle_succ_iff ..).1 h, map_zero]
lemma boundaries {n x} (h : x ∈ A.boundarySubmodule n) : f.f n x ∈ B.boundarySubmodule n := by
 obtain ⟨y, rfl⟩ := h; exact ⟨_, (f.comm ..).symm⟩
def homologyMap (n) : A.H n →ₗ[R] B.H n :=
   (A.boundariesInCycles n).mapQ (B.boundariesInCycles n) ((f.f n).restrict (p := A.Z n) (q := B.Z n) (fun _ => f.cycles)) (fun _ => f.boundaries)
@[simp] lemma on_cl {n x} (hx : x ∈ A.Z n) : f.homologyMap n (A.cl x hx) = B.cl _ (f.cycles hx) := rfl
protected def comp : ChainMap A C :=
    ⟨fun n => (g.f n).comp (f.f n), fun n x => by simp only [LinearMap.comp_apply, f.comm, g.comm]⟩
@[simp] lemma homologyMap_comp (n) : (g.comp f).homologyMap n = (g.homologyMap n).comp (f.homologyMap n) := by
 apply LinearMap.ext; intro x; obtain ⟨c, h, rfl⟩ := A.exists_representative n x; rfl
protected def id (A : ChainComplex R) : ChainMap A A := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
@[simp] lemma homologyMap_id (A : ChainComplex R) (n) : (ChainMap.id A).homologyMap n = LinearMap.id := by
 apply LinearMap.ext; intro x; obtain ⟨c, h, rfl⟩ := A.exists_representative n x; rfl
instance : Zero (ChainMap A B) := ⟨⟨fun _ => 0, by simp⟩⟩
@[simp] lemma homologyMap_zero (n) : (0 : ChainMap A B).homologyMap n = 0 := by
 apply LinearMap.ext; intro x; obtain ⟨c, h, rfl⟩ := A.exists_representative n x; exact B.cl_zero _ _

/-- quasi-isomorphism. -/
def IsQuasiIso : Prop := ∀ n, Bijective (f.homologyMap n)
def homologyEquiv (q : f.IsQuasiIso) (n) := LinearEquiv.ofBijective (f.homologyMap n) (q n)
theorem comp_quasi (e : f.IsQuasiIso) (u : g.IsQuasiIso) : (g.comp f).IsQuasiIso := fun n => by rw [homologyMap_comp]; exact (u n).comp (e n)
theorem inj_H (n) : Injective
    (f.homologyMap n) ↔ ∀ x ∈ A.Z n, f.f n x ∈ B.boundarySubmodule n → x ∈ A.boundarySubmodule n := by
 constructor
 · intro h x hx hy; exact (A.class_eq_zero_iff hx).1 (h ((f.on_cl hx).trans (((B.class_eq_zero_iff (f.cycles hx)).2 hy).trans (map_zero _).symm)))
 intro u; apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; rintro x hx; obtain ⟨c, e, rfl⟩ := A.exists_representative n x
 rw [LinearMap.mem_ker, f.on_cl, B.class_eq_zero_iff] at hx; rw [Submodule.mem_bot, A.class_eq_zero_iff]; exact u c e hx
theorem sur_H (n) : Surjective
    (f.homologyMap n) ↔ ∀ y ∈ B.Z n, ∃ x ∈ A.Z n, f.f n x - y ∈ B.boundarySubmodule n := by
 constructor
 · intro h y e; obtain ⟨x, q⟩ := h (B.cl y e); obtain ⟨x, v, rfl⟩ := A.exists_representative n x; exact ⟨x, v, (B.class_eq_iff _ _).1 (show B.cl _ (f.cycles v) = _ from q)⟩
 intro h y; obtain ⟨y, l, rfl⟩ := B.exists_representative n y; obtain ⟨x, hx, b⟩ := h y l; exact ⟨_, (f.on_cl hx).trans ((B.class_eq_iff _ l).mpr b)⟩
theorem quasi_of_bij (e : ∀ n, Bijective (f.f n)) : f.IsQuasiIso := by
 intro n; constructor
 · apply (f.inj_H n).mpr; rintro x _ ⟨y, b⟩; obtain ⟨u, rfl⟩ := (e _).2 y; rw [← f.comm] at b; exact ⟨u, (e _).1 b⟩
 apply (f.sur_H n).mpr; intro y h; obtain ⟨u, rfl⟩ := (e _).2 y; refine ⟨u,?_, by simp⟩; cases n with
 | zero => simp
 | succ n => rw [B.cycle_succ_iff, ← f.comm] at h; exact (e _).1 (h.trans (map_zero _).symm)

structure Homotopy where
 h : ∀ n, A.M n →ₗ[R] B.M (n+1)
 zero : ∀ x, f.f 0 x - l.f 0 x = B.d 0 (h 0 x)
 suc : ∀ n x, f.f (n+1) x-l.f (n+1) x = B.d _ (h (n+1) x) + h n (A.d n x)
theorem homologous (h : f.Homotopy l) (n) : f.homologyMap n = l.homologyMap n := by
 apply LinearMap.ext; intro x; obtain ⟨c, t, rfl⟩ := A.exists_representative n x; rw [f.on_cl, l.on_cl, B.class_eq_iff]; refine ⟨h.h n c,?_⟩; cases n with
 | zero => exact (h.zero ..).symm
 | succ n => rw [h.suc n c, (A.cycle_succ_iff ..).1 t, map_zero, add_zero]
end ChainMap

/-- degreewise ShortExact. Snake lemma in elements; exactness also at zero end. -/
structure ShortExact {A B C : ChainComplex R} (f : ChainMap A B) (g : ChainMap B C) : Prop where
 inj (n) : Injective (f.f n)
 sur (n) : Surjective (g.f n)
 exactD (n) : Exact (f.f n) (g.f n)
end
end AlgebraicTopology.SingularChains

end

end OAI
