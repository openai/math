module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Glass.Palette
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Encoding compatible systems with integral jet coefficients

Abstract lemma. Suppose `M` and `T` are inverse limits, `T` finitely generated
over ℤp, `M` obtained with larger coefficients `S`; coordinates on `S` yield
maps `M → T` separating points with pointwise finite support at each level.
Then `M` is generated up to isogeny by `s • t` and admits a canonical map
valued in `J ⊗ T[1/p]` for a period hom `S → J`. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {T : Tower p}

private lemma expansion (h : T.FG) :
    ∃ (J : Type 1) (_ : Fintype J) (k : ℕ) (b : J → T.lim)
      (f : J → T.lim →ₗ[ℤ_[p]] ℤ_[p]), ∀ x,
      ∑ j, f j x • b j = (p^k : ℕ) • x := by
  have := h.module
  have : Module.Finite ℤ_[p] T.of.range := Module.Finite.range T.of
  have : IsTorsionFree ℤ_[p] T.Q := .trans ℚ_[p]
  have : Module.Free ℤ_[p] T.of.range := by infer_instance
  let b := Free.chooseBasis ℤ_[p] T.of.range
  choose v hv using fun j => T.of.surjective_rangeRestrict (b j)
  obtain ⟨k,hk⟩ := h.torsion
  classical
  refine ⟨_,inferInstance,k,fun j => (p^k : ℕ) • v j,fun j => (b.coord j).comp T.of.rangeRestrict,
    fun x => ?_⟩
  simp_rw [smul_comm _ (p^k : ℕ), ← Finset.smul_sum, LinearMap.comp_apply]
  rw [← sub_eq_zero, ← smul_sub]
  apply hk
  have e : T.of.rangeRestrict (∑ j, b.coord j (T.of.rangeRestrict x) • v j) =
      T.of.rangeRestrict x := by
    simp_rw [map_sum, map_smul, hv]
    exact b.sum_repr _
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val e

variable {S : Type} [CommRing S]

namespace Glass.Palette

open Tower

/-- Recover ℤp from compatible residues. -/
def scal (p : ℕ) [Fact p.Prime] : ℤ_[p] ≃ₗ[ℤ_[p]] (scalar p).lim :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (scalarOne p)) (scalar_bijective p)

lemma scal_val (x : ℤ_[p]) (n) :
    (scal p x).val n = ULift.up (PadicInt.toZModPow (n+1) x) :=
  scalar_val p x n

variable (c : Palette p S)

/-- Unlifted transition. -/
def _root_.OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Glass.Z.step (p n : ℕ) : Z p (n+1) →+* Z p n :=
  ULift.ringEquiv.toRingHom.comp ((Tower.scalarStep p n).comp ULift.ringEquiv.symm.toRingHom)

def tape (i : c.I) : S →+ (scalar p).lim :=
  AddMonoidHom.mk' (fun x =>
    ⟨fun n => ULift.up (c.pr i n (Glass.mk p S n x)), fun n =>
      ULift.ext _ _ (by simpa only [step_mk] using!
        (c.pr_step n i (Z.step p n) (Glass.mk _ _ _ x)).symm)⟩)
    (fun x y => lim.ext' fun n => ULift.ext _ _ (by simp [lim.add_val]; rfl))

def dot (i : c.I) : S →+ ℤ_[p] :=
  (scal p).symm.toLinearMap.toAddMonoidHom.comp (c.tape i)

lemma dot_scal (i : c.I) (x) : scal p (c.dot i x) = c.tape i x :=
  (scal p).apply_symm_apply _

lemma dot_mul (σ : ℤ_[p] →+* S) (i : c.I) (x) (a) :
    c.dot i (σ a * x) = a * c.dot i x := by
  let := σ.toAlgebra
  apply (scal p).injective
  rw [dot_scal, ← smul_eq_mul a, map_smul, dot_scal]
  exact map_smul (Tower.linear (c.tape i)) a x

lemma tape_val (i : c.I) (x) (n) :
    (scal p (c.dot i x)).val n = ULift.up (c.pr i n (Glass.mk p S n x)) := by
  rw [dot_scal]; rfl

lemma ext_dot [IsHausdorff (Ideal.span {(p : S)}) S]
    {x y} (h : ∀ i, c.dot i x = c.dot i y) : x = y :=
  Glass.ext p S (fun n => c.ext fun i =>
    ULift.up.inj ((c.tape_val i x n).symm.trans (by rw [h, c.tape_val])))

lemma dot_exists [IsPrecomplete (Ideal.span {(p : S)}) S]
    (f : c.I → ℤ_[p])
    (h : ∀ n, (Function.support (fun i => (scal p (f i)).val n)).Finite) :
    ∃ x, ∀ i, c.dot i x = f i := by
  choose y hy using fun n => c.realize n (fun i => ((scal p (f i)).val n).down)
    ((h n).subset (fun i e e' => e (congrArg ULift.down e')))
  have co (n) : step p S n (y (n+1)) = y n :=
    c.ext fun i => by
      rw [c.pr_step _ _ (Z.step p n), hy, hy]
      exact congrArg ULift.down ((scal p (f i)).compat n)
  obtain ⟨x,hx⟩ := complete p S y co
  exact ⟨x, fun i => (scal p).injective (lim.ext' fun n => by rw [tape_val,hx,hy]; rfl)⟩

end Glass.Palette

open Glass.Palette

variable {M : Tower p}

/-- Separation and finite support hypotheses. -/
structure Window (write : S → T.lim → M.lim) where
  c : Glass.Palette p S
  read : c.I → M.lim →+ T.lim
  ext {x y} : (∀ i, read i x = read i y) → x = y
  read_write (i s x) : read i (write s x) = c.dot i s • x
  finite (x n) : (Function.support (fun i => (read i x).val n)).Finite

namespace Window

variable {write : S → T.lim → M.lim} (w : Window write)

private lemma entry [IsAdicComplete (Ideal.span {(p : S)}) S]
    (h : T.FG) (σ : ℤ_[p] →+* S) (g : T.lim →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ r : M.lim →+ S, (∀ i x, w.c.dot i (r x) = g (w.read i x)) ∧
      ∀ s x, r (write s x) = σ (g x) * s := by
  have fin (x : M.lim) (n) :
      (Function.support (fun i => (scal p (g (w.read i x))).val n)).Finite := by
    obtain ⟨m,hm⟩ := h.deep (n+1)
    refine (w.finite x m).subset fun i a b => a ?_
    obtain ⟨y,e⟩ := hm (w.read i x) b
    dsimp only
    rw [← e, map_nsmul, map_nsmul, Tower.lim.nsmul_val, Tower.killed]
  choose r hr using fun x => w.c.dot_exists _ (fin x)
  refine ⟨.mk' r (fun x y => w.c.ext_dot fun i => by simp [hr]), fun i x => hr x i, fun s x => ?_⟩
  change r _ = _
  exact w.c.ext_dot fun i => by
    rw [hr, w.read_write, map_smul, smul_eq_mul, dot_mul, mul_comm]

end Window

/-- Generation up to isogeny. Used as an induction principle. -/
def Generates {X : Type*} {Y : Type*} [AddCommGroup Y] (p : ℕ) (f : S → X → Y) : Prop :=
  ∀ P : Y → Prop, P 0 → (∀ s x, P (f s x)) →
    (∀ {x y}, P x → P y → P (x+y)) →
    (∀ (k : ℕ) {x}, P ((p^k : ℕ) • x) → P x) → ∀ x, P x

variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]

lemma Window.encode {write : S → T.lim → M.lim} (w : Window write)
    [IsAdicComplete (Ideal.span {(p : S)}) S]
    (h : T.FG) (σ : ℤ_[p] →+* S)
    (u : S →+* A) (comm : ∀ a : ℤ_[p], u (σ a) = algebraMap ℚ_[p] _ a) :
    Generates p write ∧
      ∃ f : M.lim →+ A ⊗[ℚ_[p]] T.Q,
        ∀ s x, f (write s x) = u s ⊗ₜ T.of x := by
  obtain ⟨J,_,k,b,g,hg⟩ := expansion h
  choose r dot write_eq using fun j => w.entry h σ (g j)
  constructor
  · intro P zero lift add div x
    apply div k
    have e : ∑ j, write (r j x) (b j) = (p^k : ℕ) • x :=
      w.ext fun i => by simp [w.read_write, dot, hg]
    rw [← e]
    exact Finset.sum_induction _ P (fun _ _ => add) zero (fun _ _ => lift ..)
  let a : ℚ_[p] := ((p^k : ℕ) : ℚ_[p])
  let t (x : M.lim) := ∑ j, u (r j x) ⊗ₜ[ℚ_[p]] T.of (b j)
  refine ⟨.mk' (fun x => a⁻¹ • t x) (fun x y => by
    simp [t, TensorProduct.add_tmul, Finset.sum_add_distrib]), fun s x => ?_⟩
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  change a⁻¹ • t _ = _
  rw [inv_smul_eq_iff₀ ha, TensorProduct.smul_tmul', TensorProduct.smul_tmul, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, ← hg, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [write_eq, map_mul, comm, ← Algebra.smul_def, TensorProduct.smul_tmul,
    map_smul]
  exact congrArg _ (IsScalarTower.algebraMap_smul ℚ_[p] (g j x) (T.of (b j)))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
