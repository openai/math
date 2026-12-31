module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene
import Mathlib.Topology.Algebra.Module.FiniteDimension
import OAI.NumberTheory.Langlands.FRep.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Linear
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteModel
import OAI.NumberTheory.Langlands.RestrictChar
import OAI.NumberTheory.Langlands.FRep.RestrictContinuous

/-!
# Transfer of trace formula to algebraically closed coefficients
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene

open NumberTheory.Langlands Extensions

open Module

set_option autoImplicit false

universe u v

variable {k : Type} [Field k] {G : Type u} [Group G]

@[expose] public section

structure Term (k : Type) [Field k] where
  M : Type v
  [add : AddCommGroup M]
  [module : Module k M]
  [finite : FiniteDimensional k M]
  F : End k M

attribute [instance] Term.add Term.module Term.finite

def Term.trace (D : Term k) (n : ℕ) : k :=
  LinearMap.trace k D.M (D.F ^ n)

structure Decorated (X : FRep k G) extends Term.{v} k where
  act : X.Hom X →ₗ[k] End k M
  act_id : act (Representation.IntertwiningMap.id _) = 1
  act_comp (i j) : act (i.comp j) = act i * act j
  comm (i) : Commute F (act i)

def Decorated.twist {X : FRep k G} (D : Decorated X) (i : X.Hom X) (n : ℕ) : k :=
  LinearMap.trace k D.M (D.act i * D.F ^ n)


structure Certificate (s : Scene G) (q : k) (X : FRep k G) where
  D : Decorated.{u,v} X
  U : Decorated.{u,v} X
  π : X →ₗ[k] U.M
  surj : Function.Surjective π
  frobenius (x : s.Mark) (a : X) : (U.F ^ x.n) (π a) = q ^ x.n • π (X.ρ x.g a)
  natural (i : X.Hom X) (a : X) : U.act i (π a) = π (i a)
  formula (n : ℕ) (hn : 0 < n) (i : X.Hom X) :
    ((s.obs n).map (fun g => LinearMap.trace k X (i.toLinearMap * X.ρ g))).sum =
      U.twist i n - D.twist i n

/-- Twisted trace formula for all continuous representations over the ground field. -/
def Rational (s : Scene G) (q : k) [TopologicalSpace k] [TopologicalSpace G] : Prop :=
  ∀ X : FRep k G, X.IsContinuous → Nonempty (Certificate.{u,v} s q X)

end

/-- Untwisted. -/
structure Packet (s : Scene G) (q : k) (X : FRep k G) where
  D : Term.{v} k
  U : Term.{v} k
  π : X →ₗ[k] U.M
  surj : Function.Surjective π
  frobenius (x : s.Mark) (a : X) : (U.F ^ x.n) (π a) = q ^ x.n • π (X.ρ x.g a)
  formula (n : ℕ) (hn : 0 < n) :
    ((s.obs n).map (X.char)).sum = U.trace n - D.trace n


variable {s : Scene G} {q : k}

section

variable {l : Type} [Field l] [Algebra k l] [FiniteDimensional k l]
  {X : FRep l G}

open Representation

variable (k X) in
def scalar (a : l) : (X.restrictScalars k).Hom (X.restrictScalars k) :=
  FRep.Hom.restrictScalars k (a • IntertwiningMap.id X.ρ)

namespace Decorated

variable (D : Decorated (X.restrictScalars k))

def action : l →+* End k D.M where
  toFun a := D.act (scalar k X a)
  map_one' := by
    rw [← D.act_id]
    congr 1
    ext x
    change X at x
    exact one_smul l (x : X)
  map_zero' := by
    rw [← D.act.map_zero]
    congr 1
    ext x
    change X at x
    exact zero_smul l (x : X)
  map_add' a b := by
    rw [← D.act.map_add]
    congr 1
    ext x
    change X at x
    exact add_smul a b (x : X)
  map_mul' a b := by
    rw [← D.act_comp]
    congr 1
    ext x
    change X at x
    exact mul_smul a b (x : X)

@[instance_reducible]
def modules : Module l D.M :=
  Module.compHom D.M D.action

theorem smul_algebraMap (a : k) (x : D.M) :
    letI := D.modules
    algebraMap k l a • x = a • x := by
  have e : scalar k X (algebraMap k l a) = a • IntertwiningMap.id _ := by
    ext
    rfl
  change D.act (scalar k X (algebraMap k l a)) x = _
  rw [e, D.act.map_smul, D.act_id]
  rfl


theorem tower :
    letI := D.modules
    IsScalarTower k l D.M := by
  let := D.modules
  refine ⟨fun a b x => ?_⟩
  rw [Algebra.smul_def, mul_smul, D.smul_algebraMap]

theorem finite' :
    letI := D.modules
    FiniteDimensional l D.M := by
  let := D.modules
  have := D.tower
  exact FiniteDimensional.right k l D.M

def up : Term l :=
  letI := D.modules
  { M := D.M
    finite := D.finite'
    F := {
      toFun := D.F
      map_add' := D.F.map_add
      map_smul' := fun a x => LinearMap.congr_fun (D.comm (scalar k X a)).eq x
    }
  }

theorem up_pow (n : ℕ) (x : D.M) : (D.up.F ^ n) x = (D.F ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    erw [pow_succ', pow_succ', End.mul_apply, ih]
    rfl

theorem trace_up (a : l) (n : ℕ) :
    Algebra.trace k l (a * D.up.trace n) = D.twist (scalar k X a) n := by
  let := D.modules
  have := D.tower
  have := D.finite'
  change Algebra.trace k l (a • LinearMap.trace l D.M (D.up.F ^ n)) = _
  erw [← map_smul, ← trace_restrictScalars, twist]
  congr 1
  ext x
  exact congrArg (D.act (scalar k X a)) (D.up_pow n x)

end Decorated


theorem trace_scalar (a : l) (g : G) :
    Algebra.trace k l (a * X.char g) =
      LinearMap.trace k _ ((scalar k X a).toLinearMap * (X.restrictScalars k).ρ g) := by
  let := ResScalar.moduleOrig k l X
  have : FiniteDimensional l (ResScalar k l X) := X.finite
  let f : End l (ResScalar k l X) := X.ρ g
  change Algebra.trace k l (a • LinearMap.trace l _ f) = _
  rw [← map_smul]
  exact (trace_restrictScalars k (a • f)).symm

theorem field_ext [CharZero k] {x y : l}
    (h : ∀ a, Algebra.trace k l (a*x) = Algebra.trace k l (a*y)) : x = y := by
  by_contra hh
  have e : Algebra.trace k l 1 = 0 := by
    rw [← inv_mul_cancel₀ (sub_ne_zero.mpr hh), mul_sub, map_sub, h, sub_self]
  rw [← map_one (algebraMap k l), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at e
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') e

def Certificate.up [CharZero k] (D : Certificate s q (X.restrictScalars k)) :
    Packet s (algebraMap k l q) X where
  D := D.D.up
  U := D.U.up
  π := {
    toFun := D.π
    map_add' := D.π.map_add
    map_smul' := fun a x => (D.natural (scalar k X a) x).symm
  }
  surj := D.surj

  frobenius x b := by
    erw [D.U.up_pow, ← map_pow]
    exact (D.frobenius x b).trans (D.U.smul_algebraMap _ _).symm
  formula n hn := by
    refine field_ext (k := k) fun a => ?_
    rw [mul_sub, map_sub, D.U.trace_up, D.D.trace_up, ← D.formula n hn]
    induction s.obs n using Multiset.induction with
    | empty => simp
    | cons g t ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        mul_add, map_add, ih, trace_scalar]

end

open TensorProduct

section

variable (L : Type) [Field L] [Algebra k L] {X : FRep k G}

def Term.base (T : Term k) : Term L where
  M := L ⊗[k] T.M
  F := T.F.baseChange L

theorem Term.pow_base (T : Term k) (n : ℕ) :
    (T.base L).F ^ n = LinearMap.baseChange L (T.F ^ n) :=
  (map_pow (End.baseChangeHom k L T.M) T.F n).symm

theorem Term.trace_base (T : Term k) (n : ℕ) :
    (T.base L).trace n = algebraMap k L (T.trace n) := by
  rw [Term.trace, Term.pow_base]
  exact LinearMap.trace_baseChange _ _



def Packet.base (P : Packet s q X) :
    Packet s (algebraMap k L q) (X.baseChange L) where
  D := P.D.base L
  U := P.U.base L
  π := P.π.baseChange L
  surj := LinearMap.baseChange_surjective L P.surj
  frobenius x a := by
    rw [P.U.pow_base L x.n]
    change (LinearMap.baseChange L (P.U.F ^ _)) ((LinearMap.baseChange L P.π) a) =
      algebraMap k L q ^ x.n • (LinearMap.baseChange L P.π) ((LinearMap.baseChange L (X.ρ x.g)) a)
    induction a using TensorProduct.inductionOn with
    | add _ _ h h' => simp [h, h', smul_add]
    | tmul c a =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, P.frobenius,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← map_pow,
        algebraMap_smul, tmul_smul]
  formula n hn := by
    rw [Term.trace_base, Term.trace_base, ← map_sub, ← P.formula n hn, map_multiset_sum,
      Multiset.map_map]
    have h : (X.baseChange L).char = algebraMap k L ∘ X.char :=
      funext fun g => LinearMap.trace_baseChange (X.ρ g) L
    rw [h]

end


section

variable [IsAlgClosed k] {X : FRep k G}

def Term.spectrum (D : Term k) : Multiset k := D.F.charpoly.roots

theorem Term.trace_eq (D : Term k) (n) : D.trace n = D.spectrum.powerSum n := by
  rw [Term.trace, End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    LinearMap.roots_charpoly_pow _ (IsAlgClosed.splits _)]
  rfl

omit [IsAlgClosed k] in
theorem Packet.functional (P : Packet s q X) (hq : q ≠ 0)
    {a : k} (ha : a ∈ P.U.spectrum) : s.Functional X (a/q) := by
  rw [Term.spectrum, ← LinearMap.charpoly_transpose] at ha
  obtain ⟨f, hf⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots ha)).exists_hasEigenvector
  have he (x) : f (P.U.F x) = a * f x :=
    LinearMap.congr_fun hf.apply_eq_smul x
  have hp (n : ℕ) (x) : f ((P.U.F ^ n) x) = a ^ n * f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', End.mul_apply, he, ih, pow_succ', mul_assoc]

  refine ⟨f.comp P.π, fun e => hf.2 (LinearMap.ext (fun x => ?_)), fun x v => ?_⟩
  · obtain ⟨v, rfl⟩ := P.surj x
    exact LinearMap.congr_fun e v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ hq), mul_comm, ← smul_eq_mul, ← map_smul,
      ← P.frobenius x, hp]

end

def Packet.iso {X Y : FRep k G} (P : Packet s q X) (e : Y.Equiv X) : Packet s q Y where
  D := P.D
  U := P.U
  π := P.π.comp e.toLinearEquiv.toLinearMap
  surj := P.surj.comp e.surjective
  frobenius x a := by
    change (P.U.F ^ x.n) (P.π (e a)) = q ^ x.n • P.π (e (Y.ρ _ a))
    rw [P.frobenius x]
    exact congrArg (fun v => q ^ x.n • P.π v) (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x.g a).symm
  formula n h := by rw [FRep.Iso.char e.iso, P.formula n h]



section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [CharZero K]
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {L : Type} [NormedField L] [NormedAlgebra K L] [IsAlgClosure K L]
  {r : K}

theorem Rational.packet (h : Rational.{u,v} s r)
    (X : FRep L G) (hx : X.IsContinuous) :
    Nonempty (Packet.{u,v} s (algebraMap K L r) X) := by
  obtain ⟨E, _, Y, hy, ⟨e⟩⟩ := hx.exists_finite_model K
  have : IsModuleTopology K E := isModuleTopologyOfFiniteDimensional
  obtain ⟨D⟩ := h (Y.restrictScalars K) (hy.restrictScalars K)
  rw [IsScalarTower.algebraMap_apply K E L]
  exact ⟨(D.up.base L).iso e.symm⟩

public theorem Rational.valid (h : Rational.{u,v} s r) (ι : L →+* ℂ)
    (hr : ι (algebraMap K L r) = s.q) : s.Valid ι := by
  have hq : algebraMap K L r ≠ 0 :=
    fun e => (Complex.ofReal_ne_zero.mpr s.pos.ne') (hr.symm.trans (by rw [e, map_zero]))
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  intro X hx
  obtain ⟨P⟩ := h.packet X hx
  refine ⟨P.D.spectrum.map ι, P.U.spectrum.map ι, fun n hn => ?_, fun a ha => ?_⟩

  · rw [Multiset.powerSum_map, Multiset.powerSum_map, ← P.U.trace_eq, ← P.D.trace_eq,
      ← map_sub, ← P.formula n hn, map_multiset_sum, Multiset.map_map]
    rfl
  · obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨_, by rw [← hr, ← map_mul, mul_div_cancel₀ _ hq], P.functional hq ha'⟩

end

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene
