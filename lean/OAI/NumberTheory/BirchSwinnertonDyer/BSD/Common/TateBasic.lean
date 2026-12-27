module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Basic

/-!
# Tate modules

Inverse limit description by compatible torsion points. This file contains
the basic interface; see also protection of the topology from any topology
on the receiver group itself.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

noncomputable section

/-- The integral Tate module: sequences with `x 0 = 0` and
`p • x (n + 1) = x n`. Thus `x n` is killed by `p ^ n`. -/
structure Tate (p : Nat.Primes) (A : Type*) [AddCommGroup A] where
  seq : ℕ → A
  zero' : seq 0 = 0
  step' (n : ℕ) : (p : ℕ) • seq (n + 1) = seq n

namespace Tate

variable {p : Nat.Primes} {A B : Type*} [AddCommGroup A] [AddCommGroup B]

instance : FunLike (Tate p A) ℕ A where
  coe := seq
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[simp] theorem apply_zero (x : Tate p A) : x 0 = 0 := x.zero'

@[simp] theorem step (x : Tate p A) (n : ℕ) : (p : ℕ) • x (n + 1) = x n := x.step' n

@[ext] theorem ext {x y : Tate p A} (h : ∀ n, x n = y n) : x = y := DFunLike.ext _ _ h

theorem pow_smul (x : Tate p A) (n : ℕ) : (p : ℕ) ^ n • x n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, step, ih]

instance : Zero (Tate p A) := ⟨⟨fun _ => 0, rfl, fun _ => smul_zero _⟩⟩

instance : Add (Tate p A) :=
  ⟨fun x y => ⟨fun n => x n + y n, by simp, by simp [smul_add]⟩⟩

instance : Neg (Tate p A) :=
  ⟨fun x => ⟨fun n => -(x n), by simp, by simp⟩⟩

instance : Sub (Tate p A) :=
  ⟨fun x y => ⟨fun n => x n - y n, by simp, by simp [smul_sub]⟩⟩

instance : SMul ℕ (Tate p A) :=
  ⟨fun k x => ⟨fun n => k • x n, by simp, fun _ => by rw [smul_comm, step]⟩⟩

instance : SMul ℤ (Tate p A) :=
  ⟨fun k x => ⟨fun n => k • x n, by simp, fun _ => by rw [smul_comm, step]⟩⟩

instance : AddCommGroup (Tate p A) :=
  Function.Injective.addCommGroup _ DFunLike.coe_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_apply (n : ℕ) : (0 : Tate p A) n = 0 := rfl
@[simp] theorem add_apply (x y : Tate p A) (n : ℕ) : (x + y) n = x n + y n := rfl
@[simp] theorem sub_apply (x y : Tate p A) (n : ℕ) : (x - y) n = x n - y n := rfl
@[simp] theorem neg_apply (x : Tate p A) (n : ℕ) : (-x) n = -(x n) := rfl
@[simp] theorem nsmul_apply (x : Tate p A) (k n : ℕ) : (k • x) n = k • x n := rfl
@[simp] theorem zsmul_apply (x : Tate p A) (k : ℤ) (n : ℕ) : (k • x) n = k • x n := rfl

/-- Projection from the inverse limit. -/
def eval (n : ℕ) : Tate p A →+ A where
  toFun x := x n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem eval_apply (n : ℕ) (x : Tate p A) : eval n x = x n := rfl

theorem nsmul_congr (x : Tate p A) (n : ℕ) {i j : ℕ}
    (h : (i : ZMod ((p : ℕ) ^ n)) = j) : i • x n = j • x n := by
  have f (k : ℕ) : k • x n = (k % ((p : ℕ) ^ n)) • x n := by
    conv_lhs => rw [← Nat.mod_add_div k ((p : ℕ) ^ n)]
    rw [add_smul, mul_comm (_ ^ _), mul_smul, pow_smul, smul_zero, add_zero]
  rw [f i, f j, show i % ((p : ℕ) ^ n) = j % ((p : ℕ) ^ n) from
    (ZMod.natCast_eq_natCast_iff ..).mp h]

instance : SMul ℤ_[p] (Tate p A) where
  smul z x := ⟨fun n => (PadicInt.toZModPow n z).val • x n, by simp, fun n => by
    rw [smul_comm, step]
    refine nsmul_congr x n ?_
    rw [ZMod.natCast_zmod_val, ← PadicInt.zmod_cast_comp_toZModPow n (n+1) (by omega),
      RingHom.comp_apply]
    exact (map_natCast _ _).symm.trans (congrArg _ (ZMod.natCast_zmod_val _))⟩

theorem smul_apply (x : Tate p A) (z : ℤ_[p]) (n : ℕ) :
    (z • x) n = (PadicInt.toZModPow n z).val • x n := rfl

instance : Module ℤ_[p] (Tate p A) where
  smul_add z x y := by ext; simp [smul_apply, smul_add]
  smul_zero z := by ext; simp [smul_apply]
  zero_smul x := by ext; simp [smul_apply]
  one_smul x := by
    ext n
    rw [smul_apply]
    exact (nsmul_congr x n (j := 1) (by simp)).trans (one_smul _ _)
  mul_smul z w x := by
    ext n
    rw [smul_apply, smul_apply, smul_apply, ← mul_smul]
    exact nsmul_congr x n (by simp)
  add_smul z w x := by
    ext n
    rw [smul_apply, add_apply, smul_apply, smul_apply, ← add_smul]
    exact nsmul_congr x n (by simp)

/-- Functoriality. -/
def map (f : A →+ B) : Tate p A →ₗ[ℤ_[p]] Tate p B where
  toFun x := ⟨fun n => f (x n), by simp, fun _ => by rw [← map_nsmul, step]⟩
  map_add' _ _ := ext fun _ => map_add f _ _
  map_smul' _ _ := ext fun _ => map_nsmul f _ _

@[simp] theorem map_apply (f : A →+ B) (x : Tate p A) (n : ℕ) :
    map f x n = f (x n) := rfl

/-- The inverse limit topology (input group given the discrete topology). -/
instance : TopologicalSpace (Tate p A) :=
  ⨅ n : ℕ, TopologicalSpace.induced (fun x => x n) ⊥

theorem continuous_iff [TopologicalSpace A] [DiscreteTopology A] {X : Type*}
    [TopologicalSpace X] {f : X → Tate p A} :
    Continuous f ↔ ∀ n, Continuous (fun x => f x n) := by
  rw [continuous_iInf_rng]
  simp_rw [continuous_induced_rng]
  rw [DiscreteTopology.eq_bot (α := A)]
  rfl

instance : IsTopologicalAddGroup (Tate p A) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact {
    continuous_add := continuous_iff.mpr fun n =>
      (continuous_iff.mp continuous_fst n).add (continuous_iff.mp continuous_snd n)
    continuous_neg := continuous_iff.mpr fun n => (continuous_iff.mp continuous_id n).neg
  }

theorem continuous_val_toZModPow (n : ℕ) :
    Continuous (fun z : ℤ_[p] => (PadicInt.toZModPow n z).val) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine (continuousAt_const (y := (PadicInt.toZModPow n z).val)).congr ?_
  have he : 0 < ((p : ℕ) : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast p.prop.pos) _
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds _ he) fun w hw => ?_
  refine congrArg _ (Eq.symm ?_)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hw).le

instance : ContinuousSMul ℤ_[p] (Tate p A) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine ⟨continuous_iff.mpr fun n => ?_⟩
  exact (continuous_of_discreteTopology (f := fun x : ℕ × A => x.1 • x.2)).comp
    (((continuous_val_toZModPow n).comp continuous_fst).prodMk
      (continuous_iff.mp continuous_snd n))

/-- The `G`-representation on the Tate module. -/
def rep {G : Type*} [Monoid G] (ρ : Representation ℤ G A) :
    Representation ℤ_[p] G (Tate p A) where
  toFun g := map (ρ g).toAddMonoidHom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem continuous_rep {G : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace A]
    [DiscreteTopology A] (ρ : Representation ℤ G A)
    (h : Continuous (fun x : G × A => ρ x.1 x.2)) :
    Continuous (fun x : G × Tate p A => rep ρ x.1 x.2) :=
  continuous_iff.mpr fun n => h.comp (continuous_fst.prodMk (continuous_iff.mp continuous_snd n))

instance : T2Space (Tate p A) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact T2Space.of_injective_continuous DFunLike.coe_injective
    (continuous_pi (continuous_iff.mp continuous_id))

/-- Evaluation with values in the n-th layer. -/
def proj (n : ℕ) : Tate p A →+ ntors A ((p : ℕ) ^ n) :=
  (eval n).codRestrict _ (fun x => ntors.mem_iff.mpr (pow_smul x n))

@[simp] theorem proj_val (n : ℕ) (x : Tate p A) : (proj n x : A) = x n := rfl

end Tate

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
