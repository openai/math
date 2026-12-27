module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow

/-!
# p-adic completion for abelian groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function

/-- Compatible sequences for the `p`-adic completion. -/
def compatibleSequences (p : Nat.Primes) (A : Type*) [AddCommGroup A] :
    Submodule ℤ_[p] ((n : ℕ) → ModPow p n A) where
  carrier := {x | ∀ m n : ℕ, ∀ h : m ≤ n, ModPow.desc h (x n) = x m}
  add_mem' := by
    intro x y hx hy m n h
    simp [hx m n h, hy m n h]
  zero_mem' := by simp
  smul_mem' := by
    intro a x hx m n h
    simp [hx m n h]

/-- `p`-adic completion, i.e. inverse limit of quotients by multiples of `p^n`. -/
def PadicCompletion (p : Nat.Primes) (A : Type*) [AddCommGroup A] :=
  ↥(compatibleSequences p A)
deriving AddCommGroup, TopologicalSpace, IsTopologicalAddGroup, T2Space

namespace PadicCompletion

variable {p : Nat.Primes} {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : Module ℤ_[p] (PadicCompletion p A) :=
  inferInstanceAs (Module _ ↥(compatibleSequences p A))

instance : ContinuousSMul ℤ_[p] (PadicCompletion p A) :=
  inferInstanceAs (ContinuousSMul _ ↥(compatibleSequences p A))

/-- Projection onto a finite level. -/
def eval (n : ℕ) : PadicCompletion p A →ₗ[ℤ_[p]] ModPow p n A :=
  (LinearMap.proj n).comp (compatibleSequences p A).subtype

@[simp] theorem desc_eval {m n : ℕ} (h : m ≤ n) (x : PadicCompletion p A) :
    ModPow.desc h (eval n x) = eval m x :=
  x.prop m n h

@[ext] theorem ext {x y : PadicCompletion p A} (h : ∀ n, eval n x = eval n y) :
    x = y := Subtype.ext (funext h)

def mk (x : ∀ n, ModPow p n A)
    (h : ∀ (m n : ℕ) (h : m ≤ n), ModPow.desc h (x n) = x m) :
    PadicCompletion p A := ⟨x,h⟩

@[simp] theorem eval_mk (n : ℕ) (x : ∀ n, ModPow p n A) (h) :
    eval n (mk x h) = x n := rfl

@[fun_prop] theorem continuous_eval (n : ℕ) :
    Continuous (eval n : PadicCompletion p A → ModPow p n A) :=
  (continuous_apply n).comp continuous_subtype_val

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → PadicCompletion p A) :
    Continuous f ↔ ∀ n, Continuous ((eval n) ∘ f) :=
  continuous_induced_rng.trans continuous_pi_iff

variable (p)

/-- Canonical map from a group to its completion. -/
def of : A →+ PadicCompletion p A where
  toFun x := mk (fun n => ModPow.mk p n x) (fun _ _ h => ModPow.desc_mk h x)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[simp] theorem eval_of (n : ℕ) (x : A) :
    eval n (of p x) = ModPow.mk p n x := rfl

theorem eval_surjective (n : ℕ) :
    Surjective (eval (p:=p) (A:=A) n) :=
  (ModPow.mk_surjective p n).of_comp (g := of p)

/-- Canonical map is linear for ℤ_[p]-modules. -/
def ofₗ [Module ℤ_[p] A] : A →ₗ[ℤ_[p]] PadicCompletion p A :=
  { of p with
    map_smul' := fun a x => by
      change of p _ = _ • of p _
      ext; simp [ModPow.mk_smul] }

@[simp] theorem ofₗ_apply [Module ℤ_[p] A] (x : A) : ofₗ p x = of p x := rfl

/-- Functoriality. -/
def map (f : A →+ B) : PadicCompletion p A →ₗ[ℤ_[p]] PadicCompletion p B where
  toFun x := mk (fun n => ModPow.map p n f (eval n x))
    (by intros; simp [ModPow.desc_map])
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

@[simp] theorem eval_map (n : ℕ) (f : A →+ B) (x : PadicCompletion p A) :
    eval n (map p f x) = ModPow.map p n f (eval n x) := rfl

theorem continuous_map (f : A →+ B) : Continuous (map p f) := by
  refine (continuous_iff _).mpr (fun n => ?_)
  have : Continuous (ModPow.map p n f) := continuous_of_discreteTopology
  exact this.comp (continuous_eval n)

@[simp] theorem map_of (f : A →+ B) (x : A) :
    map p f (of p x) = of p (f x) := ext (by simp)

@[simp] theorem map_id : map p (AddMonoidHom.id A) = LinearMap.id := by ext; simp

theorem map_comp (f : B →+ C) (g : A →+ B) :
    map p (f.comp g) = (map p f).comp (map p g) := by ext; simp [ModPow.map_comp]

@[simp] theorem map_zero_hom : map p (0 : A →+ B) = 0 := by ext; simp

theorem map_add_hom (f g : A →+ B) :
    map p (f+g) = map p f + map p g := by ext; simp [ModPow.map_add_hom]

variable {p}

open Filter Topology

theorem tendsto_iff {X : Type*} {f : X → PadicCompletion p A} {l : Filter X}
    {x : PadicCompletion p A} :
    Tendsto f l (𝓝 x) ↔ ∀ n, ∀ᶠ i in l, eval n (f i) = eval n x := by
  rw [show Tendsto f l (𝓝 x) ↔ Tendsto (Subtype.val ∘ f) l (𝓝 (Subtype.val x))
    from IsInducing.subtypeVal.tendsto_nhds_iff]
  rw [tendsto_pi_nhds]
  exact forall_congr' fun _ => by rw [nhds_discrete, tendsto_pure]; rfl

theorem of_tendsto (x : PadicCompletion p A) (a : ℕ → A)
    (ha : ∀ n, ModPow.mk p n (a n) = eval n x) :
    Tendsto (fun n => of p (a n)) atTop (𝓝 x) := by
  rw [tendsto_iff]
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [eval_of, ← ModPow.desc_mk hn, ha, desc_eval]

theorem denseRange_of : DenseRange (of (A:=A) p) := by
  intro x
  choose a ha using fun n => ModPow.mk_surjective p n (eval n x)
  exact mem_closure_of_tendsto (of_tendsto x a ha) (Eventually.of_forall fun _ => ⟨_, rfl⟩)

theorem exists_of_approximations (a : ℕ → A)
    (ha : ∀ n, ModPow.mk p n (a (n+1)) = ModPow.mk p n (a n)) :
    ∃ x : PadicCompletion p A, ∀ n, ModPow.mk p n (a n) = eval n x := by
  refine ⟨mk (fun n => ModPow.mk p n (a n)) ?_, fun _ => rfl⟩
  intro m n h
  rw [ModPow.desc_mk]
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [← ModPow.desc_mk h, ha, ModPow.desc_mk, ih]

/-- Expansion starting at level `n`. -/
theorem exists_digits {x : PadicCompletion p A} {n : ℕ} (hx : eval n x = 0) :
    ∃ b : ℕ → A, ∀ k, ModPow.mk p (n+k) (∑ i ∈ Finset.range k, p.val ^ (n+i) • b i)
      = eval (n+k) x := by
  have hex (k : ℕ) : ∃ a : A, ModPow.mk p (n+k) a = eval (n+k) x ∧ (k = 0 → a = 0) := by
    cases k with
    | zero => exact ⟨0, (map_zero (ModPow.mk p n)).trans hx.symm, fun _ => rfl⟩
    | succ k =>
      obtain ⟨a,ha⟩ := ModPow.mk_surjective p (n+(k+1)) (eval _ x)
      exact ⟨a,ha,by simp⟩
  choose a ha ha0 using hex
  have hex (k : ℕ) : ∃ b, p.val ^ (n+k) • b = a (k+1) - a k := by
    apply (ModPow.mk_eq_mk ..).mp
    rw [← ModPow.desc_mk (show n+k ≤ n+(k+1) by omega), ha, ha, desc_eval]
  choose b hb using hex
  exact ⟨b, fun k => by simp only [hb, Finset.sum_range_sub, ha0 0 rfl, sub_zero, ha]⟩

theorem exists_of_digits (p : Nat.Primes) (b : ℕ → A) :
    ∃ x : PadicCompletion p A, ∀ n, ModPow.mk p n (∑ i ∈ Finset.range n, p.val ^ i • b i)
      = eval n x := by
  refine exists_of_approximations _ (fun n => ?_)
  simp [Finset.sum_range_succ, ModPow.nsmul_eq_zero]

theorem eval_eq_zero {x : PadicCompletion p A} {n : ℕ} :
    eval n x = 0 ↔ ∃ y, p.val ^ n • y = x := by
  constructor
  · intro hx
    obtain ⟨b,hb⟩ := exists_digits hx
    obtain ⟨y,hy⟩ := exists_of_digits p b
    refine ⟨y, ext (fun k => ?_)⟩
    rw [map_nsmul, ← hy, ← map_nsmul, ← desc_eval (show k ≤ n+k by omega) x,
      ← hb, ModPow.desc_mk, Finset.smul_sum]
    simp only [pow_add, mul_smul]
  · rintro ⟨y,rfl⟩
    rw [map_nsmul, ModPow.nsmul_eq_zero]

variable (p)

theorem map_surjective (f : A →+ B) (hf : Surjective f) : Surjective (map p f) := by
  intro y
  obtain ⟨b,hb⟩ := exists_digits (show eval 0 y = 0 from
    by simpa using ModPow.nsmul_eq_zero (eval 0 y))
  simp only [zero_add] at hb
  choose a ha using fun n => hf (b n)
  obtain ⟨x,hx⟩ := exists_of_digits p a
  refine ⟨x, ext fun n => ?_⟩
  have hb' := hb n
  rw [zero_add] at hb'
  simp [eval_map, ← hx, ← hb', ha]

/-- Completion doesn't change reduction modulo prime powers. -/
def modPowEquiv (n : ℕ) :
    ModPow p n (PadicCompletion p A) ≃ₗ[ℤ_[p]] ModPow p n A where
  __ := ModPow.liftₗ p n (eval n).toAddMonoidHom (fun _ => ModPow.nsmul_eq_zero _)
  invFun := ModPow.map p n (of p)
  right_inv x := by induction x; simp
  left_inv x := by
    induction x with | _ x =>
    simp
    obtain ⟨a,ha⟩ := ModPow.mk_surjective p n (eval n x)
    rw [← ha, ModPow.map_mk, ModPow.mk_eq_mk, ← eval_eq_zero]
    simp [ha]

@[simp] theorem modPowEquiv_mk (n : ℕ) (x : PadicCompletion p A) :
    modPowEquiv p n (ModPow.mk p n x) = eval n x := by
  exact ModPow.liftₗ_mk p n _ _ x

theorem modPowEquiv_symm (n : ℕ) (x : ModPow p n A) :
    (modPowEquiv p n).symm x = ModPow.map p n (of p) x := rfl

instance [∀ n, Finite (ModPow p n A)] : CompactSpace (PadicCompletion p A) := by
  change CompactSpace {x : ∀ n, ModPow p n A //
    ∀ m n : ℕ, ∀ h : m ≤ n, ModPow.desc h (x n) = x m}
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {x : ∀ n, ModPow p n A |
    ∀ m n : ℕ, ∀ h : m ≤ n, ModPow.desc h (x n) = x m}
  simp only [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

end PadicCompletion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
