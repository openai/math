module

public import OAI.NumberTheory.BSD.AG.Coh.BC
public import OAI.NumberTheory.BSD.AG.Coh.Split
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Cohomology and base change from positive coresolutions

Algebra for the cohomology-and-base-change theorem over an arbitrary
ring. We are given cohomology modules Hⁿ, together with their analogues
at test algebras including all quotients by maximal ideals. The key
input is the ability to dimension-shift taking a coresolution by
positive objects. Then:

* If Hⁿ vanishes on closed fibers, it vanishes everywhere at tests.
* If Hⁿ⁺¹ vanishes on closed fibers, Hⁿ is finite and commutes with
  base change.
* If in addition Hⁿ⁻¹ vanishes on closed fibers (or n = 0), Hⁿ is
  projective.

Test algebras are indexed with possible repetitions to allow auxiliary
data such as the choice of fiber product space.

## Proof outline

Putting together the low-degree exact sequences and dimension shifts
gives a `Resolution`. In it we have, in families over the tests,
cochain modules Pⁱ (commuting with base change and finite projective),
cycle modules Xⁱ and exact sequences
`0 → Xⁱ → Pⁱ → Xⁱ⁺¹ → Hⁱ⁺¹ → 0`.
Here X⁰ = H⁰. We pad at i = -1 with zero modules. Vanishing of Hⁿ on
closed fibers gives exactness there at Pⁿ. The splitting criterion
then gives a contracting homotopy at Pⁿ over the base ring.

* This persists on base change, giving vanishing at all tests.
* It splits out Xⁿ⁻¹ as a direct summand of Pⁿ⁻¹; moreover computing
  Xⁿ⁻¹ as a kernel commutes with base change. By right exactness so
  does Hⁿ⁻¹ (when n > 0).
* And it splits Hⁿ⁺¹ off Xⁿ⁺¹, giving projectivity of Hⁿ⁺¹ whenever
  Hⁿ⁺² also vanishes on closed fibers.

Finally we get finiteness at field tests in all degrees, and local
constancy of truncated Euler characteristic when the degree after
truncation vanishes on closed fibers (alternating sum and local
constancy of rank).

Entry points: construct shifts (`Shift`) then apply
`Shift.resolution` and `Resolution` lemmas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.CoreSolution
open Function Splitting

universe u

structure Setup (A : Type) [CommRing A] where
  Test {B : Type} [CommRing B] : (A →+* B) → Type u
  root : Test (RingHom.id A)

variable {A : Type} [CommRing A]

structure Family (S : Setup A) where
  obj {B : Type} [CommRing B] {σ : A →+* B} : S.Test σ → Type 1
  [add : ∀ {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ), AddCommGroup (obj t)]
  [inst : ∀ {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ), Module B (obj t)]
  ext {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : obj S.root →ₛₗ[σ] obj t

attribute [instance] Family.add Family.inst

variable {S : Setup A}

structure Stable (X : Family S) : Prop where
  bc {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : BC (X.ext t)
  finite : Module.Finite A (X.obj S.root)
  proj : Module.Projective A (X.obj S.root)

/-- Vanishing at all closed fibers. -/
def FiberZero (X : Family S) : Prop :=
  ∀ I : Ideal A, I.IsMaximal →
    ∃ t : S.Test (algebraMap A (A ⧸ I)), Subsingleton (X.obj t)

structure Arrow (X Y : Family S) where
  app {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : X.obj t →ₗ[B] Y.obj t
  comm {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) (x) :
    Y.ext t (app S.root x) = app t (X.ext t x)

def Arrow.comp {X Y Z : Family S} (g : Arrow Y Z) (f : Arrow X Y) : Arrow X Z where
  app t := (g.app t).comp (f.app t)
  comm t x := by rw [LinearMap.comp_apply, g.comm, f.comm]; rfl

def Arrow.id (X : Family S) : Arrow X X where
  app _ := LinearMap.id
  comm _ _ := rfl

def Arrow.zero (X Y : Family S) : Arrow X Y where
  app _ := 0
  comm _ _ := map_zero _

/-- One step in the positive coresolution:
`0 → X → P → Y → L → 0`, where X and Y are the cycles at consecutive
slots, P the cochains at the first slot, L cohomology at the second. -/
structure Step (X Y L : Family S) where
  P : Family S
  stable : Stable P
  i : Arrow X P
  p : Arrow P Y
  q : Arrow Y L
  inj {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : Injective (i.app t)
  exact₁ {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : Exact (i.app t) (p.app t)
  exact₂ {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : Exact (p.app t) (q.app t)
  surj {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : Surjective (q.app t)

namespace Step

@[implicit_reducible]
def zero (S : Setup A) : Family S where
  obj _ := PUnit
  ext _ := 0

instance {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : Subsingleton ((zero S).obj t) :=
  ⟨fun _ _ ↦ rfl⟩

def start (X : Family S) : Step (zero S) X X where
  P := zero S
  stable := {
    bc _ := BC.of_subsingleton inferInstance inferInstance
    finite := by exact Module.Finite.of_surjective (0 : A →ₗ[A] _) (fun _ ↦ ⟨0,rfl⟩)
    proj := inferInstance
  }
  i := .id _
  p := .zero _ _
  q := .id _
  inj _ := injective_id
  exact₁ _ x := iff_of_true rfl ⟨x,rfl⟩
  exact₂ _ _ := ⟨fun h ↦ ⟨0,h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  surj _ := surjective_id

variable {X Y Z W L M N : Family S}
  (a : Step X Y L) (b : Step Y Z M) (c : Step Z W N)
  {B : Type} [CommRing B] {σ : A →+* B}

def d : Arrow a.P b.P := b.i.comp a.p

theorem exact_d (t : S.Test σ) : Exact (a.i.app t) ((a.d b).app t) :=
  (b.inj t).comp_exact_iff_exact.mpr (a.exact₁ t)

theorem dd (t : S.Test σ) :
    ((b.d c).app t).comp ((a.d b).app t) = 0 :=
  LinearMap.ext fun _ ↦ (b.exact_d c t).apply_apply_eq_zero _

theorem exact_iff (t : S.Test σ) :
    Exact ((a.d b).app t) ((b.d c).app t) ↔ Subsingleton (L.obj t) := by
  constructor
  · intro h
    suffices ∀ l : L.obj t, l = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
    intro l
    obtain ⟨y,rfl⟩ := a.surj t l
    obtain ⟨x,hx⟩ := (h _).mp ((b.exact_d c t).apply_apply_eq_zero y)
    exact (a.exact₂ t y).mpr ⟨x, b.inj t hx⟩
  · intro h z
    rw [b.exact_d c t z]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := (a.exact₂ t y).mp (h.elim _ _)
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a.p.app t x,rfl⟩

theorem criterion [Algebra A B] (t : S.Test (algebraMap A B)) :
    Exact (((a.d b).app S.root).baseChange B) (((b.d c).app S.root).baseChange B) ↔
      Subsingleton (L.obj t) :=
  (BC.exact_iff_baseChange _ _ _ _ (a.stable.bc t) (b.stable.bc t) (c.stable.bc t)
    ((a.d b).comm t) ((b.d c).comm t)).symm.trans (a.exact_iff b c t)

theorem contracts (h : FiberZero L) :
    Contracts ((a.d b).app S.root) ((b.d c).app S.root) := by
  have := b.stable.finite
  have := b.stable.proj
  have := c.stable.proj
  apply of_fibers (a.dd b c _)
  intro I hI
  obtain ⟨t,ht⟩ := h I hI
  exact (a.criterion b c t).mpr ht

include a b c in
theorem van (h : FiberZero L) (t : S.Test σ) : Subsingleton (L.obj t) := by
  let := σ.toAlgebra
  apply (a.criterion b c t).mp
  apply ((a.contracts b c h).baseChange B).exact
  rw [← LinearMap.baseChange_comp, a.dd, LinearMap.baseChange_zero]

include a b c in
theorem kernel (h : FiberZero L) : Stable X := by
  obtain ⟨⟨r,hr⟩,hc⟩ := (a.contracts b c h).before (a.dd b c _)
    (a.inj _) (a.exact_d b _)
  have := a.stable.finite
  have := a.stable.proj
  refine ⟨?_,.of_surjective r (fun x ↦ ⟨_,LinearMap.congr_fun hr x⟩),
    .of_split _ _ hr⟩
  intro R _ σ t
  let := σ.toAlgebra
  refine BC.ker _ _ _ _ (a.stable.bc t) (b.stable.bc t)
    (a.i.comm t) ((a.d b).comm t) ?_ ?_ (a.exact_d b t) (a.inj t)
  · apply (hc.baseChange R).exact
    rw [← LinearMap.baseChange_comp, (a.exact_d b _).linearMap_comp_eq_zero,
      LinearMap.baseChange_zero]
  · have hr' : (r.baseChange R).comp ((a.i.app S.root).baseChange R) = .id := by
      rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
    exact LeftInverse.injective (show LeftInverse (r.baseChange R) _ from LinearMap.congr_fun hr')

include a in
theorem finite (h : Stable Y) : Module.Finite A (L.obj S.root) :=
  have := h.finite
  .of_surjective _ (a.surj _)

include a in
theorem bc (h : Stable Y) (t : S.Test σ) : BC (L.ext t) :=
  BC.coker _ _ _ _ (a.stable.bc t) (h.bc t) (a.p.comm t) (a.q.comm t)
    (a.exact₂ _) (a.surj _) (a.exact₂ _) (a.surj _)

include a b c in
theorem proj (h : FiberZero L) (hz : Stable Z) : Module.Projective A (M.obj S.root) := by
  have h' : Contracts ((a.d b).app S.root) (b.p.app S.root) := by
    obtain ⟨u,v,e⟩ := a.contracts b c h
    exact ⟨u,v.comp (c.i.app _),e⟩
  obtain ⟨⟨s,hs⟩,-⟩ := h'.after (LinearMap.ext fun _ ↦ (b.exact₁ _).apply_apply_eq_zero _)
    (b.surj _) (b.exact₂ _)
  have := hz.proj
  exact .of_split _ _ hs

end Step

/-- A coresolution by stable terms computing H in the whole family. -/
structure Resolution (H : ℕ → Family S) where
  X : ℕ → Family S
  eq_start : X 0 = H 0
  step : ∀ n, Step (X n) (X (n+1)) (H (n+1))

namespace Resolution

variable {H : ℕ → Family S} (r : Resolution H)

def slot : ℕ → Family S
  | 0 => Step.zero S
  | n+1 => r.X n

def part : ∀ n, Step (r.slot n) (r.slot (n+1)) (H n)
  | 0 => by
      change Step (Step.zero S) (r.X 0) (H 0)
      rw [r.eq_start]
      exact Step.start _
  | n+1 => r.step n

include r

variable {n : ℕ} {B : Type} [CommRing B] {σ : A →+* B}

theorem van (h : FiberZero (H n)) (t : S.Test σ) : Subsingleton ((H n).obj t) :=
  (r.part n).van (r.part _) (r.part _) h t

theorem kernel (h : FiberZero (H n)) : Stable (r.slot n) :=
  (r.part n).kernel (r.part _) (r.part _) h

theorem finite (h : FiberZero (H (n+1))) : Module.Finite A ((H n).obj S.root) :=
  (r.part n).finite (r.kernel h)

theorem bc (h : FiberZero (H (n+1))) (t : S.Test σ) : BC ((H n).ext t) :=
  (r.part n).bc (r.kernel h) t

theorem proj_zero (h : FiberZero (H 1)) : Module.Projective A ((H 0).obj S.root) := by
  rw [← r.eq_start]
  exact (r.kernel h).proj

theorem proj_succ (h : FiberZero (H n)) (h' : FiberZero (H (n+2))) :
    Module.Projective A ((H (n+1)).obj S.root) :=
  (r.part n).proj (r.part _) (r.part _) h (r.kernel h')

end Resolution

/-! ### Constructing a resolution by dimension shifting -/

structure Iso (X Y : Family S) extends Arrow X Y where
  bij {B : Type} [CommRing B] {σ : A →+* B} (t : S.Test σ) : Bijective (app t)

def Iso.id (X : Family S) : Iso X X :=
  ⟨.id _,fun _ ↦ bijective_id⟩

def Iso.comp {X Y Z : Family S} (g : Iso Y Z) (f : Iso X Y) : Iso X Z :=
  ⟨g.toArrow.comp f.toArrow, fun t ↦ (g.bij t).comp (f.bij t)⟩

def Step.post {X Y L M : Family S} (a : Step X Y L) (e : Iso L M) : Step X Y M where
  P := a.P
  stable := a.stable
  i := a.i
  p := a.p
  q := e.toArrow.comp a.q
  inj := a.inj
  exact₁ := a.exact₁
  exact₂ t := (e.bij t).1.comp_exact_iff_exact.mpr (a.exact₂ t)
  surj t := (e.bij t).2.comp (a.surj t)

/-- Step input from a coresolution: the family of positive terms
together with low-degree fragment of LES, and higher shifts. -/
structure Shift (H K : ℕ → Family S) where
  step : Step (H 0) (K 0) (H 1)
  shift (m : ℕ) : Iso (K (m+1)) (H (m+2))

namespace Shift
variable {I : Type*} (H : I → ℕ → Family S) (s : I → I)

def iter (i : I) : ℕ → I
  | 0 => i
  | n+1 => s (iter i n)

def down (a : ∀ i, Shift (H i) (H (s i))) (i : I) :
    ∀ n m, Iso (H (iter s i n) (m+1)) (H i (n+m+1))
  | 0,m => by rw [Nat.zero_add]; exact .id _
  | n+1,m => by
      rw [Nat.succ_add, ← Nat.add_succ]
      exact (down a i n (m+1)).comp ((a (iter s i n)).shift m)

/-- Any system admitting repeated shifts gives a coresolution. -/
def resolution (a : ∀ i, Shift (H i) (H (s i))) (i : I) : Resolution (H i) where
  X n := H (iter s i n) 0
  eq_start := rfl
  step n := (a (iter s i n)).step.post (down H s a i n 0)

end Shift

/-! ### Euler characteristic -/

open Module
variable {K : Type} [Field K] {σ : A →+* K}

private theorem Step.dim {X Y L : Family S} (a : Step X Y L) (t : S.Test σ)
    (h : Module.Finite K (Y.obj t)) :
    (finrank K (L.obj t) : ℤ) =
      finrank K (X.obj t) + (finrank K (Y.obj t) : ℤ) - finrank K (a.P.obj t) := by
  have := (a.stable.bc t).finite a.stable.finite
  rw [← (a.p.app t).finrank_range_add_finrank_ker,
    ← (a.q.app t).finrank_range_add_finrank_ker,
    (a.exact₁ t).linearMap_ker_eq, (a.exact₂ t).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (a.inj t),
    LinearMap.range_eq_top.mpr (a.surj t), finrank_top]
  omega

private theorem Stable.lc {X : Family S} (h : Stable X) :
    IsLocallyConstant (rankAtStalk (R := A) (X.obj S.root)) :=
  have := h.finite
  have := h.proj
  have := Module.finitePresentation_of_projective A (X.obj S.root)
  Module.isLocallyConstant_rankAtStalk

private theorem Stable.eval {X : Family S} (h : Stable X)
    (t : S.Test σ) (p : PrimeSpectrum K) :
    rankAtStalk (X.obj S.root) (p.comap σ) = finrank K (X.obj t) := by
  let := σ.toAlgebra
  have := h.finite
  have := h.proj
  change rankAtStalk _ (p.comap (algebraMap A K)) = _
  rw [← rankAtStalk_baseChange, rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Nat.cast_id, (h.bc t).isoTensor.finrank_eq]

namespace Resolution
variable {H : ℕ → Family S} (r : Resolution H)

private theorem finite_slot (t : S.Test σ) (n) : Module.Finite K ((r.slot n).obj t) :=
  have := ((r.part n).stable.bc t).finite (r.part n).stable.finite
  Module.Finite.of_injective _ ((r.part n).inj t)

include r

theorem finite_field (t : S.Test σ) (n) : Module.Finite K ((H n).obj t) :=
  have := r.finite_slot t (n+1)
  .of_surjective _ ((r.part n).surj t)

private theorem correction (d : ℕ) :
    ∃ f : PrimeSpectrum A → ℤ, IsLocallyConstant f ∧
      ∀ {K : Type} [Field K] {σ : A →+* K} (t : S.Test σ) (p : PrimeSpectrum K),
        f (p.comap σ) =
          (∑ n ∈ Finset.range d, (-1 : ℤ)^n * finrank K ((H n).obj t)) +
          (-1)^d * finrank K ((r.slot d).obj t) := by
  induction d with
  | zero =>
    refine ⟨_,IsLocallyConstant.const 0,?_⟩
    intro K _ σ t p
    unfold slot
    rw [Module.finrank_zero_of_subsingleton]
    simp
  | succ d ih =>
    obtain ⟨f,hf,e⟩ := ih
    refine ⟨_,hf.sub ((r.part d).stable.lc.comp (fun n ↦ (-1 : ℤ)^d * n)),?_⟩
    intro K _ σ t p
    rw [Pi.sub_apply, e t, comp_apply, (r.part d).stable.eval t, Finset.sum_range_succ]
    rw [(r.part d).dim t (r.finite_slot t _), pow_succ]
    ring

/-- Partial Euler characteristic through degrees < d is locally constant
if H in degree d vanishes on closed fibers. -/
theorem euler (d : ℕ) (h : FiberZero (H d)) :
    ∃ f : PrimeSpectrum A → ℤ, IsLocallyConstant f ∧
      ∀ {K : Type} [Field K] {σ : A →+* K} (t : S.Test σ) (p : PrimeSpectrum K),
        f (p.comap σ) =
          ∑ n ∈ Finset.range d, (-1 : ℤ)^n * finrank K ((H n).obj t) := by
  obtain ⟨f,hf,e⟩ := r.correction d
  refine ⟨_,hf.sub ((r.kernel h).lc.comp (fun n ↦ (-1 : ℤ)^d * n)),?_⟩
  intro K _ σ t p
  rw [Pi.sub_apply, e t, comp_apply, (r.kernel h).eval t, add_sub_cancel_right]

end Resolution
end OAI.NumberTheory.BSD.AG.CoreSolution
