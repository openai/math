module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Finite.Sigma

/-!
# Lengths for finite positive-primitive operations

The pair spike argument transports solution-subobject lengths from an abelian-category
model to a concrete point model. This file is the interface for the common operations:
ordinary sets of tuples, with an admissibility predicate and a cost. Admissible sets
need only be additive subgroups, not stable under arbitrary scalars. Matrices are
presented as natural operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

/-- A natural operation on tuples of module elements. -/
structure Pen (K : Type) [CommRing K] (I J : Type) where
  write {X : Type} [AddCommGroup X] [Module K X] : (I → X) → (J → X)
  natural {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (f : X →ₗ[K] Y) (x : I → X) (j : J) : write (fun i => f (x i)) j = f (write x j)

variable {K : Type} [CommRing K] {I J L : Type}
variable {X : Type} [AddCommGroup X] [Module K X]

namespace Pen

def coeff (p : Pen K I J) (j : J) (i : I) : K := by
  classical
  exact p.write (fun i => Pi.single i (1 : K)) j i

lemma write_sum [Fintype I] (p : Pen K I J) (x : I → X) (j : J) :
    p.write x j = ∑ i, p.coeff j i • x i := by
  classical
  let f : (I → K) →ₗ[K] X :=
    { toFun := fun c => ∑ i, c i • x i
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [mul_smul, Finset.smul_sum] }
  have h : (fun i => f (Pi.single i (1 : K))) = x := by
    funext i; simp [f, Pi.single_apply]
  have g := p.natural f (fun i => Pi.single i (1 : K)) j
  rw [h] at g
  exact g

@[simp] lemma write_zero [Finite I] (p : Pen K I J) :
    p.write (0 : I → X) = 0 := by
  let := Fintype.ofFinite I
  funext j; simp [write_sum]

@[simp] lemma write_add [Finite I] (p : Pen K I J) (x y : I → X) :
    p.write (x + y) = p.write x + p.write y := by
  let := Fintype.ofFinite I
  funext j; simp [write_sum, Finset.sum_add_distrib]

def matrix [Fintype I] (a : J → I → K) : Pen K I J where
  write x j := ∑ i, a j i • x i
  natural := by intros; simp

variable (K) in
def select (u : J → I) : Pen K I J where
  write x j := x (u j)
  natural := by intros; rfl

def seq (p : Pen K I J) (q : Pen K J L) : Pen K I L where
  write x := q.write (p.write x)
  natural f x j := by rw [← q.natural, funext (p.natural f x)]

def sub (p q : Pen K I J) : Pen K I J where
  write x := p.write x - q.write x
  natural f x j := by simp [natural]

def kernel (p : Pen K I J) (s : Set (I → X)) : Set (I → X) :=
  {x ∈ s | p.write x = 0}

end Pen

/-- Packed family of tuples. -/
def bundleSet {A : Type} {T : A → Type}
    (s : (i : A) → Set (T i → X)) : Set ((Σ i, T i) → X) :=
  { x | ∀ i, (fun j => x ⟨i, j⟩) ∈ s i }

omit [AddCommGroup X] in
/-- Singleton tuples representing scalar subsets. -/
def solo (s : Set X) : Set (Unit → X) :=
  { x | x () ∈ s }

/-- A finite length structure. Only sets of tuples in the distinguished class will be
compared by rank. -/
structure Carpet (K X : Type) [CommRing K] [AddCommGroup X] [Module K X] where
  Good {I : Type} [Finite I] (s : Set (I → X)) : Prop
  rank {I : Type} [Finite I] (s : Set (I → X)) : ℝ
  zero_mem {I : Type} [Finite I] {s : Set (I → X)} : Good s → 0 ∈ s
  sub_mem {I : Type} [Finite I] {s : Set (I → X)} : Good s → ∀ {x y}, x ∈ s → y ∈ s → x-y ∈ s
  strict {I : Type} [Finite I] {s t : Set (I → X)} :
    Good s → Good t → s ⊂ t → rank s < rank t
  good_zero {I : Type} [Finite I] : Good ({0} : Set (I → X))
  bundle {A : Type} [Finite A] {T : A → Type} [∀ i, Finite (T i)] {s : (i : A) → Set (T i → X)} :
    (∀ i, Good (s i)) → Good (bundleSet s)
  bundle_rank {A : Type} [Fintype A] {T : A → Type} [∀ i, Finite (T i)]
      {s : (i : A) → Set (T i → X)} :
    (∀ i, Good (s i)) → rank (bundleSet s) = ∑ i, rank (s i)
  exact_write {I J : Type} [Finite I] [Finite J] {s : Set (I → X)} (p : Pen K I J) :
    Good s → Good (p.write '' s) ∧ Good (p.kernel s) ∧
      rank (p.write '' s) + rank (p.kernel s) = rank s

variable [Finite I] [Finite J] [Finite L]

namespace Carpet

variable {c : Carpet K X} {s t : Set (I → X)}

theorem Good.mono (hs : c.Good s) (ht : c.Good t) (h : s ⊆ t) :
    c.rank s ≤ c.rank t := by
  rcases h.eq_or_ssubset with h|h
  · exact le_of_eq (congrArg _ h)
  exact (c.strict hs ht h).le

theorem Good.zero_mem (hs : c.Good s) : 0 ∈ s := c.zero_mem hs

theorem Good.sub_mem (hs : c.Good s) {x y} (hx : x ∈ s) (hy : y ∈ s) : x-y ∈ s :=
  c.sub_mem hs hx hy

theorem Good.add_mem (hs : c.Good s) {x y} (hx : x ∈ s) (hy : y ∈ s) : x+y ∈ s := by
  simpa using hs.sub_mem hx (hs.sub_mem hs.zero_mem hy)

theorem Good.image (hs : c.Good s) (p : Pen K I J) : c.Good (p.write '' s) :=
  (c.exact_write p hs).1

theorem Good.kernel (hs : c.Good s) (p : Pen K I J) : c.Good (p.kernel s) :=
  (c.exact_write p hs).2.1

theorem Good.rank_exact (hs : c.Good s) (p : Pen K I J) :
    c.rank (p.write '' s) + c.rank (p.kernel s) = c.rank s :=
  (c.exact_write p hs).2.2

@[simp] theorem rank_zero (c : Carpet K X) : c.rank ({0} : Set (I → X)) = 0 := by
  let p := Pen.select K (@id I)
  have h₁ : p.write '' ({0} : Set (I → X)) = {0} := by simp
  have h₂ : p.kernel ({0} : Set (I → X)) = {0} := by
    ext; simp [Pen.kernel]; rintro rfl; exact p.write_zero
  have h := c.good_zero.rank_exact p
  rwa [h₁, h₂, add_eq_left] at h

theorem Good.rank_nonneg (hs : c.Good s) : 0 ≤ c.rank s := by
  simpa using c.good_zero.mono hs (Set.singleton_subset_iff.mpr hs.zero_mem)

theorem Good.eq_of_rank (hs : c.Good s) (ht : c.Good t) (h : s ⊆ t)
    (hr : c.rank t ≤ c.rank s) : s = t := by
  rcases h.eq_or_ssubset with h|h
  · exact h
  exact (hr.not_gt (c.strict hs ht h)).elim

theorem Good.rank_image_apply (hs : c.Good s) (p : Pen K I J)
    (hp : ∀ x ∈ s, p.write x = 0 → x = 0) :
    c.rank (p.write '' s) = c.rank s := by
  have hk : p.kernel s = {0} := by
    ext x
    simp only [Pen.kernel, Set.mem_ofPred, Set.mem_singleton_iff]
    grind [Pen.write_zero, Good.zero_mem]
  simpa [hk] using hs.rank_exact p

theorem Good.rank_image (hs : c.Good s) (p : Pen K I J) (hp : Set.InjOn p.write s) :
    c.rank (p.write '' s) = c.rank s :=
  hs.rank_image_apply p (fun _ hx h => hp hx hs.zero_mem (by simpa using h))

theorem Good.delta_image (hs : c.Good s) (ht : c.Good t) (h : s ⊆ t) (p : Pen K I J) :
    c.rank (p.write '' t) - c.rank (p.write '' s) ≤ c.rank t - c.rank s := by
  rw [← hs.rank_exact p, ← ht.rank_exact p, add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr ((hs.kernel p).mono (ht.kernel p)
    fun _ hx => ⟨h hx.1, hx.2⟩))

theorem Good.delta_kernel (hs : c.Good s) (ht : c.Good t) (h : s ⊆ t) (p : Pen K I J) :
    c.rank (p.kernel t) - c.rank (p.kernel s) ≤ c.rank t - c.rank s := by
  rw [← hs.rank_exact p, ← ht.rank_exact p, add_sub_add_comm]
  exact le_add_of_nonneg_left (sub_nonneg.mpr ((hs.image p).mono (ht.image p)
    (Set.image_mono h)))

end Carpet

abbrev duoTy (I : Type) := Σ _ : Bool, I

def duo (s t : Set (I → X)) : Set (duoTy I → X) :=
  bundleSet (fun b => bif b then t else s)

variable (K I) in
def duoL : Pen K (duoTy I) I := Pen.select K (fun i => ⟨false, i⟩)

variable (K I) in
def duoR : Pen K (duoTy I) I := Pen.select K (fun i => ⟨true, i⟩)

omit [Finite I] in
lemma duo_iff (s t : Set (I → X)) (x : duoTy I → X) :
    x ∈ duo s t ↔ (duoL K I).write x ∈ s ∧ (duoR K I).write x ∈ t := by
  refine ⟨fun h => ⟨h false, h true⟩, fun h b => ?_⟩
  cases b; exact h.1; exact h.2

omit [Finite I] in
lemma duo_inter (s t : Set (I → X)) :
    (duoL K I).write '' (((duoL K I).sub (duoR K I)).kernel (duo s t)) = s ∩ t := by
  ext x
  constructor
  · rintro ⟨y, ⟨hd, he⟩, rfl⟩
    have hd' := (duo_iff (K := K) _ _ _).mp hd
    have h : _ = _ := sub_eq_zero.mp he
    exact ⟨hd'.1, h.symm ▸ hd'.2⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => x i.2, ⟨(duo_iff (K := K) _ _ _).mpr ⟨h₁, h₂⟩, sub_self _⟩, rfl⟩

open scoped Pointwise

omit [Finite I] in
lemma duo_sub (s t : Set (I → X)) :
    ((duoL K I).sub (duoR K I)).write '' (duo s t) = s - t := by
  ext x
  constructor
  · rintro ⟨y, hd, rfl⟩
    have hd' := (duo_iff (K := K) _ _ _).mp hd
    exact ⟨_, hd'.1, _, hd'.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨fun i => bif i.1 then b i.2 else a i.2, (duo_iff (K := K) _ _ _).mpr ⟨ha, hb⟩, rfl⟩

namespace Carpet

variable {c : Carpet K X} {s t : Set (I → X)}

lemma Good.duo_good (hs : c.Good s) (ht : c.Good t) : c.Good (duo s t) := by
  apply c.bundle
  intro b; cases b; exact hs; exact ht

lemma Good.inter (hs : c.Good s) (ht : c.Good t) : c.Good (s ∩ t) := by
  rw [← duo_inter (K := K)]
  exact ((hs.duo_good ht).kernel _).image _

lemma Good.neg_mem (hs : c.Good s) {x} (hx : x ∈ s) : -x ∈ s := by
  simpa using hs.sub_mem hs.zero_mem hx

lemma Good.sub_add (ht : c.Good t) : s - t = s + t := by
  have : -t = t := Set.ext fun x => ⟨fun h => by simpa using ht.neg_mem h, fun h => ht.neg_mem h⟩
  rw [sub_eq_add_neg, this]

lemma Good.add (hs : c.Good s) (ht : c.Good t) : c.Good (s+t) := by
  rw [← ht.sub_add, ← duo_sub (K := K)]
  exact (hs.duo_good ht).image _

lemma Good.rank_modular (hs : c.Good s) (ht : c.Good t) :
    c.rank (s+t) + c.rank (s ∩ t) = c.rank s + c.rank t := by
  rw [← ht.sub_add, ← duo_sub (K := K), ← duo_inter (K := K)]
  have hd := hs.duo_good ht
  rw [(hd.kernel _).rank_image_apply _ ?_, hd.rank_exact, duo, c.bundle_rank ?_]
  · simp [add_comm]
  · intro b; cases b; exact hs; exact ht
  · rintro x ⟨_, h⟩ hL
    have hR : (duoR K I).write x = 0 := (sub_eq_zero.mp h).symm.trans hL
    funext ⟨b, i⟩
    cases b
    · exact congrFun hL i
    · exact congrFun hR i

end Carpet

omit [AddCommGroup X] in
lemma solo_le {s t : Set X} : solo s ⊆ solo t ↔ s ⊆ t :=
  ⟨fun h x hx => @h (fun _ => x) hx, fun h _ hx => h hx⟩

lemma solo_bot : solo ({0} : Set X) = {0} := by
  ext
  simp [solo, funext_iff]
  exact ⟨fun h _ => h, fun h => h ()⟩

lemma solo_add (s t : Set X) : solo (s+t) = solo s + solo t := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => h⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a (), ha, b (), hb, rfl⟩

namespace Carpet

abbrev Nice (c : Carpet K X) (s : AddSubgroup X) := c.Good (solo (s : Set X))

abbrev size (c : Carpet K X) (s : AddSubgroup X) := c.rank (solo (s : Set X))

variable {c : Carpet K X} {a b : AddSubgroup X}

lemma Nice.inf (ha : c.Nice a) (hb : c.Nice b) : c.Nice (a ⊓ b) :=
  Good.inter ha hb

lemma Nice.mono (ha : c.Nice a) (hb : c.Nice b) (h : a ≤ b) : c.size a ≤ c.size b :=
  Good.mono ha hb (solo_le.2 h)

lemma solo_sup (a b : AddSubgroup X) :
    solo ((a ⊔ b : AddSubgroup X) : Set X) = solo (a : Set X) + solo (b : Set X) := by
  rw [← solo_add]
  exact congrArg solo (Set.ext fun _ => AddSubgroup.mem_sup)

lemma Nice.sup (ha : c.Nice a) (hb : c.Nice b) : c.Nice (a ⊔ b) := by
  rw [Nice, solo_sup]
  exact Good.add ha hb

lemma Nice.eq (ha : c.Nice a) (hb : c.Nice b) (h : a ≤ b) (h' : c.size b ≤ c.size a) : a = b :=
  le_antisymm h (solo_le.1 (Good.eq_of_rank ha hb (solo_le.2 h) h').symm.subset)

lemma Nice.nonneg (ha : c.Nice a) : 0 ≤ c.size a := Good.rank_nonneg ha

lemma Nice.modular (ha : c.Nice a) (hb : c.Nice b) :
    c.size (a ⊔ b) + c.size (a ⊓ b) = c.size a + c.size b := by
  rw [size, solo_sup]
  exact Good.rank_modular ha hb

lemma nice_bot (c : Carpet K X) : c.Nice ⊥ := by
  rw [Nice, AddSubgroup.coe_bot, solo_bot]
  exact c.good_zero

@[simp] lemma size_bot (c : Carpet K X) : c.size ⊥ = 0 := by
  rw [size, AddSubgroup.coe_bot, solo_bot, rank_zero]

lemma Nice.sup_le (ha : c.Nice a) (hb : c.Nice b) :
    c.size (a ⊔ b) ≤ c.size a + c.size b := by
  rw [← ha.modular hb]
  exact le_add_of_nonneg_right (ha.inf hb).nonneg

end Carpet
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
