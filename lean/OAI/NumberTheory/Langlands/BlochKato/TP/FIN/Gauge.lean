module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
A `p`-adic gauge on an R-module (for the disk part of the FIN argument).
Uses integer-indexed balls but no topology.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function

structure Gauge (R : Type) [Ring R] (p : ℕ) (X : Type) [AddCommGroup X] [Module R X] where
  inv : Bijective (fun x : X => p • x)
  unit : Submodule R X
  cover (x : X) : ∃ n : ℕ, p^n • x ∈ unit

namespace Gauge

variable {R : Type} [Ring R] {p : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

variable (A : Gauge R p X) (B : Gauge R p Y) (C : Gauge R p Z) (i j : ℤ)

def smulP : X ≃ₗ[R] X :=
  LinearEquiv.ofBijective (p • LinearMap.id) A.inv

def scale : X ≃ₗ[R] X := A.smulP ^ i

lemma scale_add (x) : A.scale (i+j) x = A.scale i (A.scale j x) := by
  rw [scale, zpow_add]
  rfl

@[simp] lemma scale_zero (x) : A.scale 0 x = x := by
  rw [scale, zpow_zero]
  rfl

@[simp] lemma scale_one (x) : A.scale 1 x = p • x := by
  rw [scale, zpow_one]
  rfl

lemma scale_nat (n : ℕ) (x) : A.scale n x = p^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, scale_add, ih, scale_one, pow_succ', mul_smul]


@[simp] lemma scale_left (x) : A.scale (-i) (A.scale i x) = x := by
  rw [← scale_add, neg_add_cancel, scale_zero]

@[simp] lemma scale_right (x) : A.scale i (A.scale (-i) x) = x := by
  rw [← scale_add, add_neg_cancel, scale_zero]

lemma map_scale (f : X →ₗ[R] Y) (x) :
    f (A.scale i x) = B.scale i (f x) := by
  rcases i with n | n
  · change f (A.scale n x) = B.scale n (f x)
    rw [scale_nat, scale_nat, map_nsmul]
  · change f (A.scale (-↑(n+1)) x) = B.scale (-↑(n+1)) (f x)
    apply (B.scale (↑(n+1))).injective
    rw [scale_right, scale_nat, ← map_nsmul, ← scale_nat A, scale_right]

/-- Closed ball of gauge at least `i`. -/
def ball : Submodule R X := A.unit.comap (A.scale (-i)).toLinearMap

lemma mem_ball {x} : x ∈ A.ball i ↔ A.scale (-i) x ∈ A.unit := Iff.rfl

lemma ball_zero : A.ball 0 = A.unit := by
  ext; simp [mem_ball]

lemma ball_mono : Antitone A.ball := by
  intro i j h x hx
  rw [mem_ball] at hx ⊢
  rw [show -i = ↑((j-i).toNat) + (-j) by omega, scale_add, scale_nat]
  exact A.unit.toAddSubmonoid.nsmul_mem hx _


lemma scale_mem_ball_iff {x} : A.scale i x ∈ A.ball j ↔ x ∈ A.ball (j-i) := by
  rw [mem_ball, ← scale_add, mem_ball, show -j+i = -(j-i) by omega]

lemma scale_mem_unit_iff {x} : A.scale i x ∈ A.unit ↔ x ∈ A.ball (-i) := by
  rw [mem_ball, neg_neg]

lemma some_ball (x : X) : ∃ k, x ∈ A.ball k := by
  obtain ⟨n,h⟩ := A.cover x
  rw [← scale_nat A, scale_mem_unit_iff] at h
  exact ⟨_,h⟩

/-- Map increases gauge by at least `i`, specified at the unit ball. -/
def Gain (f : X →ₗ[R] Y) : Prop := ∀ ⦃x⦄, x ∈ A.unit → f x ∈ B.ball i

def Bound (f : X →ₗ[R] Y) : Prop := ∃ k, A.Gain B k f

def IsoBall (f : X →ₗ[R] Y) : Prop := ∀ x, f x ∈ B.unit ↔ x ∈ A.unit

def Sep : Prop := ∀ x, (∀ k, x ∈ A.ball k) → x = 0

lemma iso_id : A.IsoBall A .id := fun _ => Iff.rfl

variable {A B C i j} {f g : X →ₗ[R] Y}

lemma IsoBall.ball (h : A.IsoBall B f) (x) : f x ∈ B.ball i ↔ x ∈ A.ball i := by
  rw [mem_ball, ← map_scale A, h, mem_ball]

lemma IsoBall.gain (h : A.IsoBall B f) : A.Gain B 0 f := by
  intro x hx
  rwa [ball_zero, h]


lemma Gain.mono (h : A.Gain B i f) (h' : j ≤ i) : A.Gain B j f :=
  fun _ hx => B.ball_mono h' (h hx)

lemma Gain.bound (h : A.Gain B i f) : A.Bound B f := ⟨_,h⟩

lemma Gain.ball (h : A.Gain B i f) {x} (hx : x ∈ A.ball j) : f x ∈ B.ball (i+j) := by
  have hy := h ((A.mem_ball _).mp hx)
  rwa [map_scale A B, scale_mem_ball_iff, sub_neg_eq_add] at hy

lemma Gain.comp {g : Y →ₗ[R] Z} (k : B.Gain C j g) (h : A.Gain B i f) :
    A.Gain C (j+i) (g ∘ₗ f) :=
  fun _ hx => k.ball (h hx)

lemma Gain.add (h : A.Gain B i f) (k : A.Gain B i g) : A.Gain B i (f+g) :=
  fun _ hx => (B.ball i).add_mem (h hx) (k hx)

lemma Gain.sub (h : A.Gain B i f) (k : A.Gain B i g) : A.Gain B i (f-g) :=
  fun _ hx => (B.ball i).sub_mem (h hx) (k hx)

lemma Bound.comp {g : Y →ₗ[R] Z} (k : B.Bound C g) (h : A.Bound B f) :
    A.Bound C (g ∘ₗ f) := by
  obtain ⟨_, k⟩ := k
  obtain ⟨_, h⟩ := h
  exact (k.comp h).bound


open Filter

/-- Sequence convergence for the gauge, just means the errors eventually have
arbitrarily high gauge. -/
def To (A : Gauge R p X) (u : ℕ → X) (x : X) : Prop :=
  ∀ k, ∀ᶠ n in atTop, u n - x ∈ A.ball k

def Cauchy (A : Gauge R p X) (u : ℕ → X) : Prop :=
  ∀ k, ∀ᶠ n in atTop, u (n+1) - u n ∈ A.ball k

def Complete (A : Gauge R p X) : Prop :=
  ∀ u, A.Cauchy u → ∃ x, A.To u x

variable {u v : ℕ → X} {x y : X}

lemma to_const (A : Gauge R p X) (x) : A.To (fun _ => x) x :=
  fun _ => .of_forall fun _ => by rw [sub_self]; exact Submodule.zero_mem _

lemma To.map (h : A.To u x) (hf : A.Bound B f) : B.To (f ∘ u) (f x) := by
  obtain ⟨j,hf⟩ := hf
  intro k
  refine (h (k-j)).mono fun n hn => ?_
  rw [comp_apply, ← map_sub]
  exact B.ball_mono (by omega) (hf.ball hn)

lemma To.add (h : A.To u x) (g : A.To v y) : A.To (fun n => u n + v n) (x+y) := by
  intro k
  refine ((h k).and (g k)).mono fun n ⟨hu,hv⟩ => ?_
  rw [add_sub_add_comm]
  exact (A.ball k).add_mem hu hv


lemma To.ball_iff (h : A.To u x) (k : ℤ) :
    (∀ᶠ n in atTop, u n ∈ A.ball k) ↔ x ∈ A.ball k := by
  constructor
  · intro hu
    obtain ⟨n, hun, hn⟩ := (hu.and (h k)).exists
    simpa using (A.ball k).sub_mem hun hn
  · intro hx
    refine (h k).mono fun n hn => ?_
    simpa using (A.ball k).add_mem hn hx

lemma To.succ (h : A.To u x) : A.To (fun n => u (n+1)) x := by
  intro k
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h k)
  exact (eventually_ge_atTop m).mono fun n hn => hm _ (by omega)

lemma To.cauchy (h : A.To u x) : A.Cauchy u := by
  intro k
  refine ((h.succ k).and (h k)).mono fun n ⟨h1,h2⟩ => ?_
  simpa using (A.ball k).sub_mem h1 h2

lemma To.unique (h : A.To u x) (g : A.To u y) (s : A.Sep) : x = y := by
  apply sub_eq_zero.mp
  apply s
  intro k
  obtain ⟨_,h,g⟩ := ((h k).and (g k)).exists
  simpa using (A.ball k).sub_mem g h

lemma chain_ball {N : ℕ} (h : ∀ n ≥ N, u (n+1) - u n ∈ A.ball i)
    (n : ℕ) (hn : n ≥ N) : u n - u N ∈ A.ball i := by
  induction n, hn using Nat.le_induction with
  | base => rw [sub_self]; exact Submodule.zero_mem _
  | succ n hn ih => simpa using (A.ball i).add_mem (h n hn) ih


lemma Cauchy.map (h : A.Cauchy u) (hf : A.Bound B f) : B.Cauchy (f ∘ u) := by
  obtain ⟨j,hf⟩ := hf
  intro k
  refine (h (k-j)).mono fun n hn => ?_
  rw [comp_apply, comp_apply, ← map_sub]
  exact B.ball_mono (by omega) (hf.ball hn)

/-- The image of an isometry from a complete module is closed in a separated one. -/
lemma IsoBall.mem_range_of_to (hf : A.IsoBall B f) (ha : A.Complete) (sb : B.Sep)
    (u : ℕ → X) (y) (h : B.To (f ∘ u) y) : ∃ x, f x = y := by
  obtain ⟨x,hx⟩ := ha u fun k =>
    (h.cauchy k).mono fun n hn => by rwa [← hf.ball, map_sub]
  exact ⟨_, (hx.map hf.gain.bound).unique h sb⟩

/-- Neumann: `id-g` bijective with no norm loss. -/
lemma neumann (sa : A.Sep) (ha : A.Complete) (g : X →ₗ[R] X) (hg : A.Gain A 1 g) :
    Bijective (⇑((LinearMap.id : X →ₗ[R] X) - g)) ∧ A.IsoBall A ((LinearMap.id : X →ₗ[R] X) - g) := by
  let f := (LinearMap.id : X →ₗ[R] X) - g
  have iso : A.IsoBall A f := by
    intro x
    constructor
    · intro hx
      obtain ⟨n,h⟩ := A.cover x
      rw [← scale_nat A, scale_mem_unit_iff] at h
      induction n with
      | zero => simpa [ball_zero] using h
      | succ n ih =>
        have g1 : g x ∈ A.ball (-n) := A.ball_mono (by omega) (hg.ball h)
        change x - g x ∈ A.unit at hx
        rw [← ball_zero] at hx
        apply ih
        simpa using (A.ball (-n)).add_mem (A.ball_mono (by omega) hx) g1
    · intro hx
      apply A.unit.sub_mem hx
      rw [← ball_zero]
      exact A.ball_mono (by decide) (hg hx)
  refine ⟨⟨?_, ?_⟩, iso⟩
  · change Injective f
    intro x y hxy
    apply sub_eq_zero.mp
    apply sa
    intro i
    rw [← iso.ball, map_sub, hxy, sub_self]
    exact Submodule.zero_mem _
  · intro y
    let u : ℕ → X := Nat.rec 0 (fun _ x => g x + y)
    obtain ⟨i, hi⟩ := A.some_ball y
    have hd (n : ℕ) : u (n+1) - u n ∈ A.ball (i+n) := by
      induction n with
      | zero => simpa [u] using hi
      | succ n ih =>
        change (g (u (n+1)) + y) - (g (u n) + y) ∈ _
        rw [add_sub_add_right_eq_sub, ← map_sub]
        exact A.ball_mono (by omega) (hg.ball ih)
    obtain ⟨x,hx⟩ := ha u fun k =>
      (eventually_ge_atTop (k-i).toNat).mono fun n hn => A.ball_mono (by omega) (hd n)
    have hh := (hx.map hg.bound).add (A.to_const y)
    have hfix := hx.succ.unique hh sa
    exact ⟨x, show x - g x = y by nth_rw 1 [hfix]; simp⟩

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
