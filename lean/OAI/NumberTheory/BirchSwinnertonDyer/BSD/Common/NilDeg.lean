module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Unipotence bounds

`NilDeg ρ n x`: all length-n products of differences kill x.
Here a difference is `ρ g - 1`. Group law not needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {G H M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- All length-n products of differences kill a given element. -/
def NilDeg (ρ : G → M →+ M) : ℕ → M → Prop
  | 0, x => x = 0
  | n+1, x => ∀ g, NilDeg ρ n (ρ g x - x)

/-- All length-n products of differences vanish. -/
def NilIndex (ρ : G → M →+ M) (n : ℕ) : Prop := ∀ x, NilDeg ρ n x

variable {ρ : G → M →+ M} {τ : G → N →+ N} {σ : G → P →+ P}
  {i j n : ℕ} {x y : M}

@[simp] lemma nilDeg_zero : NilDeg ρ 0 x ↔ x = 0 := Iff.rfl

lemma nilDeg_succ :
    NilDeg ρ (n+1) x ↔ ∀ g, NilDeg ρ n (ρ g x - x) := Iff.rfl

lemma NilDeg.step (h : NilDeg ρ (n+1) x) (g : G) :
    NilDeg ρ n (ρ g x - x) := nilDeg_succ.mp h g

lemma nilDeg_one : NilDeg ρ 1 x ↔ ∀ g, ρ g x = x := by
  simp [nilDeg_succ, sub_eq_zero]

lemma NilDeg.zero (ρ : G → M →+ M) (n) : NilDeg ρ n 0 := by
  induction n <;> simp_all [nilDeg_succ]

lemma NilDeg.succ (h : NilDeg ρ n x) : NilDeg ρ (n+1) x := by
  induction n generalizing x with
  | zero => rw [nilDeg_zero.mp h]; exact .zero ..
  | succ n ih => exact nilDeg_succ.mpr fun g => ih (h.step g)

lemma NilDeg.mono (h : NilDeg ρ i x) (l : i ≤ j) : NilDeg ρ j x := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma NilIndex.mono (h : NilIndex ρ i) (l : i ≤ j) : NilIndex ρ j :=
  fun x => (h x).mono l

lemma NilDeg.add (hx : NilDeg ρ n x) (hy : NilDeg ρ n y) : NilDeg ρ n (x+y) := by
  induction n generalizing x y with
  | zero => simp_all
  | succ n ih =>
    refine nilDeg_succ.mpr fun g => ?_
    rw [map_add, add_sub_add_comm]
    exact ih (hx.step g) (hy.step g)

lemma NilDeg.apply (hx : NilDeg ρ n x) (g : G) : NilDeg ρ n (ρ g x) := by
  simpa using (hx.succ.step g).add hx

section
variable {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]

lemma NilDeg.map (hx : NilDeg ρ n x) (f : F) (w : ∀ g x, f (ρ g x) = τ g (f x)) :
    NilDeg τ n (f x) := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    refine nilDeg_succ.mpr fun g => ?_
    rw [← w, ← map_sub]
    exact ih (hx.step g)

lemma NilIndex.of_surjective (h : NilIndex ρ n)
    (f : F) (hf : Function.Surjective f) (w : ∀ g x, f (ρ g x) = τ g (f x)) :
    NilIndex τ n := by
  rintro y
  obtain ⟨x,rfl⟩ := hf y
  exact (h x).map f w

lemma NilDeg.extension (f : F) (w : ∀ g x, f (ρ g x) = τ g (f x))
    (hker : ∀ x, f x = 0 → NilDeg ρ i x)
    (hx : NilDeg τ j (f x)) :
    NilDeg ρ (i+j) x := by
  induction j generalizing x with
  | zero => exact hker x (nilDeg_zero.mp hx)
  | succ j ih =>
    refine nilDeg_succ.mpr fun g => ih ?_
    rw [map_sub, w]
    exact hx.step g

lemma nilDeg_map_iff (f : F) (hf : Function.Injective f)
    (w : ∀ g x, f (ρ g x) = τ g (f x)) :
    NilDeg τ n (f x) ↔ NilDeg ρ n x := by
  refine ⟨fun h => ?_, fun h => h.map f w⟩
  rw [← zero_add n]
  exact h.extension f w (by simp [map_eq_zero_iff f hf])

lemma NilIndex.of_injective (h : NilIndex τ n) (f : F) (hf : Function.Injective f)
    (w : ∀ g x, f (ρ g x) = τ g (f x)) :
    NilIndex ρ n := fun _ => (nilDeg_map_iff f hf w).mp (h _)
end

lemma NilDeg.reindex (hx : NilDeg ρ n x) (e : H → G) :
    NilDeg (fun g => ρ (e g)) n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact nilDeg_succ.mpr fun g => ih (hx.step (e g))

lemma nilDeg_reindex_iff (e : H → G) (he : Function.Surjective e) :
    NilDeg (fun g => ρ (e g)) n x ↔ NilDeg ρ n x := by
  choose s hs using he
  exact ⟨fun h => by simpa [hs] using h.reindex s, fun h => h.reindex e⟩

lemma NilIndex.reindex (h : NilIndex ρ n) (e : H → G) :
    NilIndex (fun g => ρ (e g)) n :=
  fun x => (h x).reindex e

lemma nilIndex_reindex_iff (e : H → G) (he : Function.Surjective e) :
    NilIndex (fun g => ρ (e g)) n ↔ NilIndex ρ n :=
  forall_congr' fun _ => nilDeg_reindex_iff e he

lemma NilDeg.smul {R : Type*} [DistribSMul R M] (hx : NilDeg ρ n x)
    (r : R) (w : ∀ g x, ρ g (r • x) = r • ρ g x) :
    NilDeg ρ n (r • x) :=
  hx.map (DistribSMul.toAddMonoidHom M r) (fun g x => (w g x).symm)

lemma NilDeg.neg (hx : NilDeg ρ n x) : NilDeg ρ n (-x) := by
  simpa using hx.smul (-1 : ℤ) (fun g x => map_zsmul (ρ g) _ x)

lemma NilDeg.sub (hx : NilDeg ρ n x) (hy : NilDeg ρ n y) : NilDeg ρ n (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma NilDeg.pair {y : N} (f : M →+ N →+ P)
    (w : ∀ g x y, f (ρ g x) (τ g y) = σ g (f x y))
    (hx : NilDeg ρ i x) (hy : NilDeg τ j y) :
    NilDeg σ (i+j-1) (f x y) := by
  induction i generalizing j x y with
  | zero => simpa [nilDeg_zero.mp hx] using NilDeg.zero σ (0+j-1)
  | succ i ih =>
    induction j generalizing y with
    | zero => simpa [nilDeg_zero.mp hy] using NilDeg.zero σ (i+1+0-1)
    | succ j jh =>
      rw [show i+1+(j+1)-1 = i+j+1 by omega]
      refine nilDeg_succ.mpr fun g => ?_
      have key : σ g (f x y) - f x y = f (ρ g x - x) (τ g y) + f x (τ g y - y) := by
        rw [← w, map_sub, map_sub, AddMonoidHom.sub_apply, sub_add_sub_cancel]
      rw [key]
      apply NilDeg.add
      · simpa using ih (hx.step g) (hy.apply g)
      · simpa [add_right_comm] using jh (hy.step g)

lemma NilIndex.transpose (h : NilIndex ρ n) (f : M →+ N →+ P)
    (sep : ∀ y, (∀ x, f x y = 0) → y = 0)
    (w : ∀ g, ∃ g', ∀ x y, f x (τ g y) = f (ρ g' x) y) :
    NilIndex τ n := by
  suffices aux : ∀ i j : ℕ, i+j = n → ∀ y,
      (∀ x, NilDeg ρ i x → f x y = 0) → NilDeg τ j y by
    refine fun y => aux 0 n (zero_add n) y ?_
    simp
  intro i j
  induction j generalizing i with
  | zero =>
    rintro rfl y hy
    exact nilDeg_zero.mpr (sep _ fun x => hy x (h x))
  | succ j ih =>
    intro eqn y hy
    refine nilDeg_succ.mpr fun g => ih (i+1) (by omega) _ ?_
    obtain ⟨g',hg⟩ := w g
    intro x hx
    rw [map_sub, hg, ← AddMonoidHom.sub_apply, ← map_sub]
    exact hy _ (hx.step g')

lemma NilDeg.fixed_induction {C : M → Prop} (hx : NilDeg ρ n x)
    (h : ∀ x, C x → ∀ g, C (ρ g x - x))
    (k : ∀ x, C x → (∀ g, ρ g x = x) → x = 0)
    (px : C x) :
    x = 0 := by
  induction n generalizing x with
  | zero => exact nilDeg_zero.mp hx
  | succ n ih =>
    exact k x px fun g => sub_eq_zero.mp (ih (hx.step g) (h x px g))

lemma NilDeg.finrank (hx : NilDeg ρ n x)
    (K : Type*) [DivisionRing K] [Module K M] [FiniteDimensional K M]
    (lin : ∀ g (r : K) x, ρ g (r • x) = r • ρ g x) :
    NilDeg ρ (Module.finrank K M) x := by
  let W : ℕ → Submodule K M := fun k =>
    { carrier := {y | NilDeg ρ k y}
      zero_mem' := NilDeg.zero ..
      add_mem' := fun ha hb => NilDeg.add ha hb
      smul_mem' := fun r _ ha => NilDeg.smul ha r (fun g => lin g r) }
  have stable : ∀ k, W (k+1) ≤ W k → NilDeg ρ k x := by
    intro k hk
    induction n generalizing x with
    | zero => exact hx.mono (Nat.zero_le _)
    | succ n ih =>
      exact hk (show NilDeg ρ (k+1) x from nilDeg_succ.mpr fun g => ih (hx.step g))
  have rank : ∀ k, ¬ NilDeg ρ k x → k ≤ Module.finrank K (W k) := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : ¬ NilDeg ρ k x := mt NilDeg.succ hk
      have hlt : W k < W (k+1) :=
        lt_of_le_not_ge (fun _ hm => NilDeg.succ hm) (mt (stable k) hk')
      exact lt_of_le_of_lt (ih hk') (Submodule.finrank_lt_finrank_of_lt hlt)
  by_contra h
  exact not_lt_of_ge (rank _ h) (Submodule.finrank_lt (fun e => h (show x ∈ W _ by simp [e])))

lemma NilIndex.finrank (h : NilIndex ρ n)
    (K : Type*) [DivisionRing K] [Module K M] [FiniteDimensional K M]
    (lin : ∀ g (r : K) x, ρ g (r • x) = r • ρ g x) :
    NilIndex ρ (Module.finrank K M) :=
  fun x => (h x).finrank K lin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
