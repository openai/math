module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice

/-!
# Lifting along generator-minus-1 for ambient cochains

An affine integration argument. First solve a periodic recurrence for
a family indexed by a finite cyclic quotient; then
specialize the index as a function of the first coordinate via a slice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
open Common Function

variable {R D G : Type} [CommRing R] [Group D] [TopologicalSpace D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : CRep R D) (ι : D →ₜ* G)

variable {A : Type}

def ρ : D →* Module.End R C(A → G, M) where
  toFun d := {
    toFun x := ⟨fun t => M.ρ d (x (fun i => t i * ι d)), by fun_prop⟩
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
  }
  map_one' := by
    ext x t
    change M.ρ 1 (x _) = x _
    simp
  map_mul' d e := by
    ext x t
    change M.ρ (d * e) (x _) = M.ρ d (M.ρ e (x _))
    simp [mul_assoc]

lemma fixed_iff (x : C(A → G, M)) (d : D) :
    ρ M ι d x = x ↔ ∀ t, x (fun i => t i * ι d) = M.ρ d⁻¹ (x t) := by
  constructor
  · intro h t
    rw [show x t = M.ρ d (x _) from congrArg (fun f => f t) h.symm,
      ← Module.End.mul_apply, ← map_mul]
    simp
  · intro h
    ext t
    change M.ρ d (x _) = x t
    rw [h, ← Module.End.mul_apply, ← map_mul]
    simp

section Stabilizer
variable [IsTopologicalGroup D] [CompactSpace G] [DiscreteTopology M]

lemma exists_stabilizer (x : C(A → G, M)) :
    ∃ U : OpenSubgroup D, ∀ d, d ∈ U ↔ ρ M ι d x = x := by
  let S : Subgroup D := {
    carrier := {d | ρ M ι d x = x}
    one_mem' := by simp
    mul_mem' := by intro d e h k; simpa [show _ = _ from k]
    inv_mem' := by
      intro d (h : ρ M ι d x = x)
      calc ρ M ι d⁻¹ x = ρ M ι d⁻¹ (ρ M ι d x) := by rw [h]
        _ = x := by rw [← Module.End.mul_apply, ← map_mul]; simp
  }
  refine ⟨⟨S, ?_⟩, fun _ => Iff.rfl⟩
  refine S.isOpen_of_mem_nhds (g := 1) ?_
  have ho : IsOpen {p : D × (A → G) |
      M.ρ p.1 (x (fun i => p.2 i * ι p.1)) = x p.2} :=
    (isOpen_discrete (Set.diagonal M)).preimage (f := fun p : D × (A → G) =>
      (M.ρ p.1 (x (fun i => p.2 i * ι p.1)), x p.2)) (by fun_prop)

  obtain ⟨u, v, hu, -, hs, ht, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : D))) isCompact_univ ho (by rintro ⟨d, t⟩ ⟨(rfl : d = 1), -⟩; simp)
  exact Filter.mem_of_superset (hu.mem_nhds (hs rfl)) fun d hd =>
    ContinuousMap.ext fun t => @h (d, t) ⟨hd, ht trivial⟩

variable [CompactSpace D]

private lemma exists_period (φ : D) (x : C(A → G, M)) :
    ∃ k : ℕ+, ρ M ι (φ ^ k.val) x = x := by
  obtain ⟨U, hU⟩ := exists_stabilizer M ι x
  obtain ⟨k, hk, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup)
    (Nat.card_pos (α := D ⧸ U.toSubgroup)).ne' φ
  exact ⟨⟨k, hk⟩, (hU _).mp e⟩

end Stabilizer

variable {B : Subgroup D} [hB : B.Normal] {k N : ℕ} [NeZero N]

private lemma affine (φ : D) (x : C(A → G, M)) (hx : ∀ d ∈ B, ρ M ι d x = x)
    (hk : ρ M ι (φ⁻¹ ^ k) x = x) (hlen : N = k * Nat.card M) :
    ∃ (f : ZMod N → C(A → G, M)), f 0 = 0 ∧
      (∀ j, ρ M ι φ (f (j+1)) = f j + x) ∧
      (∀ j, ∀ d ∈ B, ρ M ι d (f j) = f j) := by
  let w (i : ℕ) := ρ M ι (φ⁻¹ ^ (i+1)) x
  let u (j : ℕ) := ∑ i ∈ Finset.range j, w i
  have step (j : ℕ) : ρ M ι φ (u (j+1)) = u j + x := by
    unfold u w
    rw [Finset.sum_range_succ', map_add, map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    simp [pow_succ']
  have uw (n : ℕ) : u (k * n) = n • u k := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have e (i : ℕ) : w (k + i) = w i := by
        unfold w
        rw [add_assoc, add_comm k, pow_add, map_mul, Module.End.mul_apply, hk]
      unfold u
      rw [mul_add, mul_one, add_comm, Finset.sum_range_add]
      simp_rw [e]
      rw [add_comm, succ_nsmul]
      exact congrArg (· + _) ih
  have hN : u N = u 0 := by
    rw [hlen, uw]
    ext t
    simp [u]
  refine ⟨fun j => u j.val, by simp [u], fun j => ?_, fun j d hd => ?_⟩
  · have e : (j+1).val = (j.val+1) % N := by
      simpa using ZMod.val_natCast (n := N) (j.val+1)
    dsimp only; rw [e]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.val_lt) with h|h
    · rw [Nat.mod_eq_of_lt h, step]
    · rw [show j.val+1 = N from h, Nat.mod_self, ← hN, congrArg u h.symm]
      exact step _
  · have e (d' : D) : ρ M ι d (ρ M ι d' x) = ρ M ι d' x := by
      rw [← Module.End.mul_apply, ← map_mul, show d * d' = d' * (d'⁻¹ * (d * d')) by simp,
        map_mul, Module.End.mul_apply, hx]
      rw [← mul_assoc]
      exact hB.conj_mem' d hd d'
    simp [u, w, e]

variable [DiscreteTopology M]

def HasSlice : Prop :=
  ∃ s : C(G, D), ∀ g d, s (g * ι d) = s g * d

omit [IsTopologicalGroup G] [NeZero N] in
lemma clock (hi : HasSlice ι) (χ : D →ₜ* Multiplicative (ZMod N)) :
    ∃ c : C(G, ZMod N), c 1 = 0 ∧ ∀ g d, c (g * ι d) = c g + (χ d).toAdd := by
  obtain ⟨r, hr⟩ := hi
  exact ⟨⟨fun g => -(χ (r 1)).toAdd + (χ (r g)).toAdd, continuous_const.add
    (continuous_toAdd.comp (χ.continuous.comp r.continuous))⟩,
    by simp, by simp [hr, add_assoc]⟩

variable [CompactSpace G]

lemma integrate (hi : HasSlice ι) (a : A) (φ : D)
    (x : C(A → G, M)) (hx : ∀ d ∈ B, ρ M ι d x = x)
    (hk : ρ M ι (φ⁻¹ ^ k) x = x) (hlen : N = k * Nat.card M)
    (χ : D →ₜ* Multiplicative (ZMod N)) (step : (χ φ).toAdd = 1) (hker : B ≤ χ.ker) :
    ∃ y : C(A → G, M), (∀ t, t a = 1 → y t = 0) ∧
      (∀ d ∈ B, ρ M ι d y = y) ∧ ρ M ι φ y - y = x := by
  obtain ⟨f, f0, hs, hf⟩ := affine M ι φ x hx hk hlen
  obtain ⟨c, c1, hc⟩ := clock ι hi χ
  have ct : Continuous f := continuous_of_discreteTopology
  refine ⟨⟨fun t => f (c (t a)) t, by fun_prop⟩, (by intro t ht; simp [ht, c1, f0]), fun d hd => ?_, ?_⟩
  · ext t
    change M.ρ d (f (c (t a * ι d)) _) = f (c (t a)) t
    rw [hc, show χ d = 1 from hker hd, toAdd_one, add_zero]
    exact congrArg (fun g => g t) (hf _ d hd)
  · rw [sub_eq_iff_eq_add']
    ext t
    change M.ρ φ (f (c (t a * ι φ)) _) = f (c (t a)) t + x t
    rw [hc, step]
    exact congrArg (fun g => g t) (hs _)

variable [CompactSpace D]
variable [IsTopologicalGroup D] [Finite M] (deg : D →ₜ* Multiplicative ZHat)

lemma frob_integrate (hi : HasSlice ι) (a : A) (φ : D) (hφ : deg φ = ZHat.gen)
    (x : C(A → G, M)) (hx : ∀ d ∈ deg.ker, ρ M ι d x = x) :
    ∃ y : C(A → G, M), (∀ t, t a = 1 → y t = 0) ∧
      (∀ d ∈ deg.ker, ρ M ι d y = y) ∧ ρ M ι φ y - y = x := by
  obtain ⟨k, hk⟩ := exists_period M ι φ⁻¹ x
  let N : ℕ+ := ⟨_, Nat.mul_pos k.pos (Nat.card_pos (α := M))⟩
  let χ := (ZHat.evalMul N).comp deg
  have step : (χ φ).toAdd = 1 := by
    change ZHat.eval N (deg φ).toAdd = 1
    rw [hφ]
    exact map_one _
  have hker : deg.ker ≤ χ.ker := by
    intro d hd
    change ZHat.evalMul N (deg d) = 1
    rw [show deg d = 1 from hd, map_one]
  exact integrate M ι hi a φ x hx hk (N := N) rfl χ step hker

variable [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]

omit [IsTopologicalGroup D] in
lemma hasSlice (hi : Injective ι) : HasSlice ι := by
  obtain ⟨s, -, h⟩ := exists_slice ι hi
  exact ⟨s, h⟩

lemma frob (hi : Injective ι) (F : OpenNormalSubgroup G)
    (φ : D) (hφ : deg φ = ZHat.gen)
    (n : ℕ) (x : (Cover M ι deg F).X n)
    (hx : ∀ d ∈ deg.ker, (act M ι deg F d).f n x = x) :
    ∃ y : (Cover M ι deg F).X n,
      (∀ d ∈ deg.ker, (act M ι deg F d).f n y = y) ∧
      (act M ι deg F φ).f n y - y = x := by
  obtain ⟨y, -, hy, he⟩ := frob_integrate M ι deg (hasSlice ι hi) (0 : Fin (n+1)) φ hφ x.1
    (fun d hd => congrArg Subtype.val (hx d hd))
  refine ⟨⟨y, ?_⟩, fun d hd => Subtype.ext (hy d hd), Subtype.ext he⟩
  intro t k
  exact (fixed_iff M ι y k).mp (hy k k.2.1) t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
