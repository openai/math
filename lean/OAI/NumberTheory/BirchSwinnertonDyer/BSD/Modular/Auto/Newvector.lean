module

public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Fricke
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Finding a newvector

Work over ℂ with finite-dimensional centrally trivial Γ₀ invariants.
Given a nonzero Γ₀-fixed vector with specified Hecke eigenvalues at
almost all primes, find such a vector at a minimal level (for divisibility,
dividing the level we started with), eigen for Hecke at
all primes (meaning U at primes dividing the level) and for local Fricke.
Also gives global Fricke via `Fixed.frickeQ_sign`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

private lemma simultaneous {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (T : I → Module.End ℂ V) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hne : W ≠ ⊥)
    (hs : ∀ i, ∀ x ∈ W, T i x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i, ∃ a : ℂ, T i x = a • x := by
  obtain ⟨U, ⟨hle, hU, h⟩, hmin⟩ :=
    (measure (fun U : Submodule ℂ V => Module.finrank ℂ U)).wf.has_min
      {U | U ≤ W ∧ U ≠ ⊥ ∧ ∀ i, ∀ x ∈ U, T i x ∈ U} ⟨W, le_rfl, hne, hs⟩
  have := Submodule.finiteDimensional_of_le hle
  have := Submodule.nontrivial_iff_ne_bot.mpr hU
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨x, hle hx, hx0, fun i => ?_⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue
    ((T i).restrict (show ∀ x ∈ U, T i x ∈ U from h i))
  let E := (T i).eigenspace a
  have hne : U ⊓ E ≠ ⊥ := by
    obtain ⟨y, hy⟩ := ha.exists_hasEigenvector
    have hy' : y.1 ∈ E := Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hy.apply_eq_smul)
    exact fun e => hy.2 (Subtype.ext (show y.1 ∈ (⊥ : Submodule ℂ V) from e ▸ ⟨y.2, hy'⟩))
  have eq : U ⊓ E = U := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    refine not_lt.mp (hmin _ ⟨inf_le_left.trans hle, hne, fun j z hz =>
      ⟨h j z hz.1, Module.End.mem_eigenspace_iff.mpr ?_⟩⟩)
    rw [hc, Module.End.mem_eigenspace_iff.mp hz.2, map_smul]
  exact ⟨_, Module.End.mem_eigenspace_iff.mp (inf_eq_left.mp eq hx)⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction G V]
  {a : Nat.Primes → ℂ} {x : V} {N : ℕ} {q : Nat.Primes}

/-- Specified eigenvalues at almost all primes. -/
def AeEigen (a : Nat.Primes → ℂ) (x : V) : Prop :=
  ∀ᶠ q in cofinite, hecke q x = a q • x

/-- A newvector of minimal level (for divisibility) for a system of eigenvalues. -/
structure IsNewvector (a : Nat.Primes → ℂ) (N : ℕ) (x : V) : Prop where
  pos : 0 < N
  ne : x ≠ 0
  fixed : Fixed (Level.kZero N) x
  ae : AeEigen a x
  minimal {M : ℕ} {y : V} : M ∣ N → M < N → Fixed (Level.kZero M) y → AeEigen a y → y = 0
  hecke (q : Nat.Primes) (h : N.factorization q = 0) :
    ∃ c : ℂ, hecke q x = c • x
  signed (q : Nat.Primes) :
    fricke q (N.factorization q) • x ∈ ({x, -x} : Set V)

variable [SMulCommClass G ℂ V]

lemma AeEigen.smul (hx : AeEigen a x) (c : ℂ) : AeEigen a (c • x) := by
  filter_upwards [hx] with q h
  rw [hecke_smul, h, smul_comm c]

variable (V) in
private def aeSpace (a : Nat.Primes → ℂ) : Submodule ℂ V where
  carrier := {x | AeEigen a x}
  zero_mem' := by simp [AeEigen]
  add_mem' := by
    intro x y hx hy
    change AeEigen a x at hx
    change AeEigen a y at hy
    filter_upwards [hx, hy] with q h h'
    rw [map_add, h, h', smul_add]
  smul_mem' _ _ hx := AeEigen.smul hx _

lemma LocalOp.aeEigen {u : AddMonoid.End V} (hu : LocalOp q u) (hx : AeEigen a x) :
    AeEigen a (u x) := by
  filter_upwards [hx, eventually_cofinite_ne q] with r hr h
  rw [← (hu.hereMap h).map_hecke, hr, hu.smul]

lemma IsNewvector.smul (hx : IsNewvector a N x) {c : ℂ} (hc : c ≠ 0) :
    IsNewvector a N (c • x) where
  pos := hx.pos
  ne := smul_ne_zero hc hx.ne
  fixed := hx.fixed.smul c
  ae := hx.ae.smul c
  minimal := hx.minimal
  hecke q h := (hx.hecke q h).imp fun _ e => by rw [hecke_smul, e, smul_comm c]
  signed q := by
    rw [smul_comm _ c]
    rcases hx.signed q with h|h
    · exact .inl (by rw [h])
    · exact .inr (by simp [show _ = -x from h])

/-! ## Consequences at the level primes -/

omit [SMulCommClass G ℂ V] in
lemma IsNewvector.lower (hx : IsNewvector a N x) (h : 0 < N.factorization q) {y : V}
    (hy : Fixed (Level.kZero (N/q)) y) (ha : AeEigen a y) : y = 0 :=
  hx.minimal (Nat.div_dvd_of_dvd (dvd_of_factor_pos h))
    (Nat.div_lt_self hx.pos q.property.one_lt) hy ha

lemma IsNewvector.newAt (hx : IsNewvector a N x) (h : N.factorization q = 1) :
    NewAt q x where
  fixed := hx.fixed.fixedAt (Level.kZero_iw h)
  tr := hx.lower (by omega) (hx.fixed.lower_trK h) ((localOp_trK q).aeEigen hx.ae)
  trW := hx.lower (by omega) ((hx.fixed.weyl (Level.kZero_iw h)).lower_trK h)
    ((localOp_trK q).aeEigen ((localOp_weyl q).aeEigen hx.ae))

lemma IsNewvector.up_zero (hx : IsNewvector a N x) (h : 2 ≤ N.factorization q) :
    up q x = 0 :=
  hx.lower (by omega) (hx.fixed.lower_up h) ((localOp_up q).aeEigen hx.ae)

omit [SMulCommClass G ℂ V] in
lemma IsNewvector.fricke (hx : IsNewvector a N x) (q : Nat.Primes) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ fricke q (N.factorization q) • x = s • x := by
  rcases hx.signed q with h|h
  · exact ⟨1, .inl rfl, by simpa⟩
  · exact ⟨-1, .inr rfl, by simpa using h⟩

lemma IsNewvector.up_iw (hx : IsNewvector a N x) (h : N.factorization q = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ up q x = s • x := by
  obtain ⟨s, hs, e⟩ := hx.fricke q
  rw [h, fricke_one] at e
  exact ⟨-s, by omega, by rw [(hx.newAt h).up_eq, e, neg_smul]⟩

lemma IsNewvector.up (hx : IsNewvector a N x) (h : 0 < N.factorization q) :
    ∃ c : ℂ, up q x = c • x := by
  by_cases h' : N.factorization q = 1
  · obtain ⟨s, _, e⟩ := hx.up_iw h'
    exact ⟨s, by rw [Int.cast_smul_eq_zsmul, e]⟩
  · exact ⟨0, by rw [zero_smul, hx.up_zero (by omega)]⟩

/-! ## Finding it -/

private def op (N : ℕ) (q : Nat.Primes) : AddMonoid.End V :=
  if N.factorization q = 0 then hecke q else act (fricke q (N.factorization q))

omit [Module ℂ V] [SMulCommClass G ℂ V] in
private lemma local_op (N : ℕ) (q : Nat.Primes) : LocalOp q (op (V := V) N q) := by
  unfold op
  split
  · exact localOp_hecke _
  · exact localOp_fricke ..

omit [Module ℂ V] [SMulCommClass G ℂ V] in
private lemma fixed_op (hx : Fixed (Level.kZero N) x) (q : Nat.Primes) :
    Fixed (Level.kZero N) (op N q x) := by
  unfold op
  split
  · rename_i h
    exact hx.hecke (by simp [Level.kZero_apply, h])
  · exact hx.fricke rfl

private lemma signed_op (hx : Fixed (Level.kZero N) x) (hne : x ≠ 0)
    (hc : Central x) (he : ∃ c : ℂ, op N q x = c • x) :
    fricke q (N.factorization q) • x ∈ ({x, -x} : Set V) := by
  by_cases h : N.factorization q = 0
  · rw [h, fricke_zero]
    exact .inl ((hx.fixedAt (by simp [Level.kZero_apply,h])).spherical _)
  obtain ⟨c, he⟩ := he
  rw [op, _root_.ite_eq_right h, act_apply] at he
  have e : c ^ 2 = 1 := by
    refine smul_left_injective ℂ hne ?_
    dsimp
    rw [one_smul, sq, mul_smul, ← he, ← smul_comm _ c, ← he, hc.fricke_fricke]
  rcases sq_eq_one_iff.mp e with h|h <;> simp [he,h]

private lemma op_exists [FiniteDimensional ℂ (fixedSpace V ℂ (Level.kZero N))]
    (hx : Fixed (Level.kZero N) x) (ha : AeEigen a x) (hne : x ≠ 0) :
    ∃ y : V, Fixed (Level.kZero N) y ∧ AeEigen a y ∧ y ≠ 0 ∧
      ∀ q, ∃ c : ℂ, op N q y = c • y := by
  let W := fixedSpace V ℂ (Level.kZero N) ⊓ aeSpace V a
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le inf_le_left
  have wn : W ≠ ⊥ := fun e => hne (show x ∈ (⊥ : Submodule ℂ V) from e ▸ ⟨hx, ha⟩)
  let T (q) : Module.End ℂ V := { op N q with map_smul' := (local_op N q).smul }
  have hc (q r y) : T q (T r y) = T r (T q y) := by
    by_cases h : q = r
    · rw [h]
    exact (local_op N q).commute_apply ((local_op N r).hereMap h) y
  obtain ⟨y, ⟨hy, hb⟩, h0, he⟩ :=
    simultaneous T hc W wn (fun q z hz => ⟨fixed_op hz.1 q, (local_op N q).aeEigen hz.2⟩)
  exact ⟨_,hy,hb,h0,he⟩

theorem exists_newvector
    (hf : ∀ N, 0 < N → FiniteDimensional ℂ (fixedSpace V ℂ (Level.kZero N)))
    (hc : ∀ N (y : V), Fixed (Level.kZero N) y → Central y)
    (hN : 0 < N) (hx : Fixed (Level.kZero N) x) (ha : AeEigen a x) (hne : x ≠ 0) :
    ∃ M : ℕ, M ∣ N ∧ ∃ y : V, IsNewvector a M y := by
  obtain ⟨M, ⟨hd, z, hz, hz', hz0⟩, hm⟩ := Nat.lt_wfRel.wf.has_min
    {M | M ∣ N ∧ ∃ z : V, Fixed (Level.kZero M) z ∧ AeEigen a z ∧ z ≠ 0}
    ⟨N,dvd_refl _,x,hx,ha,hne⟩
  have hp := Nat.pos_of_dvd_of_pos hd hN
  have := hf M hp
  obtain ⟨y, hy, hb, h0, he⟩ := op_exists hz hz' hz0
  refine ⟨M,hd,y,hp,h0,hy,hb,fun p l f b => of_not_not fun n => hm _ ⟨dvd_trans p hd, _, f,b,n⟩ l,
    fun q h => ?_,fun q => signed_op hy h0 (hc _ _ hy) (he q)⟩
  simpa [op,h] using he q

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
