module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Small
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Coind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Peeling away cyclotomic powers

Internal algebra for the number-field transfer argument. There is
an intermediate problem: after peeling off the main-term representation
`head`, we can allow small cyclotomic powers (their contribution
fits within the error), but also, to give Chebotarev at the same time,
trivial summands when the weight is zero.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl

open BSD Function Filter
open scoped Abelian

variable {K : Type} [Field K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (α : ℝ)

abbrev chi (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (n : ℕ) := Rho.line (cyclo K ℓ ^ n)

/-- Allows the small powers; allows the trivial at weight zero. -/
def Trim (V : Rho (GalAbs K)) : Prop :=
  ∀ n : ℕ, (chi K ℓ n).homDim V ≠ 0 →
    (n : ℝ) ≤ α - 1/2 ∨ (α = 0 ∧ n = 0)

/-- Candidate mean for the trimmed case. -/
def base (V : Rho (GalAbs K)) : ℂ := if α = 0 then (V.invDim : ℂ) else 0

variable {ℓ α}
variable {V W U : Rho (GalAbs K)}

lemma Trim.right (h : Trim ℓ α V) (e : V.Iso (W.prod U)) : Trim ℓ α U := by
  intro n hn
  refine h n ?_
  rw [(Rho.Iso.refl _).homDim_eq e, Rho.homDim_prod_right]
  omega

lemma base_split (e : V.Iso (W.prod U)) (α : ℝ) :
    base α V = base α W + base α U := by
  unfold base
  rw [e.invDim_eq, Rho.invDim_prod]
  split <;> simp

lemma chi_zero : chi K ℓ 0 = Rho.triv _ := by rw [chi, pow_zero, Rho.line_one]

lemma base_vanish (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (α : ℝ)
    (h : (chi K ℓ 0).homDim V = 0) : base α V = 0 := by
  rw [chi_zero, Rho.homDim_triv] at h
  simp [base, h]

variable [NumberField K]

lemma Trim.induced (h : Trim ℓ α V) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    Trim ℓ α (V.induced i) := by
  intro n hn
  exact h n ((V.homDim_induced i ℓ n) ▸ hn)

lemma base_induced (α : ℝ) (V : Rho (GalAbs K))
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    base α (V.induced i) = base α V := by
  have : (V.induced i).invDim = V.invDim :=
    (Rho.homDim_triv _).symm.trans ((V.homDim_coind _ _).trans (Rho.homDim_triv _))
  simp [base, this]

variable [Places K]

private lemma exists_g (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    ∃ g, 1 < ‖cyclo K ℓ g‖ := by
  obtain ⟨v, hv⟩ : ∃ v : FPlace K, v.p ≠ ℓ :=
    (FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)).exists
  refine ⟨v.arithFrob, ?_⟩
  rw [cyclo_frob v hv, Complex.norm_natCast]
  exact_mod_cast v.one_lt_q

lemma trim_artin (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : V.Artin) :
    Trim ℓ 0 V := by
  intro n hn
  refine Or.inr ⟨rfl, ?_⟩
  obtain ⟨U, e⟩ := h.semisimple.split_irred (Rho.irred_line _) hn
  obtain ⟨g, hg⟩ := exists_g (K := K) ℓ
  have := h.finite_quotient
  have hm : cyclo K ℓ g ^ n ∈ V.roots g := by
    rw [e.roots_eq, Rho.roots_prod, Rho.roots_line]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton.mpr rfl))
  have he := V.norm_root g hm
  rw [norm_pow] at he
  exact (pow_right_strictMono₀ hg).injective (he.trans (pow_zero _).symm)

variable {D : Type} [Group D] [Finite D]
    {π : GalAbs K →* D} {hπ : Surjective π}

def NoHigh (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (α : ℝ)
    (V : Rho (GalAbs K)) (π : GalAbs K →* D) (hπ : Surjective π) : Prop :=
  ∀ n : ℕ, α < n → (piece ℓ V π hπ n).dim = 0

lemma finite_pieces (hs : V.Semisimple) :
    {n | (piece ℓ V π hπ n).dim ≠ 0}.Finite := by
  obtain ⟨g, hg⟩ := exists_g (K := K) ℓ
  have hf : {r | r ∈ (V.roots g).map norm}.Finite :=
    Multiset.finite_toSet _
  refine (hf.preimage (pow_right_strictMono₀ hg).injective.injOn).subset ?_
  intro n hn
  let T := piece ℓ V π hπ n
  have : T.roots (π g) ≠ 0 := by
    intro h
    exact hn ((T.card_roots _).symm.trans (by rw [h]; simp))
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero this
  refine Multiset.mem_map.mpr ⟨cyclo K ℓ g ^ n * x, ?_, ?_⟩
  · obtain ⟨U, e⟩ := split_piece ℓ V π hπ n hs
    rw [e.roots_eq, Rho.roots_prod, Rho.roots_twist]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨x, hx, rfl⟩))
  · rw [norm_mul, T.norm_root _ hx, mul_one, norm_pow]

/-- Reduce the no-high condition to the case where no piece is
above a putative counterexample. -/
lemma noHigh_of_max (hs : V.Semisimple)
    (h : ∀ n : ℕ, α < n → NoHigh ℓ n V π hπ → (piece ℓ V π hπ n).dim = 0) :
    NoHigh ℓ α V π hπ := by
  intro k hk
  by_contra hne
  let s := {n | (piece ℓ V π hπ n).dim ≠ 0}
  have hb : BddAbove s := (finite_pieces hs).bddAbove
  let n := sSup s
  have hn : n ∈ s := Nat.sSup_mem ⟨k, hne⟩ hb
  have hnmax : n ∈ upperBounds s := fun _ hx => le_csSup hb hx
  refine hn (h n (hk.trans_le (Nat.cast_le.mpr (hnmax hne))) ?_)
  intro k' hk'
  by_contra hne'
  exact (not_le_of_gt (Nat.cast_lt.mp hk')) (hnmax hne')

variable {E : IntermediateField ℚ ℂ}

/-- The two temporary hypotheses: no piece above α, and the
character of the main-term representation lies in the field. -/
structure Trial (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (E : IntermediateField ℚ ℂ) (α : ℝ)
    (V : Rho (GalAbs K)) (π : GalAbs K →* D) (hπ : Surjective π) : Prop
    extends Quality (standard K) ℓ E α V where
  ssV : V.Semisimple
  op : IsOpen (π.ker : Set (GalAbs K))
  noHigh : NoHigh ℓ α V π hπ
  char_mem : ∀ g, (head ℓ α V π hπ).char g ∈ E

/-- The residual summand after peeling away the head. -/
structure Residual (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (E : IntermediateField ℚ ℂ) (α : ℝ)
    (W : Rho (GalAbs K)) (π : GalAbs K →* D) (hπ : Surjective π) : Prop
    extends Quality (standard K) ℓ E α W where
  ssW : W.Semisimple
  op : IsOpen (π.ker : Set (GalAbs K))
  bare : NoHigh ℓ (α - 1/2) W π hπ

omit [Finite D] [Places K] [NumberField K] in
lemma artin_pull (ho : IsOpen (π.ker : Set (GalAbs K))) (θ : Rho D) :
    (θ.pull π).Artin := by
  refine Subgroup.isOpen_mono (fun g hg => ?_) ho
  rw [Rho.ker_pull, Subgroup.mem_comap, MonoidHom.mem_ker.mp hg]
  exact Subgroup.one_mem _

lemma Residual.twist (h : Residual ℓ E α W π hπ) (θ : Rho D) :
    let X := (θ.pull π).tprod W
    X.Semisimple ∧ Quality (standard K) ℓ (compositum E θ) α X ∧
      Trim ℓ α X ∧ base α X = 0 := by
  intro X
  have ha := artin_pull h.op θ
  have := ha.finite_quotient
  have hh (n : ℕ) (hn : α - 1/2 < n) : (chi K ℓ n).homDim X = 0 :=
    (piece_tprod ℓ W π hπ n θ).trans (Rho.homDim_zero_of_dim (h.bare n hn) _)
  refine ⟨h.ssW.tprod_left _, ?_, fun n hn => Or.inl (le_of_not_gt (fun hk => hn (hh n hk))), ?_⟩
  · have hf := finite_compositum h.finite θ
    simpa using
      (Quality.artin ℓ hf ha (fun g => char_mem_compositum E θ (π g))).tprod
        (h.toQuality.enlarge le_sup_left hf)
  · by_cases he : α = 0
    · exact base_vanish ℓ α (hh 0 (by simp [he]))
    · simp [base, he]

omit [Finite D] in
lemma Trial.peel (h : Trial ℓ E α V π hπ) :
    let T := head ℓ α V π hπ
    ∃ W, Residual ℓ E α W π hπ ∧
      W.dim = V.dim - T.dim ∧
      ∀ᶠ v : FPlace K in cofinite,
        W.char v.arithFrob = V.char v.arithFrob -
          (v.q : ℂ)^m α * T.char (π v.arithFrob) := by
  intro T
  obtain ⟨W, e⟩ := split_head ℓ α V π hπ h.ssV
  let U := (T.pull π).twist (cyclo K ℓ ^ m α)
  have hU : Quality (standard K) ℓ E α U :=
    ((Quality.artin ℓ h.finite (artin_pull h.op T)
      (fun g => h.char_mem (π g))).twist_tate _).weaken (m_le h.nonneg)
  refine ⟨W, ⟨h.toQuality.sub_piece hU e, (h.ssV.congr e).of_prod_right, h.op, ?_⟩, ?_, ?_⟩
  · intro n hn
    have hd : (piece ℓ V π hπ n).dim =
        (piece ℓ U π hπ n).dim + (piece ℓ W π hπ n).dim :=
      (dim_piece_iso ℓ π hπ n e).trans (dim_piece_prod ..)
    by_cases hna : α < n
    · rw [h.noHigh n hna] at hd
      omega
    obtain ⟨ha, rfl⟩ := active_of_close hn (le_of_not_gt hna)
    have he : T = piece ℓ V π hπ (m α) := _root_.ite_eq_left ha
    rw [dim_piece_pull, ← he] at hd
    omega
  · rw [e.dim_eq, Rho.dim_prod, Rho.dim_twist, Rho.dim_pull, Nat.add_sub_cancel_left]
  · filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)] with v hv
    rw [e.char_eq, Rho.char_prod, Rho.char_twist, Rho.char_pull, MonoidHom.pow_apply,
      cyclo_frob v hv, add_sub_cancel_left]

/-- The temporary enlargement of the trace field. -/
lemma start_trial (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple)
    (ho : IsOpen (π.ker : Set (GalAbs K))) (hn : NoHigh ℓ α V π hπ) :
    Trial ℓ (compositum E (head ℓ α V π hπ)) α V π hπ :=
  ⟨h.enlarge le_sup_left (finite_compositum h.finite _), hs, ho, hn, char_mem_compositum _ _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl
