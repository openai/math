module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.StockCore
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.Matrix

/-!
# Levels of marking torsors

Dyadic frame levels. Comparing two (positive) levels gives a 2-group kernel.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
open Filter _root_.Topology Topology

variable {B : Latch} {t : Tip B.U}

/-- Two levels with 2-group kernel. -/
@[expose] def Over (S T : Stock B t) : Prop :=
  ∃ r : S.G →* T.G, (∀ p, r (S.ρ p) = T.ρ p) ∧ IsPGroup 2 r.ker

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev red (n : ℕ) : Matrix I I ℤ_[2] →+* Matrix I I (ZMod (2^n)) :=
  (PadicInt.toZModPow n).mapMatrix

@[expose] def Level (S : Stock B t) (f : Track (B.probe t) →* Matrix I I ℤ_[2]) (n : ℕ) : Prop :=
  ∀ p q, S.ρ p = S.ρ q ↔ red n (f p) = red n (f q)

lemma exists_level (f : Track (B.probe t) →* Matrix I I ℤ_[2]) (hf : Continuous f) (n) :
    ∃ S, Level S f n := by
  apply exists_of ((red n).toMonoidHom.comp f)
  have loc i j : ∀ᶠ p in 𝓝 1, red n (f p) i j = red n (f 1) i j := by
    filter_upwards [((hf.matrix_elem i j).tendsto 1).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ((2:ℕ):ℝ) ^ (-(n:ℤ))))] with p hp
    simp only [red, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact le_of_lt hp
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => loc i j] with p hp
  simpa using Matrix.ext hp

private lemma red_ker (x : Matrix I I ℤ_[2]) (n : ℕ) :
    red n x = 0 ↔ ∀ i j, 2^n ∣ x i j := by
  rw [← Matrix.ext_iff]
  simp only [red, RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.zero_apply,
    ← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,Nat.cast_ofNat]

private lemma red_le {n m : ℕ} (mn : m ≤ n) {x : Matrix I I ℤ_[2]}
    (h : red n x = 1) : red m x = 1 := by
  rw [← map_one (red m), ← sub_eq_zero, ← map_sub, red_ker]
  rw [← map_one (red n), ← sub_eq_zero, ← map_sub, red_ker] at h
  exact fun i j => dvd_trans (pow_dvd_pow _ mn) (h i j)

private lemma red_square {n : ℕ} (hn : 1 ≤ n) {x : Matrix I I ℤ_[2]}
    (h : red n x = 1) : red (n+1) (x^2) = 1 := by
  rw [← map_one (red (n+1)), ← sub_eq_zero, ← map_sub, red_ker]
  rw [← map_one (red n), ← sub_eq_zero, ← map_sub, red_ker] at h
  intro i j
  rw [show x^2 - 1 = (x-1)*(x-1) + ((x-1)+(x-1)) by noncomm_ring,
    Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply]
  apply dvd_add
  · refine Finset.dvd_sum fun k _ => ?_
    exact dvd_trans (pow_dvd_pow _ (by omega : n+1 ≤ n+n))
      (by rw [pow_add]; exact mul_dvd_mul (h i k) (h k j))
  · rw [pow_succ', ← two_mul]
    exact mul_dvd_mul_left _ (h i j)

variable {S T : Stock B t} {f : Track (B.probe t) →* Matrix I I ℤ_[2]} {n m : ℕ}

lemma Level.one (hs : S.Level f n) (p) : S.ρ p = 1 ↔ red n (f p) = 1 := by
  simpa using hs p 1

lemma Level.over (hs : S.Level f n) (ht : T.Level f m) (hm : 1 ≤ m) (mn : m ≤ n) :
    S.Over T := by
  have h : S.ρ.ker ≤ T.ρ.ker :=
    fun p hp => (ht.one p).mpr (red_le mn ((hs.one p).mp hp))
  let r := S.ρ.liftOfSurjective S.surj ⟨T.ρ,h⟩
  have hr p : r (S.ρ p) = T.ρ p := by simp [r]
  refine ⟨r,hr,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨p,rfl⟩ := S.surj g
  change r (S.ρ p) = 1 at hg
  rw [hr,ht.one] at hg
  have grow k : red (m+k) ((f p) ^ (2^k : ℕ)) = 1 := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [← add_assoc, pow_succ _ k, pow_mul]
      exact red_square (by omega) ih
  refine ⟨n, Subtype.ext ?_⟩
  change (S.ρ p) ^ _ = 1
  rw [← map_pow,hs.one,map_pow]
  exact red_le (by omega : n ≤ m+n) (grow n)

lemma Level.size_le (hs : S.Level f n) :
    (S.size : ℕ) ≤ 2 ^ (n * Nat.card I * Nat.card I) := by
  choose p hp using S.surj
  let F : S.G → I → I → ZMod (2^n) := fun g => red n (f (p g))
  have inj : Function.Injective F := by
    intro x y h
    rw [← hp x, ← hp y]
    exact (hs _ _).mpr h
  rw [S.size_eq]
  simpa [Nat.card_fun,Nat.card_eq_fintype_card,pow_mul,ZMod.card] using Nat.card_le_card_of_injective F inj

lemma Level.log_size (hs : S.Level f n) :
    Real.log S.size.val ≤ n * (Nat.card I : ℝ)^2 * Real.log 2 := by
  have h : 0 < (S.size.val : ℝ) := by exact_mod_cast S.size.pos
  refine (Real.log_le_log h (Nat.cast_le.mpr hs.size_le)).trans ?_
  rw [Nat.cast_pow,Real.log_pow]
  simp [pow_two,mul_assoc]

theorem Over.dvd (h : S.Over T) : (T.size : ℕ) ∣ S.size := by
  obtain ⟨r,hr,_⟩ := h
  rw [S.size_eq,T.size_eq]
  exact Subgroup.card_dvd_of_surjective r (by
    intro y
    obtain ⟨p,rfl⟩ := T.surj y
    exact ⟨_,hr p⟩)

section Growth
variable {L : Type} [Group L]

private lemma two (h : IsPGroup 2 L) [Nontrivial L] : ∃ x : L, x ≠ 1 ∧ x * x = 1 := by
  obtain ⟨y,hy⟩ := exists_ne (1:L)
  obtain ⟨n,hn⟩ := h y
  induction n with
  | zero => simp [hy] at hn
  | succ n ih =>
    rw [pow_succ,pow_mul,sq] at hn
    by_cases hx : y ^ (2 ^ n : ℕ) = 1
    · exact ih hx
    · exact ⟨_,hx,hn⟩

private lemma enlarge [Finite L] (h : IsPGroup 2 L) {N : Subgroup L} [N.Normal] (hn : N ≠ ⊤) :
    let q := QuotientGroup.mk' N
    ∃ (M : Subgroup L) (x : L), M.Normal ∧ N < M ∧
    q x * q x = 1 ∧ (∀ y, y * q x = q x * y) ∧
    ∀ z ∈ M, q z = 1 ∨ q z = q x := by
  intro q
  have := QuotientGroup.nontrivial_iff.mpr hn
  have := (h.to_quotient N).center_nontrivial
  obtain ⟨⟨c,hc⟩,ne,cc⟩ := two ((h.to_quotient N).to_subgroup (Subgroup.center _))
  obtain ⟨x,hx⟩ : ∃ x, q x = c := QuotientGroup.mk'_surjective N c
  have hc2 : c * c = 1 := congrArg Subtype.val cc
  have hc' := Subgroup.mem_center_iff.mp hc
  let H : Subgroup (L ⧸ N) := {
    carrier := {y | y = 1 ∨ y = c}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [hc2]
    inv_mem' := by
      rintro _ (rfl|rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right hc2)
  }
  have : H.Normal := ⟨by
    rintro _ (rfl|rfl) g
    · exact Or.inl (by simp)
    · exact Or.inr (by rw [hc',mul_inv_cancel_right])⟩
  refine ⟨H.comap q,x,inferInstance,lt_of_le_not_ge
    (fun y hy => Or.inl ((QuotientGroup.eq_one_iff y).mpr hy)) (fun he => ne ?_),?_⟩
  · have hxn : q x = 1 := (QuotientGroup.eq_one_iff x).mpr (he (Or.inr hx))
    exact Subtype.ext (hx.symm.trans hxn)
  · rw [hx]; exact ⟨hc2,hc',fun _ hz => hz⟩

private lemma idx_pos [Finite L] (N : Subgroup L) : 0 < N.index := by rw [N.index_eq_card]; exact Nat.card_pos

private lemma idx [Finite L] (N : Subgroup L) : 0 ≤ Real.log N.index :=
  Real.log_nonneg (by exact_mod_cast idx_pos N)

private lemma idx_lt [Finite L] {N M : Subgroup L} (h : N < M) :
    Real.log M.index + Real.log 2 ≤ Real.log N.index := by
  have hr : 2 ≤ N.relIndex M := by
    have := idx_pos N
    rw [← Subgroup.relIndex_mul_index h.le] at this
    have : N.relIndex M ≠ 0 := left_ne_zero_of_mul this.ne'
    have : N.relIndex M ≠ 1 := mt Subgroup.relIndex_eq_one.mp h.not_ge
    omega
  rw [add_comm, ← Real.log_mul (by norm_num) (by exact_mod_cast (idx_pos M).ne')]
  refine Real.log_le_log (mul_pos (by norm_num) (by exact_mod_cast idx_pos M)) ?_
  exact_mod_cast (Nat.mul_le_mul_right M.index hr).trans_eq (Subgroup.relIndex_mul_index h.le)

end Growth

private lemma deck_iter (g : S.G) (i : ℕ) (s : S.X.S) :
    S.deck g (S.X.D^[i] s) = S.X.D^[i] (S.deck g s) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',S.deck_D,ih]

private lemma iter_neg (i : ℕ) (s : S.X.S) :
    S.X.D^[i] (-s) = -(S.X.D^[i] s) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,map_neg]

/-- Deck for positive d-fold turn. -/
abbrev whirl (S T : Stock B t) := (S.mon t.turn ^ (T.size : ℕ))⁻¹

/-- Propagation in quadratic steps. Price is logarithm of torsor size;
a quadratic step costs log 2. To price a square root we supply the
prices for its quadratic products with derivatives of any order, also
rotating the two factors independently by multiples of the turn at low level.
-/
lemma Over.propagate (h : S.Over T) (P : ℝ → S.X.S → Prop)
    (mono : ∀ {a b}, 0 ≤ a → a ≤ b → ∀ s, P a s → P b s)
    (split : ∀ b, 0 ≤ b → ∀ s w, P b (s+w) → P b (s-w) → P b s)
    (base : ∀ s y, (∀ u, S.eval u s = T.eval u y) → P 0 s)
    (root : ∀ b, 0 ≤ b → ∀ s, (∀ i (m n : ℕ), P b (S.deck (S.whirl T ^ m) s *
      S.X.D^[i] (S.deck (S.whirl T ^ n) s))) → P (b + Real.log 2) s)
    (s) : P (Real.log S.size.val) s := by
  obtain ⟨r,hr,hp⟩ := h
  let w : r.ker := ⟨S.whirl T,by
    change r (_⁻¹) = _
    rw [map_inv,map_pow,T.pow_size,inv_one]⟩
  suffices step : ∀ (N : Subgroup r.ker) [N.Normal] s,
      (∀ g ∈ N, S.deck g.val s = s) → P (Real.log N.index) s by
    refine mono (idx _) (Real.log_le_log (by exact_mod_cast idx_pos _) ?_) s
      (step ⊥ s (by rintro _ rfl; exact S.deck_one _))
    rw [Subgroup.index_bot,S.size_eq]
    exact_mod_cast Nat.card_le_card_of_injective _ (r.ker.subtype_injective)
  intro N
  induction N using (wellFounded_gt (α:=Subgroup r.ker)).induction
  rename_i N ih
  intro _ s hs
  by_cases hn : N = ⊤
  · subst N
    obtain ⟨y,hy⟩ := S.descend_eval T r hr s (fun k hk => hs ⟨k,hk⟩ trivial)
    simpa using base s y hy
  let q := QuotientGroup.mk' N
  obtain ⟨M,x,hM,lt,xx,cx,mz⟩ := enlarge hp hn
  let D (g : r.ker) := S.deck g.val
  have Dmul (g k) y : D g (D k y) = D (g*k) y := (S.deck_mul ..).symm
  have D1 y : D 1 y = y := S.deck_one y
  have eq (a b) (e : q a = q b) : D a s = D b s := by
    have hab : D (b⁻¹*a) s = s := hs _ ((QuotientGroup.eq_one_iff _).mp (by
      change q _ = _; rw [map_mul,map_inv,e,inv_mul_cancel]))
    exact (by rw [Dmul,mul_inv_cancel_left] : D a s = D b (D (b⁻¹*a) s)).trans (congrArg _ hab)
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply mono (add_nonneg (idx M) l2) (idx_lt lt)
  apply split _ (add_nonneg (idx M) l2) s (D x s)
  · refine mono (idx M) (le_add_of_nonneg_right l2) _ (ih M lt _ fun z hz => ?_)
    change D z _ = _
    rw [map_add,Dmul]
    rcases mz z hz with h|h
    · rw [eq z 1 (by rw [h,map_one]), D1, eq (z*x) x (by rw [map_mul,h,one_mul])]
    · rw [eq z x h, eq (z*x) 1 (by rw [map_mul,h,xx,map_one]),D1,add_comm]
  refine root _ (idx M) _ fun i m n => ih M lt _ fun z hz => ?_
  rw [map_mul,deck_iter]
  change D z (D (w^m) _) * S.X.D^[i] (D z (D (w^n) _)) = D (w^m) _ * S.X.D^[i] (D (w^n) _)
  rcases mz z hz with h|h
  · have e (l : ℕ) : D z (D (w^l) (s-D x s)) = D (w^l) (s-D x s) := by
      rw [Dmul,map_sub,map_sub,Dmul,Dmul,
        eq (z*_) (w^l) (by rw [map_mul,h,one_mul]),
        eq (_*x) (w^l*x) (by rw [map_mul,map_mul,h,one_mul,map_mul])]
    rw [e m,e n]
  · have e (l : ℕ) : D z (D (w^l) (s-D x s)) = -D (w^l) (s-D x s) := by
      rw [Dmul,map_sub,map_sub,Dmul,Dmul,neg_sub,
        eq (z*_) (w^l*x) (by rw [map_mul,h,map_mul,cx]),
        eq (z*_*x) (w^l) (by rw [map_mul,map_mul,h,← cx,mul_assoc,xx,mul_one])]
    rw [e m,e n,iter_neg,neg_mul_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
