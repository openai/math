module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Spectrum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Bounded-digit elements and their curves; density bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Polynomial

variable {p : ℕ} [Fact p.Prime] {K V : Type} [Field K] [CharP K p] [Algebra (ZMod p) K]
  [AddCommGroup V] [Module (ZMod p) V]

def chord (t x : K) : K := 1 + x * (t - 1)

omit [Algebra (ZMod p) K] in
lemma chord_frob (t : K) (n i : ℕ) :
    chord t (n : K) ^ p^i = chord (t^(p^i)) n := by
  change iterateFrobenius K p i (1 + _ * _) = _
  rw [map_add, map_mul, map_natCast, map_sub, map_one]
  rfl

def FullRoot (p : ℕ) (t : K) : Prop :=
  t = 1 ∨ ∃ e : ℕ, 0 < e ∧ IsPrimitiveRoot t (p^e - 1)

lemma choose_chord {t : K} (ht : FullRoot p t) (x : ZMod p)
    (hne : chord t (algebraMap (ZMod p) K x) ≠ 0) :
    ∃ n : ℕ, (n : ZMod p) = x ∧ t^n = chord t n := by
  rcases ht with rfl|⟨e,he,h⟩
  · exact ⟨x.val, by simp, by simp [chord]⟩
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpe : 1 < p^e := one_lt_pow₀ hp he.ne'
  have ht : t^(p^e) = t := by
    conv_lhs => rw [← Nat.sub_add_cancel hpe.le, pow_succ, h.pow_eq_one, one_mul]
  have hx : (x.val : K) = algebraMap (ZMod p) K x := by
    rw [← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_zmod_val]
  rw [← hx] at hne
  have hpow : (chord t x.val)^(p^e - 1) = 1 := by
    apply mul_right_cancel₀ hne
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hpe.le, chord_frob, ht]
  have : NeZero (p^e - 1) := ⟨by omega⟩
  obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one hpow
  let n := j + (p^e-1) * ((j : ZMod p) - x).val
  have hn : (n : ZMod p) = x := by
    unfold n
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpe.le, Nat.cast_pow, CharP.cast_eq_zero _ p,
        zero_pow he.ne', Nat.cast_one, ZMod.natCast_zmod_val]
    ring
  refine ⟨n,hn,?_⟩
  rw [← map_natCast (algebraMap (ZMod p) K), hn, ← hx]
  unfold n
  rw [pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one, hj]

lemma parameters {t : K} (ht : FullRoot p t) :
    ∃ s : Set (ZMod p), ∃ n : s → ℕ, 0 ∈ Set.range n ∧ 1 ∈ Set.range n ∧
      Nat.card (ZMod p) ≤ 2 * Nat.card s ∧
      Function.Injective (fun i ↦ (n i : K)) ∧
      ∀ i, t^(n i) = chord t (n i) := by
  let s := {x | chord t (algebraMap (ZMod p) K x) ≠ 0}
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h0 : 0 ∈ s := by simp [s, chord]
  have h1 : 1 ∈ s := by
    simp [s, chord, add_comm (1 : K)]
    rcases ht with rfl|⟨e,he,h⟩
    · exact one_ne_zero
    · exact h.ne_zero (Nat.sub_pos_of_lt (one_lt_pow₀ hp he.ne')).ne'
  have ex (x : s) : ∃ n : ℕ, (x.val = 0 → n = 0) ∧ (x.val = 1 → n = 1) ∧
      (n : ZMod p) = x.val ∧ t^n = chord t n := by
    by_cases h : x.val = 0
    · exact ⟨0, by simp [h,chord]⟩
    by_cases h' : x.val = 1
    · exact ⟨1, by simp [h',chord,add_comm (1 : K)]⟩
    obtain ⟨n,hn⟩ := choose_chord ht x x.property
    exact ⟨n,fun hx ↦ (h hx).elim,fun hx ↦ (h' hx).elim,hn⟩
  choose n hn₀ hn₁ hn ht using ex
  refine ⟨s,n,⟨⟨0,h0⟩, hn₀ _ rfl⟩,⟨⟨1,h1⟩, hn₁ _ rfl⟩, ?_, ?_, ht⟩
  · have hc : sᶜ.ncard ≤ 1 := by
      apply (Set.ncard_le_one sᶜ.toFinite).mpr
      intro x hx y hy
      simp [s,chord] at hx hy
      have hne : t - 1 ≠ 0 := by intro h; simp [h] at hx
      exact (algebraMap (ZMod p) K).injective (mul_right_cancel₀ hne
        (add_left_cancel (hx.trans hy.symm)))
    rw [Nat.card_coe_set_eq]
    have := s.ncard_add_ncard_compl
    have := Nat.card_zmod p
    omega
  · intro i j h
    apply Subtype.ext
    apply (algebraMap (ZMod p) K).injective
    rw [← hn, ← hn, map_natCast, map_natCast]
    exact h

def EigenDigits (D : ℕ) (t : K) (g : GLV (ZMod p) V) : Prop :=
  ∀ μ : K, eig g μ →
    ∃ a : Multiset ℕ, a.card ≤ D ∧ μ = (a.map (fun i ↦ t^(p^i))).prod

variable (K) in
def SmallDigits (D : ℕ) (g : GLV (ZMod p) V) : Prop :=
  ∃ t : K, FullRoot p t ∧ EigenDigits D t g

omit [Algebra (ZMod p) K] in
lemma digit_poly (t : K) (a : Multiset ℕ) :
    ∃ P : K[X], P.natDegree ≤ a.card ∧
      ∀ n : ℕ, t^n = chord t n → (a.map (fun i ↦ t^(p^i))).prod ^ n = P.eval (n : K) := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @cons i a ih =>
      obtain ⟨P,hP,h⟩ := ih
      refine ⟨(1 + X * C (t^(p^i) - 1)) * P, natDegree_mul_le.trans ?_, ?_⟩
      · rw [Multiset.card_cons, add_comm _ 1]
        refine add_le_add ((natDegree_add_le _ _).trans (max_le (by simp) ?_)) hP
        exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero, natDegree_X])
      · intro n hn
        rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, h n hn, eval_mul, eval_add,
          eval_one, eval_mul, eval_X, eval_C, ← pow_mul, mul_comm _ n, pow_mul, hn, chord_frob]
        rfl

variable {D : ℕ} {t : K} {g : GLV (ZMod p) V}

lemma prod_poly (he : EigenDigits D t g) (x : Multiset K) (hx : ∀ μ ∈ x, eig g μ) :
    ∃ P : K[X], P.natDegree ≤ D*x.card ∧
      ∀ n : ℕ, t^n = chord t n → x.prod ^ n = P.eval (n : K) := by
  induction x using Multiset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @cons μ x ih =>
      obtain ⟨P,hP,h⟩ := ih (fun ν h ↦ hx ν (Multiset.mem_cons.mpr (.inr h)))
      obtain ⟨a,ha,rfl⟩ := he μ (hx μ (by simp))
      obtain ⟨Q,hQ,e⟩ := digit_poly (p := p) t a
      refine ⟨Q*P,natDegree_mul_le.trans ?_,?_⟩
      · rw [Multiset.card_cons, mul_add, mul_one, add_comm _ D]
        exact add_le_add (hQ.trans ha) hP
      · intro n hn
        rw [Multiset.prod_cons, mul_pow, h n hn, e n hn, eval_mul]

variable [FiniteDimensional (ZMod p) V] [IsAlgClosed K]
  {d : ℕ} {f : GLV (ZMod p) V → ZMod p}

lemma chord_poly (hm : finrank (ZMod p) V ≤ p) (he : EigenDigits D t g)
    (hf : Low d f) :
    ∃ P : K[X], P.natDegree ≤ (D + finrank (ZMod p) V)*d ∧
      ∀ n : ℕ, t^n = chord t n →
        algebraMap (ZMod p) K (f (g^n)) = P.eval (n : K) := by
  suffices ∀ z ∈ Submodule.span K (freq K g d),
      ∃ P : K[X], P.natDegree ≤ (D + finrank (ZMod p) V)*d ∧
      ∀ n : ℕ, t^n = chord t n → z n = P.eval (n : K) by
    exact this _ (expand K hm g hf)
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih jh =>
      obtain ⟨P,hP,e⟩ := ih
      obtain ⟨Q,hQ,h⟩ := jh
      exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hP hQ),
        fun n hn ↦ by rw [Pi.add_apply, e n hn, h n hn, eval_add]⟩
  | smul c _ _ ih =>
      obtain ⟨P,hP,e⟩ := ih
      refine ⟨C c * P, natDegree_mul_le.trans (by simpa using hP), ?_⟩
      intro n hn
      rw [Pi.smul_apply, e n hn, eval_mul, eval_C, smul_eq_mul]
  | mem z hz =>
      obtain ⟨x,hx,hd,P,hP,e⟩ := hz
      obtain ⟨Q,hQ,h⟩ := prod_poly he x hx
      refine ⟨Q*P,natDegree_mul_le.trans ?_,?_⟩
      · rw [add_mul]
        exact add_le_add (hQ.trans (Nat.mul_le_mul_left _ hd)) hP
      · intro n hn
        rw [e,eval_mul,h n hn]

variable {m : ℕ} {Γ : Subgroup (GLV (ZMod p) V)}

lemma curve_word (hm : finrank (ZMod p) V ≤ m) (hp : m ≤ p)
    (hg : g ∈ Γ) (hs : SmallDigits K D g) :
    ∃ a : Word Γ (2 * (D+m)) 1, g ∈ Set.range a.w := by
  classical
  obtain ⟨t,ht,he⟩ := hs
  obtain ⟨s,n,⟨i₀,h₀⟩,⟨i₁,h₁⟩,hc,hi,hn⟩ := parameters ht
  let w (i : s) := g ^ n i
  have bound {f : GLV (ZMod p) V → ZMod p} {d : ℕ}
      (hf : Low d f) (hne : ∃ i, f (w i) ≠ 0) :
      {i | f (w i) = 0}.ncard ≤ (D+m)*d := by
    obtain ⟨P,hP,e⟩ := chord_poly (hm.trans hp) he hf
    have push (i : s) : P.eval (n i : K) = 0 ↔ f (w i) = 0 := by
      rw [← e _ (hn i)]
      exact map_eq_zero _
    have hz : P ≠ 0 := fun h ↦ by
      obtain ⟨i,hi⟩ := hne
      exact hi ((push i).mp (by simp [h]))
    apply le_trans (Set.ncard_le_ncard_of_injOn (t := P.roots.toFinset)
      _ (fun i h ↦ Multiset.mem_toFinset.mpr <| (mem_roots hz).mpr <| (push i).mpr h) hi.injOn)
    rw [Set.ncard_coe_finset]
    exact ((Multiset.toFinset_card_le _).trans <| (card_roots' _).trans hP).trans (by gcongr)
  have one : w i₀ = 1 := by simp [w,h₀]
  have hit : w i₁ = g := by simp [w,h₁]
  refine ⟨{
    X := s
    w := w
    one := ⟨i₀,one⟩
    mem := fun i ↦ Γ.pow_mem hg _
    bound := ?_
    grid := ?_
  }, ⟨i₁,hit⟩⟩
  · intro f d hf hne
    exact (mul_le_mul' hc (bound hf hne)).trans (le_of_eq (by ring))
  · intro d
    rw [pow_one]
    let L := (D+m)*d+1
    have hL : L ≤ 2*(D+m)*d+1 := by unfold L; rw [mul_assoc]; omega
    rcases le_total L (Set.univ : Set s).ncard with h|h
    · obtain ⟨u,_,hu⟩ := Set.exists_subset_card_eq h
      refine ⟨w '' u, ?_, (Set.ncard_image_le ..).trans (hu.le.trans hL)⟩
      rintro _ ⟨i,rfl⟩ f hf hz
      by_contra he
      have sub : u ⊆ {j | f (w j) = 0} := fun j hj ↦ hz _ ⟨j,hj,rfl⟩
      exact Nat.not_succ_le_self _ <| hu.ge.trans
        ((Set.ncard_le_ncard sub).trans <| bound hf ⟨i,he⟩)
    · refine ⟨Set.range w,subset_hull _ _,?_⟩
      rw [← Set.image_univ]
      exact (Set.ncard_image_le ..).trans (h.trans hL)

theorem large_bounds (m D d : ℕ) :
    ∃ B C : ℕ, d ≤ B ∧ ∀ {p : ℕ} [Fact p.Prime] {K V : Type}
      [Field K] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]
      [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
      {Γ : Subgroup (GLV (ZMod p) V)},
    C < p → m ≤ p → finrank (ZMod p) V ≤ m →
    Γ ≤ Subgroup.closure {g | g ∈ Γ ∧ SmallDigits K D g} →
    Window Γ B C := by
  obtain ⟨B,C,hd,h⟩ := words_bound (m^2) (2 * (D+m)) d
  refine ⟨B,C,hd,?_⟩
  intro p _ K V _ _ _ _ _ _ _ Γ hp hm' hm hg
  have hgen : Generated Γ (2 * (D+m)) :=
    hg.trans (Subgroup.closure_mono fun _ h ↦ curve_word hm hm' h.1 h.2)
  exact h (by rwa [Nat.card_zmod]) (by gcongr) hgen

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
