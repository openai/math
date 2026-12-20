module
public import OAI.NumberTheory.BSD.C04.G.P.Plan
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts
public import OAI.NumberTheory.BSD.C04.G.Planner.Schedule
import Mathlib.Logic.Equiv.Fintype

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}

variable (r) (j : r.J) (i : Fin b.D)

/-- Number of candidates per block. -/
def quota : ℕ := ⌊r.K j i / (r.k + 4 : ℝ) / r.eps⌋₊

lemma quota_upper : r.quota j i * r.eps ≤ r.K j i / (r.k + 4 : ℝ) := by
  unfold quota
  money

lemma quota_room : r.k * (r.quota j i + r.N^6) ≤ r.count i := by
  money only [r.quota_upper j i, (r.K_bounds j i).1]

private lemma quota_real (K e k : ℝ) (hk : 1 ≤ k) (he : 0 < e)
    (hK : k^2 * e ≤ K) :
    K * (1 - 5/k) ≤ (⌊K / (k+4) / e⌋₊ : ℝ) * (k * e) := by
  calc
    _ ≤ (K / (k+4) / e - 1) * (k * e) := by
      have : 0 < k := by money
      field_simp
      money
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by money)
      exact (Nat.sub_one_lt_floor _).le

lemma quota_lower : r.K j i * (1 - 5 / r.k) ≤ r.quota j i * (r.k * r.eps) :=
  quota_real _ _ _ (by money) (by money) (by money)

/-- Total number of candidates per axis, multiplied by ε;
product lower bound with small overall loss. -/
lemma quota_prod :
    r.mult j 0 * (1 - b.D * (5 / (r.k:ℝ))) ≤
    (∏ i, (r.quota j i:ℝ)) * (r.k * r.eps)^b.D := by
  calc
    _ ≤ ∏ i : Fin b.D, r.K j i * (1 - 5 / r.k) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mult_zero]
      refine mul_le_mul_of_nonneg_left ?_ (r.mult_pos ..).le
      rw [sub_eq_add_neg 1, ← mul_neg, sub_eq_add_neg]
      exact one_add_mul_le_pow (by money) _
    _ ≤ ∏ i, (r.quota j i:ℝ) * (r.k * r.eps) :=
      prod_le_prod₀ (by intros; money) (fun _ _ ↦ r.quota_lower ..)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

def maxGrant (I : ℝ) : ℕ :=
  if (r.N:ℝ) ≤ I then ⌊(1-r.eps) * I / r.eps⌋₊ else 0

private lemma maxGrant_valid (I : ℝ) {c : ℕ} (hc : 0 < c) (hc' : c ≤ r.maxGrant I) :
    (r.N:ℝ) ≤ I ∧ c * r.eps ≤ (1 - r.eps) * I := by
  unfold maxGrant at hc'
  split at hc' <;> money

private lemma maxGrant_lower (I : ℝ) :
    (1 - r.eps) * I - r.N ≤ r.maxGrant I * r.eps := by
  unfold maxGrant
  split
  · rw [← div_le_iff₀ r.eps_pos]
    refine le_trans ?_ (Nat.sub_one_lt_floor _).le
    rw [sub_div]
    gcongr; money
  · money

/-- Allocation to slots in a block. -/
def grants (I : Fin (r.N^6) → ℝ) : Fin (r.N^6) → ℕ :=
  PlanAux.trim (fun h ↦ r.maxGrant (I h)) (r.quota j i)

private lemma budget_slack :
    r.K j i / (r.k+4:ℝ) ≤
      (1-r.eps) * (r.K j i / (r.k+3:ℝ)) - (r.N:ℝ)^6 * r.N := by
  field_simp
  have h₁ : r.eps * ((r.k:ℝ)+4) ≤ 1/2 := by money
  have h₂ : ((r.k:ℝ)+4) * ((r.k:ℝ)+3) * ((r.N:ℝ)^6 * r.N) ≤ r.K j i / 2 := by money
  nlinarith [mul_le_mul_of_nonneg_right h₁ (r.K_pos j i).le]

lemma grants_spec (I : Fin (r.N^6) → ℝ)
    (h : r.K j i / (r.k + 3:ℝ) ≤ ∑ t, I t) :
    ∑ t, r.grants j i I t = r.quota j i ∧
      ∀ t, 0 < r.grants j i I t →
        (r.N:ℝ) ≤ I t ∧ r.grants j i I t * r.eps ≤ (1 - r.eps) * I t := by
  have hq : r.quota j i ≤ ∑ t, r.maxGrant (I t) := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    apply le_of_mul_le_mul_right _ r.eps_pos
    calc
      _ ≤ _ := (r.quota_upper j i).trans (r.budget_slack ..)
      _ ≤ ∑ t, ((1 - r.eps) * I t - r.N) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        gcongr; money
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun _ _ ↦ r.maxGrant_lower _
  obtain ⟨h1,h2⟩ := PlanAux.trim_spec _ _ hq
  exact ⟨h2, fun t ht ↦ r.maxGrant_valid _ ht (h1 t)⟩

lemma mean_less_spill (mom : r.Moments j) :
    (1 - 1/(r.k:ℝ)^2) * r.m j ≤ r.mean j - 2*b.D*r.eps*r.vprod j := by
  rw [sub_mul, one_mul]
  money only [mom.1]

lemma budget_of_mean (mom : r.Moments j) :
    r.K j i / (r.k + 3:ℝ) ≤ (r.T:ℝ)^2 / (2 * r.sd j ^ 2) *
      (1 / (r.k + 2:ℝ) *
        (2 / r.v j i * (r.mean j - 2*b.D*r.eps*r.vprod j))) := by
  have hs : 0 < r.sd j := by money only [mom.2]
  have hk : 0 < (r.k:ℝ) := by money
  have hv := r.v_pos j i
  have hm := r.mean_less_spill j mom
  have hs' : r.sd j ≤ (1 + 1/(r.k:ℝ)^2) * r.sigma j := by
    rw [add_mul, one_mul]
    money only [mom.2]
  calc
    _ ≤ (r.T:ℝ)^2 / (2 * ((1 + 1/(r.k:ℝ)^2)*r.sigma j)^2) *
        (1 / (r.k+2:ℝ) * (2 / r.v j i * ((1 - 1/(r.k:ℝ)^2)*r.m j))) := by
      rw [mul_pow, sigma_sq]
      unfold K m
      have := r.vprod_pos j
      have := r.nu_pos
      have := r.mu_pos
      have := r.T_pos
      field_simp
      ring_nf
      money only
    _ ≤ _ := by gcongr; money


/-! ## Balanced plans -/

variable {r j}

/-- The block of a slot. -/
abbrev blockOf (p : r.Pos) : Fin r.k := (ofLex p).1

/-- The offset of a slot. -/
abbrev offOf (p : r.Pos) : r.Offset := (ofLex p).2

lemma block_mono : Monotone (blockOf (r := r)) := by
  intro p q hpq
  rcases Prod.Lex.toLex_le_toLex.mp hpq with h|⟨h,-⟩
  · exact h.le
  · exact h.le

namespace Plan

variable (P : r.Plan j)

/-- Balanced candidate counts. -/
def Balanced : Prop :=
  ∀ bin i v, ∑ t, P.cap bin i (toLex (v,t)) = r.quota j i

variable {P}

/-- Selected blocks. -/
def Choice.blocks (c : P.Choice) : r.Blocks :=
  fun i ↦ blockOf (c.pos i)

/-- Coarse grouping of choices. -/
def Choice.group (c : P.Choice) : Fin r.n × r.Blocks :=
  (c.bin, c.blocks)

lemma Balanced.group_card (hP : P.Balanced) (g : Fin r.n × r.Blocks) :
    #{c : P.Choice | c.group = g} = ∏ i, r.quota j i := by

  rcases g with ⟨bin,u⟩
  let α := (i : Fin b.D) → Σ t : r.Offset, Fin (P.cap bin i (toLex (u i,t)))
  let f : α → P.Choice := fun x ↦
    { bin := bin
      pos := fun i ↦ toLex (u i,(x i).1)
      who := fun i ↦ (x i).2.val
      who_lt := fun i ↦ (x i).2.isLt }
  have hc : #(univ : Finset α) = ∏ i, r.quota j i := by
    simp [α, Fintype.card_pi, hP _ _ _]
  rw [← hc]
  symm
  refine card_bij (fun x _ ↦ f x) (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_ ?_
  · intro x _ y _ h
    funext i
    have h₁ : (x i).1 = (y i).1 := congrArg (fun c : P.Choice ↦ offOf (c.pos i)) h
    have h₂ : (x i).2.val = (y i).2.val := congrArg (fun c : P.Choice ↦ c.who i) h
    generalize x i = a, y i = b at *
    cases a; cases b; cases h₁
    exact congrArg (Sigma.mk _) (Fin.ext h₂)
  · intro c hc'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_filter.mp hc').2
    exact ⟨fun i ↦ ⟨offOf (c.pos i),c.who i,c.who_lt i⟩, mem_univ _, rfl⟩


/-! ## Token labels -/

def naming {i : Fin b.D} (cap : r.Pos → ℕ) : r.Pos → ℕ → r.Label i :=
  Classical.epsilon fun name ↦ ∀ p t, t ≤ cap p → ∀ q u, u ≤ cap q →
    name p t = name q u → p = q ∧ t = u

/-- Label assignment to all tokens. -/
def name (P : r.Plan j) (bin : Fin r.n) (i : Fin b.D) : r.Pos → ℕ → r.Label i :=
  naming (P.cap bin i)

variable {i}

lemma Balanced.name_injective (hP : P.Balanced)
    {bin : Fin r.n} {p q : r.Pos} {t u : ℕ}
    (ht : t ≤ P.cap bin i p) (hu : u ≤ P.cap bin i q)
    (h : P.name bin i p t = P.name bin i q u) : p = q ∧ t = u := by
  let c := P.cap bin i
  let X := Σ p, Fin (c p + 1)
  have hc : Fintype.card X ≤ Fintype.card (r.Label i) := by
    simp only [X, Fintype.card_sigma, Label, Fintype.card_fin]
    rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
    simpa only [c, sum_add_distrib, hP _ _ _, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, mul_add] using r.quota_room j i
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hc
  unfold name naming at h
  refine Classical.epsilon_spec
    (p := fun f : r.Pos → ℕ → r.Label i ↦ ∀ p t, t ≤ c p → ∀ q u, u ≤ c q →
      f p t = f q u → p = q ∧ t = u)
    ?_ p t ht q u hu h
  refine ⟨fun p t ↦ if ht : t ≤ c p then e ⟨p,t,Nat.lt_succ_of_le ht⟩ else 0, ?_⟩
  intro p t ht q u hu h
  simp only [dite_eq_left ht, dite_eq_left hu] at h
  have he := e.injective h
  exact ⟨congrArg Sigma.fst he, congrArg (fun x : X ↦ x.2.val) he⟩

lemma name_bin {bin bin' : Fin r.n} (h : i ≠ 0 → bin = bin') :
    P.name bin i = P.name bin' i := by
  obtain rfl | hi := eq_or_ne i 0
  · unfold name; rw [P.cap_zero bin bin']
  · rw [h hi]

end Plan

/-! ## Trace through one axis -/

variable (r)

/-- Local search plan at an axis, in one factor.
Slots through the selected one have been queried. -/
@[ext]
structure Track (i : Fin b.D) where
  pos : r.Pos
  label : r.Label i
  query : r.Pos → r.Label i

variable {r i}

namespace Track

/-- Validity: queries at distinct labels, only the selected slot
possibly querying the selected label. -/
structure Good (t : r.Track i) : Prop where
  inj : Injective t.query
  only_pos {p} : t.query p = t.label → p = t.pos

variable [r.Room]

/-- A label permutation matching as many queries as possible. -/
def perm (t : r.Track i) : Equiv.Perm (r.Label i) :=
  Classical.epsilon fun π ↦ π (r.star i) = t.label ∧
    ∀ p, t.query p ≠ t.label →
      π (r.tags i (some ((blockOf p).castSucc, offOf p))) = t.query p

lemma Good.perm_spec {t : r.Track i} (ht : t.Good) :
    t.perm (r.star i) = t.label ∧
    ∀ p, t.query p ≠ t.label →
      t.perm (r.tags i (some ((blockOf p).castSucc, offOf p))) = t.query p := by
  let X := {p : r.Pos // t.query p ≠ t.label}
  let slot (p : X) := ((blockOf p.1).castSucc, offOf p.1)
  have hs : Injective slot :=
    fun _ _ h ↦ Subtype.ext (ofLex.injective (Prod.ext
      (Fin.castSucc_injective _ (congrArg Prod.fst h)) (Prod.mk.inj h).2))
  let f := r.tags i ∘ Option.map slot
  have hf : Injective f := (r.tags i).injective.comp (Option.map_injective hs)
  let g (x : Option X) := x.elim t.label (fun p ↦ t.query p.1)
  have hg : Injective g := by
    rintro (_|p) (_|q) h
    · rfl
    · exact (q.2 h.symm).elim
    · exact (p.2 h).elim
    · exact congrArg some (Subtype.ext (ht.inj h))
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  unfold perm
  exact Classical.epsilon_spec
    (p := fun π : Equiv.Perm (r.Label i) ↦ π (r.star i) = t.label ∧
      ∀ p, t.query p ≠ t.label →
        π (r.tags i (some ((blockOf p).castSucc, offOf p))) = t.query p)
    ⟨π,hπ none,fun p hp ↦ hπ (some ⟨p,hp⟩)⟩

end Track


namespace Plan

variable {P : r.Plan j}

/-- Selected labels. -/
def Choice.labels (c : P.Choice) (i : Fin b.D) : r.Label i :=
  P.name c.bin i (c.pos i) (c.who i)

/-- Trace in the given factor. -/
def Leaf.track (l : P.Leaf) (f : Fin r.copies) (i : Fin b.D) : r.Track i where
  pos := l.choice.pos i
  label := l.choice.labels i
  query p := P.name l.choice.bin i p (l.tok i p f)

lemma Balanced.query_selected_iff (hP : P.Balanced) (l : P.Leaf) (f) (i) (p) :
    (l.track f i).query p = (l.track f i).label ↔ l.win i p f := by
  constructor
  · exact hP.name_injective (l.tok_le _ _ _) (l.choice.who_lt _).le
  · rintro ⟨rfl,h⟩
    exact congrArg (P.name _ _ _) h

lemma Balanced.track_good (hP : P.Balanced) (l : P.Leaf) (f) (i) :
    (l.track f i).Good where
  inj _ _ h := (hP.name_injective (l.tok_le ..) (l.tok_le ..) h).1
  only_pos h := ((hP.query_selected_iff ..).mp h).1

variable {l l' : P.Leaf}

lemma Leaf.Match.track_eq (m : l.Match l' i)
    (hb : i ≠ 0 → l.choice.bin = l'.choice.bin) (f) :
    l.track f i = l'.track f i := by
  unfold track Choice.labels
  rw [name_bin hb, m.pos, m.who, m.tok]

lemma Leaf.query_eq {f : Fin r.copies} {p : r.Pos}
    (hb : i ≠ 0 → l.choice.bin = l'.choice.bin)
    (h : l.tok i p f = l'.tok i p f) :
    (l.track f i).query p = (l'.track f i).query p := by
  simp only [track, name_bin hb, h]

end Plan

end OAI.NumberTheory.BSD.C04.G.Round
