module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Blocks
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

variable {n m D : ℕ}

/-- Sites plus one external node. -/
abbrev Vertex (n : ℕ) := Option (Fin n)

/-- A directed pair. -/
structure Pair (n : ℕ) where
  i : Vertex n
  j : Vertex n
  ne : i ≠ j

def Pair.support (p : Pair n) : Finset (Vertex n) := {p.i, p.j}

lemma Pair.i_mem (p : Pair n) : p.i ∈ p.support := mem_insert_self ..

lemma Pair.j_mem (p : Pair n) : p.j ∈ p.support := mem_insert_of_mem (mem_singleton_self _)

lemma Pair.card_support (p : Pair n) : p.support.card = 2 := by
  rw [Pair.support, card_insert_of_notMem (by simpa using p.ne), card_singleton]

def linkPair (i : Fin n) : Pair n := ⟨some i, none, Option.some_ne_none _⟩

def Edge.internal (e : Edge n) : Pair n :=
  ⟨some e.i, some e.j, fun h => e.ne (Option.some.inj h)⟩

lemma Edge.internal_site {v : Vertex n} {e : Edge n}
    (h : v ∈ e.internal.support) : ∃ b, v = some (e.atBit b) := by
  rcases mem_insert.mp h with h|h
  · exact ⟨false, h⟩
  · exact ⟨true, mem_singleton.mp h⟩

lemma link_disjoint (i : Fin n) (e : Edge n) (h : some i ∉ e.internal.support) :
    Disjoint (linkPair i).support e.internal.support := by
  rw [Pair.support, disjoint_insert_left, disjoint_singleton_left]
  refine ⟨h, fun hm => ?_⟩
  obtain ⟨_, he⟩ := Edge.internal_site hm
  exact Option.some_ne_none _ he.symm

/-- Graph edge indices. -/
abbrev Idx (D m : ℕ) := Fin D × Fin m

structure Graph (n D m : ℕ) where
  layer : Fin D → Matching n m

namespace Graph
variable (g : Graph n D m)

def edge (a : Idx D m) : Edge n := (g.layer a.1).e a.2

def pair (a : Idx D m) : Pair n := (g.edge a).internal

/-- Edge indices incident to a site. -/
def star (v : Vertex n) : Finset (Idx D m) := univ.filter (fun a => v ∈ (g.pair a).support)

lemma mem_star {v : Vertex n} {a} : a ∈ g.star v ↔ v ∈ (g.pair a).support :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma card_star (v : Vertex n) : (g.star v).card ≤ D := by
  calc
    _ ≤ (univ : Finset (Fin D)).card := ?_
    _ = D := by rw [card_univ, Fintype.card_fin]
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  rintro ⟨d,k⟩ h ⟨d',k'⟩ h' (hd : d = d')
  subst d'
  obtain ⟨b, hb⟩ := Edge.internal_site (g.mem_star.mp h)
  obtain ⟨b', hb'⟩ := Edge.internal_site (g.mem_star.mp h')
  have e : (k,b) = (k',b') := (g.layer d).inj (Option.some.inj (hb.symm.trans hb'))
  rw [(Prod.mk.inj e).1]

def around (s : Finset (Vertex n)) : Finset (Idx D m) := s.biUnion g.star

lemma disjoint {s} {a} (h : a ∉ g.around s) : Disjoint s (g.pair a).support :=
  disjoint_left.mpr fun v hv he => h (mem_biUnion.mpr ⟨v,hv,g.mem_star.mpr he⟩)

lemma card_around (s : Finset (Vertex n)) : (g.around s).card ≤ s.card * D :=
  card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun _ _ => g.card_star _))

end Graph

lemma expect_index (d : Fin D) (f : Idx D m → ℝ) (hf : ∀ a, 0 ≤ f a) :
    𝔼 k, f (d,k) ≤ (∑ a, f a) / m := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let e : Fin m ↪ Idx D m := ⟨fun k => (d,k), fun _ _ h => (Prod.mk.inj h).2⟩
  change ∑ k, f (e k) ≤ _
  rw [← sum_map]
  exact sum_le_univ_sum_of_nonneg hf

lemma Matching.expect_endpoints (M : Matching n m)
    {P : ℕ} (hp : 0 < P) (hn : n = P*m) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    𝔼 k, (f (M.e k).i + f (M.e k).j) ≤ P * 𝔼 i, f i := by
  have hp' : (P : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) = P*m := by rw [hn, Nat.cast_mul]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [hn', ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hp']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let e : Fin m × Bool ↪ Fin n := ⟨_, M.inj⟩
  calc
    _ = ∑ x, f (e x) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => by rw [Fintype.sum_bool]; exact add_comm ..
    _ ≤ _ := by rw [← sum_map]; exact sum_le_univ_sum_of_nonneg hf

/-- Sum bound with a finite exceptional set. -/
lemma sum_charge {I : Type*} (s t : Finset I) (f g : I → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (h : ∀ i ∈ s, f i ≤ g i + v) (h' : ∀ i ∈ s, i ∉ t → f i ≤ g i) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, g i) + t.card * v := by
  classical
  calc
    _ ≤ ∑ i ∈ s, (g i + if i ∈ t then v else (0 : ℝ)) :=
      sum_le_sum fun i hi => by split; exact h i hi; rw [add_zero]; exact h' i hi ‹_›
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card inter_subset_right)) hv

/-- Scale of the prescription objective. -/
def base (L : ℕ) : ℝ := 2 * L

lemma one_le_base (L : ℕ) [NeZero L] : 1 ≤ base L := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  unfold base
  cash

lemma base_pos (L : ℕ) [NeZero L] : 0 < base L := one_pos.trans_le (one_le_base L)

abbrev Script (D m L : ℕ) := Idx D m → Fin L

namespace Seed

variable {L : ℕ} {C : Stage} [C.Full] {Ω : C.Obj}
  (g : Graph n D m) (t : Pair n → Test Ω (Fin L))

/-- Sector for partial prescriptions. -/
def pin (s : Finset (Idx D m)) (y : Script D m L) : Ω.Cut :=
  ⨅ a : ↥s, (t (g.pair a)).block (y a)

def defect (p q : Pair n) (l k : Fin L) : Ω ⟶ₒ Ω :=
  (t p).p l * (t q).p k - (t q).p k * (t p).p l

/-- The local commutator hypothesis for the prescription argument. Two tests
almost commute, *even after* prescribing outcomes away from some seven vertices. -/
structure Local (α : ℝ) : Prop where
  far (p q : Pair n) : Disjoint p.support q.support →
    ∀ l k, defect t p q l k = 0
  near (p q : Pair n) : ∃ z : Finset (Vertex n), z.card = 7 ∧
    ∀ l k s y, (∀ a ∈ s, Disjoint z (g.pair a).support) →
      len ((defect t p q l k).map (pin g t s y)) ≤ α * len (pin g t s y)

private lemma le_block {s a} (ha : a ∈ s) (y) :
    pin g t s y ≤ (t (g.pair a)).block (y a) :=
  iInf_le (fun b : ↥s => (t (g.pair b)).block (y b)) ⟨a,ha⟩

private def Maximal (s : Finset (Idx D m)) (y : Script D m L) : Prop :=
  ∀ s' y', len (pin g t s' y') * base L ^ s'.card ≤ len (pin g t s y) * base L ^ s.card

variable [NeZero L] {α : ℝ} {g t} {s : Finset (Idx D m)} {y : Script D m L}

private lemma delete (h : Maximal g t s y) (u : Finset (Idx D m)) (hu : u.card ≤ 7*D) :
    len (pin g t (s \ u) y) ≤ base L ^ (7*D) * len (pin g t s y) := by
  apply le_of_mul_le_mul_right _ (pow_pos (base_pos L) (s \ u).card)
  rw [mul_comm _ (len (pin g t s y)), mul_assoc, ← pow_add]
  refine (h _ _).trans (mul_le_mul_of_nonneg_left ?_ (len_nonneg _))
  apply pow_le_pow_right₀ (one_le_base L)
  rw [Nat.add_comm, ← card_sdiff_add_card_inter s u]
  exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans hu) _

private lemma insert_bound (h : Maximal g t s y) {a} (ha : a ∉ s) (l) :
    len (pin g t s y ⊓ (t (g.pair a)).block l) * base L ≤ len (pin g t s y) := by
  let y' := Function.update y a l
  have sub : pin g t s y ⊓ (t (g.pair a)).block l ≤ pin g t (insert a s) y' := by
    apply le_iInf
    rintro ⟨b, hb⟩
    change _ ≤ (t (g.pair b)).block (Function.update y a l b)
    rcases mem_insert.mp hb with rfl|hb
    · rw [Function.update_self]
      exact inf_le_right
    · rw [Function.update_of_ne (show b ≠ a from fun e => ha (e ▸ hb))]
      exact inf_le_left.trans (le_block g t hb y)
  apply le_of_mul_le_mul_right _ (pow_pos (base_pos L) s.card)
  refine le_trans ?_ (h (insert a s) y')
  rw [mul_assoc, ← pow_succ', card_insert_of_notMem ha]
  exact mul_le_mul_of_nonneg_right (len_mono sub) (pow_pos (base_pos L) _).le

private lemma defect_len (hα : 0 ≤ α) (loc : Local g t α) (h : Maximal g t s y)
    (p q : Pair n) (l k) :
    len ((defect t p q l k).map (pin g t s y)) ≤
      α * base L ^ (7*D) * len (pin g t s y) := by
  obtain ⟨z, hz, est⟩ := loc.near p q
  let u := g.around z
  have hu : u.card ≤ 7*D := hz ▸ g.card_around z
  have sub : pin g t s y ≤ pin g t (s \ u) y :=
    le_iInf fun a => le_block g t (mem_sdiff.mp a.2).1 y
  rw [mul_assoc]
  refine (len_mono (Hom.map_mono _ sub)).trans
    ((est l k _ y (fun _ ha => g.disjoint (mem_sdiff.mp ha).2)).trans ?_)
  exact mul_le_mul_of_nonneg_left (delete h u hu) hα

private lemma small_leak (hα : 0 ≤ α) (loc : Local g t α) (h : Maximal g t s y)
    (p : Pair n) (l) :
    leak (pin g t s y) ((t p).p l) ≤
      (2 * D) * (α * base L ^ (7*D) * len (pin g t s y)) := by
  let F (a : Idx D m) := len ((defect t p (g.pair a) l (y a)).map (pin g t s y))
  let u := g.around p.support
  have hu : (u.card : ℝ) ≤ 2*D := by
    exact_mod_cast show u.card ≤ 2*D from p.card_support ▸ g.card_around p.support
  let v := α * base L ^ (7*D) * len (pin g t s y)
  have hv : 0 ≤ v := mul_nonneg
    (mul_nonneg hα (pow_pos (base_pos L) _).le) (len_nonneg _)
  have far (a : Idx D m) (_ : a ∈ s) (ha : a ∉ u) : F a ≤ 0 := by
    unfold F
    rw [loc.far _ _ (g.disjoint ha)]
    simp
  calc
    _ ≤ ∑ a : ↥s, gap (((t p).p l).map (pin g t s y)) ((t (g.pair a)).block (y a)) :=
      gap_infMany ..
    _ ≤ ∑ a : ↥s, F a := sum_le_sum fun a _ =>
      Test.gap_block_comm _ _ _ (le_block g t a.2 y) _
    _ = ∑ a ∈ s, F a := sum_attach s F
    _ ≤ (∑ _ ∈ s, (0:ℝ)) + u.card * v :=
      sum_charge _ _ _ _ _ hv (fun _ _ => by rw [zero_add]; exact defect_len hα loc h ..) far
    _ ≤ _ := by
      rw [sum_const_zero, zero_add]
      exact mul_le_mul_of_nonneg_right hu hv

/-- Loss coefficient for prescription. -/
def coeff (L D : ℕ) : ℝ := L * (2 * D) * base L ^ (7*D)

lemma coeff_nonneg (L D : ℕ) : 0 ≤ coeff L D := by unfold coeff base; positivity

private lemma total_leak (hα : 0 ≤ α) (loc : Local g t α) (h : Maximal g t s y)
    (p : Pair n) :
    ∑ l, leak (pin g t s y) ((t p).p l) ≤ coeff L D * α * len (pin g t s y) := by
  refine (sum_le_card_nsmul _ _ _ (fun l _ => small_leak hα loc h p l)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by cash only [] unfold [coeff])

private lemma all_pinned (hα : 0 ≤ α) (loc : Local g t α) (h : Maximal g t s y)
    (hpos : 0 < len (pin g t s y)) (hsmall : coeff L D * α < 1/2) :
    s = univ := by
  refine eq_univ_of_forall fun a => ?_
  by_contra ha
  let p := g.pair a
  let U := pin g t s y
  have sumb : ∑ l, len (U ⊓ (t p).block l) ≤ len U / 2 := by
    apply le_of_mul_le_mul_right _ (base_pos L)
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ _ (fun l _ => insert_bound h ha l)).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    cash only [] unfold [base]
  exact (lt_irrefl (len U)) (((t p).len_le U).trans_lt
    ((add_le_add sumb (total_leak hα loc h p)).trans_lt (by cash only [hpos, hsmall])))

/-- A seed with prescriptions on all graph edges. -/
theorem prescribe (hΩ : Ω.vol = 1) (hα : 0 ≤ α) (loc : Local g t α)
    (hsmall : coeff L D * α < 1/2) :
    ∃ y : Script D m L,
      1 ≤ len (pin g t univ y) * base L ^ (D*m) ∧
      ∀ p, (t p).excess (pin g t univ y) ≤ coeff L D * α * len (pin g t univ y) := by
  let F (x : Finset (Idx D m) × Script D m L) :=
    len (pin g t x.1 x.2) * base L ^ x.1.card
  obtain ⟨⟨s,y⟩, _, max⟩ := exists_max_image univ F univ_nonempty
  have h : Maximal g t s y := fun s' y' => max (s',y') (mem_univ _)
  have low : 1 ≤ len (pin g t s y) * base L ^ s.card := by
    refine le_trans ?_ (h ∅ y)
    rw [pin, iInf_of_empty, card_empty, pow_zero, mul_one]
    exact hΩ.ge
  have pos : 0 < len (pin g t s y) :=
    pos_of_mul_pos_left (one_pos.trans_le low) (pow_pos (base_pos L) _).le
  have := all_pinned hα loc h pos hsmall
  subst s
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at low
  exact ⟨y, low, fun p => ((t p).excess_le _).trans (total_leak hα loc h p)⟩

end Seed

/-! ## Descent in a scalable family -/

/-- Abstract interface to the slope minimization. The mark will mean split inclusion. -/
structure Profile (X : Type*) where
  mass : X → ℝ
  score : X → ℝ
  cost : X → ℝ
  mark : X → Prop
  nonneg (x) : 0 ≤ score x
  le (x) : score x ≤ mass x
  scale (x) (r : ℝ) : 0 < r → ∃ y, mark y ∧ mass y = mass x * r ∧
    score y = score x * r ∧ cost y = cost x * r

namespace Profile
variable {X : Type*} (p : Profile X)

/-- Terminal profile: no significant improvement even with a controlled cost increase. -/
def Terminal (D : ℕ) (ζ : ℝ) (x : X) : Prop :=
  ∀ (y : X) (v : ℝ), p.mass y ≤ v → p.cost y ≤ (p.cost x + D) * v →
    p.score x * p.mass y - ζ * v ≤ p.score y

def growth (D : ℕ) (ζ : ℝ) := 1 + (1 + D)/ζ

def cap (D : ℕ) (ζ : ℝ) := growth D ζ ^ (⌊1/ζ⌋₊ + 1)

variable {ζ : ℝ}

private lemma growth_one (D : ℕ) (hζ : 0 < ζ) : 1 ≤ growth D ζ :=
  le_add_of_nonneg_right (by positivity)

private lemma normalize (x : X) (hx : 0 < p.mass x) {a b : ℝ}
    (hs : p.score x ≤ a * p.mass x) (hc : p.cost x ≤ b * p.mass x) :
    ∃ y, p.mark y ∧ p.mass y = 1 ∧ p.score y ≤ a ∧ p.cost y ≤ b := by
  obtain ⟨y, m, l, s, c⟩ := p.scale x _ (inv_pos.mpr hx)
  rw [mul_inv_cancel₀ hx.ne'] at l
  refine ⟨y, m, l, ?_, ?_⟩
  · rw [s, ← div_eq_mul_inv]
    exact (div_le_iff₀ hx).mpr hs
  · rw [c, ← div_eq_mul_inv]
    exact (div_le_iff₀ hx).mpr hc

private lemma improve (hζ : 0 < ζ) (x : X) (hx : p.mass x = 1)
    {b : ℝ} (hb : 1 ≤ b) (hc : p.cost x ≤ b)
    (h : ¬ p.Terminal D ζ x) :
    ∃ y, p.mark y ∧ p.mass y = 1 ∧ p.score y ≤ p.score x - ζ ∧
      p.cost y ≤ b * growth D ζ := by
  unfold Terminal at h
  push Not at h
  obtain ⟨z,v,hl,hu,hs⟩ := h
  have nn : 0 ≤ p.mass z := (p.nonneg z).trans (p.le z)
  have vnn : 0 ≤ v := nn.trans hl
  have small : ζ*v < p.mass z := by cash only [hs, p.nonneg z, p.le x, hx, nn]
  refine p.normalize z ((mul_nonneg hζ.le vnn).trans_lt small) ?_ ?_
  · cash only [hs, hl, hζ]
  · calc
      _ ≤ (b + D) * v := hu.trans (mul_le_mul_of_nonneg_right (add_le_add hc le_rfl) vnn)
      _ ≤ b * growth D ζ * ζ * v :=
        mul_le_mul_of_nonneg_right (by
          rw [mul_assoc, growth, add_mul 1, div_mul_cancel₀ _ hζ.ne']
          cash only [hb, hζ]) vnn
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left small.le (by cash only [hb, growth_one D hζ])

private lemma descend (D : ℕ) (hζ : 0 < ζ)
    (k : ℕ) (x : X) (mk : p.mark x) (hx : p.mass x = 1)
    {b : ℝ} (hb : 1 ≤ b) (hc : p.cost x ≤ b) (hk : p.score x < ζ*k) :
    ∃ y, p.mark y ∧ p.mass y = 1 ∧ p.score y ≤ p.score x ∧
      p.cost y ≤ b * growth D ζ ^ k ∧ p.Terminal D ζ y := by
  induction k generalizing x b with
  | zero =>
    rw [Nat.cast_zero, mul_zero] at hk
    exact (not_lt_of_ge (p.nonneg x) hk).elim
  | succ k ih =>
    have hg := growth_one D hζ
    by_cases h : p.Terminal D ζ x
    · exact ⟨x, mk, hx, le_rfl, hc.trans (le_mul_of_one_le_right
        (zero_le_one.trans hb) (one_le_pow₀ hg)), h⟩
    obtain ⟨z, m, l, s, c⟩ := p.improve hζ x hx hb hc h
    rw [Nat.cast_succ] at hk
    obtain ⟨y, a, d, e, f, t⟩ := ih z m l (one_le_mul_of_one_le_of_one_le hb hg) c
      (by cash only [s, hk])
    rw [pow_succ', ← mul_assoc]
    exact ⟨y,a,d,e.trans (by cash only [s,hζ]), f,t⟩

/-- From any low-cost seed, a normalized marked terminal point. -/
theorem finish (D : ℕ) (hζ : 0 < ζ) (x : X) (hx : 0 < p.mass x)
    (hc : p.cost x ≤ p.mass x) {a : ℝ} (hs : p.score x ≤ a * p.mass x) :
    ∃ y, p.mark y ∧ p.mass y = 1 ∧ p.score y ≤ a ∧
      p.cost y ≤ cap D ζ ∧ p.Terminal D ζ y := by
  obtain ⟨z, m, l, s, c⟩ := p.normalize x hx hs (b := 1) (by rwa [one_mul])
  have hk : p.score z < ζ * ((⌊1/ζ⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ((p.le z).trans l.le).trans_lt ((div_lt_iff₀' hζ).mp (Nat.lt_floor_add_one _))
  obtain ⟨y, m', l', s', c', t⟩ := p.descend D hζ _ z m l le_rfl c hk
  rw [one_mul] at c'
  exact ⟨y,m',l',s'.trans s,c',t⟩

end Profile

section size
variable {L P : ℕ} {ζ η : ℝ}

/-- Upper bound on the ambient volume, per matching unit. -/
def inflation (L D : ℕ) := 2 * base L ^ D

lemma inflation_one (L D : ℕ) [NeZero L] : 1 ≤ inflation L D :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_base _))

structure Size (D n m : ℕ) (ζ η : ℝ) : Prop where
  many : 7 ≤ n
  swap : (1:ℝ) / n ≤ ζ
  debt : Profile.cap D ζ / m ≤ η
  entropy : Profile.cap D ζ ≤ 2 ^ m

lemma Size.volume [NeZero L] (sz : Size D n m ζ η) {v : ℝ}
    (hv : v / base L ^ (D*m) ≤ Profile.cap D ζ) :
    v ≤ inflation L D ^ m := by
  rw [inflation, mul_pow, ← pow_mul]
  exact (div_le_iff₀ (pow_pos (base_pos L) _)).mp (hv.trans sz.entropy)

theorem choose_size (D : ℕ) (hp : 0 < P) (hζ : 0 < ζ) (hη : 0 < η) :
    ∃ n m, 0 < m ∧ n = P*m ∧ Size D n m ζ η := by
  let b := Profile.cap D ζ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (7:ℝ) (1/ζ)) (max (b/η) b))
  obtain ⟨left,right⟩ := max_le_iff.mp hm.le
  obtain ⟨m7,mζ⟩ := max_le_iff.mp left
  obtain ⟨mη,mb⟩ := max_le_iff.mp right
  have m7' : 7 ≤ m := by exact_mod_cast m7
  have pos : 0 < m := (by decide : 0 < 7).trans_le m7'
  have mn := Nat.le_mul_of_pos_left m hp
  refine ⟨P*m,m,pos,rfl,m7'.trans mn,?_,?_,?_⟩
  · have le := mζ.trans (Nat.cast_le.mpr mn)
    exact (div_le_iff₀ (Nat.cast_pos.mpr (pos.trans_le mn))).mpr ((div_le_iff₀' hζ).mp le)
  · exact (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr ((div_le_iff₀' hη).mp mη)
  · exact mb.trans (by exact_mod_cast Nat.lt_two_pow_self.le)

end size
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
