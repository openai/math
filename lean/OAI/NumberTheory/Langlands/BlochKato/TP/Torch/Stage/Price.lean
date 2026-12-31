module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Stage.Sheet
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Scene entropy

Outer price of a germ set: infimum of normalized log cardinals
of finite internal supersets. Inner version and attainment for nested sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

namespace Stage

variable {u : Ultrafilter ℕ} {α β : Type} {g : ℕ} {X Y : Set (Lens u α)} {c d : ℝ}

def pile (u : Ultrafilter ℕ) (A : ℕ → Finset α) : Set (Lens u α) :=
  sheet u (fun n => ↑(A n))

lemma mem_pile {A : ℕ → Finset α} {x : ℕ → α} :
    (↑x : Lens u α) ∈ pile u A ↔ ∀ᶠ n in u, x n ∈ A n := Iff.rfl

lemma pile_sub {A B : ℕ → Finset α} :
    pile u A ⊆ pile u B ↔ ∀ᶠ n in u, A n ⊆ B n := sheet_sub

def wt (g n : ℕ) : ℝ := (n.factorial : ℝ) ^ (g+1)

lemma wt_pos (g n : ℕ) : 0 < wt g n :=
  pow_pos (Nat.cast_pos.mpr n.factorial_pos) _

def Ticket (g : ℕ) (X : Set (Lens u α)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ A, X ⊆ pile u A ∧ ∀ᶠ n in u, ((A n).card : ℝ) ≤ Real.exp (wt g n * c)

/-- We only use price for sets this small. -/
def SmallEnough (g : ℕ) (X : Set (Lens u α)) : Prop :=
  ∃ c, Ticket g X c

def price (g : ℕ) (X : Set (Lens u α)) : ℝ :=
  sInf { c | Ticket g X c }

lemma Ticket.sub (h : Ticket g Y c) (sub : X ⊆ Y) : Ticket g X c := by
  obtain ⟨hc, A, ha, he⟩ := h
  exact ⟨hc, A, sub.trans ha, he⟩

lemma Ticket.up (h : Ticket g X c) (hcd : c ≤ d) : Ticket g X d := by
  obtain ⟨hc, A, ha, he⟩ := h
  refine ⟨hc.trans hcd, A, ha, ?_⟩
  filter_upwards [he] with n hn
  exact hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcd (wt_pos g n).le))

lemma Ticket.small (h : Ticket g X c) : SmallEnough g X := ⟨_, h⟩

lemma Ticket.price_le (h : Ticket g X c) : price g X ≤ c :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ h

lemma SmallEnough.sub (h : SmallEnough g Y) (sub : X ⊆ Y) : SmallEnough g X := by
  obtain ⟨_, hc⟩ := h
  exact ⟨_, hc.sub sub⟩

lemma SmallEnough.ticket (h : SmallEnough g X) (hc : price g X < c) : Ticket g X c := by
  obtain ⟨x, hx, e⟩ := exists_lt_of_csInf_lt (s := { c | Ticket g X c }) h hc
  exact Ticket.up hx e.le

lemma price_nonneg (h : SmallEnough g X) : 0 ≤ price g X :=
  le_csInf h (fun _ hx => hx.1)

lemma price_mono (h : SmallEnough g Y) (sub : X ⊆ Y) : price g X ≤ price g Y :=
  le_csInf h fun _ hx => (Ticket.sub hx sub).price_le

lemma ticket_singleton (g : ℕ) (x : Lens u α) : Ticket g ({x} : Set (Lens u α)) 0 := by
  induction x using Germ.inductionOn with
  | _ x =>
    refine ⟨le_rfl, fun n => {x n}, Set.singleton_subset_iff.2 (mem_pile.2 ?_), ?_⟩
    · simp
    · simp

lemma pile_image [DecidableEq β] (A : ℕ → Finset α) (f : ℕ → α → β) :
    pile u (fun n => (A n).image (f n)) = send u f '' pile u A := by
  simp only [pile, Finset.coe_image, sheet_image]

lemma Ticket.image (h : Ticket g X c) (f : ℕ → α → β) :
    Ticket g (send u f '' X) c := by
  classical
  obtain ⟨hc, A, ha, he⟩ := h
  refine ⟨hc, fun n => (A n).image (f n), ?_, ?_⟩
  · rw [pile_image]
    exact Set.image_mono ha
  · filter_upwards [he] with n hn
    exact (Nat.cast_le.mpr Finset.card_image_le).trans hn

lemma SmallEnough.image (h : SmallEnough g X) (f : ℕ → α → β) : SmallEnough g (send u f '' X) := by
  obtain ⟨_, hc⟩ := h
  exact (hc.image _).small

lemma price_image_le (h : SmallEnough g X) (f : ℕ → α → β) :
    price g (send u f '' X) ≤ price g X :=
  le_csInf h fun _ hx => (Ticket.image hx _).price_le


lemma tendsto_price_iInter (hu : (u : Filter ℕ) ≤ atTop)
    {Xs : ℕ → Set (Lens u α)} (ha : Antitone Xs) (hx : ∀ i, Nested (Xs i))
    (hs : ∀ i, SmallEnough g (Xs i)) :
    Tendsto (fun i => price g (Xs i)) atTop (nhds (price g (⋂ i, Xs i))) := by
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun i =>
    h.trans_le (price_mono (hs i) (Set.iInter_subset _ i)), ?_⟩
  intro c hc
  obtain ⟨b, hb, e⟩ := exists_between hc
  obtain ⟨hb0, A, hA, he⟩ := ((hs 0).sub (Set.iInter_subset Xs 0)).ticket hb
  obtain ⟨i, hi⟩ := compact_nested hu hx ha hA
  filter_upwards [eventually_ge_atTop i] with j hj
  exact lt_of_le_of_lt (Ticket.price_le ⟨hb0, A, (ha hj).trans hi, he⟩) e

/-- Lower bound on internal cardinality. -/
def Brim (u : Ultrafilter ℕ) (g : ℕ) (A : ℕ → Finset α) (c : ℝ) : Prop :=
  ∀ b < c, ∀ᶠ n in u, Real.exp (wt g n * b) ≤ ((A n).card : ℝ)

lemma Brim.le_price {A : ℕ → Finset α} (h : Brim u g A c)
    (sub : pile u A ⊆ X) (hs : SmallEnough g X) : c ≤ price g X := by
  by_contra! hb
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  obtain ⟨e, he, he'⟩ := exists_between hd'
  obtain ⟨_, B, hB, ht⟩ := hs.ticket hd
  obtain ⟨n, h1, h2, h3⟩ := ((h _ he').and ((pile_sub.1 (sub.trans hB)).and ht)).exists
  have hh := h1.trans ((Nat.cast_le.mpr (Finset.card_le_card h2)).trans h3)
  exact not_lt_of_ge hh (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left he (wt_pos g n)))

lemma ticket_of_card (hne : X.Nonempty) {A : ℕ → Finset α} (sub : X ⊆ pile u A)
    (h : ∀ᶠ n in u, ((A n).card : ℝ) ≤ Real.exp (wt g n * c)) : Ticket g X c := by
  refine ⟨?_, A, sub, h⟩
  obtain ⟨x, hx⟩ := hne
  induction x using Germ.inductionOn
  obtain ⟨n, hn, he⟩ := ((mem_pile.1 (sub hx)).and h).exists
  have hl : 1 ≤ (A n).card := Finset.card_pos.mpr ⟨_, hn⟩
  have hh := Real.one_le_exp_iff.mp (le_trans (by exact_mod_cast hl) he)
  exact nonneg_of_mul_nonneg_right hh (wt_pos g n)


lemma attained (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Nested X) (hs : SmallEnough g X) (hne : X.Nonempty) :
    ∃ A, pile u A ⊆ X ∧ Brim u g A (price g X) := by
  classical
  obtain ⟨S, ha, hS⟩ := hx
  obtain ⟨_, _, B, hB, _⟩ := hs
  obtain ⟨c, _, hc, ct⟩ := exists_seq_strictMono_tendsto (price g X)
  let A (i n : ℕ) := (B n).filter (· ∈ S i n)
  have step (i : ℕ) : ∀ᶠ n in u, Real.exp (wt g n * c i) < ((A i n).card : ℝ) := by
    by_contra! he
    have ht : Ticket g X (c i) := by
      refine ticket_of_card hne (A := A i) ?_ he
      simp only [pile, A, Finset.coe_filter, Set.ofPred_and, Set.ofPred_mem_eq, sheet_inter]
      exact Set.subset_inter hB (hS ▸ Set.iInter_subset _ i)
    exact (hc i).not_ge ht.price_le
  obtain ⟨k, kt, ke⟩ := diagonal hu step
  refine ⟨fun n => A (k n) n, ?_, fun b hb => ?_⟩
  · rw [hS]
    refine Set.subset_iInter fun i => sheet_sub.2 ?_
    filter_upwards [kt.eventually (eventually_ge_atTop i)] with n hn
    exact fun _ hz => ha hn n (Finset.mem_filter.mp hz).2
  · filter_upwards [ke, (ct.comp kt).eventually (lt_mem_nhds hb)] with n hn he
    exact le_of_lt ((Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left he (wt_pos g n))).trans hn)

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
