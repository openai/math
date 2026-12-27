module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.DepositRun

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

namespace Token

variable {W : Type} [CommRing W] [Shop W] (P : Purse W) (D : ℕ) (b : W) (z : ℕ → W)

structure Good (s : ℕ) (u : Set (Test W)) (c : ℕ → W) : Prop where
  zero : c 0 = b
  width (k) : Small (c k) (P.bound s)
  color : ∀ t ∈ u, Color t D b z s c

variable {P D b z}

lemma Good.mono {s u c} (g : Good P D b z s u c) {v} (h : v ⊆ u) :
    Good P D b z s v c :=
  ⟨g.zero,g.width,fun _ e => g.color _ (h e)⟩

variable (P D) (one : Small (1:W) 1) (hb : Small b 1) (hz : ∀ s, Paid s → Small (z s) 1)

include hb hz

lemma leaf_good {s} (hs : s < 1000000) (u) :
    Good P D b z s u (leaf b z s) := by
  refine ⟨leaf_zero .., ?_, fun t _ => color_leaf hs t⟩
  intro k
  unfold leaf
  split
  · exact hb.mono (P.bound_ge _)
  split
  · rename_i h
    exact (hz s ⟨h.2,hs⟩).mono (P.bound_ge _)
  · exact Shop.zero.mono (P.bp _).le

include one

lemma step (s) (u) (c : ℕ → ℕ → W) (h : ∀ i < s, Good P D b z i u (c i)) :
    tickets.Buys (P.spent (s+1)-P.spent s) (fun v => ∃ x, Good P D b z s (u ∩ v) x) := by
  rcases lt_or_ge s 1000000 with hs|hs
  · exact .pure (le_trans (by positivity) (P.spend s)) ⟨_,leaf_good P D hb hz hs _⟩
  let n : Node := ⟨s,hs⟩
  have r := run_deposits n.knob (P.knob n) (P.card n)
    (P.word_fits n one (fun i e => (h i e).width))
  refine (r.buys.le (P.pay n)).map ?_
  rintro v ⟨H,card,w,V⟩
  refine ⟨n.update H b,n.update_zero H,P.small_update n H hb card w,?_⟩
  intro t ht
  exact Node.color_update (fun i hi => (h i hi).zero)
    (fun i hi => (h i hi).color t ht.1) (V t ht.2)

lemma table (s) :
    tickets.Buys (P.spent s) (fun u => ∀ i < s, ∃ x, Good P D b z i u x) := by
  induction s with
  | zero => exact .pure (by simp) (by simp)
  | succ s ih =>
    refine ih.bind ?_
    intro u h
    choose! c hc using h
    refine (step P D one hb hz s u c hc).map ?_
    intro v hv i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with e|rfl
    · exact ⟨_, (hc i e).mono Set.inter_subset_left⟩
    · exact hv

theorem run {m} (hm : 0 < m) (hd : P.N ^ expense ≤ (D:ℝ)) :
    tickets.Buys (1/P.N) (fun u =>
      ∃ y, Small (y - (D:W)^root m * b) ((D:ℝ)^root m / P.N) ∧
        ∀ t ∈ u, t b ^ 2 = t b → Valid m D (t b) (fun s => t (z s)) (t y)) := by
  refine ((table P D one hb hz (root m+1)).le (P.spent_le _)).map ?_
  intro u h
  obtain ⟨c,g⟩ := h (root m) (Nat.lt_succ_self _)
  refine ⟨trunc D (root m) m c, ?_, fun t ht => (g.color t ht).valid hm g.zero⟩
  rw [← g.zero]
  exact (small_trunc ((one_le_pow₀ P.one).trans hd)
    (root_ge m) (P.bp _).le g.width).mono (P.tail hd hm)

end Token

@[expose] public section

open Token

theorem uniform_token :
    ∃ c : ℕ, ∀ {W : Type} [CommRing W] [Shop W],
      Small (1:W) 1 → ∀ (b : W) (z : ℕ → W),
      Small b 1 → (∀ s, Paid s → Small (z s) 1) →
      ∀ {m}, 0 < m → ∀ {N}, base W ≤ N → c ≤ N →
      ∀ {D : ℕ}, N ^ c ≤ (D:ℝ) →
      tickets.Buys (1/N) (fun u =>
        ∃ y, Small (y - (D:W)^root m * b) ((D:ℝ)^root m / N) ∧
          ∀ t ∈ u, t b ^ 2 = t b → Valid m D (t b) (fun s => t (z s)) (t y)) := by
  use expense
  intro W _ _ one b z hb hz m hm N hn he D hd
  exact Token.run ⟨N,hn,(Nat.cast_le.mpr C_le).trans he⟩ D one hb hz hm hd

def tokenCost := uniform_token.choose

theorem tokenGate {W : Type} [CommRing W] [Shop W]
    (one : Small (1:W) 1) {b} {z : ℕ → W} (hb : Small b 1) (hz : ∀ s, Paid s → Small (z s) 1)
    {m} (hm : 0 < m) {N} (hn : base W ≤ N) (he : tokenCost ≤ N)
    {D : ℕ} (hd : N ^ tokenCost ≤ (D:ℝ)) :
    tickets.Buys (1/N) (fun u =>
      ∃ y, Small (y - (D:W)^root m * b) ((D:ℝ)^root m / N) ∧
        ∀ t ∈ u, t b ^ 2 = t b → Valid m D (t b) (fun s => t (z s)) (t y)) :=
  uniform_token.choose_spec one b z hb hz hm hn he hd

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
