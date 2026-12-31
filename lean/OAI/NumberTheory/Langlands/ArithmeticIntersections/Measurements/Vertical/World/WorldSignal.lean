module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldPurchase

/-!
Core signal operations and reading predicates (no pricing assumptions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

theorem Here.extend (h : u.Here t Z) (hs : u ≤ v) : v.Here t Z := by
  filter_upwards [h, World.sub hs, u.good, v.good] with _ h h' hu hv
  exact h.extend h' hu hv

theorem Here.market (h : w.Here t Z) :
    ∀ᶠ i in w.market, i.k.Here t (Z i.n) :=
  market_iff.mpr (w.cash_le.mono fun _ => h.extend)

theorem Here.congr (h : w.Here t Y) (he : ∀ᶠ n in D.U, Y n = Z n) : w.Here t Z :=
  (Eventually.and h he).mono fun _ g => g.2 ▸ g.1

theorem Here.neg (h : w.Here t Z) : w.Here t (-Z) :=
  Eventually.mono h fun _ h => h.neg

theorem Here.pow (h : w.Here t Z) (k : ℕ) : w.Here t (Z^k) :=
  Eventually.mono h fun _ h => h.pow k

theorem Here.add (h : w.Here t Y) (h' : w.Here t Z) : w.Here t (Y + Z) :=
  (Eventually.and h h').mono fun _ g => g.1.add g.2

theorem Here.sub (h : w.Here t Y) (h' : w.Here t Z) : w.Here t (Y - Z) :=
  (Eventually.and h h').mono fun _ g => g.1.sub g.2

theorem Here.mul (h : w.Here t Y) (h' : w.Here t Z) : w.Here t (Y * Z) :=
  (Eventually.and h h').mono fun _ g => g.1.mul g.2

theorem LiveAt.extend (h : u.LiveAt t Z) (hs : u ≤ v) : v.LiveAt t Z := by
  filter_upwards [h, World.sub hs, u.good, v.good] with _ h h' hu hv
  exact h.extend h' hu hv

theorem LiveAt.market (h : w.LiveAt t Z) :
    ∀ᶠ i in w.market, i.k.Live t (Z i.n) :=
  market_iff.mpr (w.cash_le.mono fun _ => h.extend)

theorem LiveAt.congr (h : w.LiveAt t Y) (he : ∀ᶠ n in D.U, Y n = Z n) : w.LiveAt t Z :=
  (Eventually.and h he).mono fun _ g => g.2 ▸ g.1

theorem LiveAt.neg (h : w.LiveAt t Z) : w.LiveAt t (-Z) :=
  Eventually.mono h fun _ h => h.neg

theorem LiveAt.pow (h : w.LiveAt t Z) (k : ℕ) : w.LiveAt t (Z^k) :=
  Eventually.mono h fun _ h => h.pow k

theorem LiveAt.add (h : w.LiveAt t Y) (h' : w.LiveAt t Z) : w.LiveAt t (Y + Z) :=
  (Eventually.and h h').mono fun _ g => g.1.add g.2

theorem LiveAt.sub (h : w.LiveAt t Y) (h' : w.LiveAt t Z) : w.LiveAt t (Y - Z) :=
  (Eventually.and h h').mono fun _ g => g.1.sub g.2

theorem LiveAt.mul (h : w.LiveAt t Y) (h' : w.LiveAt t Z) : w.LiveAt t (Y * Z) :=
  (Eventually.and h h').mono fun _ g => g.1.mul g.2

theorem Open.extend (h : u.Open Z) (hs : u ≤ v) : v.Open Z := by
  filter_upwards [h, World.sub hs, u.good, v.good] with _ h h' hu hv
  exact h.extend h' hu hv

theorem Open.market (h : w.Open Z) :
    ∀ᶠ i in w.market, i.k.Open (Z i.n) :=
  market_iff.mpr (w.cash_le.mono fun _ => h.extend)

theorem Open.congr (h : w.Open Y) (he : ∀ᶠ n in D.U, Y n = Z n) : w.Open Z :=
  (Eventually.and h he).mono fun _ g => g.2 ▸ g.1

theorem Open.neg (h : w.Open Z) : w.Open (-Z) :=
  Eventually.mono h fun _ h => h.neg

theorem Open.pow (h : w.Open Z) (k : ℕ) : w.Open (Z^k) :=
  Eventually.mono h fun _ h => h.pow k

theorem liveAt_zero : w.LiveAt t 0 := Eventually.of_forall fun _ => Kit.live_zero

theorem liveAt_one : w.LiveAt t 1 := Eventually.of_forall fun _ => Kit.live_one

theorem liveAt_scalars (a) : w.LiveAt t (Raw.scalars a) :=
  Eventually.of_forall fun _ => Kit.live_C _

theorem here_bit (e) : w.Here t (Raw.bit κ e) :=
  Eventually.of_forall fun _ => Kit.here_bit _

theorem Here.isOpen (h : w.Here t Z) : w.Open Z :=
  Eventually.mono h fun _ h => ⟨t,h⟩

theorem LiveAt.here (h : w.LiveAt t Z) : w.Here t Z :=
  Eventually.mono h fun _ h => h.isHere

theorem LiveAt.isOpen (h : w.LiveAt t Z) : w.Open Z :=
  h.here.isOpen

theorem Live.here (h : w.Live t Z) : w.Here t Z := h.liveAt.here

theorem Live.isOpen (h : w.Live t Z) : w.Open Z := h.here.isOpen

theorem legal_record {e} : w.Legal (D.record x e) :=
  Eventually.of_forall fun _ => Kit.legal_record

theorem Open.legal_step (h : w.Open Z) : w.Legal (D.step x Z b q) :=
  Eventually.mono h fun _ h => h.legal_step

theorem Open.legal_full (h : w.Open Z) : w.Legal (D.full x Z b) :=
  Eventually.mono h fun _ h => h.legal_full

theorem Afford.step (h : w.Afford (D.full x Z b) a) (q) :
    w.Afford (D.step x Z b q) a :=
  h.subset fun _ => Set.singleton_subset_iff.mpr (step_mem_full ..)

theorem Full.read (h : w.Full x Z b) : w.Read x Z b :=
  fun _ hd q => (h _ hd).step q

theorem Full.live (h : w.Full (0,t) Z b) (hz : w.LiveAt t Z) : w.Live t Z :=
  ⟨hz,b,h⟩

theorem Live.exists_read (h : w.Live t Z) : ∃ b, w.Read (0,t) Z b :=
  h.bounded.imp fun _ => Full.read

theorem Read.extend (h : u.Read x Z b) (hs : u ≤ v) : v.Read x Z b :=
  fun _ hd q => (h _ hd q).extend hs

theorem Full.extend (h : u.Full x Z b) (hs : u ≤ v) : v.Full x Z b :=
  fun _ hd => (h _ hd).extend hs

theorem Holds.extend {e} (h : u.Holds x e) (hs : u ≤ v) : v.Holds x e :=
  Afford.extend h hs

theorem Live.extend (h : u.Live t Z) (hs : u ≤ v) : v.Live t Z :=
  ⟨h.liveAt.extend hs,h.bounded.imp fun _ hh => hh.extend hs⟩

theorem Read.congr (h : w.Read x Y b) (he : ∀ᶠ n in D.U, Y n = Z n) : w.Read x Z b := by
  intro d hd q
  refine (h _ hd q).subset_eventually (he.mono ?_)
  intro _ he
  unfold Stage.step
  rw [he]

theorem Full.congr (h : w.Full x Y b) (he : ∀ᶠ n in D.U, Y n = Z n) : w.Full x Z b := by
  intro d hd
  refine (h _ hd).subset_eventually (he.mono ?_)
  intro _ he
  unfold Stage.full
  rw [he]

theorem Live.congr (h : w.Live t Y) (he : ∀ᶠ n in D.U, Y n = Z n) : w.Live t Z :=
  ⟨h.liveAt.congr he,h.bounded.imp fun _ hh => hh.congr he⟩

theorem Read.mono (h : w.Read x Z b) (hle : d ≤ b) : w.Read x Z d :=
  fun _ ha => h _ (ha.trans_le hle)

theorem Full.mono (h : w.Full x Z b) (hle : d ≤ b) : w.Full x Z d :=
  fun _ ha => h _ (ha.trans_le hle)

theorem Read.of_lt (h : ∀ d, d < b → w.Read x Z d) : w.Read x Z b := by
  intro d hd
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  exact h a ha' d ha

theorem Full.of_lt (h : ∀ d, d < b → w.Full x Z d) : w.Full x Z b := by
  intro d hd
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  exact h a ha' d ha

theorem Read.of_cash (h : ∀ᶠ v in w.cash, v.Read x Z b) : w.Read x Z b :=
  fun d hd q => Afford.of_cash (h.mono fun _ h => h d hd q)

theorem Full.of_cash (h : ∀ᶠ v in w.cash, v.Full x Z b) : w.Full x Z b :=
  fun d hd => Afford.of_cash (h.mono fun _ h => h d hd)

theorem Holds.has {e} (h : w.Holds x e) : w.Has (D.record x e) := h

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
