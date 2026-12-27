module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Tray

/-!
Paths of strict change and shared-edge transfer; dominance in collars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

section

open Real
namespace Room

variable {Y : Yard}

/-- Primed lower bound on chain thickness sent, in receiving units. -/
def offer (C A : Pack Y) (t : ℝ → ℝ) (i : ℝ) (k : ℕ) : ℝ :=
  exp (C.p t - A.p t) * (Y.f (C.x t i) + k * Y.σ) - Y.σ

/-- Capacity with primed receiver upper bounds w and donor lower bounds offer. -/
structure Plenty (s : Finset ℝ) (C A : Pack Y) (t w : ℝ → ℝ) (B : ℝ) : Prop where
  sub : s ⊆ Y.V
  nonneg : 0 ≤ w C.r
  room : w C.r + ∑ i ∈ s.erase C.r, max (w i - offer C A t i 0) 0 <
    exp (C.p t - A.p t) * (B - 2 * Y.n * Y.σ)

/-- Scalar gain from the reference drop. -/
theorem gain {B d : ℝ} (b : 10 * Y.n ≤ B) (drop : Y.δ / 2 < d) :
    (B + Y.η) + 4 * Y.n * (exp d - 1) + 3 * Y.n * Y.σ
    < exp d * (B - 2 * Y.n * Y.σ) := by
  have ed : Y.δ / 2 < exp d - 1 := by linarith only [drop, add_one_le_exp d]
  have ep : 0 ≤ exp d - 1 := by linarith only [ed, Y.gaps]
  have slack : Y.η + (3 + 2 * exp d) * Y.σ < 6 * (exp d - 1) := by
    have small : (exp d - 1) * Y.σ ≤ exp d - 1 :=
      mul_le_of_le_one_right ep (by linarith only [Y.gaps])
    linarith only [small, ed, Y.gaps]
  have scaled := mul_lt_mul_of_pos_left slack
    (show 0 < (Y.n : ℝ) by linarith only [Y.n_one])
  linarith only [scaled, mul_le_mul_of_nonneg_right b ep,
    le_mul_of_one_le_left Y.η_pos.le Y.n_one]

variable {s : Finset ℝ} {C A : Pack Y} {t w : ℝ → ℝ} {B : ℝ}

theorem plenty (sub : s ⊆ Y.V) (root : C.r ∈ s)
    (nonneg : 0 ≤ w C.r) (b : 10 * Y.n ≤ B)
    (drop : Y.δ / 2 < C.p t - A.p t)
    (cost : ℝ → ℝ) (cheap : ∀ i ∈ Y.V, 0 ≤ cost i)
    (budget : ∑ i ∈ Y.V, cost i ≤ B + Y.η)
    (cap : ∀ i ∈ s, w i ≤ Y.f (A.x t i) + cost i + Y.σ) :
    Plenty s C A t w B := by
  refine ⟨sub, nonneg, ?_⟩
  let d := C.p t - A.p t
  have d0 : 0 ≤ d := le_trans (by linarith only [Y.gaps]) drop.le
  let fee (i : ℝ) := cost i + 4 * (exp d - 1) + 2 * Y.σ
  have fn (i : ℝ) (hi : i ∈ Y.V) : 0 ≤ fee i := by
    unfold fee
    linarith only [one_le_exp d0, Y.σ_pos, cheap i hi]
  have bound (i : ℝ) (hi : i ∈ s) : w i - offer C A t i 0 ≤ fee i := by
    have h := Y.shift (A.x t i) d0
    rw [show A.x t i - d = C.x t i by unfold d Pack.x; ring] at h
    unfold offer fee
    rw [Nat.cast_zero]
    unfold d at h ⊢
    linarith only [cap i hi, h]
  have r : w C.r ≤ fee C.r := by
    have hc : offer C A t C.r 0 ≤ 0 := by
      have zero : Y.f C.d = 0 := by
        by_contra ne
        linarith only [C.spans, Y.gaps, (Y.supp (subset_closure ne)).1]
      rw [offer, Pack.x_r, zero, Nat.cast_zero]
      linarith only [Y.σ_pos]
    linarith only [bound C.r root, hc]
  calc
    _ ≤ ∑ i ∈ s, fee i := by
      rw [← add_sum_erase s fee root]
      refine add_le_add r (sum_le_sum fun i hi => ?_)
      replace hi := (mem_erase.mp hi).2
      exact max_le (bound i hi) (fn i (sub hi))
    _ ≤ ∑ i ∈ Y.V, fee i := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => fn i hi)
    _ ≤ (B + Y.η) + 4 * Y.n * (exp d - 1) + 3 * Y.n * Y.σ := by
      simp only [fee, sum_add_distrib, sum_const, nsmul_eq_mul, show #Y.V = Y.n from rfl]
      linarith only [budget,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) Y.n) Y.σ_pos.le]
    _ < _ := gain b drop

private theorem offer_zero_add (C A : Pack Y) (t : ℝ → ℝ) (i : ℝ) (k : ℕ) :
    offer C A t i k = offer C A t i 0 + exp (C.p t - A.p t) * (k * Y.σ) := by
  unfold offer
  rw [Nat.cast_zero]
  ring

theorem Plenty.top (h : Plenty s C A t w B) {i : ℝ} (hi : i ∈ s.erase C.r) :
    w C.r + w i < offer C A t i ⌊B / Y.σ⌋₊ := by
  have room : w C.r + (w i - offer C A t i 0) <
      exp (C.p t - A.p t) * (B - 2 * Y.n * Y.σ) :=
    lt_of_le_of_lt (add_le_add le_rfl ((le_max_left _ _).trans
      (single_le_sum (fun j _ => le_max_right (w j - offer C A t j 0) 0) hi)))
      h.room
  have fine : B - 2 * Y.n * Y.σ ≤ ⌊B / Y.σ⌋₊ * Y.σ := by
    have f := (div_lt_iff₀ Y.σ_pos).mp (Nat.lt_floor_add_one (B / Y.σ))
    linarith only [f, Y.σ_pos, le_mul_of_one_le_left Y.σ_pos.le Y.n_one]
  rw [offer_zero_add]
  linarith only [room.trans_le (mul_le_mul_of_nonneg_left fine (exp_pos _).le)]

theorem Plenty.split (h : Plenty s C A t w B) (k : ℝ → ℕ)
    (out : B < ∑ i ∈ s.erase C.r, k i * Y.σ) :
    ∃ a : ℝ → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i ∈ s.erase C.r, a i) = 1 ∧
      ∀ i, 0 < a i → 0 < k i ∧ a i * w C.r + w i ≤ offer C A t i (k i - 1) := by
  let u (i : ℝ) := if 0 < k i then max (offer C A t i (k i - 1) - w i) 0 else 0
  let bill (i : ℝ) := max (w i - offer C A t i 0) 0
  let E := exp (C.p t - A.p t)
  have Ep : 0 < E := exp_pos _
  have lower (i : ℝ) : E * (k i * Y.σ - Y.σ) - bill i ≤ u i := by
    unfold u
    split
    · rename_i p
      refine le_trans ?_ (le_max_left _ _)
      rw [offer_zero_add, Nat.cast_sub p, Nat.cast_one]
      have b : w i - offer C A t i 0 ≤ bill i := le_max_left _ _
      unfold E
      linarith only [b]
    · rename_i p
      rw [show k i = 0 by omega, Nat.cast_zero]
      have b : 0 ≤ bill i := le_max_right _ _
      linarith only [b, mul_pos Ep Y.σ_pos]
  let total := ∑ i ∈ s.erase C.r, u i
  have cover : w C.r < total := by
    refine lt_of_lt_of_le ?_ (sum_le_sum (fun i _ => lower i))
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [lt_sub_iff_add_lt]
    refine h.room.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub out.le (mul_le_mul_of_nonneg_right ?_ Y.σ_pos.le)) Ep.le)
    have lc : #(s.erase C.r) ≤ Y.n := card_le_card ((erase_subset _ _).trans h.sub)
    have lr : (#(s.erase C.r) : ℝ) ≤ (Y.n : ℝ) := by exact_mod_cast lc
    linarith only [lr, Y.n_one]
  have tp := h.nonneg.trans_lt cover
  refine ⟨fun i => u i / total, fun i => div_nonneg ?_ tp.le, ?_, ?_⟩
  · unfold u
    split
    · exact le_max_right _ _
    · exact le_rfl
  · simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self tp.ne'
  · intro i hi
    have up : 0 < u i := (div_pos_iff_of_pos_right tp).mp hi
    have du : u i / total * w C.r ≤ u i := by
      simpa only [div_mul_cancel₀ _ tp.ne'] using mul_le_mul_of_nonneg_left cover.le hi.le
    unfold u at up
    split at up
    · rename_i hp
      have wu := (lt_max_iff.mp up).resolve_right (lt_irrefl _)
      have : u i = offer C A t i (k i - 1) - w i :=
        (_root_.ite_eq_left hp).trans (max_eq_left wu.le)
      exact ⟨hp, by linarith only [this, du]⟩
    · exact (lt_irrefl _ up).elim

end Room

end

section

open _root_.CategoryTheory CategoryTheory
universe v u

open Real Room

/-- Setting for a strict change of reference time from C to A on
a recipient tile z, at lag t. -/
structure Way {Y : Yard} (k : Dial Y) (f : ℝ) (s : Finset ℝ) (C : Pack Y)
    (s' : Finset ℝ) (A : Pack Y) (z : Tile Y) (t : ℝ → ℝ) : Prop where
  good : k.Good f
  face : k.Show s
  start : C.U ⊆ s
  sub : s ⊆ s'
  stop : s' ⊆ Y.V
  root : A.r ∈ s'
  play : z.Play A (k A)
  foot : z.Foot A s' t
  score : -(k C).l + Y.η < C.score s t
  drop : Y.δ / 2 < C.p t - A.p t

namespace Way

variable {Y : Yard} {k : Dial Y} {f : ℝ} {s s' : Finset ℝ} {C A : Pack Y}
  {z : Tile Y} {t t' : ℝ → ℝ}

/-- Window thickness at lag u in reference-A units, on edge
from i to j. -/
def thick (A : Pack Y) (u : ℝ → ℝ) (i j : ℝ) (w : Window) :=
  exp (A.x u j) * w (u j - u i)

theorem units (A : Pack Y) (u : ℝ → ℝ) (i j : ℝ) (w : Window) :
    exp (A.p u) * thick A u i j w = exp (u j) * w (u j - u i) := by
  rw [thick, ← mul_assoc, ← exp_add, Pack.x]; ring_nf

variable (r : Way k f s C s' A z t)

def K (_r : Way k f s C s' A z t) : ℕ := ⌊(k C).B / Y.σ⌋₊

def send (_r : Way k f s C s' A z t) (i : ℝ) (m : ℕ) : Window :=
  Y.chain (C.x t i) m C.d

/-- Primed recipient thickness w'. -/
def prime (_r : Way k f s C s' A z t) (i : ℝ) : ℝ :=
  if i = A.r then 0 else thick A t A.r i ((z i).window A.d) + Y.σ

/-- Primed bounds applicable at nearby u. -/
structure Priced (r : Way k f s C s' A z t) (u : ℝ → ℝ) : Prop where
  lower : ∀ i ∈ s.erase C.r, ∀ m ≤ r.K,
    offer C A t i m ≤ thick A u C.r i (r.send i m)
  upper : ∀ i ∈ s'.erase A.r,
    thick A u A.r i ((z i).window A.d) ≤ r.prime i

/-- Product of sending chains, possibly after a cutoff. -/
def tray (r : Way k f s C s' A z t) (w : ℝ → ℕ → Window) : Tray s C.r where
  top i := if i ∈ s.erase C.r then r.K else 0
  w := w
  parked _ h := _root_.ite_eq_right h

include r

theorem startRoot : C.r ∈ s := r.start C.mem

theorem clear : k.Clear f s C t :=
  Dial.clear_of_drop r.good r.face r.stop r.sub r.start r.play r.foot r.score r.drop

theorem cost {m : ℕ} (le : m ≤ r.K) : m * Y.σ ≤ (k C).B := by
  have pos := Y.σ_pos
  have b0 : 0 ≤ (k C).B := by linarith only [r.good.B C,Y.n_one]
  exact (le_div_iff₀ pos).mp (le_trans (by exact_mod_cast le) (Nat.floor_le (by positivity)))

theorem quote (i : ℝ) (m : ℕ) :
    offer C A t i m = thick A t C.r i (r.send i m) - Y.σ := by
  rw [offer,thick, send, ←Y.chain_width (C.x t i) m C.d, ← mul_assoc, ← exp_add,
    show (C.p t - A.p t) + C.x t i = A.x t i by unfold Pack.x; ring,
    show C.x t i - C.d = t i - t C.r by rw [Pack.x_eq]; ring]

theorem plenty : Plenty s C A t r.prime (k C).B := by
  have n (i : ℝ) : 0 ≤ (z i).lev * Y.σ := mul_nonneg (by positivity) Y.σ_pos.le
  refine Room.plenty r.face.sub r.startRoot ?_ (r.good.B C) r.drop
    _ (fun i _ => n i) (r.play.budget.trans (r.good.Bclose A C)) ?_
  · unfold prime
    split
    · exact le_rfl
    · exact add_nonneg (mul_nonneg (exp_pos _).le (Window.nonneg ..)) Y.σ_pos.le
  · intro i _
    unfold prime
    split
    · exact add_nonneg (add_nonneg (Y.f.nonneg _) (n i)) Y.σ_pos.le
    · rw [thick,Pack.x_eq]
      exact add_le_add ((z i).window_cap ..) le_rfl

abbrev crest (r : Way k f s C s' A z t) (w : ℝ → ℕ → Window) : Shape :=
  (r.tray w).test (r.tray w).top

/-- Configuration for the kernel calculation: local receiving subtest v,
primed bounds at its positive lags, sending chains possibly reduced (w)
but unmodified at those lags. -/
structure Transfer (r : Way k f s C s' A z t) (v : ℝ → Window)
    (w : ℝ → ℕ → Window) (d e : WithTop ℝ) : Prop where
  ready : (Y.fielding f).Ready ⟨s',A.r,v⟩ e
  sub : (z.slot A s').Over v
  price : ∀ u, (Shape.mk s' A.r v).Pos u → r.Priced u
  fee : (f : WithTop ℝ) ≤ d
  mono : ∀ i ∈ s.erase C.r, Monotone (w i)
  le : ∀ i ∈ s.erase C.r, ∀ m, w i m ≤ r.send i m
  same : ∀ u, (Shape.mk s' A.r v).Pos u → ∀ i ∈ s.erase C.r, ∀ m,
    w i m (u i - u C.r) = r.send i m (u i - u C.r)
  pool : d ≠ ⊤ → ∀ i ∈ s.erase C.r, ∀ m ≤ r.K, w i m ∈ Y.pool
  guard : (Y.fielding f).Pays (r.crest w) d ⟨s',A.r,v⟩ e

variable {v : ℝ → Window} {w : ℝ → ℕ → Window} {d e : WithTop ℝ} {i : ℝ}

theorem top_eq (w : ℝ → ℕ → Window) (hi : i ∈ s.erase C.r) :
    (r.tray w).top i = r.K := _root_.ite_eq_left hi

namespace Transfer

variable {r} (h : r.Transfer v w d e)
include h

theorem fine : (r.tray w).Fine (Y.fielding f) d := by
  refine ⟨r.face.sub,r.startRoot,h.fee,?_,?_,fun _ => Y.pool_zero,
    fun i hi _ _ le _ => h.mono i hi le⟩
  · intro i hi
    obtain ⟨a,b,l,p⟩ := Y.chain_short (C.x t i) ((r.tray w).top i) C.d
    exact ⟨a,b,l,fun x px => p x (px.trans_le (h.le i hi _ x))⟩
  · intro fin i hi n le
    rw [r.top_eq w hi] at le
    exact h.pool fin i hi n le

variable {u : ℝ → ℝ}

theorem upper (pos : (Shape.mk s' A.r v).Pos u) (hi : i ∈ s') :
    (Shape.mk s' A.r v).high u i ≤ exp (A.p u) * r.prime i := by
  unfold Shape.high
  change (if i = A.r then 0 else _) ≤ _
  split
  · rename_i eq
    rw [prime, _root_.ite_eq_left eq, mul_zero]
  · rename_i ne
    have leaf := mem_erase.mpr ⟨ne,hi⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left ((h.price u pos).upper i leaf) (exp_pos _).le)
    rw [units]
    exact mul_le_mul_of_nonneg_left (h.sub i leaf _) (exp_pos _).le

theorem lower (pos : (Shape.mk s' A.r v).Pos u) (hi : i ∈ s.erase C.r)
    {m : ℕ} (le : m ≤ r.K) :
    exp (A.p u) * offer C A t i m ≤ exp (u i) * w i m (u i - u C.r) := by
  rw [h.same u pos i hi,← units A]
  exact mul_le_mul_of_nonneg_left ((h.price u pos).lower i hi m le) (exp_pos _).le

theorem path : (r.crest w).Path ⟨s',A.r,v⟩ := by
  refine ⟨r.sub,?_⟩
  intro u pos i hi
  refine le_trans (add_le_add (h.upper pos (r.sub r.startRoot))
    (h.upper pos (r.sub (mem_of_mem_erase hi)))) ?_
  rw [← mul_add]
  apply le_trans (mul_le_mul_of_nonneg_left (r.plenty.top hi).le (exp_pos _).le)
  change _ ≤ exp (u i) * w i ((r.tray w).top i) (u i - u C.r)
  rw [r.top_eq w hi]
  exact h.lower pos hi le_rfl

theorem share (p : ℝ → ℕ) (le : p ≤ (r.tray w).top)
    (out : (k C).B < ∑ i ∈ s.erase C.r, p i * Y.σ) :
    (r.crest w).Share ((r.tray w).prev p) ⟨s',A.r,v⟩ := by
  obtain ⟨a,nn,sum,cover⟩ := r.plenty.split p out
  refine ⟨a,fun i _ => nn i,sum,?_⟩
  intro i hi ap u pos
  obtain ⟨pp,c⟩ := cover i ap
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (h.upper pos (r.sub r.startRoot)) ap.le)
    (h.upper pos (r.sub (mem_of_mem_erase hi)))) ?_
  rw [mul_left_comm, ← mul_add]
  apply le_trans (mul_le_mul_of_nonneg_left c (exp_pos _).le)
  change _ ≤ exp (u i) * (r.tray w).prev p i (u i - u C.r)
  rw [Tray.prev, _root_.ite_eq_right pp.ne']
  exact h.lower pos hi ((Nat.sub_le ..).trans ((le i).trans (r.top_eq w hi).le))

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N]

/-- The kernel calculation. It suffices that, for in-range p, the
sending corner reading vanish when that test sits inside an allowed tile.
The test for this hypothesis need not itself be a tile (cutoffs). -/
theorem kernel (a : Arena N (Y.fielding f)) (x : a.E s)
    (van : ∀ z' : Tile Y, z'.On s → z'.Play C (k C) →
      (k.Backed s C t → z'.Overlap C (k C)) →
      ∀ p, p ≤ (r.tray w).top →
      (z'.slot C s).Over ((r.tray w).test p).w →
      a.read ((r.tray w).test p) d x = 0) :
    a.read ⟨s',A.r,v⟩ e (a.via r.sub x) = 0 := by
  refine h.fine.share_factor a h.ready h.guard h.path x ?_
  intro p le
  by_cases budget : ∑ i ∈ s.erase C.r, p i * Y.σ ≤ (k C).B
  · left
    by_cases ne : ∀ i ∈ s.erase C.r, r.send i (p i) ≠ 0
    · obtain ⟨z',o,play,ov,eq⟩ := r.clear.tile p budget ne
      exact van z' o play ov p le (fun i hi => (h.le i hi _).trans (eq i hi).le)
    push Not at ne
    obtain ⟨i,hi,zero⟩ := ne
    exact a.dead_leaf (h.fine.ready le).ok hi
      (((h.le i hi _).trans zero.le).antisymm (Window.zero_le _)) x
  · exact .inr (h.share p le (lt_of_not_ge budget))

end Transfer
end Way

end

section

open Real

namespace Dial

variable {Y : Yard} {s : Finset ℝ} {C : Pack Y}

theorem collar (T : Shape) (t : ℝ → ℝ) (state : C.U ⊆ s) :
    ∃ b H : ℝ, ∀ {k : Dial Y} {f : ℝ}, k.Good f → k.Show s →
      b ≤ (k C).B → (∀ i ∈ s, H ≤ (k C).T i) →
      -(k C).l + Y.η < C.score s t →
      ∃ z : Tile Y, z.On s ∧ z.Play C (k C) ∧
        (k.Backed s C t → z.Overlap C (k C)) ∧
        ∀ i ∈ s.erase C.r,
          T.high t C.r + T.high t i < (z.slot C s).height t i := by
  let need (i : ℝ) := (T.high t C.r + T.high t i) / exp (C.p t)
  have want (i : ℝ) : ∃ n : ℕ, 0 < n ∧ need i < n * Y.σ := by
    obtain ⟨n,l⟩ := exists_nat_gt (max (need i / Y.σ) 0)
    rw [max_lt_iff, div_lt_iff₀ Y.σ_pos] at l
    exact ⟨n, by exact_mod_cast l.2,l.1⟩
  choose n pos tall using want
  obtain ⟨j,_,late⟩ := s.exists_max_image (C.x t) ⟨_,state C.mem⟩
  refine ⟨∑ i ∈ s.erase C.r, n i * Y.σ, C.x t j + Y.η + 1, ?_⟩
  intro k f g face budget horizon score
  have clear : k.Clear f s C t := by
    refine ⟨g,face,state,score,?_⟩
    intro i hi
    linarith only [late i hi,horizon i hi]
  obtain ⟨z,o,p,ov,eq⟩ := clear.tile n budget (fun i _ => Y.chain_ne _ _ (pos i))
  refine ⟨z,o,p,ov,?_⟩
  intro i hi
  have thick := Y.chain_width (C.x t i) (n i) C.d
  rw [eq i hi, show C.x t i - C.d = t i - t C.r by rw [Pack.x_eq]; ring] at thick
  have win : need i < exp (C.x t i) * (z i).window C.d (t i - t C.r) := by
    rw [thick]
    exact (tall i).trans_le (le_add_of_nonneg_left (Y.f.nonneg _))
  unfold need at win
  rw [div_lt_iff₀' (exp_pos _), ← mul_assoc, ← exp_add,
    show C.p t + C.x t i = t i by unfold Pack.x; ring] at win
  exact win

end Dial

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
