module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Layout

/-!
# Picking a perturbation

For any subbag with a slot i, the focus is not allowed near X_i.
The nominal offset tested at slope X_i is affine in
the common perturbation, with gradient at least 1/2.
So each constraint can rule out at most one candidate
in a grid of step 4ρ, if we demand absolute offset at least ρ.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

variable {P : Type}

abbrev Pin (P : Type) := P × ℕ

def tot {α : Type} (m : Multiset α) (f : α → ℝ) := (m.map f).sum

lemma tot_bag (s : Finset ℕ) (p : ℕ → P) (f : P → ℝ) :
    tot (bag s p) f = ∑ i ∈ s, f (p i) := by
  rw [tot,map_bag]
  rfl

lemma tot_add (m k : Multiset P) (f : P → ℝ) :
    tot (m+k) f = tot m f + tot k f := by simp [tot]

namespace Layout

variable (L : Layout P)

/-- Perturbed fractional weight. -/
def b (τ : ℝ) (p : Pin P) := L.cut p.1 + τ
def X (p : Pin P) := rung L.μ true p.2
def Z (l : ℕ) := rung L.μ false l

lemma contrast (p) (l) : 1/2 ≤ L.X p - L.Z l := by
  simp only [X,Z,rung]
  linarith [L.μ_le, mul_nonneg (Nat.cast_nonneg p.2) L.μ_pos.le,
    mul_nonneg (Nat.cast_nonneg l) L.μ_pos.le]

/-- Nominal total horizontal frequency when there are slots m
and the remainder points towards u. -/
def moment (m : Multiset (Pin P)) (u τ : ℝ) :=
  tot m (fun p => L.b τ p * L.X p) + u * (1 - tot m (L.b τ))

lemma change (m) (u τ r) :
    L.moment m u τ - L.moment m u r =
      (τ-r) * (tot m L.X - (Multiset.card m : ℝ)*u) := by
  induction m using Multiset.induction_on with
  | empty => simp [moment,tot]
  | cons p m ih =>
    unfold moment tot b at *
    rw [Multiset.card_cons]
    simp only [Multiset.map_cons,Multiset.sum_cons]
    push_cast
    linarith

lemma excess (m : Multiset (Pin P)) (l) :
    (Multiset.card m : ℝ) * L.Z l ≤ tot m L.X := by
  induction m using Multiset.induction_on with
  | empty => simp [tot]
  | cons p m ih =>
    rw [Multiset.card_cons,tot,Multiset.map_cons,Multiset.sum_cons]
    push_cast
    unfold tot at ih
    linarith [L.contrast p l]

variable {m : Multiset (Pin P)} {l : ℕ}

lemma gain {p : Pin P} {k} (hp : p ∈ k) (le : k ≤ m)
    {τ r} (h : r + 4*L.ρ ≤ τ) :
    L.moment m (L.Z l) r - L.moment k (L.X p) r + 2*L.ρ ≤
    L.moment m (L.Z l) τ - L.moment k (L.X p) τ := by
  rw [← sub_nonneg,sub_add_eq_sub_sub,sub_nonneg,sub_sub_sub_comm,L.change,L.change,
    ← mul_sub]
  obtain ⟨s,rfl⟩ := exists_add_of_le le
  rw [tot_add,Multiset.card_add,Nat.cast_add]
  rw [show 2*L.ρ = (4*L.ρ)*(1/2) by ring]
  refine mul_le_mul (by linarith) ?_ (by norm_num) (by linarith [L.ρ_pos])
  have card : (1:ℝ) ≤ Multiset.card k := by
    exact_mod_cast Multiset.card_pos_iff_exists_mem.mpr ⟨_,hp⟩
  linarith [L.excess s l,
    mul_le_mul card (L.contrast p l) (by norm_num) (by positivity)]

def shift (n : ℕ) := n * (4*L.ρ)

lemma step {i j} (h : i < j) : L.shift i + 4*L.ρ ≤ L.shift j := by
  simpa [shift,add_mul] using mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (show i+1 ≤ j from h)) (show 0 ≤ 4*L.ρ by linarith [L.ρ_pos])

theorem jitter (l) (hm : Multiset.card m ≤ L.N) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ L.δ ∧
      ∀ k ≤ m, ∀ p ∈ k, L.ρ ≤ |L.moment m (L.Z l) τ - L.moment k (L.X p) τ| := by
  classical
  by_contra! e
  let I := Fin (count L.N + 1)
  have covers (n : I) := e (L.shift n)
    (by unfold shift; have := L.ρ_pos; positivity)
    (by
      refine le_trans ?_ L.small
      unfold shift; gcongr
      · linarith [L.ρ_pos]
      · exact Nat.lt_succ_iff.mp n.isLt)
  choose k hk p hp bad using covers
  let A := m.toFinset ×ˢ m.powerset.toFinset
  let f := fun i => (p i,k i)
  have maps : Set.MapsTo f (Finset.univ : Finset I) A := by
    intro i _
    exact Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.mem_of_le (hk i) (hp i)), Multiset.mem_toFinset.mpr
        (Multiset.mem_powerset.mpr (hk i))⟩
  have few : A.card < (Finset.univ : Finset I).card := by
    simp only [A,I,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.lt_succ_iff]
    apply le_trans (Nat.mul_le_mul (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _))
    rw [Multiset.card_powerset,count]
    gcongr
  have no {i j : I} (lt : i < j) (eq : f i = f j) : False := by
    have h := L.gain (l := l) (hp i) (hk i) (L.step (Fin.mk_lt_mk.mp lt))
    have b := bad j
    rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2] at b
    linarith [(abs_lt.mp (bad i)).1,(abs_lt.mp b).2]
  obtain ⟨i,-,j,-,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to few maps
  exact (lt_or_gt_of_ne ne).elim (fun l => no l eq) (fun l => no l eq.symm)

structure Arena (n : ℕ) where
  side : Bool
  low : ℕ
  top : Multiset (Pin P)
  τ : ℝ
  nn : 0 ≤ τ
  small : τ ≤ L.δ
  arity : Multiset.card top = n+1
  room : n < L.N
  light : L.light (top.map Prod.fst)
  gap : ∀ k ≤ top, ∀ p ∈ k, L.ρ ≤ |L.moment top (L.Z low) τ - L.moment k (L.X p) τ|

variable {L} {n : ℕ}

theorem arena (side low) (size : Multiset.card m = n+1) (room : n < L.N)
    (light : L.light (m.map Prod.fst)) :
    ∃ a : L.Arena n, a.side = side ∧ a.low = low ∧ a.top = m := by
  obtain ⟨τ,nn,small,gap⟩ := L.jitter low (le_trans size.le room)
  exact ⟨⟨side,low,m,τ,nn,small,size,room,light,gap⟩,rfl,rfl,rfl⟩

namespace Arena

variable (a : L.Arena n)

def q := L.moment a.top (L.Z a.low) a.τ

def focus (k : Multiset (Pin P)) :=
  (a.q - tot k (fun p => L.b a.τ p * L.X p)) / (1 - tot k (L.b a.τ))

def pivot (σ : Bool) (k) (x) := turn σ (L.X x - a.focus k)

def jaw (p : ℕ → Pin P) : Jaw where
  μ := L.μ
  ρ := L.ρ
  θ := L.θ n
  μ_pos := L.μ_pos
  ρ_pos := L.ρ_pos
  θ_pos := L.theta_pos n
  scale := L.scale.trans (mul_le_mul_of_nonneg_right (L.theta n) L.ρ_pos.le)
  aisle := aisle a.side
  j := Prod.snd ∘ p
  b := L.b a.τ ∘ p
  q := a.q

abbrev Active (s : Finset ℕ) (p : ℕ → Pin P) := bag s p ≤ a.top

variable {s : Finset ℕ} {p : ℕ → Pin P}

lemma sub (h : a.Active s p) {t} (le : t ⊆ s) : a.Active t p :=
  le_trans (Multiset.map_le_map (Finset.val_le_iff.mpr le)) h

lemma size (h : a.Active s p) : s.card ≤ L.N := by
  simpa [card_bag] using le_trans (Multiset.card_le_card h) (le_trans a.arity.le a.room)

lemma lit (h : a.Active s p) : L.light (bag s (Prod.fst ∘ p)) := by
  have v := L.lighter a.light (Multiset.map_le_map h)
  rwa [map_bag] at v

lemma focus_eq (s p) : (a.jaw p).focus s = a.focus (bag s p) := by
  rw [focus,tot_bag,tot_bag]
  rfl

lemma pivot_eq (s p σ) : (a.jaw p).pivot s σ = a.pivot σ (bag s p) ∘ p := by
  unfold Jaw.pivot
  rw [focus_eq]; rfl

lemma residual (s p u) :
    a.q - L.moment (bag s p) u a.τ = (a.jaw p).nom s u := by
  rw [moment,tot_bag,tot_bag,← sub_sub]
  rfl

lemma wiggle (p i) : |(a.jaw p).b i - L.cut (p i).1| ≤ L.δ := by
  change |_ + a.τ - _| ≤ _
  simpa [abs_of_nonneg a.nn] using a.small

lemma fine (h : a.Active s p) : (a.jaw p).Fine s := by
  have hm : 0 < (a.jaw p).m s := by
    refine sub_pos.mpr (L.below (a.size h) (a.lit h) ?_)
    exact fun i _ => add_le_add le_rfl (a.small.trans (L.enough a.room))
  have nn (i) : 0 ≤ (a.jaw p).b i := add_nonneg (L.cut_pos _).le a.nn
  have one : (a.jaw p).m s ≤ 1 :=
    sub_le_self _ (Finset.sum_nonneg fun i _ => nn i)
  refine ⟨hm,fun i _ => nn i,?_⟩
  intro i hi
  have gap : L.ρ ≤ |a.q - L.moment (bag s p) (L.X (p i)) a.τ| :=
    a.gap _ h _ (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  rw [residual,Jaw.nom_m _ hm,abs_mul,abs_of_pos hm] at gap
  rw [abs_sub_comm]
  exact gap.trans (mul_le_of_le_one_right (abs_nonneg _) one)

lemma top_focus (h : bag s p = a.top) : (a.jaw p).focus s = L.Z a.low := by
  have hm := (a.fine h.le).m
  have k := a.residual s p (L.Z a.low)
  rw [h,q,sub_self,Jaw.nom_m _ hm] at k
  exact sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_right hm.ne')

end Arena

end Layout

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
