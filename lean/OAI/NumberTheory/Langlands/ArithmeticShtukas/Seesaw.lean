module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.Interval
import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Tower
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.Linarith

/-!
# Earning against washed prices

Single movement rank inequality.

Suppose:

* Native prices live in a letter atop a chart.
* They are loaded into the year's EP room via washing,
  preserving ranks (and weakly reducing gaps).
* A fee pulse acts by a chosen epic representative.

We want to compare its *current* (image of hot price modulo cold)
to the two price quotas. Normalize by the credit marker.
Assume negligible:

* native inclusion error cold-to-hot;
* arrears, meaning colength of either native price doesn't
  exceed its counterpart at destination;
* cold ballast at destination, i.e., it eventually reaches the foot;
* **short** epic blockage.

Then both quotas trail current negligibly. Note no need to transport
*coverage* of prices through specialization. Only blockage (on the
whole cell) matters; we needn't even check epic action on cold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw

open Combinatorics.Langlands

open scoped Ac
open LatticeModifications PIT

variable {p : Film}

structure Prices (p : Film) where
  X : p.C
  hot : Sb X
  cold : Sb X

def arrears {X Y : p.C} (r : Sb X) (s : Sb Y) := max 0 (gap ⊤ r - gap ⊤ s)

/-- Total native penalty. -/
def penalty (r s : Prices p) (n : ℕ) :=
  gap r.cold r.hot + gap s.cold s.hot +
    (arrears r.cold s.cold + arrears r.hot s.hot) + gap (p.foot _ n) s.cold

theorem penalty_nonneg (r s : Prices p) (n) : 0 ≤ penalty r s n :=
  add_nonneg (add_nonneg (add_nonneg (gap_nonneg ..) (gap_nonneg ..))
    (add_nonneg (le_max_left ..) (le_max_left ..))) (gap_nonneg ..)

variable {C : Ac.{0}} [Abel C] [Measured C]

abbrev Tick (C : Ac) := AT (AF.id C) (AF.id C)

structure Pane (r : Prices p) (t : Tick C) where
  native : p.C
  q : Sq native r.X
  room : C
  wash : Wash native room
  same : wash.scale = 1
  depth : wash.Follows wash (p.depth _) (t.app _)

variable {r s : Prices p} {t : Tick C}

namespace Pane

variable (P : Pane r t)

def post (U : Sb r.X) : Sb P.room := P.wash (P.q.pull U)

abbrev hot := P.post r.hot
abbrev cold := P.post r.cold
abbrev roof := P.post ⊤
abbrev floor := P.post ⊥

theorem mono : Monotone P.post :=
  P.wash.monotone.comp P.q.pull_mono

theorem cuts (U V) : gap (P.post U) (P.post V) ≤ gap U V := by
  refine (P.wash.gap_le _ _).trans_eq ?_
  rw [P.same,one_mul,Sq.gap_pull]

theorem colength (U) : gap P.roof (P.post U) = gap ⊤ U := by
  rw [gap_eq, sup_eq_left.mpr (P.mono le_top), ← P.q.gap_pull, gap_eq,
    sup_eq_left.mpr (P.q.pull_mono le_top)]
  dsimp only [roof,post]
  rw [P.wash.rk_apply,P.wash.rk_apply,P.same,one_mul,one_mul]

private theorem deeper (n) :
    (t.app _).push (P.post (p.foot _ n)) ≤ P.post (p.foot _ (n+1)) := by
  apply P.depth.inc
  apply (Coat.scale_square p.τ P.q).push_le_iff.mp
  rw [Film.foot,Film.foot,Film.force, ← Mor.range_seq]
  change ((p.force _ n ≫ₐ p.depth r.X).range) ≤ _
  rw [p.natural]

omit [Measured C] in
private theorem stays {X} (K : Sb X) (t : Tick C) : K ≤ (t.app _).pull K := by
  rw [← Mor.push_le_iff]
  nth_rw 1 [← K.range_incl]
  rw [← Mor.range_seq]
  have z : K.incl ≫ₐ t.app _ = _ ≫ₐ K.incl := t.natural K.incl
  rw [z]
  exact (Mor.range_seq_le ..).trans_eq K.range_incl

private theorem clears (K : Sb P.room) (z : ℝ)
    (h : gap P.roof ((t.app _).push P.roof ⊔ K) ≤ z)
    (n : ℕ) : gap P.roof K ≤ n * z + gap (P.post (p.foot _ n)) K := by
  induction n generalizing K with
  | zero =>
    rw [Film.foot,Film.force,Mor.range_aid,Nat.cast_zero,zero_mul,zero_add]
  | succ n ih =>
    refine (gap_triangle _ _ _).trans ((add_le_add h le_rfl).trans ?_)
    rw [gap_sup₂_eq,(t.app _).gap_gc]
    have ih' := ih ((t.app _).pull K)
      ((gap_anti_right (sup_le_sup_left (stays K t) _) _).trans h)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ z,add_assoc]
    refine add_le_add le_rfl (ih'.trans (add_le_add le_rfl ?_))
    rw [← (t.app _).gap_gc]
    exact gap_mono_left (P.deeper n) _

end Pane

variable (P : Pane r t) (Q : Pane s t) (f : Mor P.room Q.room)

def flow := gap (f.push P.hot) Q.cold

def obstruction :=
  gap Q.roof (f.push P.roof ⊔ Q.floor ⊔ (t.app _).push Q.roof)

theorem flow_bound (n : ℕ) :
    gap ⊤ s.cold ≤ n * obstruction P Q f + gap (p.foot _ n) s.cold +
      (gap ⊤ r.hot + flow P Q f) := by
  rw [← Q.colength]
  refine (gap_triangle _ (f.push P.roof ⊔ Q.cold) _).trans (add_le_add ?_ ?_)
  · refine (Q.clears _ _ ?_ n).trans (add_le_add le_rfl
      ((gap_anti_right le_sup_right _).trans (Q.cuts ..)))
    rw [sup_comm]
    exact gap_anti_right (sup_le_sup (sup_le_sup le_rfl (Q.mono bot_le)) le_rfl) _
  rw [gap_sup₂_eq]
  exact (gap_triangle _ (f.push P.hot) _).trans (add_le_add
    ((f.gap_push ..).trans (P.cuts ..)) le_rfl)

private theorem sees (r : Prices p) :
    gap r.hot r.cold = gap r.cold r.hot + gap ⊤ r.cold - gap ⊤ r.hot := by
  simp only [gap_eq,top_sup_eq]
  rw [sup_comm]
  ring

theorem balances (n : ℕ) :
    max (gap P.hot P.cold) (gap Q.hot Q.cold) ≤
      (penalty r s n + n * obstruction P Q f) + flow P Q f := by
  refine (max_le_max (P.cuts ..) (Q.cuts ..)).trans ?_
  rw [sees,sees]
  have b := flow_bound P Q f n
  have c : gap ⊤ r.cold - gap ⊤ s.cold ≤ arrears r.cold s.cold := le_max_right ..
  have h : gap ⊤ r.hot - gap ⊤ s.hot ≤ arrears r.hot s.hot := le_max_right ..
  have c0 : 0 ≤ arrears r.cold s.cold := le_max_left ..
  have h0 : 0 ≤ arrears r.hot s.hot := le_max_left ..
  rw [penalty]
  exact max_le (by linarith only [b,c,h0,gap_nonneg s.cold s.hot])
    (by linarith only [b,h,c0,gap_nonneg r.cold r.hot])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw
