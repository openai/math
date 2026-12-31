module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Passage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Label

/-!
# Coordinating finite two-wire plans along a clock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

open Combinatorics.Langlands.Crossing OPlan Classical

structure Stage (C : Ac.{0}) [Tensor C] (W : Bool → Type) (b : ℕ) where
  u : Bool → ℕ
  bin : Fin b → Bin W u
  err : Labels W → Labels W → Mor (bath C u) (bath C u)

namespace Stage
variable {C : Ac.{0}} [Tensor C] {W : Bool → Type} {b : ℕ}

instance : Nonempty (Stage C W b) :=
  ⟨fun _ => 0, fun _ => ⟨false,fun _ => 1,fun _ => one_pos,1,one_pos,
    fun _ _ _ => 0,fun _ _ _ => 0⟩,fun _ _ => 0⟩

variable [QLinear C]

abbrev shift (p : Stage C W b) (j i) :=
  log ((p.bin j).m i) - log (p.u i)

structure Good (k : Kit C) (p : Stage C W b) (n z ε T R : ℝ) : Prop where
  pos : ∀ i, 0 < p.u i
  identity (x y : Labels W) : (if y = x then aid _ else 0) =
    (∑ᶠ j, both C (p.bin j) x y) + p.err x y
  rank (x y) : Through k (p.err x y) (k.rank (bath C p.u) * exp (-T*n))
  upper (i) : log (p.u i) ≤ R * n ^ 2
  small (j) : log (p.bin j).k ≤ ε*n
  linear (j i) : |p.shift j i| ≤ R*n
  total (j) : |(∑ i, p.shift j i) - (if (p.bin j).rev then -z else z)| ≤ R

lemma of_plan (k : Kit C)
    {n z ε T R} (p : OPlan W n z ε (T+1) R) :
    ∃ (b : Fin (⌈R⌉₊+1)) (q : Stage C W b), q.Good k n z ε T R :=
  ⟨⟨p.bins, Nat.lt_succ_of_le (Nat.cast_le.mp (p.bins_le.trans (Nat.le_ceil R)))⟩,
   ⟨p.u,p.bin,Overt.err C p⟩,
   p.u_pos, identity C p, through_err k p, p.u_le, p.slack_le, p.shift_le, p.total⟩

variable {I : Type} {t : Timer I}
variable {J K : Label I}

abbrev ww (J K : Label I) (i : I) : Bool → Type
| false => J i
| true => K i

instance {i} (x) : Finite (ww J K i x) := by cases x <;> exact Label.fin ..

lemma exists_family (op : OPlanResult.{0}) (k : Kit C) {z r ε T}
    (mj : Modest t J) (mk : Modest t K) (e : 0 < ε) (hT : 0 < T) (rz : Rate t z r) :
    ∃ (R : ℝ) (b : ℕ) (p : ∀ i, Stage C (ww J K i) b),
      1 ≤ R ∧ ∀ᶠ i in t.fl, (p i).Good k (t.N i) (z i) ε T R := by
  obtain ⟨a,A⟩ := mj
  obtain ⟨b,B⟩ := mk
  obtain ⟨M,lin⟩ := rz.linear
  obtain ⟨L,hL⟩ := exists_gt (max M (max a b))
  rw [max_lt_iff,max_lt_iff] at hL
  obtain ⟨R,hR,h⟩ := op L ε (T+1) (A.nonneg.trans_lt hL.2.1) e (by positivity)
  let P (b : Fin (⌈R⌉₊+1)) (i) := ∃ q : Stage C (ww J K i) b,
    q.Good k (t.N i) (z i) ε T R
  have g : ∀ᶠ i in t.fl, ∃ b, P b i := by
    filter_upwards [t.top.eventually h,lin,A.bound.plain hL.2.1,B.bound.plain hL.2.2] with
      i h li j l
    let := fun x => Fintype.ofFinite (ww J K i x)
    exact (h (z i) (li.trans (mul_le_mul_of_nonneg_right hL.1.le (t.N_nonneg i)))
      (ww J K i) (fun x => by
        rw [← Nat.card_eq_fintype_card]; cases x; exact j; exact l)).elim (of_plan k)
  obtain ⟨b,f⟩ := (frequently_exists (p := P)).mp g.frequently
  obtain ⟨s,m,p⟩ := eventually_iff_exists_mem.mp f.eventually
  unfold P at p
  choose! q hq using p
  exact ⟨R,b,q,hR,eventually_of_mem m hq⟩

end Stage

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
