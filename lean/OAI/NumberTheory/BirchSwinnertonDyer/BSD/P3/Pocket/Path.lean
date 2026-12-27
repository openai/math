module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Sweep.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Kit

/-!
Legal moves and deletion budget for Pocket dials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

open Sweep Sweep.Knot

variable {Y : Yard} {f : ℝ} {m : Finset ℝ} {p q : Dial Y}
  {price : Finset ℝ → Dial Y → Pack Y → ℝ} {unit : ℝ}

def Yard.kit (Y : Yard) (f : ℝ) : Kit (Pack Y) (Dial Y) where
  ok m p := p.OK f m
  easy A p q := p.Easy q A
  hard A p q := p.Hard q A
  paid m p := m.card ≤ 1 ∧ ∀ A, (p A).Z = ↑(Y.start f)
  asleep m p := ∃ i ∈ m, ∀ A, (p A).T i = -1
  depth n := WithTop.recTopCoe (narrow Y 0).dial (depth Y f) n
  narrow n := (narrow Y n).dial
  wide n := (wide Y n).dial

theorem Dial.paid_measured (ok : p.OK f m) (paid : (Y.kit f).paid m p) :
    p.Measured f (fun _ => Y.start f) := by
  refine ⟨paid.2,fun _ => le_rfl,fun _ _ => le_add_of_nonneg_right zero_le_one,?_⟩
  intro A
  rcases ok.mode with full | ⟨z,M⟩
  · exact (WithTop.coe_ne_top ((paid.2 A).symm.trans (full A))).elim
  · exact M.tight A

theorem Yard.legal (Y : Yard) (fee : 1 ≤ f) : (Y.kit f).Legal where
  depth_ok n := by
    induction n with
    | top => exact (narrow_round Y fee 0).left
    | coe n => exact (depth_round Y fee n).left
  depth_mono := by
    have mono : Monotone (depth Y f) :=
      monotone_nat_of_le_succ (fun n => (depth_round Y fee n).le)
    intro i j le
    induction i with
    | top => rw [top_unique le]
    | coe i =>
      induction j with
      | top => exact depth_le Y f i
      | coe j => exact mono (_root_.ENat.natCast_le_natCast.mp le)
  narrow_ok n := (narrow_round Y fee n).left
  wide_ok n := (wide_round Y fee n).left
  narrow_mono := monotone_nat_of_le_succ (fun n => (narrow_round Y fee n).le)
  wide_mono := monotone_nat_of_le_succ (fun n => (wide_round Y fee n).le)
  widen n := (collar_round Y fee n).le.trans (lower_round Y fee n).le

/-- Upper bound for billed sweeps: can take the price at each state
in a different setting (before/after that state's move). -/
def Yard.Allows (Y : Yard) (f : ℝ)
    (price : Finset ℝ → Dial Y → Pack Y → ℝ) (unit : ℝ) :=
  ∀ (m : Finset ℝ) (k : Pack Y → Dial Y),
    (∀ A, (k A).OK f m) → (∀ A, (Y.kit f).paid m (k A)) →
    ∑ A, price m (k A) A ≤ unit

namespace Sweep.Round

theorem route (r : Round f ∅ p q)
    (step : ∀ A, (before p q A).Easy (after p q A) A ∨
      (before p q A).Hard (after p q A) A) :
    (Y.kit f).Route p q :=
  sweep p q (fun _ v => (Y.kit f).Route p v) .refl (fun A _ _ old =>
    .tail old ⟨r.before_ok A,r.after_ok A,r.shift A,A,step A⟩)

theorem easy_route (r : Round f ∅ p q)
    (fixed : ∀ A, (p A).h = (q A).h) :
    (Y.kit f).Route p q :=
  r.route (fun A => .inl (easy fixed A))

theorem travel (r : Round f m p q) (fixed : ∀ A, (p A).h = (q A).h)
    (hp : (Y.kit f).paid m p) (hq : (Y.kit f).paid m q)
    (allows : Y.Allows f price unit) :
    (Y.kit f).Travel m (price m) p q (unit + unit) := by
  have paid₁ (A) : (Y.kit f).paid m (before p q A) := by
    refine ⟨hp.1,fun B => ?_⟩
    unfold before
    split
    · exact hq.2 B
    · exact hp.2 B
  have paid₂ (A) : (Y.kit f).paid m (after p q A) := by
    refine ⟨hp.1,fun B => ?_⟩
    unfold after
    split
    · exact hq.2 B
    · exact hp.2 B
  let cost (A) := price m (before p q A) A + price m (after p q A) A
  have bound : ∑ A, cost A ≤ unit + unit := by
    simpa only [cost, sum_add_distrib] using add_le_add
      (allows m _ r.before_ok paid₁) (allows m _ r.after_ok paid₂)
  refine .mono (sweep p q
    (fun s v => (Y.kit f).Travel m (price m) p v (∑ A ∈ s, cost A)) ?_ ?_) bound
  · rw [sum_empty]
    exact .nil r.left hp
  · intro A s n old
    rw [sum_insert n, add_comm]
    exact old.trans (.step (r.before_ok A) (r.after_ok A)
      (paid₁ A) (paid₂ A) (r.shift A) (easy fixed A))

end Sweep.Round

namespace Yard

private theorem delete (fee : 1 ≤ f) (ms : m ⊆ Y.V) (one : m.card ≤ 1)
    (allows : Y.Allows f price unit) (k : ℕ) :
    (Y.kit f).Travel m (price m) (mark Y (Y.start f) m k).dial
      ((Y.kit f).depth 0) (k * unit + k * unit) := by
  have r (i) := mark_round Y fee le_rfl ms i
  have paid (i) : (Y.kit f).paid m (mark Y (Y.start f) m i).dial := ⟨one,fun _ => rfl⟩
  induction k with
  | zero =>
    have zero : (Y.kit f).depth 0 = (mark Y (Y.start f) m 0).dial := by
      change depth Y f 0 = _
      rw [mark_zero,depth,Nat.cast_zero,add_zero]
    rw [zero,Nat.cast_zero,zero_mul,add_zero]
    exact .nil (r 0).right (paid 0)
  | succ k ih =>
    exact .mono (((r k).travel (fun _ => rfl) (paid _) (paid _) allows).trans ih)
      (by push_cast; linarith only)

variable (Y)

/-- Initial setting has paid depth. -/
theorem base_paid (f : ℝ) : (Y.kit f).paid ∅ ((Y.kit f).depth 0) := by
  change (Y.kit f).paid ∅ (depth Y f 0)
  rw [depth,Nat.cast_zero,add_zero]
  exact ⟨by simp,fun _ => rfl⟩

theorem course (fee : 1 ≤ f) (nn : 0 ≤ unit) (allows : Y.Allows f price unit) :
    (Y.kit f).Course Y.V price (rounds Y * unit) where
  toLegal := Y.legal fee
  many := le_trans (by decide) Y.large
  narrow_zero := rfl
  depth_trip n := (depth_round Y fee n).easy_route (fun _ => rfl)
  narrow_trip n := (narrow_round Y fee n).easy_route (fun _ => rfl)
  widen_trip n := Relation.ReflTransGen.trans
    ((collar_round Y fee n).easy_route (fun _ => rfl))
    ((lower_round Y fee n).route (fun A =>
      .inr (Round.hard (p := (mid Y n).dial) (q := (wide Y n).dial)
        (fun _ => ⟨rfl,rfl,rfl⟩) (fun _ => rfl) A)))
  base := Y.base_paid f
  price_sum := by
    have pos : 0 < rounds Y := Nat.ceil_pos.mpr
      (div_pos (by linarith only [Y.T_ge]) Y.η_pos)
    exact (allows _ _ (fun _ => (Y.legal fee).depth_ok 0)
      (fun _ => Y.base_paid f)).trans (le_mul_of_one_le_left nn (by exact_mod_cast pos))
  deletion v hv :=
    ⟨_,⟨v,mem_singleton_self _,fun _ => mark_end Y (Y.start f) (mem_singleton_self _)⟩,
      delete fee (singleton_subset_iff.mpr hv) (by simp) allows (rounds Y)⟩

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
