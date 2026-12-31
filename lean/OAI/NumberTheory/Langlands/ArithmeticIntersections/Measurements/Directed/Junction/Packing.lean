module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Estimates

/-!
# Packing a synchronized plan

For the clock formulation used in pricing, the slack labels should
live on the x and y steps independently, not between them.
We pack the old label space into the second bath, so a disagreement
at the middle kills that channel automatically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Real

variable {C : Ac.{0}} [SemTensor C] {m : Caps C}

namespace Route

variable {D : Type} {o : Bool} {W U V : C}

/-- With a pair of labels on each step; don't require agreement. -/
def channel (r : Route D o W U V) (s t : D × D) : Channel W U V :=
  pair o (r.f s.1 s.2) (r.g t.2 t.1)

variable [Fintype D]

def pack (r : Route D o W U V) :
    Route D o W (copies D U).obj (copies D V).obj where
  M := (copies D r.M).obj
  f d e := cell (copies D U) (copies D r.M) d e (r.f d e)
  g e a := cell (copies D r.M) (copies D V) e a (r.g e a)

lemma pack_diag (r : Route D o W U V) (d e a) : r.pack.channel (d,e) (a,e) =
    spot W (copies D U) (copies D V) d a (r.map d e a) :=
  pair_cell_diag _ (copies D r.M) _ _ e _ _ _

lemma pack_off (r : Route D o W U V) (d a : D) {e e'} (h : e ≠ e') :
    r.pack.channel (d,e) (a,e') = 0 :=
  pair_cell_off (copies D U) (copies D r.M) (copies D V) h d a _ _

variable [Nonempty D] {r : Route D o W U V} {u : ℝ}

private lemma mult_pos (D : Type) [Fintype D] [Nonempty D] : (0:ℝ) < Fintype.card D :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma Valid.pack_delta (hr : r.Valid m u) (h : m.Law) (hU : 0 < m.rank U) :
    r.pack.delta m = r.delta m := by
  simp only [delta, pack, h.rank_copies, log_mul (mult_pos D).ne' hr.pos.ne',
    log_mul (mult_pos D).ne' hU.ne', add_sub_add_left_eq_sub]

lemma Valid.pack (hr : r.Valid m u) (h : m.Law) (hU : 0 < m.rank U) : r.pack.Valid m u where
  pos := by
    simp only [Route.pack, h.rank_copies]
    exact mul_pos (mult_pos D) hr.pos
  delta_le := (hr.pack_delta h hU).symm ▸ hr.delta_le
  tight := h.tight_copies _ hr.tight

end Route

namespace Plan

variable {B : Type} {W₁ W₂ : C} (p : Plan B W₁ W₂)

abbrev Slack := p.D × p.D

/-- Packed second boundary. -/
abbrev b := p.b₂.repeat p.D

/-- Packed second route. -/
abbrev r (o) (i : B) : Route p.D (!o) W₂ p.b.U p.b.V := (p.r₂ o i).pack

abbrev post (d a) := spot W₂ (copies p.D p.b₂.U) (copies p.D p.b₂.V) d a

def loss : Channel W₂ p.b.U p.b.V :=
  ∑ d, ∑ a, p.post d a (p.err d a)

variable {A : Type} [AddCommGroup A]
variable (t : Channel W₁ p.b₁.U p.b₁.V →+ Channel W₂ p.b.U p.b.V →+ A)

private lemma expand (o i) :
    (∑ s, ∑ z, t ((p.r₁ o i).channel s z) ((p.r o i).channel s z)) =
      ∑ d, ∑ a, ∑ e, t ((p.r₁ o i).map d e a) (p.post d a ((p.r₂ o i).map d e a)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (fun e' _ h => by
    rw [r, Route.pack_off _ _ _ h.symm, map_zero]), r, Route.pack_diag]
  rfl

private def restrict (d a : p.D) :
    Channel W₁ p.b₁.U p.b₁.V →+ Channel W₂ p.b₂.U p.b₂.V →+ A :=
  AddMonoidHom.mk' (fun x => (t x).comp (p.post d a)) (by
    intros; ext; rw [map_add]; rfl)

variable {p} [Fintype B] {n : ℕ} {ε T K : ℝ}

open Classical in
theorem Valid.packed (hp : p.Valid m n ε T K) :
    t (p.b₁.q ▷ₐ W₁) (p.b.q ▷ₐ W₂) =
      (∑ i : Bool × B, ∑ s, ∑ z, t ((p.r₁ i.1 i.2).channel s z) ((p.r i.1 i.2).channel s z))
        + t (p.b₁.q ▷ₐ W₁) p.loss := by
  calc
    _ = ∑ d, ∑ a, if d = a then p.restrict t d a (p.b₁.q ▷ₐ W₁) (p.b₂.q ▷ₐ W₂) else 0 := by
      rw [← Bath.spot_repeat p.b₂ (I := p.D), map_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    _ = _ := by
      simp only [hp.identity, Finset.sum_add_distrib, expand, loss, map_sum]
      congr 1
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      rfl

lemma Valid.card_slack (hp : p.Valid m n (ε/2) T K) :
    (Fintype.card p.Slack : ℝ) ≤ exp (ε*n) := by
  have e : ε*n = (ε/2)*n + (ε/2)*n := by ring
  rw [Fintype.card_prod, Nat.cast_mul, e, exp_add]
  exact mul_le_mul hp.card hp.card (by positivity) (exp_pos _).le

lemma Valid.loss (hp : p.Valid m n ε (T+ε) K) (h : m.Law) :
    m.Through p.loss (m.rank p.b.U * exp (-T*n)) := by
  apply (h.through_sum fun d => h.through_sum fun a => (hp.through d a).wrap _ _).mono
  rw [h.rank_copies]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e : exp (-T * (n:ℝ)) = exp (ε*n) * exp (-(T+ε)*n) := by
    rw [← exp_add]
    congr 1
    ring
  rw [mul_assoc _ (m.rank p.b₂.U) (exp (-T*n)), e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_left_comm (m.rank p.b₂.U) (exp (ε*n))]
  exact mul_le_mul_of_nonneg_right hp.card (mul_pos hp.b₂.pos (exp_pos _)).le

lemma Valid.b (hp : p.Valid m n ε T K) (h : m.Law) : p.b.Valid m (K*n) :=
  hp.b₂.repeat h _ (Nat.cast_pos.mpr Fintype.card_pos)

lemma Valid.r (hp : p.Valid m n ε T K) (h : m.Law) (o i) :
    (p.r o i).Valid m (K*n) :=
  (hp.r₂ o i).pack h hp.b₂.pos

lemma Valid.balanced_pack (hp : p.Valid m n ε T K) (h : m.Law) (o i) :
    |(p.r₁ o i).delta m + (p.r o i).delta m| ≤ K := by
  rw [(hp.r₂ o i).pack_delta h hp.b₂.pos]
  exact hp.balanced o i

end Plan

instance {B : Type} {W₁ W₂ : C} : Nonempty (Plan B W₁ W₂) :=
  ⟨{ D := Unit
     b₁ := ⟨0,0,0⟩
     b₂ := ⟨0,0,0⟩
     r₁ := fun _ _ => ⟨0, fun _ _ => 0, fun _ _ => 0⟩
     r₂ := fun _ _ => ⟨0, fun _ _ => 0, fun _ _ => 0⟩
     err := fun _ _ => 0 }⟩


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
