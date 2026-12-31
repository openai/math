module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.HighTrip
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Trade.Fractional

/-!
# High product quote against cheap reference
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


lemma cheap_cap {l : Filter ℕ} {x : ℕ → V.Cut} {a : ℕ → ℝ}
    (hv : V.Neutral) (ha : Tendsto a l (𝓝 0))
    (hx : ∀ᶠ i in l, Paid (x i) ∧ fee (x i) ≤ a i * V.rank) :
    Cheap l x := by
  have z := ha.mul_const V.rank
  rw [zero_mul] at z
  exact ⟨hx.mono (fun _ => And.left), squeeze_zero' (.of_forall fun _ => fee_nn hv _)
    (hx.mono (fun _ => And.right)) z⟩

variable [R.Coherent] {P : PrimePlaces R} {k : ℕ}

lemma high_quote {tr : Trip} {m : Stamp R} (hp : P.Valid) (h : m.Sound P)
    (hk : 0 < k) (tiny : tr.Tiny)
    (hv : V.Neutral) (ht : T.Neutral) {f : Stair V.Cut k} {g : Stair T.Cut k}
    (hf : Fair tr P f) (hg : Fair tr P g)
    {z : ℕ → (V.tensor T).Cut} (hz : Cheap tr.u.f z) (A : ℕ → (V.tensor T).Cut) :
    Falling tr.u.f tr.w (fun i => (tr.w i).ask P f g (A i) (z i)) := by
  apply Falling.close
  intro δ hd
  obtain ⟨a', ap, za', cheap⟩ := tiny
  let a i := (2*(k:ℝ)+1) * a' i
  have za : Tendsto a tr.u.f (𝓝 0) := by
    simpa using! za'.const_mul (2*(k:ℝ)+1)
  obtain ⟨ε, _, n, hn, small, tuned⟩ := tune V T k hd
  let B i := fee (z i) + 4*n*V.rank*T.rank * a i
  have zB : Tendsto B tr.u.f (𝓝 0) := by
    simpa using! hz.fee_lim.add (za.const_mul (4*n*V.rank*T.rank))
  let q i := Real.sqrt (max (B i) (a' i))
  have zq : Tendsto q tr.u.f (𝓝 0) := by
    simpa using! (zB.max za').sqrt
  let L i := 2*k*(tr.w i).mass
  have ev : ∀ᶠ i in tr.u.f, ∃ (x : ℕ → V.Cut) (y : ℕ → T.Cut),
      (∀ j, Paid (x j) ∧ fee (x j) ≤ q i * L i * V.rank) ∧
      (∀ j, Paid (y j) ∧ fee (y j) ≤ q i * L i * T.rank) ∧
      Trade.quote n (z i) x y (m.sale (tr.w i) f g) ≤
        2 * Trade.noise V T n * L i + q i := by
    filter_upwards [hz.paid, zq.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
    have ai := ap i
    have pos : 0 < max (B i) (a' i) := ai.trans_le (le_max_right ..)
    have thin : B i ≤ q i ^ 2 := by simp [q,Real.sq_sqrt pos.le]
    unfold L
    rw [← Stamp.Sound.cost_sale (m := m) (tr.w i) f g]
    apply Trade.finite_quote
      (fun p => m.ticket ((tr.w i).lot f g p) p) (fun s => h.ok hp hk s _)
      hv ht (show 0 < q i from Real.sqrt_pos.mpr pos) hi'.le hi hn
      (show 0 ≤ a i by unfold a; positivity) thin
    intro p pg
    change 2*k*(tr.w i).d p < (2*k+1) * a' i
    linarith only [mul_le_mul_of_nonneg_left (cheap i p pg)
      (Nat.cast_nonneg (α := ℝ) k), ai]
  obtain ⟨x, ev⟩ := tr.u.eventually_exists.mp ev
  obtain ⟨y, ev⟩ := tr.u.eventually_exists.mp ev
  have cap : Tendsto (fun i => q i * L i) tr.u.f (𝓝 0) := by
    simpa using! zq.mul (tr.mass.const_mul (2*(k:ℝ)))
  have fall : Falling tr.u.f tr.w (fun i => (tr.w i).bid P f g n (x i) (y i)) :=
    Falling.bid hn
      (fun j => hf _ (cheap_cap hv cap (ev.mono fun _ hi => hi.1 j)))
      (fun j => hg _ (cheap_cap ht cap (ev.mono fun _ hi => hi.2.1 j)))
  apply (fall.add (Falling.lim tr.pos tr.mass zq le_rfl)).mono
  refine ev.mono fun i hi => ?_
  have d := (h.bid hk _ _ _ (A i) _ _ _ _).trans hi.2.2
  have sz : 0 ≤ L i := mul_nonneg (by positivity) (tr.w i).mass_nn
  unfold L at d sz
  linarith only [d,mul_le_mul_of_nonneg_right small sz,
    mul_le_mul_of_nonneg_right tuned (tr.w i).mass_nn]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
