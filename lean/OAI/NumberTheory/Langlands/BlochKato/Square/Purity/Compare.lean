module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Padding
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Comparing different directions of padding

Although padding uses a specific path, we can get an upper bound
by using any sufficiently rich alternative. See `compare`.
This lets us compare the trim path to the padding path
in proving purity.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Section Filter Topology

variable {C : Canopy} (F : FirstRead C) (e : Width) (g : C.P) (x y : C.Crown)

private theorem late {w} (hw : Wide w) :
    ∀ᶠ n in atTop, ∀ i, F.lag n i < w i := by
  have lag n : F.lag n = C.wt F.path.full - C.wt (F.path.back n) := by
    rw [← F.path.sum n, map_add, add_sub_cancel_left]
    rfl
  have lim : Tendsto F.lag atTop (𝓝 0) := by
    rw [funext lag, ← sub_self (C.wt F.path.full)]
    exact tendsto_const_nhds.sub F.path.limit
  exact eventually_all.mpr fun i =>
    (tendsto_pi_nhds.mp lim i).eventually (gt_mem_nhds (hw i))

/-- Joint bound.
In the joint gauge g + full, estimate the rank of the join by
promoting information at a fine splitting in each gauge direction.
It suffices that the two small increments sum to the lag at m. -/
private theorem both (p q : C.P) (sum : p + q = g)
    (h : y ≤ C.shift p (F.raw (e + C.wt q) x))
    (n m : ℕ) (inc : C.wt q + F.lag n = F.lag m) (w) :
    rk (C.shift F.path.full y w ⊔ C.shift g (C.shift F.path.full (F.pad e x)) w) ≤
    rk (C.shift g (F.padded e x m) w) := by
  -- In both cases, put the short piece *into* raw.
  have a : C.shift F.path.full y ≤
      C.shift (p + F.path.back n) (F.raw (e + F.lag m) x) := by
    apply (C.mono _ h).trans
    rw [C.comm _ p, C.add, ← F.path.sum n, C.add, ← inc, ← add_assoc]
    exact C.mono _ (C.mono _ (F.move _ _ _))

  have b : C.shift g (C.shift F.path.full (F.pad e x)) ≤
      C.shift (p + F.path.back n) (F.raw (e + F.lag m) x) := by
    rw [F.shift_pad]
    apply (C.mono _ (iInf_le _ n)).trans
    rw [← sum, C.add, C.add, FirstRead.padded, C.comm q, ← inc, add_comm (C.wt q),
      ← add_assoc]
    exact C.mono _ (C.mono _ (F.move _ _ _))

  apply (rk_mono (sup_le (a w) (b w))).trans
  have mass : C.wt (p + F.path.back n) = C.wt (g + F.path.back m) := by
    apply add_right_cancel (b := F.lag n)
    rw [← sum, add_right_comm p q, map_add _ (_ + _), add_assoc, inc]
    unfold FirstRead.lag
    rw [← map_add, add_assoc, F.path.sum, ← map_add, add_assoc, F.path.sum]
  rw [FirstRead.padded, ← C.add, C.rk_shift', C.rk_shift', mass]

open RankMetric

/-- If y lies below all the promotions coming from a rich enough set
of splittings of g, then y lies below the padded probe shifted by g.

Here a splitting into a big piece p and a small piece q is used by reading
with increment increased by the weight of q, then shifting by p. -/
theorem compare (hg : Wide (C.wt g))
    (h : ∀ δ, Wide δ → δ ≤ C.wt g →
      ∃ p q, p + q = g ∧ C.wt q = δ ∧ y ≤ C.shift p (F.raw (e + C.wt q) x)) :
    y ≤ C.shift g (F.pad e x) := by
  rw [← C.shift_le_shift F.path.full, C.comm _ g]
  intro w
  rw [← sup_eq_right]
  symm
  apply eq_of_le_of_rk_ge le_sup_right
  let := Ranked.metricSpace (C.b.Leaf w)
  have lim : Tendsto (fun m => rk (C.shift g (F.padded e x m) w)) atTop
      (𝓝 (rk (C.shift g (C.shift F.path.full (F.pad e x)) w))) := by
    rw [F.shift_pad, C.shift_iInf, iInf_apply]
    exact (continuous_rk.tendsto _).comp
      (tendsto_atTop_iInf fun _ _ t => C.mono _ (F.decreasing _ _ t) _)
  apply ge_of_tendsto lim
  filter_upwards [late F hg] with m hm
  obtain ⟨n,hn⟩ := (late F (F.path.wide m)).exists
  obtain ⟨p,q,s,d,l⟩ := h (F.lag m - F.lag n) (fun i => sub_pos.mpr (hn i))
    (fun i => (sub_le_self _ (F.path.wide n i).le).trans (hm i).le)
  exact both F e g x y p q s l n m (by rw [d, sub_add_cancel]) w

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
