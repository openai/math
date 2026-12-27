module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Recover.Pluck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Recovery


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Recover

variable {K : Type} [Fintype K] [DecidableEq K]
    {P : K → Pencil} [∀ i, (P i).IsArith]
    (c : Factorial) (X : Rectangle K) {t : Twist P} {L : ℝ}

open Real Topology Canvas

lemma Stage.close (d : Stage P) (full : ∀ i, (P i).IsFull)
    (hx : 0 ≤ d.X.2) {V} (hv : d.X.vol < V) :
    ∃ A, ∀ᶠ F in atTop, size (d.screen F A) ≤ V := by
  classical
  obtain ⟨b⟩ := Batch.nonempty d
  obtain ⟨E, inf, gauss⟩ := Mirage.gauss full b.σ.pure b.σ.ne
  refine b.criterion hx (b.ratio full hx) (∑ v ∈ E, Pole.atBase v)
    (Pole.IsPin.sum fun v _ => Pole.isPin_atBase v) ?_ hv
  intro η pos
  obtain ⟨D, deg⟩ := d.degree_bound hx
  obtain ⟨B, _, want⟩ := Mirage.recover full b.σ.pure b.σ.ne D (half_pos pos)
  obtain ⟨a, ha, h⟩ := b.listen B (half_pos pos) E
  obtain ⟨G, low, k⟩ := want a ha.le
  filter_upwards [h, self_mem_nhdsWithin] with q h hq
  filter_upwards [d.bounds, h G low, d.scale.eventually k,
    d.index.eventually (deg.and (b.degree hx (le_of_lt hq)))]
    with r listed h k size f hf v m
  simp [Pole.atBase_inl]
  split
  · rename_i hv
    have bd i : (degrees P (b.slack q) r.n) i ≤ D*r.n.factorial := by
      apply le_trans _ (size.1 i)
      rw [size.2, Pi.add_apply]
      exact Nat.le_add_right ..
    apply (k v f _ hf.1 bd _ (h f hf v hv) m).trans_eq
    rw [← mul_add, add_assoc, add_halves]
  · rename_i hv
    have non : ¬ v.IsArch := fun e => hv (by rw [e]; exact inf)
    apply ((coeff_le_norm ..).trans (gauss v hv _ _ _ hf.1)).trans
    rw [←hf.2]
    have := norm_le_finite non (listed.cheap v)
    rw [d.capY] at this
    simpa [Pole.H_inl, non] using this

public lemma mu_close (full : ∀ i, (P i).IsFull) (_h : t.fee ≤ L)
    (hx : 0 ≤ X.2) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Finset (Test P),
      ∀ᶠ F in atTop,
        size (⨅ T ∈ A, (T.expr.eval (leaf P c F (X + t.enlarge L))).level (T.threshold t L)) ≤
          X.vol + ε := by
  exact Stage.close ⟨c, X, t, L⟩ full hx (show X.vol < _ by linarith)

end Recover
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
