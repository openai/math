module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Tape.Gauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Seed

/-!
# Gauged readings detect the direct readings

First assume some (possibly very low) readings at the site. Stretch
the negative weight vector; the minimum factor realizing the thresholds
cannot exceed one, by a strict gauge estimate. Now drop the assumption
by seeding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L I : Type} [Fintype I]
variable {t : Tape I L (QpBar p)} {h b : I → ℝ}

namespace Tape.Valid

variable [Engine] [Nontrivial N] [Finite L]
variable {D : Stage p N (.fixed L)} {w : World D} {x : Book N} {f : I → FixedRaw p L}

private lemma tighten (ht : t.Valid h) (hn : ∀ i, h i < 0)
    (hp : ∀ i, w.Mark x (t.pulse f i) (t.degree i * h i))
    {r : ℝ} (hr : 1 < r) (hf : ∀ i, w.Mark x (f i) (r * h i)) (i) :
    w.Better x (f i) (r * h i) := by
  have he : r * h i < h i := by simpa using mul_lt_mul_of_neg_right hr (hn i)
  have k := (hp i).better (mul_lt_mul_of_pos_left he (Nat.cast_pos.mpr (ht.pos i)))
  have c := k.add (ht.correction (ht.stretch hr.le) hf i).neg
  rw [← sub_eq_add_neg, sub_sub_cancel] at c
  exact c.root (hf i).compact (ht.pos i)

private lemma seeded (ht : t.Valid h) (hn : ∀ i, h i < 0)
    (hp : ∀ i, w.Mark x (t.pulse f i) (t.degree i * h i))
    (hs : ∀ i, ∃ b, w.Mark x (f i) b) :
    ∀ i, w.Mark x (f i) (h i) := by
  choose b hb using hs
  let S : Set ℝ := {r | 1 ≤ r ∧ ∀ i, w.Mark x (f i) (r * h i)}
  have hl : BddBelow S := ⟨1,fun _ h => h.1⟩
  have k : S.Nonempty := by
    suffices ∀ᶠ r in atTop, r ∈ S from this.exists
    filter_upwards [eventually_ge_atTop 1,
      eventually_all.mpr fun i => eventually_ge_atTop (b i / h i)] with r hr hk
    exact ⟨hr,fun i => (hb i).mono ((div_le_iff_of_neg (hn i)).mp (hk i))⟩
  let r := sInf S
  have hr : 1 ≤ r := le_csInf k (fun _ h => h.1)
  have hf (i) : w.Mark x (f i) (r * h i) := by
    have hc := (hb i).compact
    refine ⟨hc,(hc.live 0).read_of_lt fun d hd => ?_⟩
    obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt k ((lt_div_iff_of_neg (hn i)).mpr hd)
    exact ((hs.2 i).mono ((lt_div_iff_of_neg (hn i)).mp hlt).le).read
  rcases hr.eq_or_lt with he | hlt
  · simpa [← he] using hf
  have hm : ∀ᶠ s in 𝓝 r, s ∈ S := by
    refine (le_mem_nhds hlt).and (eventually_all.mpr fun i => ?_)
    exact (tendsto_id.mul_const (h i)).eventually (ht.tighten hn hp hlt hf i).near
  obtain ⟨s,hs,hlt⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ s in 𝓝[<] r, s < r from self_mem_nhdsWithin)).exists
  exact (hlt.not_ge (csInf_le hl hs)).elim

lemma detect (ht : t.Valid h) (hn : ∀ i, h i < 0)
    (hp : ∀ i, w.Mark x (t.pulse f i) (t.degree i * h i))
    (hf : ∀ i, w.Compact (f i)) (i) : w.Mark x (f i) (h i) := by
  have hs := (ladder_sum fun i => seed (hf i) x).bid
  rw [Finset.sum_const_zero] at hs
  refine ⟨hf i,Assembly.BaseLaw.read_reflect ((hf i).live 0) fun r hr => ?_⟩
  obtain ⟨v,hv,h⟩ := hs r hr
  exact ⟨v,hv,(ht.seeded hn (fun j => (hp j).extend hv.le) h i).read⟩

end Tape.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
