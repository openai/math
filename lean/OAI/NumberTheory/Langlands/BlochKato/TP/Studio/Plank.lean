module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tiny
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type}

/-- Simultaneous row-wise choice. -/
lemma pick_rows {X : Type} [Nonempty X] {p : ∀ n, I n → X → Prop}
    (h : ∀ᶠ n in uf.f, ∀ i, ∃ x, p n i x) :
    ∃ f : RowSeq I X, ∀ᶠ n in uf.f, ∀ i, p n i (f n i) := by
  classical
  exact ⟨fun n i => if e : ∃ x, p n i x then e.choose else Classical.ofNonempty,
    h.mono fun n hn i => by dsimp only; rw [dite_eq_left (hn i)]; exact (hn i).choose_spec⟩

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Lighter than `weight`. -/
def HS.light (x : HS I K) (j : ℕ) : HB I :=
  HB.mk (fun n i => (reps x n i).size (1/4) j) <|
    (x.fit.weight j).of_abs_le (Eventually.of_forall fun n i => by
      rw [abs_of_nonneg ((reps x n i).size_nonneg (by norm_num) _)]
      exact Seam.size_le_weight _ (by norm_num) _)

lemma Draw.light {x : HS I K} {f} (h : Draw x f) (j) :
    Draw (x.light j) (fun n i => (f n i).size (1/4) j) :=
  (HB.draw_mk _ _).iff.mpr (h.eventually.mono fun n hn i => by rw [hn])

namespace Slices
@[scoped ultra_rule] lemma reel_light {x : HS I K} {f} (h : Draw x f) (j) :
    (reel h).light j = reel (h.light j) := rfl
end Slices

open scoped Slices

lemma HS.light_le (x : HS I K) (j) : x.light j ≤ x.weight j := by
  ultra with n i; exact Seam.size_le_weight _ (by norm_num) _

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Packets

variable (P : Packets K)

/-- Hyper padding. As in base `Packets.quantitative`, with costs uniform in rows and the
witness switch lying in HS itself. -/
lemma h_quantitative (U : OpenNormalSubgroup K) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (I : ℕ → Type) (X : HB I), 1 ≤ X →
      ∀ p : HS I K, p.Level U →
        P.HAllows p (HB.const I C * p.light k * X.recip)
          (X^17 * HB.const I C * p.light k) := by
  obtain ⟨k,C,hC,h⟩ := P.switches U
  let D := (C+C)+(C+C)
  refine ⟨k,D 0,add_nonneg (add_nonneg (hC _) (hC _)) (add_nonneg (hC _) (hC _)), ?_⟩
  intro I X hX p hp
  obtain ⟨q,hq⟩ := pick_rows (I := I)
    (p := fun n i q => P.Switch (reps p n i) q ∧
      ∀ j s, Paid U k C (reps X n i) (reps p n i) (q j s))
    (by ultra [hX,hp] with n hn hp i; exact h _ (hn i) _ (hp i))
  have fit (j s) : SeamFit (fun n i => q n i j s) := by
    refine ⟨fun l => ?_,U,hq.mono fun n hn i => ((hn i).2 j s).level⟩
    apply (((X.qp.pow 17).mul (RowQP.const (C l))).mul ((draw p).light (l+k)).qp).of_abs_le
    filter_upwards [hq] with n hn i
    rw [abs_of_nonneg (Seam.weight_nonneg ..)]
    exact ((hn i).2 j s).weight l
  have bothq : ∀ᶠ n in uf.f, ∀ i,
      Paid U k D (reps X n i) (reps p n i) (both (q n i)) := by
    filter_upwards [hq] with n hn i
    have h' := (hn i).2
    exact ((h' _ _).add (h' _ _)).add ((h' _ _).add (h' _ _))
  refine ⟨fun j s => HS.mk _ (fit j s), ?_, ?_, ?_⟩
  · ultra [hq] with n hn i
    exact (hn i).1
  · ultra [bothq,hX] with n hn hx i
    rw [max_eq_left (hx i), ← div_eq_mul_inv, le_div_iff₀ (lt_of_lt_of_le zero_lt_one (hx i)),
      mul_comm]
    exact (hn i).mass
  · ultra [bothq] with n hn i
    apply ((le_abs_self _).trans (Seam.abs_flip_mass_le _ 0)).trans
    simpa only [zero_add] using (hn i).weight 0

private lemma afford (a b : HB I) :
    a * (max 1 (a * max b 1)).recip ≤ b.recip := by
  ultra with n i
  rw [max_eq_left (le_max_left ..), ← div_eq_mul_inv,
    div_le_iff₀ (lt_of_lt_of_le (show (0:ℝ) < 1 from zero_lt_one) (le_max_left ..)),
    ← div_eq_inv_mul, le_div_iff₀ (lt_of_lt_of_le (show (0:ℝ) < 1 from zero_lt_one) (le_max_right ..))]
  exact le_max_right ..

lemma h_cheap (p : HS I K) (b : HB I) : ∃ c, P.HAllows p b.recip c := by
  obtain ⟨U,hp⟩ := p.exists_level
  obtain ⟨k,C,-,h⟩ := P.h_quantitative U
  exact ⟨_, (h I _ le_sup_left p hp).mono (afford _ b) le_rfl⟩

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
