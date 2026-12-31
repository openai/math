module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Extraction

/-!
# Enclosing a high seed
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

namespace Divisor

variable [A.DivisorAlgebra] {D Z : A.Divisor}

private lemma sep_add {X Y : A.Divisor} (hx : X ⊓ D = 0) (hy : Y ⊓ D = 0) :
    (X+Y) ⊓ D = 0 := by
  have step : (X+Y) ⊓ D ≤ X := calc
    _ ≤ (X+Y) ⊓ (X+D) := inf_le_inf le_rfl le_add_self
    _ = X := by rw [← add_inf,hy,add_zero]
  exact ((le_inf step inf_le_right).trans hx.le).antisymm bot_le

lemma twice_of_test
    (test : ∀ J : A.Divisor, J ≤ D → J.deg ≤ 2 * (J ⊓ Z).deg) :
    D ≤ Z + Z := by
  let T := Z+Z
  let X := D-T
  let Y := T-D
  have dx : (D ⊓ T) + X = D := inf_add_sub ..
  have ty : (D ⊓ T) + Y = T := by rw [inf_comm]; exact inf_add_sub ..
  have xy : X ⊓ Y = 0 := by
    apply add_left_cancel (a := D ⊓ T)
    rw [add_inf,dx,ty,add_zero]
  have it (n : ℕ) : ∃ J : A.Divisor, J ≤ D ∧ J ⊓ Y = 0 ∧ n * X.deg ≤ J.deg := by
    induction n with
    | zero =>
      exact ⟨0,bot_le,inf_eq_left.mpr bot_le, by rw [Nat.cast_zero,zero_mul,deg_zero]⟩
    | succ n ih =>
      obtain ⟨J,hj,sep,low⟩ := ih
      let K := J ⊓ Z
      have k : K ⊓ Y = 0 :=
        ((inf_le_inf inf_le_left le_rfl).trans sep.le).antisymm bot_le
      refine ⟨K + K + X, ?_, sep_add (sep_add k k) xy, ?_⟩
      · suffices K + K ≤ D ⊓ T from (add_le_add this le_rfl).trans dx.le
        apply (add_le_add_iff_right Y).mp
        rw [ty, ← sup_add_inf, sep_add k k, add_zero]
        exact sup_le (add_le_add inf_le_right inf_le_right) tsub_le_self
      · rw [deg_add, deg_add, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add (low.trans ((test J hj).trans (two_mul K.deg).le)) le_rfl
  apply tsub_eq_zero_iff_le.mp
  change X = 0
  by_contra hn
  have pos : 0 < X.deg :=
    (deg_zero (A := A)).symm.trans_lt (deg_strictMono (lt_of_le_of_ne bot_le (Ne.symm hn)))
  obtain ⟨n,hn⟩ := exists_nat_gt (D.deg / X.deg)
  obtain ⟨J,hj,_,low⟩ := it n
  exact ((div_lt_iff₀ pos).mp hn).not_ge (low.trans (deg_strictMono.monotone hj))

end Divisor

variable [A.DivisorAlgebra] [A.DivisorLaws]
  [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]
  [A.SecantLaws] [Uncountable ι]

/-- First hypothesis to bound the degree; second hypothesis visible corner
input on packets of large width. -/
lemma GainReady.enclose (h : A.GainReady)
    {v : Chart G ι → Cut S → ℝ} (hv : A.Probe v)
    {l l' : ℝ} (hl : l' < l)
    (Z : A.Divisor) (t B : ℝ)
    (bound : ∀ Q : Chart G ι, t < Q.width →
      (A.obj Q).size (A.seed v l' Q (A.whole Q)) ≤ B)
    (vis : ∀ Q : Chart G ι, t < Q.width → B < Q.width →
      ∀ J : A.Divisor, J.deg ≤ B → A.High v l Q (J Q) → J.deg ≤ 2 * (J ⊓ Z).deg) :
    ∃ t₀, ∀ Q : Chart G ι, t₀ < Q.width →
      A.seed v l Q (A.whole Q) ≤ (Z + Z : A.Divisor) Q := by
  obtain ⟨_, variation⟩ := h.var hv
  obtain ⟨P,hp⟩ := h.chart (|t|+|B|+1)
  have pt : t < P.width := by rw [hp]; linarith [le_abs_self t, abs_nonneg B]
  have pb : B < P.width := by rw [hp]; linarith [le_abs_self B, abs_nonneg t]
  have pp : 0 < P.width := by rw [hp]; positivity
  obtain ⟨R,hr⟩ := h.chart (2*P.width)
  refine ⟨2*R.width, fun Q hq => ?_⟩
  have w := variation.seed_invariant (h.inv_whole Q.width) l
  have high (Q' : Chart G ι) (_ : Q'.width = Q.width) :=
    (variation.viable Q').high_seed l (A.obj Q').has_hi
  have b := bound R (by linarith)
  obtain ⟨D,hs,hd⟩ := h.hull_free hv w high hl hq (b.trans_lt (by linarith))
  have db := hd.trans b
  have test (J : A.Divisor) (hj : J ≤ D) : J.deg ≤ 2 * (J ⊓ Z).deg := by
    have jb := (Divisor.deg_strictMono.monotone hj).trans db
    apply vis P pt pb J jb
    exact h.descend_high hv w high hs (by linarith) hj (jb.trans_lt pb)
      (by linarith [J.nonneg])
  exact (hs.contains rfl).trans (Divisor.monotone Q (Divisor.twice_of_test test))

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
