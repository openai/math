module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong.Sky

/-! Removing finiteness of tests gives the echo. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

namespace Gong
variable {H : t.Screen} {y s : ℝ} (g : Gong H y) (I : Box L)

open Filter _root_.Topology

lemma close (r : ∀ v, 0 ≤ v → (t.T v).Rational (H v)) (s : ℝ) {ε} (p : 0 < ε) :
    ∃ Z, g.Leg I w s Z ∧
      rk Z < rk (test H s w ⊓ test (octave H I) (s+t.mass I) w) + ε := by
  let P := {Z // g.Leg I w s Z}
  have : Nonempty P := ⟨⊤,g.leg_top I w s⟩
  have : IsDirected P (· ≥ ·) := ⟨fun a b =>
    ⟨⟨_,a.2.inf b.2⟩,show _ ≤ a.1 from inf_le_left,show _ ≤ b.1 from inf_le_right⟩⟩
  let x := ⨅ a : P, a.1
  have l (Z) (h : g.Leg I w s Z) : x ≤ Z := iInf_le (fun a : P => a.1) ⟨Z,h⟩
  have m : x ≤ test H s w ⊓ test (octave H I) (s+t.mass I) w :=
    le_inf (le_test.mpr fun _ _ a b c d =>
      Mor.push_le_iff.mpr (l _ (g.leg I a b c le_rfl (r _ a) (.inl d))))
      (le_test.mpr fun _ _ a b c d =>
        Mor.push_le_iff.mpr (l _ (g.leg I a b c le_sup_left
          ((r _ a).sup (song_rat ..)) (.inr ⟨d,le_sup_right⟩))))
  have := RankMetric.infConvergenceClass (t.T w).Cut
  have cv : Tendsto (fun a : P => a.1) atBot (𝓝 x) :=
    tendsto_atBot_iInf fun _ _ h => h

  obtain ⟨a,h⟩ := (((continuous_rk.tendsto x).comp cv).eventually
    (gt_mem_nhds (lt_add_of_le_of_pos (rk_mono m) p))).exists
  exact ⟨_,a.2,h⟩

include g
lemma echo {N} (hp : 0 ≤ N) (e : Stops H N)
    (r : ∀ v, 0 ≤ v → (t.T v).Rational (H v)) :
    Echo H (octave H I) N (t.mass I) y := by
  intro n d w hd hn hw
  have p := hp.trans_lt hn
  apply le_of_forall_pos_le_add
  intro x hx
  choose Z l c using fun i : ℕ => g.close (w:=w) I r (i*d) (div_pos hx p)
  apply (g.finite I n hp hd.le hn
    ((le_add_of_nonneg_right (t.mass_pos I).le).trans hw) e (r _ p.le) (fun i _ => l i)).trans
  apply le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (c i).le hd.le)
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [←mul_assoc,mul_div_cancel₀ _ p.ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong
