module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Deep
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Box
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitBasic

/-!
# Dial that combines jet weights

For nonnegative weights mix individual jet dials, reading in reverse
a lower bound on the weight of every term in the Taylor expansion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open Edge

variable {μ : Type} [Fintype μ]

def dot (w l : μ → ℝ) := ∑ i, w i * l i

lemma dot_add (v w l : μ → ℝ) : dot (v+w) l = dot v l + dot w l := by
  simp [dot,add_mul,Finset.sum_add_distrib]

lemma dot_one [DecidableEq μ] (i : μ) (c : ℝ) (l : μ → ℝ) :
    dot (Pi.single i c) l = c * l i := by
  unfold dot
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j h; simp [h]

lemma moment_dot (w : μ → ℝ) (e : μ →₀ ℕ) :
    moment w e = dot w (fun i => e i) := rfl

def highRow (u : Ultrafilter ℕ) (x : μ → K) (w : μ → ℝ) (s : ℝ) : Word μ u :=
  row u (fun n => High x w (n.factorial * s)) (fun _ => High.zero) High.add High.neg

variable {u : Ultrafilter ℕ} {x : μ → K} {w : μ → ℝ}

lemma mem_highRow {s : ℝ} {f : ℕ → Poly μ} :
    (↑f : Raw μ u) ∈ highRow u x w s ↔ ∀ᶠ n in u, High x w (n.factorial * s) (f n) :=
  Iff.rfl

lemma highRow_add {v : μ → ℝ} {r s : ℝ} :
    highRow u x v r ⊓ highRow u x w s ≤ highRow u x (v+w) (r+s) := by
  intro z
  induction z using Germ.inductionOn
  rintro ⟨hr,hs⟩
  apply mem_highRow.mpr
  filter_upwards [mem_highRow.mp hr,mem_highRow.mp hs] with n hr hs e he
  rw [mul_add,moment_dot,dot_add]
  exact add_le_add (hr e he) (hs e he)

structure Weighs (x : μ → K) (w : μ → ℝ) (d : Dial μ) : Prop where
  forward {u : Ultrafilter ℕ} {F m a} {z : Raw μ u} {l : μ → ℝ}
      (hz : z ∈ deck u F m a)
      (hj : ∀ i, z ∈ jet u i (x i) (l i)) :
      z ∈ d.lit u F m a (dot w l)
  read {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {F m a s t} (h : s < t) :
      d.lit u F m a t ≤ highRow u x w s

namespace Weighs

lemma zero (x : μ → K) : Weighs x 0 (.const 0) where
  forward hz _ := by
    simp only [Dial.lit_const, dot, Pi.zero_apply,zero_mul,Finset.sum_const_zero, ite_eq_left le_rfl]
    exact hz
  read _ _ _ _ _ _ h := by
    rw [Dial.lit_const]
    split
    · rename_i ht
      intro z
      induction z using Germ.inductionOn
      exact fun _ => mem_highRow.mpr (Eventually.of_forall fun _ =>
        (High.nonneg le_rfl).mono
          (mul_nonpos_of_nonneg_of_nonpos (fac_pos _).le (h.le.trans ht)))
    · exact bot_le

lemma one [DecidableEq μ] (x : μ → K) (i : μ) {c : ℝ} (hc : 0 < c) :
    Weighs x (Pi.single i c) (.scale c (.site i (some (x i)))) := by
  constructor
  · intro u F m a z l hz hj
    rw [dot_one,Dial.lit_scale hc,mul_div_cancel_left₀ _ hc.ne', Dial.lit_site]
    have h : sprig u a i (some (x i)) (l i) ≤ close (sprig u a i (some (x i))) (l i) :=
      le_close_iff.mpr fun _ h => sprig_anti h.le
    exact ⟨hz,h (hj i)⟩
  · intro u hu F m a s t h
    rw [Dial.lit_scale hc,Dial.lit_site]
    obtain ⟨r,hs,ht⟩ := exists_between ((div_lt_div_iff_of_pos_right hc).mpr h)
    refine inf_le_right.trans ((close_le _ ht).trans ?_)
    intro z
    induction z using Germ.inductionOn
    intro hz
    apply mem_highRow.mpr
    filter_upwards [mem_jet.mp hz,(gap_floor hs).filter_mono hu] with n hj hs e he
    rw [moment_dot,dot_one]
    rw [mul_comm c,← div_le_iff₀ hc,mul_div_assoc]
    exact hs.trans (Nat.cast_le.mpr (exponent_of_dvd i _ hj he))

lemma add {v : μ → ℝ} {d e : Dial μ} (hd : Weighs x v d) (he : Weighs x w e) :
    Weighs x (v+w) (.plus d e) := by
  constructor
  · intro u F m a z l hz hj
    rw [dot_add,Dial.lit_plus]
    refine le_blend (d.lit u F m a) _ le_rfl ?_
    exact ⟨hd.forward hz hj,he.forward hz hj⟩
  · intro u hu F m a s t h
    rw [Dial.lit_plus]
    refine blend_le_of h fun b c hbc => ?_
    obtain ⟨y,hy,hb⟩ := exists_between (sub_lt_iff_lt_add.mpr hbc)
    rw [show s = y + (s-y) by ring]
    exact (inf_le_inf (hd.read hu hb) (he.read hu (by linarith only [hy]))).trans highRow_add

lemma exists_dial (x : μ → K) (hw : 0 ≤ w) : ∃ d, Weighs x w d := by
  classical
  have est (s : Finset μ) : ∃ d, Weighs x (∑ i ∈ s, Pi.single i (w i)) d := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (show ∃ d, Weighs x 0 d from ⟨_,zero x⟩)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      rcases (show 0 ≤ w i from hw i).eq_or_lt with he|hp
      · simpa [← he]
      obtain ⟨e,h⟩ := ih
      exact ⟨_,(one x i hp).add h⟩
  have eq : (∑ i, Pi.single i (w i)) = w := by
    ext i
    rw [Finset.sum_apply,Fintype.sum_eq_single i]
    · simp
    · intro j h; simp [Ne.symm h]
  simpa only [eq] using est Finset.univ

end Weighs

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
