module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing

import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw
import OAI.Probability.Langlands.CovarianceReindexing
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Soundness of passive snapshots

Permutations and product laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Lab Probability.Langlands.Cov _root_.Filter
open scoped Topology

variable {I κ m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {E : κ → Type} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {L L' : I → Lab finiteKit} {X : I → Geo finiteKit} {Ω : I → Type}
  (U : UFrame I) (r : ℝ) (c : Tapestry E W X)
  (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i)

structure Capture : Prop where
  resolves : ∀ᶠ i in U.f, Resolves (e i)
  weighs : Weighs U.f r c
  site : WeighsAt U.f r c e w

variable {U r c e w}

theorem Resolves.pull {Ω : Type} {X : Geo finiteKit} {e : Eye X Ω}
    (h : Resolves e) {A B : Lab finiteKit} (g : Gate A B)
    {t : Tone B} (ht : t.Good) (x : State X A) (w) :
    e.J x (Tone.pull g t) w = e.J (push g x) t w := by
  have := h.cone
  obtain ⟨_,_,h⟩ := h.law
  exact h.J_pull _ _ ht _

theorem Resolves.extend {Ω : Type} {X : Geo finiteKit} {e : Eye X Ω}
    (h : Resolves e) {A B C : Lab finiteKit} (g : Gate C (A.prod B))
    {t : Tone A} (ht : t.Good) (a) (z : State X C) (w)
    (x : State X A) (y : State X B) (hs : push g z = x ⊗ₑ y) :
    e.J z (Tone.pull g (t.product (Tone.full B a))) w = e.J x t w + a * lon y := by
  rw [h.pull _ (ht.product (Tone.good_full ..)), hs]
  have := h.cone
  obtain ⟨_,_,hl⟩ := h.law
  exact hl.J_prism h.prism x y ht a w

omit [Fintype m] in
theorem snapshot_eq {x : ∀ i, Point m → State (X i) (L i)} (hr : 0 < r)
    {t : Probes L} {P} {b}
    (hb : Tendsto (fun i => (e i).J (x i P) (t i) (w i) - (e i).J (x i 1) (t i) (w i))
      U.f (𝓝 (r*b))) :
    snapshot U r e w x t P = b := by
  unfold snapshot
  rw [hb.limUnder_eq, mul_div_cancel_left₀ _ hr.ne']

namespace Capture

variable (h : Capture U r c e w)
include h

theorem word : WordRate U.f X r W :=
  ⟨h.weighs.pos,h.weighs.rate⟩

theorem exposure (S : Stack E m) : Exposure U r e w (fun i => c i S) where
  resolves := h.resolves
  pos := h.weighs.pos
  metric := h.weighs.metric S
  solar _ _ _ hs := h.site _ _ _ hs tendsto_const_nhds

theorem split {x : ∀ i, Point m → State (X i) (L i)}
    {z : ∀ i, Point (m ⊕ n) → State (X i) (L' i)}
    (hx : Exposure U r e w x)
    (T : Stack E n)
    (g : ∀ i, Gate (L' i) ((L i).prod (Strip (W i) n)))
    (hz : ∀ i (P : Point m) (Q : Point n), push (g i) (z i (P.prod Q)) = x i P ⊗ₑ c i T Q)
    {t : Probes L} (ht : Moderate U.f X t) (a : ℝ) (P : Point m) (Q : Point n) :
    snapshot U r e w z (extendProbe (fun i => (g i).toEquiv) t a) (P.prod Q) =
      snapshot U r e w x t P - a * logVol Q := by
  refine snapshot_eq h.weighs.pos ?_
  have H := h.weighs.longitude T 1 Q
  rw [logVol_one, sub_zero] at H
  rw [mul_sub, sub_eq_add_neg, ← neg_mul, mul_left_comm (-r)]
  refine ((hx.tendsto ht P).add (H.const_mul a)).congr' ?_
  have h1 : (1 : Point m).prod (1 : Point n) = 1 := Point.ext Matrix.fromBlocks_one
  filter_upwards [h.resolves,ht.good] with i he hi
  rw [← h1]
  symm
  refine (congrArg₂ (· - ·) (he.extend (g i) hi a _ (w i) _ _ (hz i P Q))
    (he.extend (g i) hi a _ (w i) _ _ (hz i 1 1))).trans ?_
  ring

theorem sound : Album.Sound U.f X r (photo U r c e w) where
  law S := (h.exposure S).jLaw
  full S a P := by
    refine snapshot_eq h.weighs.pos ?_
    have H := h.weighs.longitude S 1 P
    rw [logVol_one, sub_zero] at H
    rw [neg_mul, mul_neg, ← neg_mul, mul_left_comm]
    apply (H.const_mul a).congr'
    filter_upwards [h.resolves] with i hi
    have := hi.cone
    obtain ⟨_,_,hl⟩ := hi.law
    rw [hl.J_full, hl.J_full, mul_sub]
  prod S T _ ht a P Q := h.split (h.exposure S) T
    (fun _ => (Strip.sew ..).symm)
    (z := fun i => c i (S.sum T))
    (fun i _ _ => by simp [Shuttle.split]) ht a P Q
  perm S g t ht P := by
    refine snapshot_eq h.weighs.pos ?_
    apply ((h.exposure S).tendsto ht P).congr'
    filter_upwards [h.resolves,ht.good] with i he hi
    have eq (P) :
        (e i).J (c i (S.reindex g) (Point.reindex P g)) (reindexProbes g t i) (w i) =
        (e i).J (c i S P) (t i) (w i) := by
      refine (he.pull (Strip.reindex _ g).symm hi _ _).trans ?_
      rw [(c i).reindex, push_symm_push]
    rw [← Point.reindex_one g, eq, eq]

end Capture
end OAI.NumberTheory.Langlands.BlochKato.Cal
