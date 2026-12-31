module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Impact
public import OAI.NumberTheory.Langlands.BlochKato.SR.GroveBeacon
import OAI.NumberTheory.Langlands.Concave.Moreau
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Forcing peak slope by a second load

SR §26: analytic part of a new endpoint assay. In a horizontal vacancy
we start with any desired reading (unit), and put in a vertical-band leg
load on top, of size 1. Try to make the total slope ≥ 2 - ε in a large
ball. A proximal move for the perturbed sum must then be large and must
nearly saturate both readings' Lipschitz bounds. Parameters are held
fixed while passing to the core so we can recover *some* point, obtaining
the unit slope criterion for the horizontal vacancy reading.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

/-- One finite-anchor assay. The lower slope bound is strict here. -/
def Squall {X : Type} [MetricSpace X]
    (D : DegreePair X) (o : X) (J : X → ℝ) (a b ε r : ℝ) : Prop :=
  ∃ F : Concave X, o ∈ F.dom ∧
    (∀ x ∈ F.dom, x ∈ D.dom ∧
      F x - F o ≤ a*D.h x + b*D.v x + J x + (1+ε)*dist x o) ∧
    (∀ x, dist x o ≤ 2*r → ¬F.SlopeLe x (2-ε))

/-- Uniform cost bound for a witness. -/
def skirt (r a b : ℝ) := max (3*r) (max (9*r/a) (9*r/b))

lemma Squall.witness {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {D : DegreePair X} {o J a b ε r C}
    (q : Squall D o J a b ε r)
    (h : Roof D.h o C) (v : Roof D.v o C) (j : ∀ x, J x ≤ dist x o)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (tiny : a*C + b*C ≤ ε) (eps : ε ≤ 1/4) :
    ∃ y ∈ D.dom, dist y o ≤ skirt r a b ∧ (∀ s, -skirt r a b ≤ side D s y) ∧
      r ≤ dist y o ∧ (1-3*ε)*dist y o ≤ J y := by
  obtain ⟨F,f0,fp,fs⟩ := q
  let y := F.prox r o
  have fy : y ∈ F.dom := F.prox_mem hr o
  have ac : 0 ≤ a*C := mul_nonneg ha.le h.nonneg
  have bc : 0 ≤ b*C := mul_nonneg hb.le h.nonneg
  let d := dist y o
  have hd : 0 ≤ d := dist_nonneg
  have t : 2-ε < d/r := by
    by_contra! le
    have hy : d ≤ 2*r :=
      ((div_le_iff₀ hr).mp le).trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
    exact fs y hy ((F.slopeLe_prox hr o).mono (by rw [dist_comm]; exact le))
  obtain ⟨m,w⟩ := fp _ fy
  have hu := h.cap _ m.1
  have vu := v.cap _ m.2

  have f : d/r*d ≤ F y-F o := by
    have g := F.gap hr o f0
    rw [F.M_eq hr,dist_self,dist_comm o] at g
    linear_combination g
  have g : d/r*d ≤ (2 + 2*ε)*d :=
    f.trans (w.trans (by linear_combination a*hu + b*vu + j y + d*tiny))
  have low : r ≤ d := by
    rw [← one_mul r, ←le_div_iff₀ hr]; linarith
  have up : d ≤ 3*r := by
    rw [←div_le_iff₀ hr]
    linarith [le_of_mul_le_mul_right g (hr.trans_le low)]
  have nn : 0 ≤ d/r*d := by positivity
  have ee : (2+2*ε)*d ≤ 9*r := by
    have ee : 2+2*ε ≤ 3 := by linarith
    linear_combination 3*up + d*ee
  have hn : - (9*r/a) ≤ D.h y := by
    rw [←neg_div,div_le_iff₀ ha]
    linear_combination nn + f + w + b*vu + j y + d*tiny + d*ac + ee
  have vn : - (9*r/b) ≤ D.v y := by
    rw [←neg_div,div_le_iff₀ hb]
    linear_combination nn + f + w + a*hu + j y + d*tiny + d*bc + ee
  unfold skirt
  refine ⟨y,m,up.trans (le_max_left ..),?_,low,?_⟩
  · rintro (_|_)
    · exact le_trans (neg_le_neg ((le_max_left ..).trans (le_max_right ..))) hn
    · exact le_trans (neg_le_neg ((le_max_right ..).trans (le_max_right ..))) vn
  · linear_combination d*t.le + f + w + a*hu + b*vu + d*tiny

open Cal
variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}
variable {C : ℝ} {α : I → ℝ}

namespace Impact
variable {m : Impact Z a}

def Storm (m : Impact Z a) (C : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ 1/4 → ∀ r, 0 < r →
    ∃ A B, 0 < A ∧ 0 < B ∧ A*C+B*C ≤ ε ∧
      ∀ᶠ i in U.f, Squall ((G i).d a) ((G i).o a) (m.J i) A B ε r

private lemma choose_tail {X : I → Type} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop}
    (h : ∀ᶠ i in U.f, ∃ x, P i x) : ∃ u : ∀ i, X i, ∀ᶠ i in U.f, P i (u i) :=
  ⟨fun i => Classical.epsilon (P i),h.mono fun _ => Classical.epsilon_spec⟩

lemma Good.peak (h : m.Good C α 1) (w : m.Storm C) :
    Peak m.f (Z.g.o _) := by
  intro c hc lt R
  let ε := (1-c)/4
  have he : 0 < ε := by dsimp [ε]; linarith
  have ee : ε ≤ 1/4 := by dsimp [ε]; linarith
  obtain ⟨r,hr⟩ := exists_gt (max 0 (R/ε))
  obtain ⟨hr,rr⟩ := max_lt_iff.mp hr
  obtain ⟨A,B,hA,hB,sm,ev⟩ := w ε he ee r hr
  have q : ∀ᶠ i in U.f, ∃ y ∈ ((G i).d a).dom, dist y ((G i).o a) ≤ skirt r A B ∧
      (∀ s, -skirt r A B ≤ side ((G i).d a) s y) ∧ r ≤ dist y ((G i).o a) ∧
      (1-3*ε)*dist y ((G i).o a) ≤ m.J i y := by
    filter_upwards [ev,h.cap,h.tap] with i e c p
    refine e.witness (c.roof h.nn _ false) (c.roof h.nn _ true) ?_ hr hA hB sm ee
    intro x
    rw [dist_comm]
    simpa only [p.zero,one_mul,sub_zero] using p.lip ((G i).o a) x
  let : ∀ i, Nonempty ((G i).X a) := fun _ => ⟨(G _).o _⟩
  obtain ⟨u,hu⟩ := choose_tail q
  obtain ⟨x,s⟩ := h.full _ u (skirt r A B)
    (hu.mono fun _ hu => ⟨hu.1,hu.2.1,hu.2.2.1⟩)
  use x
  have dy := s.dist_tends (h.origin a)
  have low := ge_of_tendsto dy (hu.mono fun _ hu => hu.2.2.2.1)
  have gain := le_of_tendsto_of_tendsto (dy.const_mul (1-3*ε))
    (h.tends s) (hu.mono fun _ hu => hu.2.2.2.2)
  rw [dist_comm]
  have cost := (div_lt_iff₀ he).mp (rr.trans_le low)
  dsimp [ε] at gain cost
  linarith

lemma Good.endpoint [U.CI] (h : m.Good C α 1) (w : m.Storm C) :
    ∃ ξ, Beacon m.f ξ ∧ ∀ s, 0 ≤ s →
      Raises (Z.g.d a).v (Z.g.d a).v (ξ.ray · s) := by
  obtain ⟨ξ,f⟩ := (h.peak w).beacon
    (fun x y => by simpa only [one_mul] using h.lip x y) h.concave
  refine ⟨ξ,f,fun _ hs => rise_along ?_ hs⟩
  intro x t ht; rw [f.buse]
  exact sub_nonpos.mpr (h.gain_v x ht)

end Impact
end OAI.NumberTheory.Langlands.BlochKato.SR
