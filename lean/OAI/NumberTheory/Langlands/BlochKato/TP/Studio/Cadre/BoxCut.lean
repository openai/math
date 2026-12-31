module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Equipped.BoxPulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch

/-! # Finite splitting maps -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace Studio.Cadre

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (D : Cadre K) (U : Coef)

open Classical

def boxRise (d v) : D.X U d →ₗ[D.E.R] D.X U v :=
  if h : D.X U d ≤ D.X U v then Submodule.inclusion h else 0

def boxCut (v d w : ℕ →₀ Pole K) : D.X U v →ₗ[D.E.R] D.X U d :=
  if h : ∃ f : D.X U v →ₗ[D.E.R] D.X U d, ∀ x, x.val - (f x).val ∈ D.X U w then h.choose
  else 0

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}
variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}

namespace Equipped

variable (h : D.Equipped R)
include h

lemma box_rise {U : Coef} (l : d ≤ v) (x : D.X U d) :
    (D.boxRise U d v x).val = x.val := by
  rw [boxRise,dite_eq_left (h.box_le U l)]
  rfl

variable (s : BoxSplit D.b i a p v d w)
include s

lemma box_cut {U : Coef} (x : D.X U v) :
    x.val - (D.boxCut U v d w x).val ∈ D.X U w := by
  rw [boxCut,dite_eq_left (h.box_slice U s)]
  exact (h.box_slice U s).choose_spec x


variable {U : Coef}

lemma box_cut_iff (x : D.X U v) (y : D.X U d) :
    D.boxCut U v d w x = y ↔ x.val - y.val ∈ D.X U w := by
  constructor
  · rintro rfl; exact h.box_cut s x
  · intro k
    refine Subtype.ext (sub_eq_zero.mp (h.box_cross U s
      ((D.X _ d).sub_mem (D.boxCut U v d w x).property y.property) ?_))
    simpa using (D.X _ w).sub_mem k (h.box_cut s x)

lemma box_cut_nat {V : Coef} (f : U →+ V) (x : D.X U v) :
    D.boxCut V v d w (D.xmap f v x) = D.xmap f d (D.boxCut U v d w x) := by
  rw [h.box_cut_iff s]
  change D.map f _ - D.map f _ ∈ _
  rw [← map_sub]
  exact D.goes f w (h.box_cut s x)

lemma box_cut_add (x : D.X U v) :
    (D.boxCut U v d w x).val + (D.boxCut U v w d x).val = x.val := by
  let y := D.boxCut U v d w x
  have e : D.boxCut U v w d x = ⟨_,h.box_cut s x⟩ := by
    rw [h.box_cut_iff s.symm]
    change x.val - (x.val - y.val) ∈ _
    rw [sub_sub_cancel]
    exact y.property
  rw [e]
  exact add_sub_cancel _ _


lemma box_cut_fee {dye : D.Pigment} {c : ℝ} (hc : dye.Sane c) (m : ℕ) [NeZero m]
    {r H : ℝ} (hr : 1 ≤ r) (hH : 2 ≤ H)
    {x : D.X (Coef.pair m) v} (hx : x.val ∈ dye.low m v r) :
    D.E.Force (c * boxVol D.b d / H) (fun g =>
      (g • D.boxCut _ v d w x).val ∈ dye.low m d (H^c*r)) := by
  refine (hc m).patch s.high i (Grid.Apart.singleton s.symm.nonneg)
    (by simpa [Grid.whole] using s.width) hr _
    (D.boxCut _ v d w x).property ?_ hH
  intro q hq
  rw [Finset.mem_singleton] at hq
  subst q
  refine ⟨a,x.val,s.inf, ?_,?_⟩
  · rwa [← s.v_eq]
  · rw [← s.v_eq, ← s.w_eq, ← neg_sub]
    exact Submodule.neg_mem _ (h.box_cut s x)

end Equipped

lemma Equipped.box_cut_multi (h : D.Equipped R)
    (hv : BoxHigh D.b v) {g : Finset (Pole K)} (hg : Grid.Apart g)
    (hw : Pole.width (Grid.whole g) = boxWidth D.b v i)
    (s : ∀ p ∈ g, BoxSplit D.b i a p v d (v - Finsupp.single i p))
    {dye : D.Pigment} {c : ℝ} (hc : dye.Sane c) (m : ℕ) [NeZero m]
    {r H : ℝ} (hr : 1 ≤ r) (hH : 2 ≤ H)
    (x : D.X (Coef.pair m) v)
    (hx : ∀ p ∈ g,
      (D.boxCut _ v d (v - Finsupp.single i p) x).val ∈ dye.low m d r) :
    D.E.Force (c * boxVol D.b v / H) (fun n =>
      (n • x).val ∈ dye.low m v (H^c*r)) := by
  refine (hc m).patch hv i hg hw hr _ x.property ?_ hH
  intro p hp
  refine ⟨0,(D.boxCut _ v d (v - Finsupp.single i p) x).val,
    inf_eq_left.mpr (s p hp).symm.nonneg,?_,?_⟩
  · rw [Finsupp.single_zero,add_zero]
    exact (hc m).larger (s p hp).high (s p hp).le hr (hx p hp)
  · rw [Finsupp.single_zero,add_zero]
    exact h.box_cut (s p hp) x

end Studio.Cadre
end OAI.NumberTheory.Langlands.BlochKato.TP
