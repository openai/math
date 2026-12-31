module

public import OAI.NumberTheory.Langlands.Charts.Slides
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Classical small variation of a light fleck with inhabited fibers -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Charts.Price

open scoped Ac
open Filter Topology Set BLine
variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {P : H.Price} {R : P.Recovery}
variable {A : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}
variable {I : Type*} {F : Ultrafilter I}
variable {l : Fleck I K H A}

lemma Recovery.map_mono (R : P.Recovery) (p : P.Good) {x y : H A} (h : P.Left.Slide x y) :
    R.map x ≤ R.map y := by
  apply R.order
  intro J hJ
  refine (slide_left h y hJ).trans ?_
  rw [Q,p.partner y hJ, div_self A.dim_pos.ne']

lemma Recovery.Joint.rdist_le (p : P.Good) {x y : H A} {M δ} (h : R.Joint M δ x y) :
    rdist (R.map x) (R.map y) ≤ 2 * δ := by
  obtain ⟨z,-,a,b,c,d⟩ := h
  refine (rdist_triangle _ (R.map z) _).trans ?_
  rw [rdist_comm (R.map z), rdist_of_le (R.map_mono p a), rdist_of_le (R.map_mono p b)]
  unfold Recovery.r at *
  linarith

lemma Fleck.Light.constant_fiber (h : l.Light R F U) (p : P.Good)
    {z} (hz : pt z ∈ U) {y} (hy : y ∈ l.over (fun _ => z)) :
    R.map y = R.map (l.x z) := by
  symm
  apply rdist_eq_zero.mp
  apply le_antisymm _ (rdist_nonneg ..)
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨_,s⟩ := h.soft
  obtain ⟨D,d,j⟩ := s.joint hz _ (half_pos hε)
  simpa only [show 2*(ε/2)=ε by ring] using (j (fun _ => z)
    (Eventually.of_forall fun _ => ⟨mem_of_mem_nhds d,hz⟩) y hy).rdist_le p

lemma Fleck.Light.rdist (h : l.Light R F U) (p : P.Good) (hu : IsOpen U)
    (fiber : ∀ z, pt z ∈ U → (l.over (fun _ => z)).Nonempty)
    {z} (hz : pt z ∈ U) :
    Tendsto (fun w => rdist (R.map (l.x z)) (R.map (l.x w))) (𝓝 z) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le (rdist_nonneg ..), ?_⟩
  intro ε he
  obtain ⟨_,s⟩ := h.soft
  obtain ⟨D,d,j⟩ := s.joint hz (ε/3) (by positivity)
  filter_upwards [d, (continuous_pt.tendsto z) (hu.mem_nhds hz)] with w hw hw'
  obtain ⟨y,hy⟩ := fiber w hw'
  rw [← h.constant_fiber p hw' hy]
  exact lt_of_le_of_lt ((j (fun _ => w) (Eventually.of_forall fun _ => ⟨hw,hw'⟩)
    y hy).rdist_le p) (by linarith)

end OAI.NumberTheory.Langlands.Charts.Price
