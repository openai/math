module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Through the diamonds: the clear region

In gluing, we work with an open set `clear` leaving room for local
overwrites on smaller diamonds. It excludes all echoes of the closed
6L diamonds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology

variable {n : ℕ} (f : Fleet n)

/-- Away from the closed diamonds used in gluing. -/
def clear : Set (V 4) :=
  {x | ∀ i k, x - f.step k ∉ closure (f.diamond i (6*f.L))}

/-- All echoes of node events. -/
def vertices : Set (V 4) :=
  {x | ∃ i k, x - f.step k = (f.node i).event}

lemma add_step_mem_clear (x k) : x + f.step k ∈ f.clear ↔ x ∈ f.clear := by
  constructor
  · intro hx i j
    simpa only [step_add, add_sub_add_right_eq_sub] using hx i (j + k)
  · intro hx i j
    simpa only [step_sub, sub_sub_eq_add_sub] using hx i (j - k)

lemma add_step_mem_vertices (x k) : x + f.step k ∈ f.vertices ↔ x ∈ f.vertices := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i,j-k, by rw [step_sub, sub_sub_eq_add_sub]; exact h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j+k, by rw [step_add, add_sub_add_right_eq_sub]; exact h⟩

lemma not_clear {x} (hx : x ∉ f.clear) :
    ∃ i k, x - f.step k ∈ closure (f.diamond i (6*f.L)) := by
  by_contra! h
  exact hx h

lemma event_vertex (i) : (f.node i).event ∈ f.vertices :=
  ⟨i,0, by rw [step_zero, sub_zero]⟩

lemma event_mem (i) {T} (h : 0 < T) : (f.node i).event ∈ f.diamond i T :=
  ⟨tx 0 0, by simpa [dia] using h, by rw [chart_center, center_zero]⟩

private lemma dia_closed (T) : IsCompact {y : V 4 | |y 0| + 2 * rad (sp y) ≤ T} := by
  refine (((isCompact_Icc (a := -T) (b := T)).prod (isCompact_rad_le T)).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset
    (isClosed_le ((continuous_apply _).abs.add
      (continuous_const.mul (continuous_rad.comp continuous_sp))) continuous_const) ?_
  intro y hy
  change |y 0| + 2 * rad (sp y) ≤ T at hy
  have ha : |y 0| ≤ T := by linarith only [hy, rad_nonneg (sp y)]
  have hb : rad (sp y) ≤ T := by linarith only [hy, rad_nonneg (sp y), abs_nonneg (y 0)]
  exact ⟨(y 0, sp y), ⟨abs_le.mp ha,hb⟩, tx_sp y⟩

namespace LocalOK

variable {f} (g : f.LocalOK) {x : V 4}
include g

lemma step_embedding : Topology.IsClosedEmbedding f.step := by
  have h : Function.LeftInverse (fun y : V 4 => y 0 / f.P) (fun t => tx (t*f.P) 0) :=
    fun _ => mul_div_cancel_right₀ _ g.P_pos.ne'
  exact (h.isClosedEmbedding ((continuous_apply _).div_const _)
    ((continuous_id.mul continuous_const).tx continuous_const)).comp
    Int.isClosedEmbedding_coe_real

open scoped Pointwise in
lemma echo_closed (S : Fin n → Set (V 4)) (h : ∀ i, IsCompact (S i)) :
    IsClosed {x | ∃ i k, x - f.step k ∈ S i} := by
  have he : {x | ∃ i k, x - f.step k ∈ S i} = ⋃ i, S i + Set.range f.step := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i,k,hx⟩
      exact ⟨i,_,hx,_,⟨k,rfl⟩,sub_add_cancel ..⟩
    · rintro ⟨i,y,hy,z,⟨k,rfl⟩,rfl⟩
      exact ⟨i,k, by rwa [add_sub_cancel_right]⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i =>
    g.step_embedding.isClosed_range.add_left_of_isCompact (h i)

lemma vertices_closed : IsClosed f.vertices :=
  g.echo_closed (fun i => {(f.node i).event}) (fun _ => isCompact_singleton)

private lemma sandwich (i) {T U} (h : T < U) (hu : U ≤ f.maxT) :
    IsCompact (closure (f.diamond i T)) ∧ closure (f.diamond i T) ⊆ f.diamond i U :=
  let S := {y : V 4 | |y 0| + 2 * rad (sp y) ≤ T}
  have hs : S ⊆ dia U := fun _ hx => lt_of_le_of_lt hx h
  have hc : IsCompact (f.chart i '' S) :=
    (dia_closed T).image_of_continuousOn fun _ hx =>
      (g.chart_cd _ (dia_mono hu (hs hx))).continuousAt.continuousWithinAt
  have hm : closure (f.diamond i T) ⊆ f.chart i '' S :=
    closure_minimal (image_mono fun y hx => (le_of_lt hx : |y 0| + 2 * rad (sp y) ≤ T)) hc.isClosed
  ⟨hc.of_isClosed_subset isClosed_closure hm, hm.trans (image_mono hs)⟩

lemma diamond_compact (i) {T} (h : T < f.maxT) : IsCompact (closure (f.diamond i T)) :=
  (g.sandwich i h le_rfl).1

lemma diamond_closure (i) {T U} (h : T < U) (hu : U ≤ f.maxT) :
    closure (f.diamond i T) ⊆ f.diamond i U :=
  (g.sandwich i h hu).2

lemma six_lt_seven : 6 * f.L < 7 * f.L :=
  mul_lt_mul_of_pos_right (by norm_num) g.L_pos

lemma seven_lt_maxT : 7 * f.L < f.maxT :=
  mul_lt_mul_of_pos_right (by norm_num) g.L_pos

lemma six_lt_maxT : 6 * f.L < f.maxT := g.six_lt_seven.trans g.seven_lt_maxT

lemma clear_open : IsOpen f.clear := by
  have he : f.clearᶜ = {x | ∃ i k, x - f.step k ∈ closure (f.diamond i (6*f.L))} :=
    Set.ext fun _ => ⟨f.not_clear, by rintro ⟨i,k,h⟩ hc; exact hc i k h⟩
  rw [← isClosed_compl_iff, he]
  exact g.echo_closed _ fun i => g.diamond_compact i g.six_lt_maxT

lemma clear_cover (x) : x ∈ f.clear ∨ ∃ i k, x - f.step k ∈ f.diamond i (7*f.L) :=
  or_iff_not_imp_left.mpr fun hx =>
    let ⟨i,k,h⟩ := f.not_clear hx
    ⟨i,k,g.diamond_closure _ g.six_lt_seven g.seven_lt_maxT.le h⟩

lemma closure_clear (hx : x ∈ closure f.clear) (i k) :
    x - f.step k ∉ f.diamond i (6*f.L) :=
  have h : IsClosed {y | y - f.step k ∉ f.diamond i (6*f.L)} :=
    ((g.diamond_open _ g.six_lt_maxT.le).preimage
      (continuous_id'.sub continuous_const)).isClosed_compl
  closure_minimal (fun y (hy : y ∈ f.clear) hy' => hy i k (subset_closure hy')) h hx

lemma hole_six (i) : f.hole i ⊆ f.diamond i (6*f.L) := by
  apply image_mono
  rintro y ⟨h₁,h₂⟩
  change |y 0| + 2 * rad (sp y) < _
  linarith only [h₁,h₂,g.L_pos]

lemma clear_exterior : closure f.clear ⊆ f.exterior :=
  fun _ hx i k hh => g.closure_clear hx i k (g.hole_six _ hh)

lemma clear_subset : f.clear ⊆ f.exterior :=
  subset_closure.trans g.clear_exterior

lemma exterior_not_vertex (hx : x ∈ f.exterior) : x ∉ f.vertices := by
  rintro ⟨i,k,h⟩
  apply hx i k
  rw [h, ← center_zero]
  exact g.center_hole i (by rw [abs_zero]; exact g.L_pos.le)

lemma diamond_vertex {i} (hx : x ∈ f.diamond i f.maxT) :
    x ∈ f.vertices ↔ x = (f.node i).event := by
  constructor
  · rintro ⟨j,k,h⟩
    have hx₀ : x - f.step 0 ∈ f.diamond i f.maxT := by simpa using hx
    obtain ⟨rfl,hk⟩ := g.diamond_unique hx₀ (h.symm ▸ f.event_mem j g.maxT_pos)
    rwa [← hk, step_zero, sub_zero] at h
  · rintro rfl; exact f.event_vertex _

lemma diamond_clear {i} (hx : x ∈ f.diamond i f.maxT) :
    x ∈ f.clear ↔ x ∉ closure (f.diamond i (6*f.L)) := by
  constructor
  · intro hc
    simpa using hc i 0
  · intro hc j k h
    have hx₀ : x - f.step 0 ∈ f.diamond i f.maxT := by simpa using hx
    obtain ⟨rfl,hk⟩ := g.diamond_unique hx₀ (g.diamond_closure _ g.six_lt_maxT le_rfl h)
    apply hc
    rwa [← hk, step_zero, sub_zero] at h

end LocalOK

namespace Framed

variable {f} (h : f.Framed) {x : V 4}
include h

lemma central_k (hx : x 0 ∈ Icc 0 f.P) {i k}
    (hd : x - f.step k ∈ f.diamond i f.maxT) : k = 0 := by
  obtain ⟨a,b⟩ := h.diamond_time hd
  rw [Pi.sub_apply, step_time] at a b
  have hp := (a.trans b).le
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right h' hp, b, hx.1]
  · exact hk
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right h' hp, a, hx.2]

lemma clear_cover (g : f.LocalOK) (hx : x 0 ∈ Icc 0 f.P) :
    x ∈ f.clear ∨ ∃ i, x ∈ f.diamond i (7*f.L) := by
  rcases g.clear_cover x with hc | ⟨i,k,hxk⟩
  · exact Or.inl hc
  · have hk := h.central_k hx (f.diamond_mono _ g.seven_lt_maxT.le hxk)
    exact Or.inr ⟨i, by simpa [hk] using hxk⟩

end Framed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet
