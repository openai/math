module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Live
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {κ : Fin 2 → ℝ} {δ L : ℝ} {I : Type} {u : Ultrafilter I} {n : I → ℕ}
variable {B : I → Bank} {v : ∀ i, SS (Fin (n i))}

/-- Small overall trace implies small traces on the four lanes. -/
lemma Track.small_of_overall (h : Track κ δ L u B v)
    (hw : Tendsto (fun i => (v i).w (overall _)) ↑u (𝓝 0)) (g : Lane) :
    Tendsto (fun i => (v i).w ((route g).avg _)) ↑u (𝓝 0) := by
  let Y (i : I) := (route g).avg (Fin (n i))
  have he : Tendsto (fun i => (v i).e (Y i) (overall _ - Y i)) ↑u (𝓝 0) := by
    simp only [Y, ←sum_lane_avg, ←Finset.sum_erase_eq_sub (h:=Finset.mem_univ g), Form.sum2]
    convert tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ.erase g) => h.e_trace g j) using 2
    exact (Finset.sum_eq_zero (fun _ hj => ite_eq_right (Finset.mem_erase.mp hj).1.symm)).symm
  have ht := hw.sub (he.const_mul 2)
  rw [mul_zero,sub_zero] at ht
  apply squeeze_zero' (h.legal.mono fun _ hi => hi.w_pos _) _ ht
  filter_upwards [h.legal] with i hi
  have hi' := hi.unmarked.euler (route g).avg_mem (lane_sub_mem g)
  simpa using (le_sub_iff_add_le.mpr hi')


def permanent (u : Ultrafilter I) (S : ∀ i, Set (SS (Fin (n i)))) : Bank :=
  Bank.limit ↑u fun i => Bank.generate (S i)

lemma permanent_eq (S : ∀ i, Set (SS (Fin (n i)))) (m) :
    permanent u S m =
      attained ↑u (fun i => convexHull ℝ (samples (S i) (Fin m))) :=
  attained_closure

theorem launch (hp : Params κ δ) (hn : Tendsto n ↑u atTop) {S : ∀ i, Set (SS (Fin (n i)))}
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (↑u : Filter I), Ready κ δ L ε (S i)) :
    ∃ w, TopThread κ δ L (permanent u S) w := by
  let f (i : I) (s : SS (Fin (n i))) := s.w (overall _)
  have get i (h : Ready κ δ L 1 (S i)) :
      ∃ s ∈ S i, ∀ t ∈ S i, f i s ≤ f i t + 1/((n i:ℝ)+1) := by
    let P := f i '' S i
    have hne : P.Nonempty := by
      obtain ⟨s,hs,_⟩ := h.small
      exact ⟨_,s,hs,rfl⟩
    have hb : BddBelow P := ⟨0, by
      rintro _ ⟨s,hs,rfl⟩; exact (h.graded.legal hs).w_pos _⟩
    obtain ⟨_,⟨s,hs,rfl⟩,lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right _ (show 0 < 1/((n i:ℝ)+1) by positivity))
    exact ⟨s,hs,fun t ht => lt.le.trans (by gcongr; exact csInf_le hb ⟨t,ht,rfl⟩)⟩
  choose! v hv hv' using get
  have h : Track κ δ L u (fun i => Bank.generate (S i)) v :=
    ⟨hp,hn,fun _ he => (hS _ he).mono (fun _ => Bank.good_generate),
      (hS _ zero_lt_one).mono fun i hi => Bank.mem_generate hi.graded (hv i hi)⟩
  have hw : Tendsto (fun i => f i (v i)) ↑u (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun _ hz => h.legal.mono fun _ hi => hz.trans_le (hi.w_pos _),?_⟩
    intro ε he
    filter_upwards [hS _ zero_lt_one,hS _ (half_pos he),
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn).eventually_lt_const (half_pos he)]
      with i hi hi' hn'
    obtain ⟨t,ht,hw⟩ := hi'.small
    apply lt_of_le_of_lt (hv' i hi t ht)
    rw [Function.comp_apply] at hn'
    simpa [f,overall] using add_lt_add_of_le_of_lt hw hn'
  obtain ⟨_,hc,_⟩ := h.roundize (h.small_of_overall hw)
  obtain ⟨_,ht,_⟩ := hc.compress
  exact Live.exists_top ⟨ht,hp,h.limit⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
