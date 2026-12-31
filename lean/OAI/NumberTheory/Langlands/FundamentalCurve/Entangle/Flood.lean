module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Kick

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle



/-- Flooding a smaller trace by the full trace and refining there.
Controls both the cost increase and the smaller trace's residual. -/
lemma Jet.flood {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} {s t : State V} {x y : V} (j : Jet K s (x+y) t)
    (hs : Legal K s) (ht : Legal K t) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K) :
    t.w x ≤ s.w x + s.d (x+y) ∧
    t.r y ≤ s.w x + 3*s.d (x+y) ∧
    |t.b y y| ≤ s.w x + 2*s.d (x+y) := by
  let H := t.h - s.h
  have eq : t.d (x+y) + H (x+y) (x+y) = s.d (x+y) := by
    rw [State.d_eq,State.d_eq,j.e_eq]
    have := j.exact
    rw [State.r,j.touch] at this
    rw [show H _ _ = _ from Form.sub_app ..]
    linarith
  have mono : H x x ≤ H (x+y) (x+y) := by
    rw [H.add1,H.add2]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sub_nonneg.mpr (j.h_le hx hy)))
      (sub_nonneg.mpr (j.h_le hy (c.add hx hy)))
  have hw : t.w x ≤ s.w x + s.d (x+y) := by
    rw [←eq]
    calc
      _ = s.w x + (t.d x + H x x) - s.d x := by
        rw [State.d_eq,State.d_eq,j.e_eq]
        unfold H; rw [Form.sub_app]; ring
      _ ≤ _ := by linarith [ht.d_add c hx hy,hs.d_pos c hx]
  have hd : t.d (x+y) ≤ s.d (x+y) := by
    rw [←eq]; exact le_add_of_nonneg_right ((sub_nonneg.mpr (j.h_le hx hx)).trans mono)
  have b1 : t.b x x ≤ t.w x := by
    have h := ht.d_pos c hx
    rw [State.d,State.r] at h
    linarith [ht.g_pos x]
  have b2 : t.b y y ≤ s.w x + 2*s.d (x+y) := by
    calc
      _ = 2*t.b (x+y) y + t.b x x + t.d (x+y) := by
        rw [State.d,j.exact,t.b.add1,t.b.add1,t.b.add2,t.b.add2,t.b.sym y x]
        ring
      _ ≤ _ := by linarith [ht.b_nonpos c (c.add hx hy) hy j.exact]
  have hy' := ht.d_add c hy hx
  rw [add_comm, State.d] at hy'
  refine ⟨hw, by linarith, abs_le.mpr ⟨?_,b2⟩⟩
  linarith [ht.r_pos hy,hs.w_pos x,hs.d_pos c (c.add hx hy)]

namespace TopThread

variable {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread}
variable (h : TopThread κ δ L B w) {n : ℕ}
include h

lemma covariance (g : Lane) (x y : Fin n → ℝ) :
    (w n).g ((route g).atV x) ((route g).atV y) = (x ⬝ᵥ y)^2 := by
  rw [h.g_same,h.amp_eq,one_mul]

lemma clean (g : Lane) (x y : Fin n → ℝ) :
    (w n).b ((route g).atV x) ((route g).atV y) = 0 := by
  rw [State.b_eq,h.covariance,h.h_same,h.amp_eq,(h.seed n).e_eq]
  rw [show (route g).atV = fun x : Fin n → ℝ => probe g.1 (atSign g.2 x) from rfl,templateE_atSign]
  simp

lemma small_defect (n) : (w n).d 1 ≤ (w n).w 1 := by
  rw [State.d_eq]
  have all : 0 ≤ (w n).e 1 1 + (w n).h 1 1 := by
    conv_rhs =>
      lhs; arg 2; rw [←sum_lane_total]
    conv_rhs =>
      rhs; arg 2; rw [←sum_lane_total]
    rw [Form.sum1,Form.sum1,←Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro g _
    let x := (route g).total (Fin n)
    have v : (w n).b x x = 0 := by
      simp [x,Route.total,Route.part,Form.sum1,Form.sum2,h.clean]
    have vg : (w n).g x x = n := by simp [x,Route.total,h.g_part,h.amp_eq]
    rw [State.b_eq, vg] at v
    have e : (w n).e x (1-x) = -(n:ℝ) := by rw [(h.seed n).e_eq]; exact templateE_compl ..
    have p := (h.legal n).h_pos (x:=x) (route g).total_mem (lane_compl_mem g)
    rw [Form.sub2] at e p
    linear_combination - v - e + p
  linarith

lemma flood (hn : 0 < n) :
    ∃ t ∈ B n, Refines (tests _) (w n) t ∧
      t.w (overall _) ≤ 448 * (n:ℝ)⁻¹ ∧
      t.r (diagonal.avg _) ≤ 448 * (n:ℝ)⁻¹ ∧
      |t.b (diagonal.avg _) (diagonal.avg _)| ≤ 448 * (n:ℝ)⁻¹ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let x := overall (Fin n)
  let y := diagonal.avg (Fin n)
  have c := tests_cone (Signed (Fin n))
  have l := h.legal n
  have hx : x ∈ interior (tests _) := by
    rw [show x = (n:ℝ)⁻¹ • 1 by simp [x,overall]]
    exact c.smul_int (by positivity) one_interior
  have hy : y ∈ tests _ := diagonal.avg_mem
  have hs : x+y ∈ interior (tests _) := add_comm y x ▸ c.add_int hy hx
  have hx := interior_subset hx
  have lo : (w n).w x ≤ 16 * (n:ℝ)⁻¹ := by
    unfold x overall
    rw [Fintype.card_fin,l.w_smul (interior_subset one_interior) (by positivity)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.w_one_bd _) (sq_nonneg _)
      _ = _ := by field_simp
  have d0 : (w n).d x ≤ (w n).w x := by
    have one : 1 ∈ tests (Signed (Fin n)) := interior_subset one_interior
    unfold x overall
    rw [l.d_smul one (by positivity), l.w_smul one (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.small_defect _) (sq_nonneg _)
  have d := l.d_add c (interior_subset hs) (show (2:ℝ) • x - y ∈ tests _ from diagonal_sub_mem)
  rw [show x+y+((2:ℝ) • x-y) = (3:ℝ) • x by module,l.d_smul hx (by norm_num)] at d
  obtain ⟨t,ht,j⟩ := h.good.pivot h.params (h.mem n) (h.round n) _ hs
  obtain ⟨w1,r1,b1⟩ := j.toJet.flood l j.legal_t c hx hy
  have hpos : 0 < (n:ℝ)⁻¹ := by positivity
  exact ⟨t,ht,j.toRefines,w1.trans (by linarith), r1.trans (by linarith),
    b1.trans (by linarith)⟩

end TopThread
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
