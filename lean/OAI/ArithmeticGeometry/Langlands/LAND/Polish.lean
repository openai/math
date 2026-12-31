module

public import OAI.ArithmeticGeometry.Langlands.LAND.Proto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Calls
import OAI.NumberTheory.Langlands.RepeatBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-! # Clipping and squeezing a Proto into a Cert -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands Probability.Langlands


open ArithmeticIntersections.Sep

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Finite I] {n : ℕ}
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {A : Row C}


structure Tight (H δ ε : ℝ) where
  b : ℝ
  c : ℝ
  Hpos : 0 < H
  dpos : 0 < δ
  bpos : 0 < b
  area : 4*(4*H)*(5*δ) ≤ b^2
  sq : 4*(4*H)*(δ+b) < c^2
  slack : 2*δ+b ≤ c
  small : c ≤ ε
  resolution : c+δ ≤ ε * normalCall 1 0

lemma tight_exists (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, Nonempty (Tight H ((H⁻¹)^8) ε) := by
  filter_upwards [eventually_ge_atTop (10^8), eventually_ge_atTop ((1/ε)^2),
    eventually_ge_atTop ((2/(ε * normalCall 1 0))^2)] with H hlo he1 he2
  refine ⟨H⁻¹ ^ 3, √(H⁻¹), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals growth [hlo, he1, he2, he, normalCall_one_zero_pos]

variable {r : Ruler E} {y : I → E} {G : Finset (MatIso (Word n I) (Word n I))}
    {H δ ε cap h : ℝ} {w v x : S (A.reps (Word n I))}
    (p : Proto r y G H δ cap h w v)


private structure Polish (p : Proto r y G H δ cap h w v)
    (x : S (A.reps (Word n I))) : Prop where
  lo : shift 0 (-(cap*h)) ≤ x
  hi : x ≤ shift 0 (cap*h)
  call (g t) (ht : 0 ≤ t) : ccall h x (S.gate g x) t ≤ ccall h w (S.gate g w) t
  cut (g) : S.gate g x ≤ shift x (4*H*h)
  blank (g) : Local (fun i ↦ y i = 0) g → S.gate g x = x
  near : gap v x + gap x v ≤ 5*δ*h

private lemma gate_chop (g) (x z : S (A.reps (Word n I))) (hz : S.gate g z = z) (B : ℝ) :
    S.gate g (chop z x B) = chop z (S.gate g x) B := by
  simp only [chop, S.gate_sup, S.gate_inf, S.gate_shift, hz]

private lemma polish (hh : 0 < h) (hp : 0 < H) (hcap : 0 ≤ cap)
    (c : S A) (hc : Near (2*(H*h)) (2*(δ*h)) w (S.rep (Word n I) c)) :
    ∃ x, Polish p x := by
  let z := chop 0 (S.rep (Word n I) c) (cap*h)
  have hz g : S.gate g z = z := by
    unfold z
    rw [gate_chop _ _ _ (S.gate_zero ..), S.gate_rep]
  have hh' : 0 ≤ 2*(H*h) := by positivity
  have hz' : Near (2*(H*h)) (2*(δ*h)) w z := by
    rw [← chop_eq_self p.lo p.hi]
    exact ⟨(chop_call _ _ _ _ hh').trans hc.1, (chop_call _ _ _ _ hh').trans hc.2⟩
  refine ⟨chop z w (2*(H*h)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_trans _ le_sup_left
    exact le_inf p.lo ((le_chop ..).trans (le_shift z hh'))
  · refine sup_le (inf_le_left.trans p.hi) ?_
    apply le_trans _ (chop_le _ _ (by positivity) : z ≤ _)
    exact shift_le _ (neg_nonpos.mpr hh')
  · intro g t ht
    rw [gate_chop _ _ _ (hz g)]
    exact div_le_div_of_nonneg_right
      (chop_call _ _ _ _ (mul_nonneg ht hh.le)) hh.le
  · intro g
    rw [gate_chop _ _ _ (hz g), show 4*H*h = 2*(2*(H*h)) by ring]
    exact chop_cut _ _ _ hh'
  · intro g bg
    rw [gate_chop _ _ _ (hz g), p.blank g bg]
  · apply le_trans (add_le_add (gap_triangle v w _) (gap_triangle _ w v))
    rw [gap_eq_zero.mpr p.mono, add_zero]
    have h₁ := (chop_loss_lower ..).trans hz'.1
    have h₂ := chop_loss_upper z w (2*(H*h))
    rw [gap_shift_left, neg_neg] at h₂
    linarith only [h₁, h₂.trans hz'.2, p.near]

lemma ccall_symm (g) :
    ccall h (S.gate g x) x = ccall h x (S.gate g.symm x) := by
  ext t
  unfold ccall
  rw [← S.gap_gate g.symm x, S.gate_shift, S.gate_symm_gate]

lemma move_symm (σ : Equiv.Perm I) : (move n σ).symm = move n σ.symm := by
  unfold move
  rw [← MatIso.ofEquiv_symm]
  rfl

omit [NormedSpace ℝ E] in
lemma travel_symm (σ : Equiv.Perm I) : travel y σ.symm = travel y σ := by
  unfold travel
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Equiv.sum_comp σ (fun i ↦ ‖y i - y (σ.symm i)‖ ^ 2)]
  simp only [σ.symm_apply_apply]
  simp_rw [show ∀ i, ‖y (σ i) - y i‖ = ‖y i - y (σ i)‖ from fun i ↦ norm_sub_rev _ _]

omit [QLinear C] in
private lemma mkCut {x y' : S (A.reps (Word n I))} (hh : 0 < h)
    {f : ℝ → ℝ} {a : ℝ} (hc : y' ≤ shift x (4*H*h))
    (hle : ∀ t, 0 ≤ t → t ≤ 4*H → ccall h x y' t ≤ f t + a) :
    CutLe (4*H) a (ccall h x y') f where
  near := hle
  far _ ht := by
    rw [ccall, gap_eq_zero.mpr (hc.trans (shift_mono le_rfl
      (mul_le_mul_of_nonneg_right ht.le hh.le))), zero_div]

variable {p}

private lemma call_close (q : Polish p x) (hh : 0 < h) (t : Tight H δ ε) (σ) :
    dist v (S.gate (move n σ) v) / h ≤ dist x (S.gate (move n σ) x) / h + t.b := by
  have z τ : CutLe (4*H) (5*δ) (ccall h v (S.gate (move n τ) v))
      (ccall h x (S.gate (move n τ) x)) := by
    refine mkCut hh ((p.cut τ).trans (shift_mono le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [t.Hpos]) hh.le))) ?_
    intro s _ _
    unfold ccall
    rw [div_le_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
    apply le_trans (gap_triangle _ (S.gate (move n τ) x) _)
    have z' := gap_triangle (S.gate (move n τ) x) (shift x (s*h)) (shift v (s*h))
    rw [gap_shift_shift] at z'
    rw [S.gap_gate]
    linarith only [z', q.near]
  apply ccall_dist_le_add hh _ _ _ _ (mul_nonneg (by norm_num) t.Hpos.le)
    t.bpos.le t.area (z σ)
  rw [ccall_symm, ccall_symm, move_symm]
  exact z _

private lemma gate_bound (q : Polish p x) (hh : 0 < h) (t : Tight H δ ε)
    (g) (hg : ccall h w (S.gate g w) 0 ≤ δ) :
    dist x (S.gate g x) ≤ ε * h := by
  have hx := (q.call g 0 le_rfl).trans hg
  have hx' : ccall h (S.gate g x) x 0 ≤ δ := by
    simpa only [ccall, zero_mul, shift_zero, gap, LMS.gate, S.rk_act, inf_comm] using hx
  have hg0 : Curve (fun _ ↦ 0) := ⟨fun _ ↦ le_rfl, antitone_const, MeasureTheory.integrableOn_zero⟩
  have mk g (hz : ccall h x (S.gate g x) 0 ≤ δ) :
      CutLe (4*H) (5*δ) (ccall h x (S.gate g x)) (fun _ ↦ 0) :=
    mkCut hh (q.cut _) (fun _ hs _ ↦ ((ccall_curve hh ..).anti hs).trans
      (hz.trans (by linarith only [t.dpos])))
  rw [ccall_symm] at hx'
  have hz := ccall_dist_le hh x (S.gate g x) hg0
    (mul_nonneg (by norm_num) t.Hpos.le) le_rfl (by simp [area]) t.bpos.le t.area (mk _ hx)
    (by rw [ccall_symm]; exact mk _ hx')
  apply (div_le_iff₀ hh).mp
  exact hz.trans (le_trans (by linarith only [t.slack,t.dpos]) t.small)

private lemma perm_bound (q : Polish p x) (hh : 0 < h) (t : Tight H δ ε) (σ) :
    dist x (S.gate (move n σ) x) / h ≤ r.C * travel y σ + ε := by
  have mk τ : CutLe (4*H) (5*δ) (ccall h x (S.gate (move n τ) x))
      (roof (r.C/2 * travel y τ + δ)) := by
    refine mkCut hh (q.cut _) (fun s hs hs' ↦ ?_)
    exact (q.call _ _ hs).trans ((p.tail τ s hs hs').trans
      (add_le_add le_rfl (by linarith only [t.dpos])))
  have hp : 0 < r.C/2 * travel y σ + δ := add_pos_of_nonneg_of_pos
    (mul_nonneg (half_pos r.cp).le (Real.sqrt_nonneg _)) t.dpos
  refine (ccall_dist_le hh _ _ (roof_curve hp) (mul_nonneg (by norm_num) t.Hpos.le)
    hp.le (roof_area hp).le t.bpos.le t.area (mk σ) ?_).trans (by linarith only [t.small,t.slack])
  rw [ccall_symm, move_symm, ← travel_symm σ]
  exact mk _

private lemma normal_cmp {a d b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : a ≤ d + b) (s : ℝ) : normalCall a s ≤ normalCall d s + b := by
  refine (normalCall_mono ha hle s).trans ?_
  have h := abs_normalCall_sub_le (d+b) d s
  rw [add_sub_cancel_left, abs_of_nonneg hb, abs_le] at h
  linarith

private lemma normal_bound (q : Polish p x) (hh : 0 < h) (t : Tight H δ ε) (σ : Equiv.Perm I)
    (hs : Function.Involutive σ) (s) (hs' : 0 ≤ s) :
    |ccall h x (S.gate (move n σ) x) s -
      normalCall (dist x (S.gate (move n σ) x)/h) s| ≤ t.c := by
  have ha := ccall_area hh x (S.gate (move n σ) x)
  have he : σ.symm = σ := Equiv.ext fun i ↦ σ.injective ((σ.apply_symm_apply i).trans (hs i).symm)
  rw [ccall_symm, move_symm, he] at ha
  refine CutLe.normal_close ?_ (ccall_curve hh ..)
    (mul_nonneg (by norm_num) t.Hpos.le) (by linarith only [ha])
    (add_nonneg t.dpos.le t.bpos.le) (by linarith only [t.slack,t.dpos]) t.sq s hs'
  refine mkCut hh (q.cut _) (fun a h₁ h₂ ↦ ?_)
  refine (q.call _ _ h₁).trans ((p.normal _ hs a h₁ h₂).trans ?_)
  rw [add_comm δ, ← add_assoc]
  exact add_le_add (normal_cmp (by positivity) t.bpos.le (call_close q hh t σ) a) le_rfl

private lemma certify (q : Polish p x) (hh : 0 < h) (t : Tight H δ ε) :
    Cert S r y ε G h A x where
  blank := q.blank
  gate g hg h' := gate_bound q hh t g (p.gate g hg h')
  dist_le := perm_bound q hh t
  gaussian σ hs a ha := (normal_bound q hh t σ hs a ha).trans t.small
  swaps σ k a b hs := by
    obtain ⟨hu,hl⟩ := p.swaps σ k a b hs
    have hc := (q.call _ _ le_rfl).trans hu
    have hn := normal_bound q hh t σ hs.invol 0 le_rfl
    have cmp := normal_cmp (by positivity) t.bpos.le (call_close q hh t σ) 0
    have hp : 0 ≤ dist x (S.gate (move n σ) x) / h := by positivity
    rw [normalCall_zero_right hp] at hn cmp
    apply le_of_mul_le_mul_right _ normalCall_one_zero_pos
    rw [← show ∀ z : ℝ, |z * normalCall 1 0| = |z| * normalCall 1 0 by
      intro; rw [abs_mul, abs_of_pos normalCall_one_zero_pos]]
    rw [sub_mul, abs_le]
    rw [abs_le] at hn
    constructor
    · linarith only [cmp, hl, t.resolution, t.slack, t.dpos]
    · linarith only [hn.1,hc,t.resolution]

lemma Proto.certify (p : Proto r y G H δ cap h w v) (hh : 0 < h)
    (hcap : 0 ≤ cap) (t : Tight H δ ε)
    (c : S A) (hc : Near (2*(H*h)) (2*(δ*h)) w (S.rep (Word n I) c)) :
    ∃ x, Cert S r y ε G h A x ∧ shift 0 (-(cap*h)) ≤ x ∧ x ≤ shift 0 (cap*h) := by
  obtain ⟨_,q⟩ := polish p hh t.Hpos hcap c hc
  exact ⟨_, LAND.certify q hh t, q.lo,q.hi⟩

end OAI.ArithmeticGeometry.Langlands.LAND
