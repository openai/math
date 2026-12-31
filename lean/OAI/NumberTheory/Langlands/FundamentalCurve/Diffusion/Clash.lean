module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Flicker
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Initial

/-!
# The blocking trick

Take a candidate shape (positive frequency in x; negative frequency
in r) and the max with two other shapes, each of which blocks the
candidate outside a desired sign of phase derivative. The gain, in
the difference of Dirichlet bills for x-motion and y-motion in absolute
coordinates, is pointwise nonnegative. Near the center and on good
phases, the gain is large (product of frequencies).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Frame

variable (F : Frame G)

def gain (h : Shape(G)) : Shape(G) :=
  fun z => F.bill .x h z - F.bill .y h z

variable (z : TimeGroup G × TimeGroup G)

private def edge (h : Shape(G)) (j) :=
  F.D .y h j z * (F.D .x h j z - F.D .y h j z)

private def Both (h : Shape(G)) :=
  ∀ j i, Rate (fun s => h (F.walk i j s z)) (h z) (F.D i h j z)

variable {F z} {h k : Shape(G)}

private theorem edge_sum (p : 0 ≤ h z) :
    (∑ j, h z * F.edge z h j / (scale z.1 * scale z.2)) ≤ F.gain h z := by
  unfold gain bill
  rw [← sub_div, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc (2:ℝ), div_mul_eq_div_div _ (2:ℝ)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (scale_pos _).le (scale_pos _).le)
  unfold edge
  linarith only [mul_nonneg p (sq_nonneg (F.D .x h j z - F.D .y h j z))]

private theorem Both.sup (p : F.Both z h) (q : F.Both z k) : F.Both z (h ⊔ k) := by
  intro j i
  rcases (p j i).sort (q j i) with ⟨-,r,_⟩|⟨-,r,_⟩
  all_goals exact r.saved

private theorem Both.edge_gt (p : F.Both z h) (q : F.Both z k) (l : k z < h z) (j) :
    F.edge z (h ⊔ k) j = F.edge z h j := by
  have e i : F.D i (h ⊔ k) j z = F.D i h j z := ((p j i).gt (q j i) l).1.speed_eq
  unfold edge
  rw [e,e]

private theorem max_edge {a b c d : ℝ} (h : 0 ≤ b*(a-b)) (k : 0 ≤ d*(c-d)) :
    0 ≤ max b d * (max a c - max b d) := by
  rcases lt_or_ge (max b d) 0 with l|l
  · apply mul_nonneg_of_nonpos_of_nonpos l.le
    rw [sub_nonpos]
    apply max_le_max
    · exact sub_nonpos.mp (le_of_not_gt (fun e =>
        (mul_neg_of_neg_of_pos (lt_of_le_of_lt (le_max_left ..) l) e).not_ge h))
    · exact sub_nonpos.mp (le_of_not_gt (fun e =>
        (mul_neg_of_neg_of_pos (lt_of_le_of_lt (le_max_right ..) l) e).not_ge k))
  · rcases le_total b d with i|i
    · rw [max_eq_right i] at l ⊢
      exact k.trans (mul_le_mul_of_nonneg_left (sub_le_sub (le_max_right ..) le_rfl) l)
    · rw [max_eq_left i] at l ⊢
      exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub (le_max_left ..) le_rfl) l)

private theorem Both.edge_sup (p : F.Both z h) (q : F.Both z k) (j)
    (pos : 0 < (h ⊔ k) z)
    (a : k z ≤ h z → 0 < h z → 0 ≤ F.edge z h j)
    (b : h z ≤ k z → 0 < k z → 0 ≤ F.edge z k j) :
    0 ≤ F.edge z (h ⊔ k) j := by
  rw [Pi.sup_apply] at pos
  rcases lt_trichotomy (k z) (h z) with l|e|l
  · rw [p.edge_gt q l]
    exact a l.le (by rwa [sup_eq_left.mpr l.le] at pos)
  · have d i : F.D i (h ⊔ k) j z = max (F.D i h j z) (F.D i k j z) :=
      ((p j i).tie (q j i) e.symm).1.speed_eq
    rw [edge,d,d]
    rw [sup_eq_left.mpr e.le] at pos
    exact max_edge (a e.le pos) (b e.ge (pos.trans_eq e.symm))
  · rw [sup_comm,q.edge_gt p l]
    exact b l.le (by rwa [sup_eq_right.mpr l.le] at pos)

variable [IsMatrixLie G] {φ ψ : TimeGroup G → ℝ}

private theorem both_initial (p : Smooth φ) (q : Smooth ψ) : F.Both z (initial φ ψ) :=
  fun j i => (F.initial_rate i j z p q).1

private theorem edge_initial (p : Smooth φ) (q : Smooth ψ) (pos : 0 < initial φ ψ z) (j) :
    F.edge z (initial φ ψ) j =
      scale z.1^2 * F.right j φ z.1 * -F.left j ψ (z.2*z.1⁻¹) := by
  rw [edge, (F.initial_rate _ _ _ p q).2 pos,(F.initial_rate _ _ _ p q).2 pos]
  simp only [reduceCtorEq, ↓reduceIte]
  ring

end Frame

namespace Spot

variable {F : Frame G} (S : Spot F) (u v : Flicker)

def lead : Shape(G) := initial (S.candidate u) (S.candidate v)

def shield : Shape(G) := initial (S.blocker u) S.bar ⊔ initial S.bar (S.blocker v)

def clash : Shape(G) := S.lead u v ⊔ S.shield u v

variable (z : TimeGroup G × TimeGroup G)

private def rel (z : TimeGroup G × TimeGroup G) := z.2*z.1⁻¹

private theorem signs (p : 0 < S.lead u v z) (w : S.shield u v z ≤ S.lead u v z) :
    0 < S.χ z.1 ∧ 0 < S.cos u z.1 ∧ 0 < S.χ (rel z) ∧ 0 < S.cos v (rel z) := by
  let a := S.candidate u z.1
  let b := S.candidate v (rel z)
  have A : a ≤ S.bar z.1 := (S.candidate_bounds u _).2
  have B : b ≤ S.bar (rel z) := (S.candidate_bounds v _).2
  have pos : 0 < a+b-1 :=
    (lt_max_iff.mp (pos_of_mul_pos_right p (scale_pos _).le)).resolve_right (lt_irrefl _)
  have win : S.blocker u z.1 ≤ a ∧ S.blocker v (rel z) ≤ b := by
    rw [shield,Pi.sup_apply,sup_le_iff] at w
    have next {f g} (le : initial f g z ≤ S.lead u v z) :
        f z.1 + g (rel z)-1 ≤ a+b-1 :=
      (le_max_left _ 0).trans (((mul_le_mul_iff_right₀ (scale_pos z.1)).mp le)
        |>.trans_eq (max_eq_left pos.le))
    constructor <;> linarith [next w.1,next w.2]
  have ap : 0 < a := by linarith [(S.bar_bounds (rel z)).2]
  have bp : 0 < b := by linarith [(S.bar_bounds z.1).2]
  have t := S.candidate_win ap win.1
  exact ⟨t.1,t.2,S.candidate_win bp win.2⟩

/-- Unscaled candidate directional coefficient. -/
def coeff (j) :=
  (scale z.1)^2 * (F.right j S.θ z.1 * F.left j S.θ (z.2*z.1⁻¹)) / scale z.2

private def amp (u : Flicker) (x) := S.τ x * (0.01 * S.cos u x)

variable [IsMatrixLie G] [CompactSpace G]

private theorem smooth :
    Smooth (S.candidate u) ∧ Smooth (S.blocker u) ∧ Smooth S.bar := by
  obtain ⟨_,_,k⟩ := S.inputs
  obtain ⟨a,b,c⟩ := k u _ le_rfl
  exact ⟨a.smooth,b.smooth,c.smooth⟩

private theorem leadBoth : F.Both z (S.lead u v) :=
  Frame.both_initial (S.smooth u).1 (S.smooth v).1

private theorem shieldBoth : F.Both z (S.shield u v) :=
  (Frame.both_initial (S.smooth u).2.1 (S.smooth u).2.2).sup
    (Frame.both_initial (S.smooth v).2.2 (S.smooth v).2.1)

private theorem leadEdge (p : 0 < S.lead u v z) (j) :
    F.edge z (S.lead u v) j =
      scale z.2 * (S.coeff z j * (S.amp u z.1 * S.amp v (rel z)) * (u.a * -v.a)) := by
  rw [lead,Frame.edge_initial (S.smooth u).1 (S.smooth v).1 p,candidate_left,candidate_right]
  unfold coeff amp rel
  rw [← mul_assoc (scale z.2),← mul_assoc (scale z.2), mul_div_cancel₀ _ (scale_ne_zero _)]
  ring

private theorem edge_nonneg (h : 0 ≤ u.a * -v.a) (j)
    (pos : 0 < S.clash u v z) : 0 ≤ F.edge z (S.clash u v) j := by
  apply (S.leadBoth u v z).edge_sup (S.shieldBoth u v z) j pos
  · intro w p
    obtain ⟨mx,cx,mr,cr⟩ := S.signs u v z p w
    rw [S.leadEdge u v z p]
    have k : 0 ≤ S.coeff z j :=
      div_nonneg (mul_nonneg (sq_nonneg _) (S.sign j _ _ mx mr)) (scale_pos _).le
    have a (i : Flicker) x (l : 0 < S.cos i x) : 0 ≤ S.amp i x :=
      mul_nonneg (S.time x).1 (by positivity)
    exact mul_nonneg (scale_pos _).le (mul_nonneg (mul_nonneg k
      (mul_nonneg (a u _ cx) (a v _ cr))) h)
  · intro _ p
    obtain ⟨-,b,l⟩ := S.smooth u
    obtain ⟨-,d,-⟩ := S.smooth v
    apply (Frame.both_initial b l).edge_sup (Frame.both_initial l d) j p
    · intro _ p
      rw [Frame.edge_initial b l p, S.bar_left]
      simp
    · intro _ p
      rw [Frame.edge_initial l d p, S.bar_right]
      simp

omit [IsMatrixLie G] [CompactSpace G] in
private theorem clash_nonneg : 0 ≤ S.clash u v z :=
  (initial_nonneg (S.candidate u) (S.candidate v) z).trans le_sup_left

private theorem term_nonneg (h : 0 ≤ u.a * -v.a) (j) :
    0 ≤ S.clash u v z * F.edge z (S.clash u v) j / (scale z.1 * scale z.2) := by
  rcases (S.clash_nonneg u v z).eq_or_lt with e|l
  · rw [← e,zero_mul,zero_div]
  exact div_nonneg (mul_nonneg l.le (S.edge_nonneg u v z h j l))
    (mul_nonneg (scale_pos _).le (scale_pos _).le)

theorem gain_nonneg (h : 0 ≤ u.a * -v.a) : 0 ≤ F.gain (S.clash u v) z :=
  (Finset.sum_nonneg (fun j _ => S.term_nonneg u v z h j)).trans
    (Frame.edge_sum (S.clash_nonneg u v z))

def Good (u : Flicker) (x : TimeGroup G) : Prop :=
  (S.χ x = 1 ∧ S.τ x = 1) ∧ 1/2 ≤ S.cos u x

omit [IsMatrixLie G] [CompactSpace G] in
private theorem winning {u x} (g : S.Good u x) :
    0.69 ≤ S.candidate u x ∧ S.blocker u x ≤ 0.625 ∧ S.bar x = 0.71 ∧ 0.005 ≤ S.amp u x :=
  ⟨by simpa [g.1.2] using (S.candidate_bounds u x).1,
    S.blocker_low g.1.2 g.1.1 g.2,
    by simp [bar,g.1.2],
    by rw [amp,g.1.2]; linarith [g.2]⟩

theorem gain_big (h : 0 ≤ u.a * -v.a) (j) {η} (p : 0 < η) (k : η ≤ S.coeff z j)
    (gx : S.Good u z.1) (gr : S.Good v (z.2*z.1⁻¹)) :
    (0.38 * (η * (0.005 * 0.005))) * (u.a * -v.a) ≤ F.gain (S.clash u v) z := by
  obtain ⟨ax,bx,cx,ex⟩ := S.winning gx
  obtain ⟨ar,br,cr,er⟩ := S.winning gr
  have px := scale_pos z.1
  have py := scale_pos z.2
  have high : scale z.1 * 0.38 ≤ S.lead u v z :=
    mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) px.le
  have win : S.shield u v z < S.lead u v z := by
    apply lt_of_lt_of_le _ high
    rw [shield, Pi.sup_apply, sup_lt_iff]
    constructor <;>
      exact mul_lt_mul_of_pos_left (max_lt (by linarith) (by norm_num)) px
  have hp := (mul_pos px (by norm_num)).trans_le high
  apply le_trans _ (Frame.edge_sum (S.clash_nonneg u v z))
  apply le_trans _ (Finset.single_le_sum
    (fun i _ => S.term_nonneg u v z h i) (Finset.mem_univ j))
  rw [le_div_iff₀ (mul_pos px py),clash,Pi.sup_apply,sup_eq_left.mpr win.le,
    (S.leadBoth u v z).edge_gt (S.shieldBoth u v z) win, S.leadEdge u v z hp]
  calc
    _ = scale z.1 * 0.38 * (scale z.2 * (η * (0.005 * 0.005) * (u.a * -v.a))) := by ring
    _ ≤ _ := by
      have en : (0:ℝ) ≤ 0.005 := by norm_num
      exact mul_le_mul high (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul k (mul_le_mul ex er en (en.trans ex)) (mul_nonneg en en) (p.le.trans k)) h)
        py.le) (mul_nonneg py.le (mul_nonneg (by positivity) h)) hp.le

end Spot
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
