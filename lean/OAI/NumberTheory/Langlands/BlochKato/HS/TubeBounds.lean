module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Flat.Tubes

/-!
# Two bounds near the flat

* Either of two offsets can be used for the surplus bound.
* A sensor tested across *output* points reads its (linear) input
  response up to bounded error.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS
open Filter
open scoped Topology RealInnerProductSpace

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Abbreviate the surplus hypothesis for `Slice.energy`. -/
abbrev Slice.Surplus (s : Slice lam c Lip) (x : s.X) (e : ℝ) :=
  s.toll x - c ≤ e

namespace Flat

variable (v : Flat U S E)

def offset : E := (2*lam) • v.g - v.a

variable {v} {x : E} {z : ∀ i, (S i).X}

lemma Sep.cost (h : v.Sep z (v.pt x) 0) :
    Tendsto (fun i => (S i).δ (S i).h ((S i).P (z i)) (v.pt x i)) U.f (𝓝 v.h) := by
  have t := (h.prox.h_inc h.good_out ((v.sep_self _).good_out)).add (v.cost_tendsto x)
  rw [zero_add] at t
  exact t.congr fun _ => by simp only [costAt, out, Slice.δ, ← add_div, sub_add_sub_cancel]

lemma Sep.cross (h : v.Sep z (v.pt x) 0) (y) :
    v.Sep (fun i => (S i).P (z i)) (v.pt y) (v.cross x y) :=
  (v.sep_cross x y).symm.of_left h.prox.symm

/-- Bound the gain from `pt y` to the proximal output above z using
optimality of the output above `pt 0`. All terms in the proximal
gap have known limits. The sharp slope bound is needed only at `pt 0`. -/
lemma Sep.gain (h : v.Sep z (v.pt x) 0) (y) :
    ∃ f : I → ℝ, Tendsto f U.f (𝓝 (v.rate*v.r + ⟪v.a,x-y⟫)) ∧
      ∀ᶠ i in U.f, (S i).δ (S i).D ((S i).P (z i)) (v.pt y i) ≤ f i := by
  obtain ⟨p,hp,hg⟩ := v.sharp
  have hd : v.Sep (v.pt 0) (v.out 0) v.r := v.sep_cross 0 0
  have h₁ := hp.mul hd
  have h₂ := (((hd.symm.pow 2).add (((v.sep_out 0 x).of_right h.prox.symm).pow 2)).sub
    ((h.cross 0).symm.pow 2)).div_const 2
  have hl := h₁.sub ((v.degree y).add h₂)
  rw [v.cross_eq, dist_comm x 0, zero_sub, inner_neg_right] at hl
  rw [show v.rate*v.r + ⟪v.a,x-y⟫ =
    v.rate*v.r - (⟪v.a,y⟫ +
      (v.r^2 + dist 0 x ^ 2 - (v.r^2 + dist 0 x ^ 2 - 2 * -⟪v.a,x⟫)) / 2) by
      rw [inner_sub_right]; ring]
  refine ⟨_,hl,?_⟩
  filter_upwards [hg] with i hi
  have hg' : (S i).δ (S i).D (v.out 0 i) (v.pt 0 i) ≤ p i * (S i).sep (v.pt 0 i) (v.out 0 i) := by
    rw [Slice.sep,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi (S i).t_pos.le
  have hc := (S i).gap' (v.pt 0 i) ((S i).mem ((S i).good_P (z i)))
  simp only [Slice.δ,out,pt,sub_div] at hg' hc ⊢
  linarith only [hg',hc]

private lemma offset_bound (v : Flat U S E) (x : E) :
    let y := x + v.offset
    let z := x - v.offset
    v.rate*v.r + ⟪v.a,x-z⟫ + lam * ⟪v.g,z-y⟫ +
      (dist x y ^ 2 + dist x z ^ 2)/2 -
      (v.cross x y ^ 2 + v.cross x z ^ 2)/4 ≤
      (v.rate ^ 2 - ‖v.a - (2 * lam) • v.g‖ ^ 2) / 2 := by
  intro y z
  have hy : y - x = v.offset := by unfold y; abel
  have hz : z - x = -v.offset := by unfold z; abel
  have hx : x - z = v.offset := by unfold z; abel
  have hzy : z-y = -v.offset + -v.offset := by unfold z y; abel

  rw [v.cross_eq, v.cross_eq, dist_comm x y, dist_comm x z,
    dist_eq_norm, dist_eq_norm, hy,hz,hx,hzy, norm_neg,
    show v.a - (2 * lam) • v.g = -v.offset by rw [offset, neg_sub], norm_neg,
    inner_add_right, inner_neg_right, inner_neg_right]
  have hu : ‖v.offset‖ ^ 2 = (2*lam) * ⟪v.g,v.offset⟫ - ⟪v.a,v.offset⟫ := by
    rw [← real_inner_smul_left, ← inner_sub_left]
    exact (real_inner_self_eq_norm_sq _).symm
  linarith only [hu,sq_nonneg (v.rate-v.r)]

lemma Sep.surplus (h : v.Sep z (v.pt x) 0) (hl : 0 < lam)
    {e} (he : v.budget v.h - c < e) :
    ∀ᶠ i in U.f, (S i).Surplus (z i) e := by
  change ∀ᶠ i in U.f, (S i).toll (z i) - c ≤ e
  simp only [sub_le_iff_le_add]
  rw [budget, sub_lt_iff_lt_add,min_lt_iff] at he
  rcases he with he | he
  · have t := h.cost.add ((h.pow 2).div_const (2*lam))
    rw [zero_pow (by decide), zero_div, add_zero] at t
    filter_upwards [v.good_pt x,t.eventually (gt_mem_nhds he)] with i hx hi
    exact ((S i).direct _ ((S i).mem hx)).trans (le_of_lt hi)
  · let u := x+v.offset
    let w := x-v.offset
    obtain ⟨f,hf,hb⟩ := h.gain w
    have t₁ := ((((v.sep_pt x u).of_left h.symm).pow 2).add
      (((v.sep_pt x w).of_left h.symm).pow 2)).div_const 2
    have t₂ := (((h.cross u).pow 2).add ((h.cross w).pow 2)).div_const 4
    have t := ((hf.add ((v.horiz_diff w u).const_mul lam)).add t₁).sub t₂

    have h' := (v.offset_bound x).trans_lt (b := _)
      (show _ < 2*lam*(e+c) by rw [div_lt_iff₀' (by positivity)] at he;linarith only [he])
    filter_upwards [v.good_pt u,v.good_pt w,hb,t.eventually (gt_mem_nhds h')] with i hu hw hf' hi
    apply le_of_mul_le_mul_left _ (show 0 < 2 * lam by positivity)
    refine ((S i).split _ ((S i).mem hu) ((S i).mem hw)).trans ?_
    exact (sub_le_sub (add_le_add (add_le_add hf' le_rfl) le_rfl) le_rfl).trans (le_of_lt hi)

end Flat

namespace Sensor
variable {v : Flat U S E} (s : Sensor v)

def size := √s.normSq

lemma size_sq : s.size^2 = s.normSq :=
  Real.sq_sqrt (ge_of_tendsto' s.level fun _ => sq_nonneg _)

lemma size_nonneg : 0 ≤ s.size := Real.sqrt_nonneg _

lemma tendsto_norm : Tendsto (fun i => ‖s.w i‖) U.f (𝓝 s.size) :=
  s.level.sqrt.congr fun _ => Real.sqrt_sq (norm_nonneg _)

def err := (s.size + 1) * (|Lip (v.k+1)| * (1 + v.k))

def read (i : I) (x : (S i).X) : ℝ :=
  ⟪s.w i, (S i).d x⟫ / (S i).t

lemma read_pt (x y) :
    Tendsto (fun i => s.read i (v.pt x i) - s.read i (v.pt y i)) U.f
      (𝓝 (s.response (x-y))) := by
  rw [map_sub]
  exact ((s.slope x).sub (s.slope y)).congr fun _ => by
    rw [← sub_div, ← inner_sub_right, sub_sub_sub_cancel_right, inner_sub_right, sub_div]
    rfl

lemma read_err {x} {z : ∀ i, (S i).X} (h : v.Sep z (v.pt x) 0) :
    ∀ᶠ i in U.f, |s.read i ((S i).P (z i)) - s.read i (v.pt x i)| ≤ s.err := by
  filter_upwards [v.good_pt x,h.good_out,h.eventually (gt_mem_nhds zero_lt_one),
    s.tendsto_norm.eventually (gt_mem_nhds (lt_add_one _))] with i hx hz hi hs
  let a := v.pt x i
  let b := (S i).P (z i)
  have hsep : (S i).sep b a ≤ 1 + v.k := by
    refine ((S i).sep_triangle b ((S i).P a) a).trans ?_
    rw [(S i).sep_comm ((S i).P a) a]
    exact add_le_add (((S i).sep_P _ _).trans (le_of_lt hi)) ((S i).sep_move hx)
  have ht := (S i).t_pos
  rw [read, read, ← sub_div, ← inner_sub_right, abs_div, abs_of_pos ht]
  refine (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) ht.le).trans ?_
  rw [← dist_eq_norm, mul_div_assoc]
  unfold err
  refine mul_le_mul (le_of_lt hs) ?_ (by positivity)
    ((norm_nonneg _).trans (le_of_lt hs))
  have hd := (S i).d_lip hz ((S i).upward hx (le_add_of_nonneg_right zero_le_one))
  refine (div_le_div_of_nonneg_right hd ht.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul (le_abs_self _) hsep ((S i).sep_nonneg ..) (abs_nonneg _)

lemma read_bound {x y} {z w : ∀ i, (S i).X}
    (h : v.Sep z (v.pt x) 0) (h' : v.Sep w (v.pt y) 0) :
    ∀ᶠ i in U.f, s.response (x-y) - (2 * s.err + 1) ≤
      ⟪s.w i, (S i).d ((S i).P (z i)) - (S i).d ((S i).P (w i))⟫ / (S i).t := by
  filter_upwards [s.read_err h,s.read_err h',
    (s.read_pt x y).eventually (lt_mem_nhds (sub_one_lt _))] with i h₁ h₂ h₃
  rw [inner_sub_right, sub_div]
  change _ ≤ s.read _ _ - s.read _ _
  change _ < s.read _ _ - s.read _ _ at h₃
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

end Sensor
end OAI.NumberTheory.Langlands.BlochKato.HS
