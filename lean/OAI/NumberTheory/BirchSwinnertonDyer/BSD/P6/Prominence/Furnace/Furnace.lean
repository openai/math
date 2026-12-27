module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CashCtrl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prominence

open P3.Stars P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

namespace Furnace

def pitch (M : ℝ) := exp M * (Window.speed * exp (3*M))
def fence (M : ℝ) := exp M * (2 * (2*pitch M))

lemma steep (M) : 0 ≤ pitch M := by
  have := Window.speed_pos
  unfold pitch
  positivity

lemma lip {M} {w : Window} (h : Window.Recipe M w) (x y) :
    |w x - w y| ≤ pitch M * |x-y| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => (w.smooth.differentiable (by simp)).differentiableAt)
    (fun z _ => by simpa [pitch] using h.gev.bound 1 z) (Set.mem_univ y) (Set.mem_univ x)

/-- Costs on the menu of short-star operations driven by recipe geometry.
The span is used separately (<1). `wall` pays for the guard in
any subdivision. Both sides of the activation gap are covered. -/
structure Pays (cap : ℝ) (w : Spoke) (M b : ℝ) (v : Place ℚ) : Prop where
  step : exp M ≤ cap
  wall : fence M ≤ cap
  high : w.height ≤ cap
  overhead : w.overhead v ≤ cap
  cash : w.cash 1 b ≤ cap
  gap (t : ℝ) : exp (-M) ≤ t → t ≤ exp M →
    w.lock t v |b| ≤ cap ∧ (-w.seam).credit t ≤ cap

theorem Pays.mono {C C' M M' b : ℝ} {w : Spoke} {v : Place ℚ}
    (h : Pays C w M b v) (hc : C ≤ C') (hm : M' ≤ M) :
    Pays C' w M' b v where
  step := (exp_le_exp.mpr hm).trans (h.step.trans hc)
  wall := by
    refine le_trans ?_ (h.wall.trans hc)
    unfold fence pitch
    have := Window.speed_pos
    gcongr
  high := h.high.trans hc
  overhead := h.overhead.trans hc
  cash := h.cash.trans hc
  gap t ht ht' :=
    (h.gap t ((exp_le_exp.mpr (neg_le_neg hm)).trans ht)
      (ht'.trans (exp_le_exp.mpr hm))).imp (·.trans hc) (·.trans hc)

/-- A family recipe suffices for the actual spoke control. -/
theorem recipe_ctrl {I : Type} {w : I → Spoke} {u M : I → ℝ}
    (hm : Lin u M)
    (mono : ∀ i g g', w i g = w i g')
    (recp : ∀ i g, Window.Recipe (M i) (w i g)) :
    Spoke.Ctrl u w where
  level := ⟨Classical.ofNonempty,fun i _ _ _ => mono i _ _⟩
  radius := ⟨_,hm,fun i g => (recp i g).supp⟩
  deriv k := ⟨_,hm.exp.mul ((ExpLin.const _ _).mul
    (((ExpLin.const _ _).mul (hm.const_mul _).exp).pow _)),fun i g => (recp i g).gev.bound k⟩

/-- All inputs at once. Charges one auxiliary gap `t` separately
to simplify the arithmetic bound. -/
private structure Test where
  u : ℝ
  pos : 0 ≤ u
  w : Spoke
  mono : ∀ g g', w g = w g'
  recipe : ∀ g, Window.Recipe u (w g)
  b : ℝ
  hb : |b| ≤ u
  v : Place ℚ
  hv : v.size ≤ u
  t : ℝ
  lo : exp (-u) ≤ t
  hi : t ≤ exp u

open Test in
private def price (x : Test) : ℝ :=
  max (max (exp x.u) (fence x.u))
    (max (max x.w.height (x.w.overhead x.v))
      (max (x.w.cash 1 x.b)
        (max (x.w.lock x.t x.v |x.b|) ((-x.w.seam).credit x.t))))

open Test in
private theorem recipe_price : ExpLin u price := by
  have hc := recipe_ctrl (Lin.refl u) mono recipe
  have hb : ExpLin u b := ((Lin.refl u).of_le' Test.hb).expLin
  have hv : ExpLin u (fun x => x.v.size) := by
    refine (ExpLin.refl u).of_le' fun x => ?_
    rw [abs_of_nonneg (by positivity)]
    exact x.hv
  have hex := (Lin.refl u).exp
  have pos (x : Test) : 0 < x.t := (exp_pos _).trans_le x.lo
  have ht : ExpLin u t :=
    hex.of_le' fun x => (abs_of_pos (pos x)).le.trans x.hi
  have hi : ExpLin u (fun x => x.t⁻¹) := by
    refine hex.of_le' fun x => ?_
    rw [abs_of_pos (inv_pos.mpr (pos x)), inv_le_comm₀ (pos x) (exp_pos _), ← exp_neg]
    exact x.lo
  have ho := (hc.price hv (.const u 0)).max (hc.lo.exp.mul (hc.revPrice hv (.const u 0)))
  have hh : ExpLin u (fun x => x.w.height) := by
    refine (hex.mul hex).of_le' fun x => ?_
    rw [abs_of_nonneg (hc.valid x).height_nonneg]
    refine Spoke.height_le_of_positive (by positivity) ?_
    intro g t p
    exact mul_le_mul (exp_le_exp.mpr ((le_abs_self t).trans ((x.recipe g).supp _ p)))
      ((x.recipe g).height t) p.le (exp_pos _).le
  have wall : ExpLin u (fun x => fence x.u) :=
    hex.mul ((ExpLin.const _ _).mul ((ExpLin.const _ _).mul <|
      hex.mul ((ExpLin.const _ _).mul ((Lin.refl u).const_mul _).exp)))
  exact (hex.max wall).max ((hh.max ho).max ((hc.cash (.const ..) (.const ..) hb).max
    ((hc.lock ht hi hv hb.abs).max (hc.seam.neg.credit ht hi))))

/-- Absolute furnace exponent. -/
@[no_expose] def exponent : ℝ := recipe_price.bound.choose

lemma nonneg : 0 ≤ exponent := recipe_price.bound.choose_spec.1

private lemma Test.le (x : Test) :
    price x ≤ exp (exponent * (1 + x.u)) := by
  simpa [exponent, abs_of_nonneg x.pos] using
    (le_abs_self _).trans (recipe_price.bound.choose_spec.2 x)

private lemma Test.pays (x : Test) :
    Pays (exp (exponent * (1 + x.u))) x.w x.u x.b x.v := by
  have h := x.le
  simp only [price,max_le_iff] at h
  rcases h with ⟨⟨s,z⟩,⟨w,o⟩,b,-⟩
  refine ⟨s,z,w,o,b,fun t ht ht' => ?_⟩
  have h' := ({ x with t := t, lo := ht, hi := ht' } : Test).le
  simp only [price,max_le_iff] at h'
  exact h'.2.2.2

/-- Single exponent across all recipe costs. Constants may depend on the
geometry bound and the width, and a finite list of places. -/
theorem pays (c b : ℝ) (opens : Finset (Place ℚ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 ≤ d → ∀ v ∈ opens, ∀ w : Spoke,
      (∀ g g', w g = w g') → (∀ g, Window.Recipe (d+c) (w g)) →
      Pays (C * exp (exponent * d)) w (d+c) b v := by
  let K : ℝ := max (max c |b|) (opens.sup Place.size : ℕ)
  have Kc : c ≤ K := le_max_of_le_left (le_max_left ..)
  have Kb : |b| ≤ K := le_max_of_le_left (le_max_right ..)
  have K0 : 0 ≤ K := (abs_nonneg _).trans Kb
  refine ⟨exp (exponent * (1 + K)),exp_pos _,fun d hd v hv w hw hs => ?_⟩
  have Kv : v.size ≤ K := (show (v.size : ℝ) ≤ (opens.sup Place.size : ℕ) from
    Nat.cast_le.mpr (Finset.le_sup hv)).trans (le_max_right ..)
  have le : d+c ≤ d+K := by linarith
  let x : Test :=
    { u := d+K, pos := by positivity
      w := w, mono := hw, recipe := fun g => (hs g).mono le
      b := b, hb := by linarith
      v := v, hv := by linarith
      t := 1, lo := exp_le_one_iff.mpr (by linarith)
      hi := one_le_exp_iff.mpr (by positivity) }
  refine x.pays.mono ?_ le
  rw [← exp_add]
  change exp (exponent * (1 + (d+K))) ≤ _
  exact exp_le_exp.mpr (le_of_eq (by ring))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prominence.Furnace
