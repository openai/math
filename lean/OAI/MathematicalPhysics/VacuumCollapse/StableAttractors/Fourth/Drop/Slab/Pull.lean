module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

/-!
# Passing to box coordinates

Exact part of EDrop. Raw pullback algebra for coordinate changes,
used twice near mild tips.

`Slab.Presents`: a PDE written in a chart. This interface (action +
principal tensor) suffices without identifying coefficients under
multiple successive changes, and thus without tracking that the
presentation is literally a formula for a single pullback.

Also the connection identities used in estimating the coefficients:
`Slab.Raw.change`, `Slab.inverse_trace`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
open Filter Topology

/-- Local chart from box coordinates. -/
structure Map where
  event : X 4 → X 4
  coord : X 4 → X 4

namespace Map

def comp (F G : Map) : Map :=
  ⟨F.event ∘ G.event, G.coord ∘ F.coord⟩

/-- Smooth coordinates at a point. -/
structure At (F : Map) (y : X 4) : Prop where
  event : CAt ⊤ F.event y
  coord : CAt ⊤ F.coord (F.event y)
  left : F.coord ∘ F.event =ᶠ[𝓝 y] id
  right : F.event ∘ F.coord =ᶠ[𝓝 (F.event y)] id

variable {F G : Map} {y : X 4}

theorem At.eq (h : F.At y) : F.coord (F.event y) = y := h.left.eq_of_nhds

theorem At.inverse (h : F.At y) : At ⟨F.coord, F.event⟩ (F.event y) := by
  refine ⟨h.coord, ?_, h.right, ?_⟩ <;> dsimp only <;> rw [h.eq]
  · exact h.event
  · exact h.left

theorem At.comp (h : F.At (G.event y)) (h' : G.At y) : (F.comp G).At y := by
  have hcont : Tendsto F.coord (𝓝 (F.event (G.event y))) (𝓝 (G.event y)) := by
    simpa only [ContinuousAt, h.eq] using h.coord.continuousAt
  refine ⟨h.event.chain h'.event,
    CAt.chain (f := F.coord) (g := G.coord) (x := F.event (G.event y)) ?_ h.coord, ?_, ?_⟩
  · simpa only [h.eq] using h'.coord
  · exact ((h.left.comp_tendsto h'.event.continuousAt).fun_comp G.coord).trans h'.left
  · exact ((h'.right.comp_tendsto hcont).fun_comp F.event).trans h.right

theorem At.jac_mul (h : F.At y) :
    (jac F.coord (F.event y)).mm (jac F.event y) = Mat.one _ := by
  rw [← jac_comp (h.coord.diff le_top) (h.event.diff le_top), jac_congr h.left, jac_id]

theorem At.jac_inv (h : F.At y) :
    (jac F.event y).inv = jac F.coord (F.event y) :=
  Mat.inv_eq_left_inv h.jac_mul

theorem At.det (h : F.At y) : (jac F.event y).det ≠ 0 :=
  Mat.det_ne_of_left_inv h.jac_mul

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : X 4 → E}

theorem At.uncompose (h : F.At y) {n : ℕ∞} (hv : CAt n (v ∘ F.event) y) :
    CAt n v (F.event y) := by
  have g : CAt n (v ∘ F.event) (F.coord (F.event y)) := h.eq.symm ▸ hv
  exact (g.chain (h.coord.lower le_top)).congr (h.right.symm.fun_comp v)

/-- Reverse a derivative in a chart. -/
theorem At.reverse (h : F.At y) (hv : CAt 1 (v ∘ F.event) y) (i : Fin 4) :
    pd i v (F.event y) =
      ∑ j : Fin 4, jac F.coord (F.event y) j i • pd j (v ∘ F.event) y := by
  have g : CAt 1 (v ∘ F.event) (F.coord (F.event y)) := h.eq.symm ▸ hv
  have e : (v ∘ F.event) ∘ F.coord =ᶠ[𝓝 (F.event y)] v := h.right.fun_comp v
  rw [← pd_congr i e]
  have u := pd_comp i g.diff1 (h.coord.diff le_top)
  rw [h.eq] at u
  exact u

end Map

variable {ι : Type}

/-! ### Raw operators: the pull formula -/

namespace Raw

/-- Convert to LHS signs; `τ` becomes the 00 coefficient. -/
def usingCoeff (τ : ℝ) (A : Wave.Coeff ι) : Raw ι :=
  (WKB.ell τ A.p, fun i j k => -A.low (some i) j k, fun j k => -A.low none j k)

/-- Transform by Jacobian J and second derivatives H of the inverse chart.
H a i b = ∂ₐ Jᵢᵦ. -/
def tilt [DecidableEq ι] (P : Raw ι) (J : Mat 4) (H : Fin 4 → Mat 4) : Raw ι :=
  (Mat.pull P.a J.tp,
   fun i k l =>
     (if l = k then ∑ a, ∑ b, P.a a b * H a i b else 0) +
     ∑ j, P.b j k l * J i j,
   P.c)

/-- Use coordinates z. Unlike a Wave.Coeff pull, this does not normalize
the 00 coefficient; allows e.g. optical coordinates. -/
def change [DecidableEq ι] (P : Raw ι) (z : X 4 → X 4) (x : X 4) : Raw ι :=
  P.tilt (jac z x) (fun a => pd a (jac z) x)

theorem tilt_sub [DecidableEq ι] (A B : Raw ι) (J : Mat 4) (H : Fin 4 → Mat 4) :
    tilt (A - B) J H = tilt A J H - tilt B J H := by
  refine Prod.ext (Mat.sub_pull ..) (Prod.ext ?_ rfl)
  funext i k l
  simp only [tilt, a, b, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
    sub_mul, Finset.sum_sub_distrib]
  split <;> abel

variable [Fintype ι] (P : Raw ι) {u v : X 4 → ι → ℂ} {x : X 4}

theorem congr (h : u =ᶠ[𝓝 x] v) : P.act u x = P.act v x := by
  simp only [act, pd_congr _ h, pds_congr _ h, h.eq_of_nhds]

theorem scale (r : ℝ) : (r • P).act u x = r • P.act u x := by
  ext k : 1
  simp only [act, a, b, c, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, smul_add, mul_smul, Finset.sum_apply, Finset.smul_sum]

theorem act_diff (Q : Raw ι) (f : X 4 → ι → ℂ) (y : X 4) :
    (P - Q).act f y = P.act f y - Q.act f y := by
  funext i
  simp only [act, a, b, c, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    sub_smul, Finset.sum_sub_distrib, Pi.add_apply]
  abel

theorem usingCoeff_act (τ : ℝ) (A : Wave.LinearEq ι) (h : CAt 2 u x) :
    (usingCoeff τ (A x)).act u x = WKB.op τ A u x := by
  funext k
  rw [WKB.op_eq τ A h]
  simp only [act, usingCoeff, a, b, c, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, neg_smul, Finset.sum_neg_distrib]
  abel

private theorem twist_low
    (b : Fin 4 → ι → ℝ) (J : Mat 4) (v : Fin 4 → ι → ℂ) :
    (∑ i, ∑ l, (∑ j, b j l * J i j) • v i l) =
      ∑ j, ∑ l, b j l • ∑ i, J i j • v i l := by
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem change_act [DecidableEq ι] {z : X 4 → X 4}
    (hz : CAt 2 z x) (hu : CAt 2 u (z x)) :
    (P.change z x).act u (z x) = P.act (u ∘ z) x := by
  -- Infer pd_comp applications before matching the displayed Jacobian.
  have hd (i : Fin 4) : pd i (u ∘ z) x = ∑ k, jac z x k i • pd k u (z x) :=
    (pd_comp i (hu.diff (by decide)) (hz.diff (by decide)) :)
  rw [act, act, Wave.trace_comp P.a hu hz]
  have low (k : ι) := twist_low (fun j l => P.b j k l) (jac z x) (fun i => pd i u (z x))
  funext k
  simp only [change, tilt, a, b, c, hd, Function.comp_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [low, ← add_assoc]

theorem map_act [DecidableEq ι] {F : Map} {y : X 4}
    (hf : F.At y) (hu : CAt 2 u (F.event y)) :
    (P.change F.coord (F.event y)).act (u ∘ F.event) y = P.act u (F.event y) := by
  have ha : CAt 2 (u ∘ F.event) (F.coord (F.event y)) := by
    rw [hf.eq]
    exact hu.chain (hf.event.lower le_top)
  have e := P.change_act (hf.coord.lower le_top) ha
  rw [hf.eq] at e
  exact e.trans (P.congr (hf.right.fun_comp u))

theorem tilt_smooth [DecidableEq ι] {A : X 4 → Raw ι} {J : X 4 → Mat 4} {H : X 4 → Fin 4 → Mat 4}
    {y : X 4} (a0 : CAt ⊤ A y) (j : CAt ⊤ J y) (h : CAt ⊤ H y) :
    CAt ⊤ (fun z => tilt (A z) (J z) (H z)) y := by
  unfold tilt a b c
  refine (CAt.pull a0.fst j.tp).prodMk (ContDiffAt.prodMk ?_ a0.snd.snd)
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => ?_
  split_ifs <;> unfold CAt at * <;> fun_prop

open Wave

private theorem neg_blend (x y s : ℝ) :
    -(x + s*y) = -x + s*(-y) := by ring

private theorem ell_blend (τ υ : ℝ) (a b : WP) (s : ℝ) :
    WKB.ell (τ+s*υ) (a+s•b) = WKB.ell τ a + s • WKB.ell υ b := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact neg_blend ..
  · exact neg_blend ..
  · have algebra (x y z t : ℝ) :
        -((x+s*z)+(y+s*t))/2 = -(x+y)/2 + s*(-(z+t)/2) := by ring
    exact algebra ..

omit [Fintype ι] in
theorem blend (τ υ : ℝ) (a b : Coeff ι) (s : ℝ) :
    usingCoeff (τ+s*υ) (a+s•b) = usingCoeff τ a + s • usingCoeff υ b :=
  Prod.ext (ell_blend ..) (Prod.ext
    (by funext i j k; exact neg_blend ..)
    (by funext j k; exact neg_blend ..))

/-- `usingCoeff` as a continuous linear map. -/
def package : (ℝ × Coeff ι) →L[ℝ] Raw ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => usingCoeff x.1 x.2
      map_add' x y := by simpa using! blend x.1 y.1 x.2 y.2 1
      map_smul' s x := by
        have : usingCoeff 0 (0 : Coeff ι) = 0 := by simpa using blend 0 0 (0 : Coeff ι) 0 1
        simpa only [this, zero_add] using! blend 0 x.1 0 x.2 s }

end Raw

/-! ### Doubled operators -/

namespace Pair

def ofTwin (P : Twin ι) : Pair ι :=
  fun x => (Raw.usingCoeff 1 (P.diag x), Raw.usingCoeff 0 (P.off x))

def pull [DecidableEq ι] (P : Pair ι) (F : Map) : Pair ι :=
  fun y =>
    let x := F.event y
    ((P x).1.change F.coord x, (P x).2.change F.coord x)

variable [Fintype ι] (P : Pair ι) {u v : Field ι} {x : X 4}

theorem act_diff (Q : Pair ι) (f : Field ι) (y : X 4) :
    (P - Q).act f y = P.act f y - Q.act f y := by
  simp only [act, Twin.join_apply, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
    Raw.act_diff, ← Twin.pack_sub]
  rw [add_sub_add_comm]

theorem act_at {P Q : Pair ι} {y : X 4} (h : P y = Q y) (f : Field ι) :
    P.act f y = Q.act f y := by
  simp only [act, Twin.join_apply, h]

theorem act_congr (hu : u =ᶠ[𝓝 x] v) : P.act u x = P.act v x := by
  simp only [act, Twin.join_apply, Raw.congr _ (Twin.row_congr hu _)]

theorem ofTwin_act (A : Twin ι) (hu : CAt 2 u x) :
    (ofTwin A).act u x = A.act u x := by
  simp only [act, Twin.join_apply, ofTwin, Raw.usingCoeff_act _ _ (hu.row _), Twin.single,
    WKB.op, Twin.act_apply, zero_smul, one_smul, zero_add, sub_eq_add_neg]

theorem scale (r : ℝ) : (r • P).act u x = r • P.act u x := by
  simp only [act, Twin.join_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    Raw.scale, ← smul_add]
  exact Twin.pack_map (fun z : ℂ => r • z) _ _

theorem pull_act [DecidableEq ι] {F : Map} {y : X 4}
    (hf : F.At y) (hu : CAt 2 u (F.event y)) :
    (P.pull F).act (u ∘ F.event) y = P.act u (F.event y) := by
  have e (b : Bool) : Twin.row b (u ∘ F.event) = (Twin.row b u) ∘ F.event := rfl
  simp only [act, Twin.join_apply, pull, e, Raw.map_act _ hf (hu.row _)]

theorem pull_smooth [DecidableEq ι] {P : Pair ι}
    {y : X 4} {F : Map} (f : F.At y) (h : CAt ⊤ (P ∘ F.event) y) :
    CAt ⊤ (P.pull F) y := by
  have j := jac_reg (k := ⊤) (f.coord.lower le_top)
  have ja := j.comp _ f.event
  have he : CAt ⊤ (fun y i => pd i (jac F.coord) (F.event y)) y :=
    contDiffAt_pi.mpr (fun i => (j.pd i le_top).comp _ f.event)
  exact (Raw.tilt_smooth h.fst ja he).prodMk (Raw.tilt_smooth h.snd ja he)

end Pair

variable [Fintype ι]

/-! ### Presentations -/

/-- Q is P written in a chart, with the equation multiplied by r
(e.g., to normalize the mixed coefficient to order one). -/
structure Presents (Q P : Pair ι) (F : Map) (r : ℝ) (y : X 4) : Prop where
  chart : F.At y
  wave (u : Field ι) (hu : CAt 2 u (F.event y)) :
    Q.act (u ∘ F.event) y = r • P.act u (F.event y)
  principal : Q.a y = r • Mat.pull (P.a (F.event y)) (jac F.coord (F.event y)).tp

variable {Q P R : Pair ι} {F G : Map} {r s : ℝ} {y : X 4}

namespace Presents

theorem pull [DecidableEq ι] (hf : F.At y) :
    Presents (P.pull F) P F 1 y where
  chart := hf
  wave _ hu := by rw [P.pull_act hf hu, one_smul]
  principal := by rw [one_smul]; rfl

theorem scale (h : Presents Q P F r y) (s : ℝ) :
    Presents (s • Q) P F (s*r) y where
  chart := h.chart
  wave u hu := by rw [Q.scale, h.wave u hu, mul_smul]
  principal := by
    change s • Q.a y = _
    rw [h.principal, mul_smul]

theorem comp (h : Presents Q P F r (G.event y)) (h' : Presents R Q G s y) :
    Presents R P (F.comp G) (s*r) y where
  chart := h.chart.comp h'.chart
  wave u hu := by
    change CAt 2 u (F.event (G.event y)) at hu
    have hc : CAt 2 (u ∘ F.event) (G.event y) := hu.chain (h.chart.event.lower le_top)
    change R.act ((u ∘ F.event) ∘ G.event) y = _
    rw [h'.wave _ hc, h.wave _ hu, mul_smul]
    rfl
  principal := by
    have hg : DifferentiableAt ℝ G.coord (F.coord (F.event (G.event y))) := by
      rw [h.chart.eq]
      exact h'.chart.coord.diff le_top
    simp only [Map.comp, Function.comp_apply]
    rw [jac_comp hg (h.chart.coord.diff le_top), h.chart.eq, Mat.tp_mm, Mat.pull_mm,
      h'.principal, h.principal, Mat.smul_pull, mul_smul]

theorem agree {P' Q' : Pair ι} {F' : Map} {z : ℝ}
    (h : Presents Q P F z y) (g : F'.At y) (e : F'.event =ᶠ[𝓝 y] F.event)
    (hq : Q' y = Q y) (hp : P' (F'.event y) = P (F.event y)) :
    Presents Q' P' F' z y where
  chart := g
  wave u hu := by
    rw [Pair.act_at hq, Q.act_congr (e.fun_comp u)]
    rw [e.eq_of_nhds] at hu hp ⊢
    rw [h.wave u hu, Pair.act_at hp]
  principal := by
    have ev : jac F'.coord (F'.event y) = jac F.coord (F.event y) := by
      rw [← g.jac_inv, ← h.chart.jac_inv, jac_congr e]
    simpa only [Pair.a, hp, hq, ev] using h.principal

theorem defect_eq (h : Presents Q P F r y) {φ : X 4 → ℝ}
    (hφ : CAt 1 φ (F.event y)) :
    defect Q.a (φ ∘ F.event) y = r * defect P.a φ (F.event y) := by
  let ψ := φ ∘ F.event
  have hg : (jac F.coord (F.event y)).tp.mv (grad ψ y) = grad φ (F.event y) := by
    funext i
    exact (h.chart.reverse (hφ.chain (h.chart.event.lower le_top)) i).symm
  change Mat.bil (Q.a y) (grad ψ y) (grad ψ y) = _
  rw [h.principal, Mat.smul_bil, Mat.pull_bil, hg]
  rfl

theorem twin {A : Twin ι} (h : Presents Q (Pair.ofTwin A) F r y)
    (u : Field ι) (hu : CAt 2 u (F.event y)) :
    Q.act (u ∘ F.event) y = r • A.act u (F.event y) := by
  rw [h.wave u hu, Pair.ofTwin_act A hu]

end Presents

/-! ### Connection by forward Hessians -/

theorem pd_jac {f : X 4 → X 4} {x : X 4} (h : CAt ⊤ f x) (i j k : Fin 4) :
    pd i (jac f) x k j = pds [i, j] f x k := by
  have ht : CAt 1 (pd j f) x := h.pd _ le_top
  have hj : CAt 1 (jac f) x := jac_reg (h.lower le_top)
  rw [← pd_apply i hj.diff1,
    ← pd_apply i (differentiableAt_pi.mp hj.diff1 k)]
  exact pd_apply i ht.diff1 k

/-- For estimating the first-order correction from connection terms.
Useful when one chart coordinate is null, so that the corresponding
second normal derivative of the embedding is not needed. -/
theorem inverse_trace (p : Mat 4) (h : F.At y) (i : Fin 4) :
    (∑ a, ∑ b, p a b * pd a (jac F.coord) (F.event y) i b) =
      -∑ k, (∑ a, ∑ b,
        p.pull (jac F.coord (F.event y)).tp a b * pd a (jac F.event) y k b) *
        jac F.coord (F.event y) i k := by
  let p' := p.pull (jac F.coord (F.event y)).tp
  have eJ : (jac F.event y).mm (jac F.coord (F.event y)) = Mat.one 4 := by
    rw [← h.jac_inv, Mat.mm_inv h.det]
  have eP : p'.pull (jac F.event y).tp = p := by
    unfold p'
    rw [← Mat.pull_mm, ← Mat.tp_mm, eJ, Mat.tp_one, Mat.pull_one]
  have hess (a b : Fin 4) : pds [a, b] (F.coord ∘ F.event) y = 0 := by
    have he (k : X 4) : pd b id k = axis (X 4) b := pd_id b
    rw [pds_congr _ h.left]
    change pd a (pd b id) y = 0
    rw [funext he, pd_const]
  have e := congrFun (Wave.trace_comp p' (h.coord.lower le_top) (h.event.lower le_top)) i
  simp only [hess, smul_zero, Finset.sum_const_zero, Pi.zero_apply, eP, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← pd_jac h.coord] at e
  exact eq_neg_of_add_eq_zero_left e.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
