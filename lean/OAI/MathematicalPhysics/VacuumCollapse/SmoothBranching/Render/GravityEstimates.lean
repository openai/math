module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity.GravityUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Further estimates for gravitational operators

Proof of `Gravity.UltraAPI`. Close the expressions of cost O(1) (for
the given budget) under polynomial operations, inversion and square
root of absolute value when away from zero to budget, and differentiation.

Also radial jets on Sobolev spaces at the natural loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

section
namespace Gravity
open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Matrix Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

def OK (b : Budget) (x : Hy D) (f : D → E) : Prop := AllJetAt b 1 f x

namespace OK

variable {b : Budget} {x : Hy D} {f g : D → E}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem jets (h : OK b x f) : AllJetAt b 1 f x := h

theorem arg (hx : ‖x‖ ≲[b] 1) : OK b x (fun y => y) := AllJetAt.id hx

theorem const {c : E} : OK b x (fun _ => c) := AllJetAt.const (.const _)

theorem add (h : OK b x f) (g' : OK b x g) : OK b x (fun y => f y + g y) :=
  h.jets.add g'

theorem sub (h : OK b x f) (g' : OK b x g) : OK b x (fun y => f y - g y) :=
  h.jets.sub g'

theorem neg (h : OK b x f) : OK b x (fun y => -f y) := h.jets.neg

theorem smul {r : D → ℝ} (hr : OK b x r) (h : OK b x f) :
    OK b x (fun y => r y • f y) :=
  (hr.jets.smul h.jets).mono (.const _)

theorem mul {r s : D → ℝ} (hr : OK b x r) (hs : OK b x s) :
    OK b x (fun y => r y * s y) := hr.smul hs

theorem half {r : D → ℝ} (h : OK b x r) : OK b x (fun y => r y / 2) := by
  simp only [div_eq_mul_inv]
  exact h.mul const

theorem prod {g : D → F} (h : OK b x f) (k : OK b x g) :
    OK b x (fun y => (f y, g y)) := h.jets.prodMk k.jets

theorem fst {f : D → E × F} (h : OK b x f) : OK b x (fun y => (f y).1) := h.jets.fst
theorem snd {f : D → E × F} (h : OK b x f) : OK b x (fun y => (f y).2) := h.jets.snd

theorem map (L : E →L[ℝ] F) (h : OK b x f) : OK b x (fun y => L (f y)) := h.jets.map L

theorem pi {p : D → I → E} (h : ∀ i, OK b x (fun y => p y i)) :
    OK b x p := AllJetAt.pi h

theorem app {p : D → I → E} (h : OK b x p) (i : I) :
    OK b x (fun y => p y i) := h.jets.apply i

theorem sum {p : D → I → E} (h : ∀ i, OK b x (fun y => p y i)) :
    OK b x (fun y => ∑ i, p y i) :=
  AllJetAt.sum (f := fun i y => p y i) fun i _ => h i

theorem dot {p q : D → I → ℝ} (h : OK b x p) (k : OK b x q) :
    OK b x (fun y => p y ⬝ᵥ q y) := by
  unfold dotProduct
  exact sum fun i => (h.app i).mul (k.app i)

theorem deriv (h : OK b x f) {q : E → F} (k : OK b (f x) q) {v : D → E}
    (hv : OK b x v) : OK b x (fun y => fderiv ℝ q (f y) (v y)) :=
  ((h.jets.comp_left k.jets.fderiv).clm_apply hv.jets).mono (.const _)

/-! ### Away from zero -/

theorem reciprocal {z : Hy ℝ} (hz : 1 ≲[b] z) : z⁻¹ ≲[b] 1 := by
  have nz := hz.nz (.of_forall one_ne_zero)
  have h : z⁻¹ * 1 ≲[b] z⁻¹ * z := (Budget.Bound.refl _).mul hz
  simp only [mul_one] at h
  exact h.trans (.of_ev_eq (nz.mono inv_mul_cancel₀))

open scoped ContDiff

theorem via_one (w : ℝ → ℝ) (wc : ContDiffAt ℝ ∞ w 1)
    (m : ∀ r s, w (r*s) = w r * w s) {p : D → ℝ} (h : OK b x p)
    (hp : 1 ≲[b] p x) (hw : w (p x) ≲[b] 1) : OK b x (fun y => w (p y)) := by
  have hn := hp.nz (.of_forall one_ne_zero)
  have hj : AllJetAt b 1 (fun y => (p x)⁻¹ * p y) x :=
    (h.jets.const_smul (reciprocal hp)).mono (.const _)
  have hk : AllJetAt b 1 w ((p x)⁻¹ * p x) := by
    refine .of_compact (s := {1}) isCompact_singleton ?_ (hn.mono inv_mul_cancel₀)
    rintro _ rfl
    exact wc
  refine (((hj.comp_left hk).const_smul hw).mono (.const _)).congr ?_
  exact hn.mono fun hn => Filter.Eventually.of_forall fun y => by
    simp only [smul_eq_mul, ← m, mul_inv_cancel_left₀ hn]

theorem inv {p : D → ℝ} (h : OK b x p) (hp : 1 ≲[b] p x) :
    OK b x (fun y => (p y)⁻¹) :=
  via_one _ (contDiffAt_id.inv one_ne_zero) mul_inv h hp (reciprocal hp)

theorem root {p : D → ℝ} (h : OK b x p) (hp : 1 ≲[b] p x) :
    OK b x (fun y => Real.sqrt |p y|) := by
  refine via_one (fun z => Real.sqrt |z|) ?_ ?_ h hp ?_
  · refine (contDiffAt_id.sqrt one_ne_zero).congr_of_eventuallyEq ?_
    exact (lt_mem_nhds one_pos).mono fun _ hz => congrArg _ (abs_of_pos hz)
  · intro r s
    rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]
  · have H : |p x| + 1 ≲[b] 1 := h.jets.val.add .rfl
    refine Budget.Bound.trans (.of_le (.of_forall (Real.sqrt_nonneg _)) ?_) H
    refine .of_forall ?_
    intro i
    nlinarith [Real.sq_sqrt (abs_nonneg (p x)), sq_nonneg (Real.sqrt |p x| - 1)]

/-! ### Matrix operations -/

variable {m : D → Matrix I J ℝ}

theorem row (h : OK b x m) (i : I) : OK b x (fun y => m y i) :=
  app (p := fun y i => m y i) h i

theorem entry (h : OK b x m) (i : I) (j : J) : OK b x (fun y => m y i j) :=
  (h.row i).app j

theorem rows (h : ∀ i, OK b x (fun y => m y i)) : OK b x m := pi h

theorem entries (h : ∀ i j, OK b x (fun y => m y i j)) : OK b x m :=
  rows fun i => pi (h i)

theorem transpose (h : OK b x m) : OK b x (fun y => (m y)ᵀ) :=
  entries fun i j => h.entry j i

theorem mv {v : D → J → ℝ} (h : OK b x m) (hv : OK b x v) :
    OK b x (fun y => m y *ᵥ v y) :=
  pi fun i => (h.row i).dot hv

theorem mm {n : D → Matrix J K ℝ} (h : OK b x m) (hn : OK b x n) :
    OK b x (fun y => m y * n y) :=
  entries fun i k => (h.row i).dot (hn.transpose.row k)

theorem sample [DecidableEq J] {p : D → (J → ℝ) → (I → ℝ)}
    (h : ∀ v, OK b x (fun y => p y v)) :
    OK b x (fun y => samples (p y)) :=
  entries fun i _ => (h _).app i

omit [Fintype I] in
theorem product (s : Finset I) {p : D → I → ℝ} (h : ∀ i, OK b x (fun y => p y i)) :
    OK b x (fun y => ∏ i ∈ s, p y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

section
variable [DecidableEq I] {m : D → Matrix I I ℝ}

theorem det (h : OK b x m) : OK b x (fun y => (m y).det) := by
  simp only [det_apply']
  exact sum fun σ => const.mul (product _ fun i => h.entry (σ i) i)

theorem adj (h : OK b x m) : OK b x (fun y => (m y).adjugate) := by
  refine entries fun i j => ?_
  simp only [adjugate_apply]
  refine det (rows fun k => ?_)
  by_cases e : k = j <;> simp [e]
  · exact const
  · exact h.row k

theorem inverse (h : OK b x m) (hd : 1 ≲[b] (m x).det) :
    OK b x (fun y => (m y)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (h.det.inv hd).smul h.adj
end

/-! ### Gravity -/

variable {p : D → G}

theorem volume (h : OK b x p) (hd : Nondeg b (p x)) :
    OK b x (fun y => dvol (p y)) := (h.map mat).det.root hd

theorem density (h : OK b x p) (hd : Nondeg b (p x)) :
    OK b x (fun y => dens (p y)) :=
  (h.volume hd).smul (((h.map mat).inverse hd).map dualTen)

theorem reversal (h : OK b x p) (hd : Nondeg b (p x)) (v : G) :
    OK b x (fun y => rev (p y) v) := by
  unfold rev tr
  exact const.sub (((((h.map mat).inverse hd).map dualTen).dot const).half.smul h)

theorem deWitt (h : OK b x p) (hd : Nondeg b (p x)) :
    OK b x (fun y => dewitt (p y)) := by
  have i := (h.map mat).inverse hd
  have hr : OK b x (fun y => raise (p y)) := by
    unfold raise
    exact sample fun _ => (h.volume hd).smul (((i.mm const).mm i).map dualTen)
  unfold dewitt
  exact sample fun _ => const.smul (hr.mv (h.reversal hd _))

theorem principal (h : OK b x p) (hd : Nondeg b (p x)) (i j : Ix) :
    OK b x (fun y => einA (p y) i j) := by
  have d := h.deWitt hd
  have m := (h.map mat).inverse hd
  unfold einA lorenz
  exact ((m.entry i j).smul d).sub <|
    (d.mm const).mm (sample fun _ => ((h.reversal hd _).map mat).mv (m.mv const))

theorem varA (h : OK b x p) (hd : Nondeg b (p x)) (i j : Ix) {v : D → G} (hv : OK b x v) :
    OK b x (fun y => dA (p y) i j (v y)) := by
  unfold dA
  exact h.deriv ((arg h.jets.val).principal hd i j) hv

theorem christoffel {z : D → Jet1 G} (h : OK b x z) (hd : Nondeg b (z x).1) :
    OK b x (fun y => chr (z y)) := by
  have m := (h.fst.map mat).inverse hd
  have d i := (h.snd.app i).map mat
  unfold chr
  refine rows fun a => ?_
  refine map ten (entries fun i j => ?_)
  exact sum fun c => ((m.entry a c).mul ((((d i).entry j c).add
    ((d j).entry i c)).sub ((d c).entry i j))).half

theorem einstein {z : D → Jet2 G} (h : OK b x z) (hd : Nondeg b (z x).1.1) :
    OK b x (fun y => ein 0 (z y)) := by
  have v i := h.fst.snd.app i
  have p := h.fst.fst
  unfold ein moms
  refine sub (sub (pi fun a => ?_) ?_) ?_
  · exact add (half (sum fun i => sum fun j =>
      (v i).dot ((p.varA hd i j const).mv (v j))))
      (const.mul ((p.density hd).app a))
  · exact sum fun i => sum fun j => (p.varA hd i j (v i)).mv (v j)
  · exact sum fun i => sum fun j => (p.principal hd i j).mv ((h.snd.app i).app j)

theorem lowerB {z : D → Jet1 G} (h : OK b x z) (hd : Nondeg b (z x).1) :
    OK b x (fun y => einB (z y)) := by
  have h' : OK b x (fun y => (z y, (0 : Hess G))) := h.prod const
  unfold einB
  exact pi fun _ => sample fun _ => neg (h'.deriv ((arg h'.jets.val).einstein hd) const)

theorem lowerC {z : D → Jet2 G} (h : OK b x z) (hd : Nondeg b (z x).1.1) :
    OK b x (fun y => einC (z y)) := by
  unfold einC
  exact sample fun _ => neg (h.deriv ((arg h.jets.val).einstein hd) const)

/-! ### Gauge terms -/

variable {z : D → Block} {u : D → Jet1 Block} {v : D → Jet2 Block} {η : D → T}

theorem A (h : OK b x z) : OK b x (fun y => (z y).A) := h.map Block.aMap
theorem B (h : OK b x z) : OK b x (fun y => (z y).B) := h.map Block.bMap
theorem gamma (h : OK b x z) : OK b x (fun y => (z y).gamma) := h.map Block.gammaMap

theorem top (h : OK b x z) (i : Ix) : OK b x (fun y => cTop (z y) i) := by
  unfold cTop
  exact const.mm h.B

theorem low (h : OK b x u) : OK b x (fun y => cLow (u y)) := by
  unfold cLow
  exact (h.fst.gamma.mm h.fst.B).add (sum fun i => const.mm (h.snd.app i).B)

theorem gaugeA (h : OK b x z) : OK b x (fun y => fixA (z y)) := by
  unfold fixA
  exact pi fun i => pi fun j => ((h.top i).transpose.mm h.A).mm (h.top j)

theorem gaugeB (h : OK b x u) : OK b x (fun y => fixB (u y)) := by
  unfold fixB
  have c := h.fst
  refine pi fun j => sub (add (sum fun i => ?_) ?_) ?_
  · have d := h.snd.app i
    exact (c.top i).transpose.mm ((d.A.mm (c.top j)).add (c.A.mm (d.top j)))
  · exact ((c.top j).transpose.mm c.A).mm h.low
  · exact ((c.B.mm c.gamma.transpose).mm c.A).mm (c.top j)

theorem lowDer (h : OK b x v) (he : OK b x η) (i : Ix) :
    OK b x (fun y => cLowDer (η y) (v y) i) := by
  unfold cLowDer
  have d j := h.fst.snd.app j
  have c := h.fst.fst
  exact (((d i).gamma.mm c.B).add (c.gamma.mm (d i).B)).add (sum fun j =>
    (((h.snd.app i).app j).top j).add ((he.app i).smul ((d j).top j)))

theorem gaugeC (h : OK b x v) (he : OK b x η) :
    OK b x (fun y => fixC (η y) (v y)) := by
  unfold fixC
  have p := h.fst.fst
  have c := p.A.mm h.fst.low
  exact sub (sum fun i => (p.top i).transpose.mm
    ((((h.fst.snd.app i).A.mm h.fst.low).add (p.A.mm (h.lowDer he i))).sub
      ((he.app i).smul c))) ((p.B.mm p.gamma.transpose).mm c)

end OK

end

public theorem makeUltraAPI : UltraAPI where
  ein_all hx hd := (OK.arg hx).einstein hd
  chr_all hx hd := (OK.arg hx).christoffel hd
  linA_all hx hd := by
    have h := OK.arg hx
    unfold linA
    exact OK.add (OK.pi fun i => OK.pi fun j => h.fst.principal hd i j) h.snd.gaugeA
  linB_all hx hd := by
    have h := OK.arg hx
    unfold linB
    exact (h.fst.lowerB hd).add h.snd.gaugeB
  linC_all hx hd := by
    have h := OK.arg hx
    unfold linC
    exact (h.snd.fst.lowerC hd).add (h.snd.snd.gaugeC h.fst)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gravity.makeUltraAPI

end Gravity
end

/-! ## Radial jets in Sobolev spaces -/

open Cyl Micro
open scoped FastInstances FastInstances.Normed

variable [DilationAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public theorem rj1_loc_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V 4 → E}, IsCd 1 f → LocBall (sob (s+1)) f r →
      LocBall (sob s) (rj1 f) (C*r) := by
  obtain ⟨C,hC,h⟩ := rpd_loc_bound (n := 4) (E := E) (s+1)
  rw [add_sub_cancel_right] at h
  refine ⟨max 1 C, by positivity, fun {r f} hc hf => LocBall.prod ?_ ?_⟩
  · exact (hf.of_le (by linarith)).mono (le_mul_of_one_le_left hf.nonneg (le_max_left ..))
  · exact loc_pi_exact.mpr ⟨mul_nonneg (by positivity) hf.nonneg, fun i =>
      (h hc hf i).mono (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)⟩

public theorem dir_loc_bound (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r} {f : V n → E}, LocBall (sob s) f r → ∀ i,
      LocBall (sob s) (fun x => dir x i • f x) (C*r) := by
  let η (i : Fin n) (x : V n) := spotIn x * dir x i
  have hm i : Mask (η i) :=
    mask_spotIn.mul_off fun _ hx => contDiffAt_pi.mp (contDiffAt_dir hx) i
  choose C hC h using fun i => look_loc_bound (E := E) (hm i) s
  refine ⟨_, Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC i).le),
    fun {r f} hf i => ⟨by rw [hf.at_zero, smul_zero], fun j => ?_⟩⟩
  have e : spot j (fun x => dir x i • f x) = look j (η i) f := by
    funext x
    simp only [spot, look_apply, dy, η, mul_smul]
    rw [dir_smul (by positivity)]
  rw [e]
  exact (h i hf j).mono (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ i)) hf.nonneg)

public theorem rj2_loc_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V 4 → E}, IsCd 2 f → LocBall (sob (s+2)) f r →
      LocBall (sob s) (rj2 f) (C*r) := by
  obtain ⟨A,a,h⟩ := rj1_loc_bound (E := E) (s+1)
  obtain ⟨B,b,k⟩ := rpd_loc_bound (n := 4) (E := E) (s+1)
  rw [add_sub_cancel_right] at k
  obtain ⟨C,c,l⟩ := dir_loc_bound (E := E) 4 s
  let D := B*A + C*A
  refine ⟨max A D, by positivity, fun {r f} hc hf => ?_⟩
  have g := h (hc.of_le (by decide)) (hf.of_le (by linarith))
  rw [funext (rj2_eq hc)]
  refine LocBall.prod ((g.of_le (by linarith)).mono
    (mul_le_mul_of_nonneg_right (le_max_left ..) hf.nonneg)) ?_
  refine LocBall.mono ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)
  have dn : 0 ≤ D * r := mul_nonneg (by unfold D; positivity) hf.nonneg
  refine loc_pi_exact.mpr ⟨dn, fun i => loc_pi_exact.mpr ⟨dn, fun j => ?_⟩⟩
  have gj : LocBall (sob (s+1)) (rpd j f) (A*r) := (loc_prod_exact.mp g).2.apply j
  rw [show D*r = B*(A*r) + C*(A*r) by unfold D; ring]
  exact (k (hc.rpd j (by decide)) gj i).sub (l (gj.of_le (by linarith)) i)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
