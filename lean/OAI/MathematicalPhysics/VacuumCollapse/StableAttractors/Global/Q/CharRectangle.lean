module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.CharFace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Existence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Zero -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.API

-- internal

/-!
# Characteristic rectangle theory for DN [V, Q3.2]

Final section `DN`:
* `unique`: from incoming data.
* `exists_on_compare`: full bounded rectangle near regular solution.
* `exists_on_short_y`, `exists_on_short_u`: collars.

Proof strategy (also for the collars): correct a background solution
on the whole rectangle. On thin rectangles, it's enough to start
with just an approximate solution, thanks to anisotropic scaling: the
short direction becomes standard size, and the defect gains a
small factor (with the right cancellations on faces). The key
small-defect solver is `Frame.solve`, using the existence theorem
from `Char.Existence`; to get constraints it uses matching to faces
via uniqueness, then propagation from `System.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance Price

-- begin internal

/-!
## Characteristic uniqueness on rectangles

An energy identity for differences, pointwise quadratic error bound,
and flux uniqueness. A version where a row need not be satisfied at
points where that component of the difference vanishes also covers
constraint matching on characteristic faces.
-/

namespace Char

open Set

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Difference-equation condition in the form necessary for energy:
equating the energy input to work of a given forcing. -/
private def Difference (c : Medium ι κ) (u g : Section ι κ) (x : Shell) : Prop :=
  let d := fun r => dang r u x
  (u x).1 ⬝ᵥ residualA (c x) u x d = (u x).1 ⬝ᵥ (g x).1 ∧
  (u x).2 ⬝ᵥ residualB (-1) (c x) u x d = (u x).2 ⬝ᵥ (g x).2

private def flux (c : Medium ι κ) (u : Section ι κ) (r : Fin 3) (x : Shell) :=
  -band r (c x).symbol (u x) (u x)

variable {c : Medium ι κ} {u g : Section ι κ} {x : Shell}

private lemma reg_symbol (hc : CAt 1 c x) : CAt 1 (fun x => (c x).symbol) x :=
  contDiff_symbol.contDiffAt.comp x hc

private def div (c : Medium ι κ) (u : Section ι κ) (x : Shell) :=
  du (powerA u) x - dy (powerB c u) x + ∑ r, dang r (flux c u r) x

private lemma div_eq (hc : CAt 1 c x) (hu : CAt 1 u x) (hd : Difference c u g x) :
    div c u x =
      -(dy (fun x => (c x).f) x * squares (u x).2) +
      2 * ((u x).1 ⬝ᵥ (g x).1 + (c x).f * ((u x).2 ⬝ᵥ (g x).2)) -
      ∑ r, band r (dang r (fun x => (c x).symbol) x) (u x) (u x) := by
  have h (r) : dang r (flux c u r) x =
      -(band r (dang r (fun x => (c x).symbol) x) (u x) (u x) +
        2 * band r (c x).symbol (u x) (dang r u x)) := by
    rw [← dang_band _ (reg_symbol hc) hu]
    unfold dang flux
    rw [fderiv_fun_neg]
    rfl
  rw [div, sub_eq_add_neg, ← neg_one_mul, work hc hu _ (fun r => dang r u x),
    neg_one_mul, hd.1, hd.2]
  simp only [h, Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_mul]
  abel

private lemma coercivity {u : ℋ (State ι κ)} {f : ℋ ℝ}
    (hf : Ev (0 < f)) (hf' : f⁻¹ ≪₀ 1) :
    ‖u‖ * ‖u‖ ≪₀ squares u.1 + f * squares u.2 := by
  have ha : Ev (‖u.1‖^2 ≤ squares u.1) := Ev.all (norm_sq_le_squares _)
  have hb : Ev (‖u.2‖^2 ≤ squares u.2) := Ev.all (norm_sq_le_squares _)
  simp_rw [Prod.norm_def]
  dominance

private lemma dom_div {s : Set Shell} (hs : IsCompact s)
    (hc : COn 1 c s) (hf : ∀ x ∈ s, 0 < (c x).f)
    (hu : COn 1 u s) (hd : ∀ x ∈ s, Difference c u g x)
    {x : ℋ Shell} (hx : Ev (x ∈ s)) (hg : g x ≪₀ ‖u x‖) :
    div c u x ≪₀ powerA u x + powerB c u x := by
  have reg : COn 1 (fun x => (c x).f) s :=
    fun _ hx => contDiff_f.contDiffAt.comp _ (hc _ hx)
  apply Gauge.Dom.trans _ (coercivity (u := u x) (hx.mono (fun h => hf _ h))
    (compact_dom hs hx (reg.continuousOn.inv₀ (fun x hx => (hf _ hx).ne'))))
  have df : dy (fun x => (c x).f) x ≪₀ 1 := compact_dom hs hx
    (fun _ hz => ((reg _ hz).dy (by decide : (0 : ℕ∞)+1 ≤ 1)).continuousAt.continuousWithinAt)
  have h : u x ≪₀ ‖u x‖ := Gauge.Dom.self_norm
  have main := ((df.qunitmul (dom_squares h.qsnd)).neg).add
    (((bi_dot.dom h.qfst hg.qfst).add
      ((compact_dom hs hx reg.continuousOn).qunitmul (bi_dot.dom h.qsnd hg.qsnd))).const_mul 2)
  have err : ∑ r, band r (dang r (fun x => (c x).symbol) x) (u x) (u x) ≪₀ ‖u x‖ * ‖u x‖ := by
    refine Gauge.Dom.sum _ (fun r _ => ?_)
    have a : dang r (fun x => (c x).symbol) x ≪₀ 1 := compact_dom hs hx
      (fun _ hz => ((reg_symbol (hc _ hz)).dang _ (by decide : (0 : ℕ∞)+1 ≤ 1))
        |>.continuousAt |>.continuousWithinAt)
    exact (dom_band r a h h h.qfst h.qfst).congr_right (Ev.all (by intro; rw [one_mul]))
  exact (main.sub err).congr (hx.mono fun h => (div_eq (hc _ h) (hu _ h) (hd _ h)).symm)

private lemma diff_zero {R : Rect} (hR : R.Ok)
    (hc : COn 1 c (tube R.region))
    (hf : ∀ x ∈ tube R.region, 0 < (c x).f)
    (hu : COn 1 u (tube R.region))
    (hd : ∀ x ∈ tube R.region, Difference c u g x)
    (hg : ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → g x ≪₀ ‖u x‖)
    (ho : ∀ x ∈ tube R.onOut, (u x).1 = 0)
    (hi : ∀ x ∈ tube R.onIn, (u x).2 = 0)
    (hx : x ∈ tube R.region) : u x = 0 := by
  have hs : IsCompact (tube R.region) := isCompact_tube (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨C, -, hC⟩ := Gauge.Dom.uniform_ordinary (p := fun x => x ∈ tube R.region)
    (x := div c u) (a := fun x => powerA u x + powerB c u x)
    (fun x hx => dom_div hs hc hf hu hd hx (hg x hx))
  have hn (y) (hy : y ∈ tube R.region) : 0 ≤ powerA u y ∧ 0 ≤ powerB c u y :=
    ⟨squares_nn _, mul_nonneg (hf _ hy).le (squares_nn _)⟩
  have hv : powerA u x = 0 ∧ powerB c u x = 0 := by
    refine flux_zero_rect (C := C) (q := flux c u) hR
      (fun _ h => reg_powerA (hu _ h))
      (fun _ h => reg_powerB (hc _ h) (hu _ h))
      (fun r _ h => (reg_band r (reg_symbol (hc _ h)) (hu _ h) (hu _ h)).neg)
      hn ?_ ?_ ?_ x hx
    · intro y hy
      have h := Ev.const_iff.mp hC y hy
      rw [abs_of_nonneg (add_nonneg (hn y hy).1 (hn y hy).2)] at h
      exact h
    · intro y hy; rw [powerA, ho _ hy, squares_zero]
    · intro y hy; rw [powerB, hi _ hy, squares_zero, mul_zero]
  exact Prod.ext ((squares_eq_zero _).mp hv.1)
    ((squares_eq_zero _).mp ((mul_eq_zero.mp hv.2).resolve_left (hf _ hx).ne'))

/-! ### Differences of solutions -/

def screenJet (w : Section ι κ) (x : Shell) : Jet ι κ := fun r => dang r w x

lemma reg_screenJet {w : Section ι κ} {k : ℕ∞} (hw : CAt (k+1) w x) :
    CAt k (screenJet w) x :=
  CAt.pi_iff.mpr (fun r => hw.dang r le_rfl)

private lemma difference_of_eq {v w : Section ι κ} (hv : CAt 1 v x) (hw : CAt 1 w x)
    {d : Medium ι κ}
    (ha : (v x).1 = (w x).1 ∨ (c x).uEq v x ∧ (d x).uEq w x)
    (hb : (v x).2 = (w x).2 ∨ (c x).yEq (-1) v x ∧ (d x).yEq (-1) w x) :
    Difference c (v-w)
      (fun x => (c x).rhs (screenJet w x) - (d x).rhs (screenJet w x)) x := by
  have hj : (fun r => dang r (v-w) x) = (fun r => dang r v x) - fun r => dang r w x := by
    funext r
    rw [dang, fderiv_sub hv.diff1 hw.diff1]
    rfl
  unfold screenJet
  constructor
  · rw [hj]
    rcases ha with h | ⟨h₁, h₂⟩
    · rw [Pi.sub_apply, Prod.fst_sub, h, sub_self, zero_dotProduct, zero_dotProduct]
    congr 1
    have hd : du (v-w) x = du v x - du w x := by
      rw [du, fderiv_sub hv.diff1 hw.diff1]
      rfl
    rw [residualA, bi_actA.subR, hd, Prod.fst_sub, h₁, Prod.fst_sub,
      ← h₂, Coeff.rhs_fst, Coeff.rhs_fst]
    abel
  · rw [hj]
    rcases hb with h | ⟨h₁, h₂⟩
    · rw [Pi.sub_apply, Prod.snd_sub, h, sub_self, zero_dotProduct, zero_dotProduct]
    congr 1
    have hd : dy (v-w) x = dy v x - dy w x := by
      rw [dy, fderiv_sub hv.diff1 hw.diff1]
      rfl
    rw [residualB, bi_actB.subR, hd, Prod.snd_sub, smul_sub, h₁, Prod.snd_sub,
      ← h₂, Coeff.rhs_snd, Coeff.rhs_snd]
    abel

variable {m : Shell × State ι κ → Coeff ι κ} {R : Rect} {v w : Section ι κ}

/-- Uniqueness. Missing rows are allowed wherever corresponding
components already agree. -/
theorem unique (hR : R.Ok)
    (hm : ContDiff ℝ 1 m) (hf : ∀ z, 0 < (m z).f)
    (hv : COn 1 v (tube R.region)) (hw : COn 1 w (tube R.region))
    (ha : ∀ x ∈ tube R.region, (v x).1 = (w x).1 ∨
      (m (x, v x)).uEq v x ∧ (m (x, w x)).uEq w x)
    (hb : ∀ x ∈ tube R.region, (v x).2 = (w x).2 ∨
      (m (x, v x)).yEq (-1) v x ∧ (m (x, w x)).yEq (-1) w x)
    (ho : ∀ x ∈ tube R.onOut, (v x).1 = (w x).1)
    (hi : ∀ x ∈ tube R.onIn, (v x).2 = (w x).2) :
    EqOn v w (tube R.region) := by
  intro x hx
  refine sub_eq_zero.mp (diff_zero (u := v-w) (c := fun x => m (x, v x)) hR
    (fun _ h => hm.contDiffAt.comp _ (contDiffAt_id.prodMk (hv _ h))) (fun _ _ => hf _)
    (fun _ h => (hv _ h).sub (hw _ h))
    (fun y h => difference_of_eq (d := fun x => m (x, w x))
      (hv _ h) (hw _ h) (ha _ h) (hb _ h)) ?_
    (fun _ h => sub_eq_zero.mpr (ho _ h))
    (fun _ h => sub_eq_zero.mpr (hi _ h)) hx)
  intro y hy
  have hs : IsCompact (tube R.region) := isCompact_tube (isCompact_uIcc.prod isCompact_uIcc)
  have yy : y ≪₀ 1 := compact_dom hs hy continuousOn_id
  have j : screenJet w y ≪₀ 1 := compact_dom hs hy
    (fun _ h => (reg_screenJet (k := 0) (hw _ h)).continuousAt.continuousWithinAt)
  have jv := yy.prodMk (compact_dom hs hy hv.continuousOn)
  have jw := yy.prodMk (compact_dom hs hy hw.continuousOn)
  have h := (contDiff_rhs (ι := ι) (κ := κ)).fun_comp
    ((hm.fun_comp contDiff_fst).prodMk contDiff_snd)
  refine (dom_sub h (jv.prodMk j) (jw.prodMk j) (a := ‖v y - w y‖) ?_ :)
  apply Gauge.Dom.of_le
  evt []
  simp

/-! ### Faces

Given the incoming component on a face, and the other component on the corner,
we have uniqueness on the face from the tangential row alone. Indeed extend the
fields trivially from the face to the rectangle and apply uniqueness there!
-/

def toOut (R : Rect) (x : Shell) : Shell := ((R.u₀, x.1.2), x.2)
def toIn (R : Rect) (x : Shell) : Shell := ((x.1.1, R.y₀), x.2)

lemma contDiff_toOut {n} : ContDiff ℝ n (toOut R) :=
  (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd

lemma contDiff_toIn {n} : ContDiff ℝ n (toIn R) :=
  (contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd

lemma out_region : tube R.onOut ⊆ tube R.region := tube_mono (fun _ hx => hx.1)
lemma in_region : tube R.onIn ⊆ tube R.region := tube_mono (fun _ hx => hx.1)
lemma corner_out : tube {R.corner} ⊆ tube R.onOut :=
  tube_mono (singleton_subset_iff.mpr ⟨⟨left_mem_uIcc, left_mem_uIcc⟩, rfl⟩)
lemma corner_in : tube {R.corner} ⊆ tube R.onIn :=
  tube_mono (singleton_subset_iff.mpr ⟨⟨left_mem_uIcc, left_mem_uIcc⟩, rfl⟩)

lemma toOut_face (hx : x ∈ tube R.region) : toOut R x ∈ tube R.onOut :=
  ⟨⟨⟨left_mem_uIcc, hx.1.2⟩, rfl⟩, hx.2⟩

lemma toIn_face (hx : x ∈ tube R.region) : toIn R x ∈ tube R.onIn :=
  ⟨⟨⟨hx.1.1, left_mem_uIcc⟩, rfl⟩, hx.2⟩

lemma toOut_corner (hx : x ∈ tube R.onIn) : toOut R x ∈ tube {R.corner} :=
  ⟨show (R.u₀, x.1.2) = R.corner by rw [hx.1.2]; rfl, hx.2⟩

lemma toIn_corner (hx : x ∈ tube R.onOut) : toIn R x ∈ tube {R.corner} :=
  ⟨show (x.1.1, R.y₀) = R.corner by rw [hx.1.2]; rfl, hx.2⟩

lemma toOut_eq (hx : x ∈ tube R.onOut) : toOut R x = x :=
  Prod.ext (Prod.ext hx.1.2.symm rfl) rfl
lemma toIn_eq (hx : x ∈ tube R.onIn) : toIn R x = x :=
  Prod.ext (Prod.ext rfl hx.1.2.symm) rfl

private lemma toOut_pde {b : Coeff ι κ} (hv : CAt 1 v (toOut R x))
    (h : b.yEq (-1) v (toOut R x)) : b.yEq (-1) (v ∘ toOut R) x := by
  have d := CAt.diff1 (hv.chain contDiff_toOut.contDiffAt)
  have e : dy (v ∘ toOut R) x = dy v (toOut R x) :=
    (hasDerivAt_y d).unique (hasDerivAt_y hv.diff1)
  have f : (fun r => dang r (v ∘ toOut R) x) = fun r => dang r v (toOut R x) :=
    funext (fun r => (hasDerivAt_roll_zero r d).unique (hasDerivAt_roll_zero r hv.diff1))
  rw [Coeff.yEq, e, f]
  exact h

lemma face_out (hR : R.Ok)
    (hm : ContDiff ℝ 1 m) (hf : ∀ z, 0 < (m z).f)
    (hv : COn 1 v (tube R.onOut)) (hw : COn 1 w (tube R.onOut))
    (hv' : ∀ x ∈ tube R.onOut, (m (x, v x)).yEq (-1) v x)
    (hw' : ∀ x ∈ tube R.onOut, (m (x, w x)).yEq (-1) w x)
    (ho : ∀ x ∈ tube R.onOut, (v x).1 = (w x).1)
    (hc : ∀ x ∈ tube {R.corner}, (v x).2 = (w x).2) :
    EqOn v w (tube R.onOut) := by
  have h : EqOn (v ∘ toOut R) (w ∘ toOut R) (tube R.region) :=
    unique (m := fun z => m (toOut R z.1, z.2)) hR
      (hm.comp ((contDiff_toOut.comp contDiff_fst).prodMk contDiff_snd)) (fun _ => hf _)
      (fun _ hx => (hv _ (toOut_face hx)).comp _ contDiff_toOut.contDiffAt)
      (fun _ hx => (hw _ (toOut_face hx)).comp _ contDiff_toOut.contDiffAt)
      (fun _ hx => Or.inl (ho _ (toOut_face hx)))
      (fun _ hx => Or.inr ⟨toOut_pde (hv _ (toOut_face hx)) (hv' _ (toOut_face hx)),
        toOut_pde (hw _ (toOut_face hx)) (hw' _ (toOut_face hx))⟩)
      (fun _ hx => ho _ (toOut_face (out_region hx)))
      (fun _ hx => hc _ (toOut_corner hx))
  intro x hx
  rw [← toOut_eq hx]
  exact h (out_region hx)

private lemma toIn_pde {b : Coeff ι κ} (hv : CAt 1 v (toIn R x))
    (h : b.uEq v (toIn R x)) : b.uEq (v ∘ toIn R) x := by
  have d := CAt.diff1 (hv.chain contDiff_toIn.contDiffAt)
  have e : du (v ∘ toIn R) x = du v (toIn R x) :=
    (hasDerivAt_u d).unique (hasDerivAt_u hv.diff1)
  have f : (fun r => dang r (v ∘ toIn R) x) = fun r => dang r v (toIn R x) :=
    funext (fun r => (hasDerivAt_roll_zero r d).unique (hasDerivAt_roll_zero r hv.diff1))
  rw [Coeff.uEq, e, f]
  exact h

lemma face_in (hR : R.Ok)
    (hm : ContDiff ℝ 1 m) (hf : ∀ z, 0 < (m z).f)
    (hv : COn 1 v (tube R.onIn)) (hw : COn 1 w (tube R.onIn))
    (hv' : ∀ x ∈ tube R.onIn, (m (x, v x)).uEq v x)
    (hw' : ∀ x ∈ tube R.onIn, (m (x, w x)).uEq w x)
    (hi : ∀ x ∈ tube R.onIn, (v x).2 = (w x).2)
    (hc : ∀ x ∈ tube {R.corner}, (v x).1 = (w x).1) :
    EqOn v w (tube R.onIn) := by
  have h : EqOn (v ∘ toIn R) (w ∘ toIn R) (tube R.region) :=
    unique (m := fun z => m (toIn R z.1, z.2)) hR
      (hm.comp ((contDiff_toIn.comp contDiff_fst).prodMk contDiff_snd)) (fun _ => hf _)
      (fun _ hx => (hv _ (toIn_face hx)).comp _ contDiff_toIn.contDiffAt)
      (fun _ hx => (hw _ (toIn_face hx)).comp _ contDiff_toIn.contDiffAt)
      (fun _ hx => Or.inr ⟨toIn_pde (hv _ (toIn_face hx)) (hv' _ (toIn_face hx)),
        toIn_pde (hw _ (toIn_face hx)) (hw' _ (toIn_face hx))⟩)
      (fun _ hx => Or.inl (hi _ (toIn_face hx)))
      (fun _ hx => hc _ (toIn_corner hx))
      (fun _ hx => hi _ (toIn_face (in_region hx)))
  intro x hx
  rw [← toIn_eq hx]
  exact h (in_region hx)

end Char

/-!
## DN characteristic rescaling and constraints
-/

namespace Char

open Set

lemma out_eq (R : Rect) : R.onOut = {R.u₀} ×ˢ uIcc R.y₀ R.y₁ :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
    ⟨⟨(mem_singleton_iff.mp h.1).symm ▸ left_mem_uIcc, h.2⟩, h.1⟩⟩

lemma in_eq (R : Rect) : R.onIn = uIcc R.u₀ R.u₁ ×ˢ {R.y₀} :=
  Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, (mem_singleton_iff.mp h.2).symm ▸ left_mem_uIcc⟩, h.2⟩⟩

lemma u_ne {R : Rect} (h : R.Ok) : R.u₀ ≠ R.u₁ :=
  h.elim (fun h => h.1.ne) (fun h => h.1.ne')

lemma y_ne {R : Rect} (h : R.Ok) : R.y₀ ≠ R.y₁ :=
  h.elim (fun h => h.2.ne') (fun h => h.2.ne)

end Char

namespace Rescale

open Set Q.Char DN

lemma coeff_C1 : ContDiff ℝ 1 coeff := contDiff_coeff.of_le (by simp)
lemma coeff_pos (z) : 0 < (coeff z).f :=
  div_pos (Real.exp_pos _) (by norm_num)

lemma faces_same {R : Rect} (hR : R.Ok) {vo vi v : DN.Field}
    (hf : Faces R vo vi) (hv : COn 1 v (tube R.region))
    (ho : EqOn v vo (tube R.onOut)) (hi : EqOn v vi (tube R.onIn)) : Faces R v v := by
  refine ⟨fun x hx => hv x (out_region hx), fun x hx => hv x (in_region hx),
    ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro x hx
    have d := hv _ (out_region hx)
    have o := hf.out_smooth _ hx
    have p := hf.onOut _ hx
    rw [out_eq] at ho hx
    exact (outAt_congr (y_ne hR) d o ho hx).mpr p
  · intro x hx
    have d := hv _ (in_region hx)
    have i := hf.in_smooth _ hx
    have p := hf.onIn _ hx
    rw [in_eq] at hi hx
    exact (inAt_congr (u_ne hR) d i hi hx).mpr p
  · intro x hx
    exact (cornerAt_congr (hv _ (out_region (corner_out hx)))
      (hf.out_smooth _ (corner_out hx))
      (by rw [show x.1 = R.corner from hx.1]; exact ho.mono corner_out) hx.2).mpr
        (hf.corner _ hx)

/-- Solve just with incoming data, then recover all face components
and propagate constraints. -/
lemma promote {R : Rect} (hR : R.Ok)
    {vo vi : DN.Field} (hf : Faces R vo vi)
    {k : ℕ} (hk : 3 ≤ k) {v : DN.Field}
    (hv : COn k v (tube R.region))
    (hs : ∀ x ∈ tube R.region, Sat v x)
    (ho : ∀ x ∈ tube R.onOut, (v x).1 = (vo x).1)
    (hi : ∀ x ∈ tube R.onIn, (v x).2 = (vi x).2) :
    Development k R vo vi v := by
  have k₁ : 1 ≤ (k : ℕ∞) := by exact_mod_cast Nat.le_trans (by decide) hk
  have out := face_out hR coeff_C1 coeff_pos
    (fun _ hx => (hv _ (out_region hx)).lower k₁) hf.out_smooth
    (fun _ hx => (hs _ (out_region hx)).2) (fun _ hx => (hf.onOut _ hx).pde)
    ho (fun _ hx => (hi _ (corner_in hx)).trans (congrArg Prod.snd (hf.agree hx).symm))
  have inc := face_in hR coeff_C1 coeff_pos
    (fun _ hx => (hv _ (in_region hx)).lower k₁) hf.in_smooth
    (fun _ hx => (hs _ (in_region hx)).1) (fun _ hx => (hf.onIn _ hx).pde)
    hi (fun _ hx => (ho _ (corner_out hx)).trans (congrArg Prod.fst (hf.agree hx)))
  have f := faces_same hR hf (hv.lower k₁) out inc
  exact ⟨⟨hv, perfect_rect hR (hv.lower (by exact_mod_cast hk)) hs
    f.onOut f.onIn f.corner⟩, out, inc⟩

/-! ### Affine chart

Evolve in positive p,q even for past rectangles.
Covariant scaling: coordinates scale by r²,s² respectively,
state *corrections* scale by r,s; this preserves principal symmetry.
-/

structure Chart where
  e : ℝ
  r : ℝ
  s : ℝ
  pEnd : ℝ
  qEnd : ℝ

namespace Chart
open Extensions

def duScale (C : Chart) := C.e*C.r*C.r
def dyScale (C : Chart) := -(C.e*C.s*C.s)
def linkScale (C : Chart) := C.e*C.r*C.s

structure Good (C : Chart) (R : Rect) : Prop where
  e : |C.e| = 1
  r : C.r ∈ Ioc 0 1
  s : C.s ∈ Ioc 0 1
  pEnd : 0 < C.pEnd
  qEnd : 0 < C.qEnd
  u : R.u₀+C.duScale*C.pEnd = R.u₁
  y : R.y₀+C.dyScale*C.qEnd = R.y₁

def box (C : Chart) : Set Plane := Icc 0 C.pEnd ×ˢ Icc 0 C.qEnd

def go (C : Chart) (R : Rect) (x : Shell) : Shell :=
  ((R.u₀+C.duScale*x.1.1, R.y₀+C.dyScale*x.1.2), x.2)

def back (C : Chart) (R : Rect) (x : Shell) : Shell :=
  (((x.1.1-R.u₀)/C.duScale, (x.1.2-R.y₀)/C.dyScale), x.2)

variable {C : Chart} {R : Rect} {n : WithTop ℕ∞} {k : ℕ∞}

lemma smooth_back : ContDiff ℝ n (C.back R) := by unfold back; fun_prop

lemma Good.ok (h : C.Good R) : R.Ok := by
  unfold Rect.Ok
  rw [← h.u, ← h.y, duScale, dyScale]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h.e with he | he
  · left
    constructor <;> price [h.r, h.s, h.pEnd, h.qEnd]
  · right
    constructor <;> price [h.r, h.s, h.pEnd, h.qEnd]

lemma Good.er (h : C.Good R) : C.e*C.r ≠ 0 := by price [h.e, h.r]
lemma Good.es (h : C.Good R) : C.e*C.s ≠ 0 := by price [h.e, h.s]
lemma Good.du_ne (h : C.Good R) : C.duScale ≠ 0 := mul_ne_zero h.er h.r.1.ne'
lemma Good.dy_ne (h : C.Good R) : C.dyScale ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.es h.s.1.ne')

lemma Good.back_go (h : C.Good R) (x : Shell) : C.back R (C.go R x) = x := by
  simp [go, back, h.du_ne, h.dy_ne]

lemma Good.go_back (h : C.Good R) (x : Shell) : C.go R (C.back R x) = x := by
  simp [go, back, mul_div_cancel₀ _ h.du_ne, mul_div_cancel₀ _ h.dy_ne]

private lemma aff {a b v P : ℝ} (hv : v ≠ 0) (hP : 0 < P) (he : a+v*P = b) (t : ℝ) :
    a+v*t ∈ uIcc a b ↔ t ∈ Icc 0 P := by
  change t ∈ (v*·) ⁻¹' ((a+·) ⁻¹' uIcc a b) ↔ _
  rw [preimage_const_add_uIcc, preimage_const_mul_uIcc hv, sub_self, zero_div,
    ← he, add_sub_cancel_left, mul_div_cancel_left₀ _ hv, uIcc_of_le hP.le]

lemma Good.mem (h : C.Good R) (x : Shell) : C.go R x ∈ tube R.region ↔ x ∈ tube C.box :=
  and_congr (and_congr (aff h.du_ne h.pEnd h.u _) (aff h.dy_ne h.qEnd h.y _)) Iff.rfl

lemma Good.mem_back (h : C.Good R) (x : Shell) :
    C.back R x ∈ tube C.box ↔ x ∈ tube R.region := by rw [← h.mem, h.go_back]

lemma Good.mem_out (h : C.Good R) (x : Shell) :
    C.go R x ∈ tube R.onOut ↔ x ∈ tube C.box ∧ x.1.1 = 0 := by
  rw [← h.mem]
  have ht : (C.go R x).1.1 = R.u₀ ↔ x.1.1 = 0 := by simp [go, h.du_ne]
  exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, ht.mp hx.1.2⟩, fun hx => ⟨⟨hx.1.1, ht.mpr hx.2⟩, hx.1.2⟩⟩

lemma Good.mem_in (h : C.Good R) (x : Shell) :
    C.go R x ∈ tube R.onIn ↔ x ∈ tube C.box ∧ x.1.2 = 0 := by
  rw [← h.mem]
  have ht : (C.go R x).1.2 = R.y₀ ↔ x.1.2 = 0 := by simp [go, h.dy_ne]
  exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, ht.mp hx.1.2⟩, fun hx => ⟨⟨hx.1.1, ht.mpr hx.2⟩, hx.1.2⟩⟩

/-- Scale correction going back into DN chart. -/
def corr (C : Chart) (z : DN.State) : DN.State := (C.r • z.1, C.s • z.2)

/-- Reference plus correction. -/
def restore (C : Chart) (R : Rect) (w z : DN.Field) (x : Shell) :=
  w x + C.corr (z (C.back R x))

/-- RHS scaling into box chart. -/
def rhsScale (C : Chart) (f : DN.State) : DN.State :=
  ((C.e*C.r) • f.1, (C.e*C.s) • f.2)

/-- Principal scaling into box chart, with given source. -/
def tune (C : Chart) (c : Char.Coeff ix iz) (src : DN.State) : Char.Coeff ix iz :=
  (src, C.duScale • c.shift, C.linkScale • c.cross, c.f)

/-- Angular RHS scaling. The cross coefficient works for both components
thanks to using r,s in both state and RHS scalings. -/
theorem tuned_rhs (C : Chart) (c : Char.Coeff ix iz) (b : DN.State)
    (d₀ d : Char.Jet ix iz) :
    (C.tune c (C.rhsScale (c.rhs d₀ - b))).rhs d =
      C.rhsScale (c.rhs (d₀ + fun r => C.corr (d r)) - b) := by
  apply Prod.ext
  all_goals
    funext
    simp only [Char.Coeff.rhs, tune, rhsScale, corr, Char.Coeff.src,
      Char.Coeff.shift, Char.Coeff.f, Char.Coeff.cross, Pi.smul_apply, Pi.add_apply,
      Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
  · have shift (g v : ℝ) :
        C.duScale*g*v = C.e*C.r*(g*(C.r*v)) := by unfold duScale; ring
    have cross (f g v : ℝ) :
        f*(C.linkScale*g*v) = C.e*C.r*(f*(g*(C.s*v))) := by unfold linkScale; ring
    simp only [shift, cross]
    abel
  · have cross (g v : ℝ) :
        C.linkScale*g*v = C.e*C.s*(g*(C.r*v)) := by unfold linkScale; ring
    simp only [cross]
    abel

def transport (w : DN.Field) (x : Shell) : DN.State :=
  ((du w x).1, (-1 : ℝ) • (dy w x).2)

def gap (w : DN.Field) (x : Shell) (q : DN.State) :=
  (coeff (x, q)).rhs (screenJet w x) - transport w x

/-- DN defect of the reference field. -/
def defect (w : DN.Field) (x : Shell) := gap w x (w x)

/-- Equation for corrections on the box. The added source `a` should
equal the reference defect (scaled, pulled back) on the tube. -/
def equation (C : Chart) (R : Rect) (w a : DN.Field) : System ix iz := fun q =>
  let x := C.go R q.1
  let s := w x + C.corr q.2
  C.tune (coeff (x, s))
    (C.rhsScale (gap w x s) - C.rhsScale (defect w x) + a q.1)

lemma src_zero (C : Chart) (R : Rect) (w a : DN.Field) (p : Shell) :
    (C.equation R w a (p, 0)).src = a p := by
  have h : C.corr 0 = 0 := Prod.ext (smul_zero ..) (smul_zero ..)
  simp [equation, Char.Coeff.src, tune, defect, h]

variable {w z v : DN.Field} {p : Shell}

lemma Good.restore (h : C.Good R) (w z : DN.Field) (p : Shell) :
    C.restore R w z (C.go R p) = w (C.go R p) + C.corr (z p) := by
  unfold Chart.restore
  rw [h.back_go]

lemma corr_reg {q : Shell → DN.State} (hq : CAt k q p) :
    CAt k (fun x => C.corr (q x)) p :=
  ((CAt.const C.r).smul hq.fst).prodMk ((CAt.const C.s).smul hq.snd)

lemma restore_reg (h : C.Good R)
    (hw : COn k w (tube R.region)) (hz : COn k z (tube C.box)) :
    COn k (C.restore R w z) (tube R.region) :=
  fun _ hx => (hw _ hx).add (corr_reg
    ((hz _ ((h.mem_back _).mpr hx)).chain smooth_back.contDiffAt))

lemma corr_deriv {f : ℝ → DN.State} {f' x} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => C.corr (f t)) (C.corr f') x :=
  (hf.fst_val.const_smul C.r).prodMk (hf.snd_val.const_smul C.s)

private lemma through_u (hw : CAt 1 w (C.go R p)) :
    HasDerivAt (fun u => w (C.go R ((u, p.1.2), p.2)))
      (C.duScale • du w (C.go R p)) p.1.1 := by
  have h : HasDerivAt (fun u => R.u₀ + C.duScale*u) C.duScale p.1.1 := by
    simpa using ((hasDerivAt_id' p.1.1).const_mul C.duScale).const_add R.u₀
  exact (hasDerivAt_u hw.diff1).scomp p.1.1 (h := fun u => R.u₀ + C.duScale*u) h

private lemma through_y (hw : CAt 1 w (C.go R p)) :
    HasDerivAt (fun y => w (C.go R ((p.1.1, y), p.2)))
      (C.dyScale • dy w (C.go R p)) p.1.2 := by
  have h : HasDerivAt (fun y => R.y₀ + C.dyScale*y) C.dyScale p.1.2 := by
    simpa using ((hasDerivAt_id' p.1.2).const_mul C.dyScale).const_add R.y₀
  exact (hasDerivAt_y hw.diff1).scomp p.1.2 (h := fun y => R.y₀ + C.dyScale*y) h

private lemma through_ang (hw : CAt 1 w (C.go R p)) (r : Fin 3) :
    HasDerivAt (fun t => w (C.go R (roll r t p))) (dang r w (C.go R p)) 0 :=
  hasDerivAt_roll_zero r hw.diff1

lemma rhsScale_injective (h : C.Good R) : Function.Injective C.rhsScale :=
  fun _ _ he => Prod.ext (smul_right_injective _ h.er (congrArg Prod.fst he))
    (smul_right_injective _ h.es (congrArg Prod.snd he))

private lemma transport_scale (h : C.Good R)
    (hv : CAt 1 v (C.go R p)) (hw : CAt 1 w (C.go R p)) (hz : CAt 1 z p)
    (he : ∀ q, v (C.go R q) = w (C.go R q) + C.corr (z q)) :
    C.rhsScale (transport v (C.go R p) - transport w (C.go R p)) =
      ((du z p).1, (dy z p).2) := by
  have hu := through_u hv
  have hy := through_y hv
  simp_rw [he] at hu hy
  have a := hu.unique ((through_u hw).add (corr_deriv (hasDerivAt_u hz.diff1)))
  have b := hy.unique ((through_y hw).add (corr_deriv (hasDerivAt_y hz.diff1)))
  apply Prod.ext
  · apply smul_right_injective _ h.r.1.ne'
    simp only [rhsScale, transport, Prod.fst_sub]
    rw [← mul_smul, mul_comm C.r, ← duScale, smul_sub, ← Prod.smul_fst, a,
      Prod.fst_add, Prod.smul_fst, add_sub_cancel_left]
    rfl
  · apply smul_right_injective _ h.s.1.ne'
    simp only [rhsScale, transport, Prod.snd_sub]
    rw [← mul_smul, mul_comm C.s, smul_sub, ← mul_smul, ← mul_smul, mul_neg_one,
      ← dyScale, ← Prod.smul_snd, b, Prod.snd_add, Prod.smul_snd, add_sub_cancel_left]
    rfl

/-- Corrector PDE implies original equation, by the two scaling identities
`tuned_rhs` (angular RHS) and `transport_scale` (planar LHS). -/
theorem sat (h : C.Good R)
    (hv : CAt 1 v (C.go R p)) (hw : CAt 1 w (C.go R p)) (hz : CAt 1 z p)
    (he : ∀ q, v (C.go R q) = w (C.go R q) + C.corr (z q))
    {a : DN.Field} (ha : a p = C.rhsScale (defect w (C.go R p)))
    (hp : PDEAt 1 (C.equation R w a) z p) :
    Sat v (C.go R p) := by
  have ej : screenJet v (C.go R p) =
      screenJet w (C.go R p) + (fun r => C.corr (screenJet z p r)) := by
    funext r
    have ht := through_ang hv r
    simp_rw [he] at ht
    exact ht.unique ((through_ang hw r).add (corr_deriv (hasDerivAt_roll_zero r hz.diff1)))
  suffices hs : transport v (C.go R p) =
      (coeff (C.go R p, v (C.go R p))).rhs (screenJet v (C.go R p)) from
    ⟨(congrArg Prod.fst hs : _), (congrArg Prod.snd hs : _)⟩
  have hz' : ((du z p).1, (dy z p).2) =
      (C.equation R w a (p, z p)).rhs (screenJet z p) := by
    refine Prod.ext hp.1 ?_
    exact (one_smul ℝ _).symm.trans hp.2
  apply sub_left_inj (a := transport w (C.go R p)) |>.mp
  apply rhsScale_injective h
  rw [transport_scale h hv hw hz he, hz']
  dsimp only [equation]
  rw [ha, sub_add_cancel, gap, tuned_rhs, he, ej]

theorem development (h : C.Good R)
    {vo vi : DN.Field} (hf : Faces R vo vi)
    {k : ℕ} (hk : 3 ≤ k)
    (hw : COn k w (tube R.region))
    (hz : COn k z (tube C.box))
    {a : DN.Field}
    (ha : ∀ p ∈ tube C.box, a p = C.rhsScale (defect w (C.go R p)))
    (hp : ∀ p ∈ tube C.box, PDEAt 1 (C.equation R w a) z p)
    (ho : ∀ p ∈ tube C.box, p.1.1 = 0 →
      (vo (C.go R p)).1 - (w (C.go R p)).1 = C.r • (z p).1)
    (hi : ∀ p ∈ tube C.box, p.1.2 = 0 →
      (vi (C.go R p)).2 - (w (C.go R p)).2 = C.s • (z p).2) :
    Development k R vo vi (C.restore R w z) := by
  have surj : Function.Surjective (C.go R) := fun x => ⟨_, h.go_back x⟩
  have k₁ : 1 ≤ (k : ℕ∞) := by exact_mod_cast Nat.le_trans (by decide) hk
  have hv := restore_reg h hw hz
  refine promote h.ok hf hk hv ?_ ?_ ?_
  · intro x hx
    obtain ⟨p, rfl⟩ := surj x
    have hp' := (h.mem p).mp hx
    exact sat h ((hv _ hx).lower k₁) ((hw _ hx).lower k₁) ((hz _ hp').lower k₁)
      (h.restore w z) (ha _ hp') (hp _ hp')
  · intro x hx
    obtain ⟨p, rfl⟩ := surj x
    obtain ⟨hp, he⟩ := (h.mem_out p).mp hx
    rw [h.restore, Prod.fst_add]
    exact (sub_eq_iff_eq_add'.mp (ho p hp he)).symm
  · intro x hx
    obtain ⟨p, rfl⟩ := surj x
    obtain ⟨hp, he⟩ := (h.mem_in p).mp hx
    rw [h.restore, Prod.snd_add]
    exact (sub_eq_iff_eq_add'.mp (hi p hp he)).symm

lemma restore_radial (hw : Radial w) (hz : Radial z) :
    Radial (C.restore R w z) := by
  funext x
  simp only [radial, Function.comp_apply, restore]
  rw [hw.rad, show C.back R (rad x) = rad (C.back R x) from rfl, hz.rad]

end Chart
end Rescale

namespace Rescale.Chart

open Q.Char DN Set

/-! ## Uniform existence -/

section Estimates

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {n : ℕ∞} {x : ℋ E} {p : ℋ Shell} {w : ℋ DN.Field}

lemma stretch {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℋ ℝ} {v : ℋ (E → F)}
    (ha : a ≪₀ b) (hv : OB n v x 1) : OB n (fun y => a • v y) x b :=
  ((Gauge.Sym.const ha).smul hv).mono (by dominance only)

lemma ob_jet (hp : p ≪₀ 1) (hw : OB (n+1) w p 1) :
    OB n (screenJet w) p 1 :=
  Gauge.Sym.pi fun i => hw.qang hp i le_rfl

lemma ob_coeff {g : ℋ (E → Shell)} {v : ℋ (E → DN.State)}
    (hg : OB n g x 1) (hv : OB n v x 1) :
    OB n (fun y => coeff (g y, v y)) x 1 :=
  (hg.prodMk hv).qpost (contDiff_coeff.of_le (WithTop.coe_le_coe.mpr le_top))

lemma ob_gap {g : ℋ (E → Shell)} {v : ℋ (E → DN.State)}
    (hg : OB n g x 1) (hw : OB (n+1) w (g x) 1)
    (hv : OB n v x 1) :
    OB n (fun y => gap w (g y) (v y)) x 1 :=
  Gauge.Sym.sub
    (((ob_coeff hg hv).prodMk (hg.qthen (ob_jet hg.val hw))).qpost contDiff_rhs)
    (hg.qthen ((hw.qdu le_rfl).fst.prodMk
      ((Gauge.Sym.fixed (-1 : ℝ)).qsmul (hw.qdy le_rfl).snd)))

lemma ob_defect (hp : p ≪₀ 1) (hw : OB (n+1) w p 1) :
    OB n (defect w) p 1 :=
  ob_gap (ob_id n hp) hw (hw.lower (by simp))

lemma small_dom {δ : ℋ ℝ} (hδ : Char.Small δ) : δ ≪₀ 1 := by
  dominance only [hδ.pos, hδ.small 1 zero_lt_one]

lemma wtB_dom (hp : p ≪₀ 1) : (1 : ℋ ℝ) ≪₀ wtB p := by
  have hc : Continuous wtB := by unfold wtB; fun_prop
  obtain ⟨a, ha, h⟩ := hp.qaway hc fun _ => Real.exp_pos _
  dominance only [h, ha]

lemma wtA_dom (hp : p ≪₀ 1) : (1 : ℋ ℝ) ≪₀ wtA p := by
  have hc : Continuous wtA := by unfold wtA wtB; fun_prop
  obtain ⟨a, ha, h⟩ := hp.qaway hc fun _ => add_pos (Real.exp_pos _) (Real.exp_pos _)
  dominance only [h, ha]

lemma tame_of_bounded {n : ℕ} (hn : 1 ≤ n)
    {s : ℋ (Set Plane)} (hs : ∀ p : ℋ Shell, Ev (p ∈ tube s) → p ≪₀ 1)
    {c : ℋ (System ix iz)} {δ : ℋ ℝ}
    (hc : ∀ p : ℋ Shell, Ev (p ∈ tube s) →
      ∀ v : ℋ DN.State, v ≪₀ 1 →
      OB n c (p, v) 1 ∧ ∃ a : ℝ, 0 < a ∧ Ev (a ≤ (c (p, v)).f))
    (hz : ∀ p : ℋ Shell, Ev (p ∈ tube s) →
      OB n (fun z => (c (z, 0)).src) p δ) :
    Tame n c s 0 δ 1 := by
  refine ⟨zero_lt_one, le_rfl, ?_, ?_, ?_⟩
  · intro p hp v hv
    obtain ⟨hr, ha⟩ := hc p hp v (by dominance only [hv])
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    have wa := wtA_dom (hs p hp)
    have wb := wtB_dom (hs p hp)
    exact ⟨hr.snd.fst.mono wa, hr.snd.snd.fst.mono wb, hr.fst.fst.mono wa,
      hr.fst.snd.mono wb, hr.snd.snd.snd, ha⟩
  · intro p hp
    exact ⟨(hz p hp).fst.mono (by dominance only [wtA_dom (hs p hp)]),
      (hz p hp).snd.mono (by dominance only [wtB_dom (hs p hp)])⟩
  · intro p hp v hv q hq _
    obtain ⟨hr, _⟩ := hc p hp v (by dominance only [hv])
    exact (hr.snd.snd.snd.qdir_one (l := 0)
      ((Gauge.Sym.fixed ((0, 1), (0 : Quaternion ℝ))).prodMk (Gauge.Sym.const hq))
      (by simpa using hn)).val.trans (wtB_dom (hs p hp))

end Estimates

/-! ### Uniform charts -/

structure Frame (C : ℋ Chart) (R : ℋ Rect) : Prop where
  good : Ev (C.Good R)
  u : R.u₀ ≪₀ 1
  y : R.y₀ ≪₀ 1
  pEnd : C.pEnd ≪₀ 1
  qEnd : C.qEnd ≪₀ 1

variable {C : ℋ Chart} {R : ℋ Rect}

namespace Frame

variable (h : Frame C R)
include h

lemma e : C.e ≪₀ 1 := .of_le (h.good.mono fun g => by price [g.e])

lemma r : C.r ≪₀ 1 := .of_le (h.good.mono fun g => by price [g.r])

lemma s : C.s ≪₀ 1 := .of_le (h.good.mono fun g => by price [g.s])

lemma box_dom (p : ℋ Shell) (hp : Ev (p ∈ tube C.box)) : p ≪₀ 1 := by
  have ha : Ev (‖p‖ ≤ C.pEnd + C.qEnd + 1) := by
    evt [hp]
    rw [Prod.norm_def, Prod.norm_def, hp.2]
    price only [hp.1.1, hp.1.2]
  dominance only [ha, h.pEnd, h.qEnd]

lemma mem {p : ℋ Shell} (hp : Ev (p ∈ tube C.box)) :
    Ev (C.go R p ∈ tube R.region) := by
  evt [hp, h.good] with hp hg
  exact (hg.mem p).mpr hp

lemma mem_back {x : ℋ Shell} (hx : Ev (x ∈ tube R.region)) :
    Ev (C.back R x ∈ tube C.box) := by
  evt [hx, h.good] with hx hg
  exact (hg.mem_back x).mpr hx

lemma du : C.duScale ≪₀ C.r := by
  unfold duScale; dominance only [h.e, h.r]

lemma dy : C.dyScale ≪₀ C.s := by
  unfold dyScale; dominance only [h.e, h.s]

lemma link : C.linkScale ≪₀ 1 := by
  unfold linkScale; dominance only [h.e, h.r, h.s]

lemma go (n : ℕ∞) {p : ℋ Shell} (hp : Ev (p ∈ tube C.box)) :
    OB n (C.go R) p 1 := by
  have i := ob_id n (h.box_dom p hp)
  exact (((Gauge.Sym.const h.u).add (stretch (h.du.trans h.r) i.fst.fst)).prodMk
    ((Gauge.Sym.const h.y).add (stretch (h.dy.trans h.s) i.fst.snd))).prodMk i.snd

lemma region_dom (x : ℋ Shell) (hx : Ev (x ∈ tube R.region)) : x ≪₀ 1 :=
  (h.go 0 (h.mem_back hx)).val.congr (h.good.mono fun hg => hg.go_back x)

lemma back (hunit : Ev (C.r = 1 ∧ C.s = 1)) (n : ℕ∞)
    {x : ℋ Shell} (hx : Ev (x ∈ tube R.region)) :
    OB n (C.back R) x 1 := by
  have hdu : Ev (|C.duScale| = 1) := by
    evt [h.good, hunit] with hg hu
    simp [duScale, hu.1, hg.e]
  have hdy : Ev (|C.dyScale| = 1) := by
    evt [h.good, hunit] with hg hu
    simp [dyScale, hu.2, hg.e]
  have i := ob_id n (h.region_dom x hx)
  unfold Chart.back
  simp_rw [div_eq_inv_mul]
  exact ((stretch (show C.duScale⁻¹ ≪₀ 1 by dominance only [hdu])
      (i.fst.fst.sub (Gauge.Sym.const h.u))).prodMk
    (stretch (show C.dyScale⁻¹ ≪₀ 1 by dominance only [hdy])
      (i.fst.snd.sub (Gauge.Sym.const h.y)))).prodMk i.snd

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {n : ℕ∞} {x : ℋ E} {v : ℋ (E → DN.State)} {δ : ℋ ℝ}

lemma corr (hv : OB n v x δ) : OB n (fun y => C.corr (v y)) x δ :=
  ((Gauge.Sym.const h.r).qsmul hv.fst).prodMk ((Gauge.Sym.const h.s).qsmul hv.snd)

lemma rhsScale (hv : OB n v x 1) : OB n (fun y => C.rhsScale (v y)) x 1 :=
  (stretch (h.e.qunitmul h.r) hv.fst).prodMk
    (stretch (h.e.qunitmul h.s) hv.snd)

lemma tune {d : ℋ (E → Char.Coeff ix iz)} (hd : OB n d x 1)
    (hv : OB n v x 1) : OB n (fun y => C.tune (d y) (v y)) x 1 :=
  hv.prodMk ((stretch (h.du.trans h.r) hd.snd.fst).prodMk
    ((stretch h.link hd.snd.snd.fst).prodMk hd.snd.snd.snd))

end Frame

/-! ### Unified small defect solver -/

lemma Frame.tame (h : Frame C R)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℋ ℝ} (hδ : Char.Small δ)
    {w a : ℋ DN.Field}
    (hw : ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB (n+1) w x 1)
    (ha : ∀ p : ℋ Shell, Ev (p ∈ tube C.box) → OB n a p δ) :
    Tame n (C.equation R w a) C.box 0 δ 1 := by
  refine tame_of_bounded hn h.box_dom ?_ ?_
  · intro p hp v hv
    have i := ob_id n ((h.box_dom p hp).prodMk hv)
    have hg := i.fst.qthen (h.go n hp)
    have hw' := hw _ (h.mem hp)
    have hw₀ := hg.qthen (hw'.lower (by simp))
    have hw₁ := hw₀.add (h.corr i.snd)
    constructor
    · exact h.tune (ob_coeff hg hw₁)
        (((h.rhsScale (ob_gap hg hw' hw₁)).sub (h.rhsScale (ob_gap hg hw' hw₀))).add
          (i.fst.qthen ((ha p hp).mono (small_dom hδ))))
    · have hc : Continuous (fun z => (coeff z).f) :=
        contDiff_coeff.continuous.snd.snd.snd
      exact (hg.val.prodMk hw₁.val).qaway hc coeff_pos
  · intro p hp
    simp_rw [src_zero]
    exact ha p hp

/-- Unified defect solver. On a pair of bounded rectangles related by a chart,
we assume smooth control of:

* reference `w` in original coordinates (bounded),
* its scaled defect in new coordinates (small via extension `a`),
* differences to incoming traces in original coordinates but relative to the
  scaling for each state component (small via extensions `o,i`).

We get a solution; preserves radiality; small deviation for unit charts. -/
lemma Frame.solve (h : Frame C R)
    {vo vi : ℋ DN.Field} (hf : Ev (Faces R vo vi))
    {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k+48 ≤ n)
    {δ : ℋ ℝ} (hδ : Char.Small δ)
    {w a : ℋ DN.Field}
    (hw : ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB (n+1) w x 1)
    (ha : ∀ p : ℋ Shell, Ev (p ∈ tube C.box) → OB n a p δ)
    (ha' : Ev (∀ p ∈ tube C.box, a p = C.rhsScale (defect w (C.go R p))))
    {o : ℋ (Shell → A)} {i : ℋ (Shell → B)}
    (ho : ∀ x : ℋ Shell, Ev (x ∈ tube R.onOut) → OB n o x δ)
    (hi : ∀ x : ℋ Shell, Ev (x ∈ tube R.onIn) → OB n i x δ)
    (ho' : Ev (∀ x ∈ tube R.onOut, (vo x).1 - (w x).1 = C.r • o x))
    (hi' : Ev (∀ x ∈ tube R.onIn, (vi x).2 - (w x).2 = C.s • i x)) :
    ∃ v : ℋ DN.Field,
      (Ev (Development k R vo vi v ∧ (Radial w → Radial v))) ∧
      (Ev (C.r = 1 ∧ C.s = 1) →
        ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB k (v - w) x δ) := by
  let D : ℋ Zone := ⟨false, C.pEnd, C.qEnd⟩
  have hd : Ev D.Thick := h.good.mono fun g => ⟨g.pEnd, g.qEnd⟩
  obtain ⟨M, _, hM⟩ := h.pEnd.qbound
  have hm : Ev (D.pEnd ≤ M) := hM.mono fun hb => (le_abs_self _).trans hb
  have hoo (p : ℋ Shell) (hp : Ev (p ∈ tube C.box ∧ p.1.1 = 0)) :
      OB n (fun y => o (C.go R y)) p δ := by
    apply (h.go n (hp.mono fun hp => hp.1)).qthen
    apply ho
    evt [hp, h.good] with hp g
    exact (g.mem_out p).mpr hp
  have hii (p : ℋ Shell) (hp : Ev (p ∈ tube C.box ∧ p.1.2 = 0)) :
      OB n (fun y => i (C.go R y)) p δ := by
    apply (h.go n (hp.mono fun hp => hp.1)).qthen
    apply hi
    evt [hp, h.good] with hp g
    exact (g.mem_in p).mpr hp
  obtain ⟨z, hz, hzb⟩ := exists_solution (by omega) hn hd hm hδ
    (h.tame (by omega : 1 ≤ n) hδ hw ha) hoo hii
  have hzw : Ev (∀ p ∈ tube C.box, CAt k z p) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => (hzb p hp).uc k le_rfl
  have hww : Ev (∀ x ∈ tube R.region, CAt k w x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
      (hw x hx).uc k (by exact_mod_cast show k ≤ n+1 by omega)
  refine ⟨C.restore R w z, ?_, fun hu x hx => ?_⟩
  · evt [h.good, hf, ha', ho', hi', hz, hzw, hww] with g f aeq out inc hz zr wr
    refine ⟨development g f hk wr zr aeq (fun p hp => (hz.2 p hp).1) ?_ ?_,
      fun wrad => restore_radial wrad hz.1⟩
    · intro p hp he
      rw [out _ ((g.mem_out p).mpr ⟨hp, he⟩), (hz.2 p hp).2.1 he]
    · intro p hp he
      rw [inc _ ((g.mem_in p).mpr ⟨hp, he⟩), (hz.2 p hp).2.2 he]
  · change OB k (fun y => w y + C.corr (z (C.back R y)) - w y) x δ
    simp only [add_sub_cancel_left]
    exact h.corr ((h.back hu k hx).qthen (hzb _ (h.mem_back hx)))

/-! ### Comparing to bounded rectangle solutions -/

def orient (R : Rect) : ℝ := if R.u₀ < R.u₁ then 1 else -1

def standard (R : Rect) : Chart :=
  ⟨orient R, 1, 1, |R.u₁-R.u₀|, |R.y₁-R.y₀|⟩

lemma orient_abs (R : Rect) : |orient R| = 1 := by unfold orient; split <;> simp

lemma standard_good {R : Rect} (h : R.Ok) : (standard R).Good R := by
  refine ⟨orient_abs R, ⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩,
    abs_pos.mpr (sub_ne_zero.mpr (u_ne h).symm),
    abs_pos.mpr (sub_ne_zero.mpr (y_ne h).symm), ?_, ?_⟩
  · change _ + orient R * 1 * 1 * |R.u₁-R.u₀| = _
    unfold orient
    rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> split <;> price
  · change _ + -(orient R * 1 * 1) * |R.y₁-R.y₀| = _
    unfold orient
    rcases h with ⟨hu, hy⟩ | ⟨hu, hy⟩ <;> split <;> price

lemma standard_frame (hR : Ev R.Ok)
    {M : ℝ} (hb : Ev (∀ z ∈ R.region, ‖z‖ ≤ M)) :
    Frame (standard R) R := by
  have ha : Ev (‖(R.u₀, R.y₀)‖ ≤ M) :=
    hb.mono fun h => h _ ⟨left_mem_uIcc, left_mem_uIcc⟩
  have hd : Ev (‖(R.u₁, R.y₁)‖ ≤ M) :=
    hb.mono fun h => h _ ⟨right_mem_uIcc, right_mem_uIcc⟩
  have a : (R.u₀, R.y₀) ≪₀ 1 := by dominance only [ha]
  have b : (R.u₁, R.y₁) ≪₀ 1 := by dominance only [hd]
  exact ⟨hR.mono (fun h => standard_good h), a.qfst, a.qsnd,
    (b.qfst.sub a.qfst).norm, (b.qsnd.sub a.qsnd).norm⟩

lemma defect_fst {w : DN.Field} {x : Shell} (h : (coeff (x, w x)).uEq w x) :
    (defect w x).1 = 0 := sub_eq_zero.mpr h.symm

lemma defect_snd {w : DN.Field} {x : Shell} (h : (coeff (x, w x)).yEq (-1) w x) :
    (defect w x).2 = 0 := sub_eq_zero.mpr h.symm

def cost (k : ℕ) := 2*k+48

lemma cost_room (k : ℕ) :
    (cost k : ℕ∞) + 2 ≤ order k := by
  exact_mod_cast show cost k + 2 ≤ order k by unfold cost order; omega

lemma cost_room' (k : ℕ) :
    (cost k : ℕ∞) + 1 ≤ order k :=
  (add_le_add_right (by decide : (1 : ℕ∞) ≤ 2) _).trans (cost_room k)

end Rescale.Chart

open Q.Char DN Rescale.Chart Set

namespace Rescale.Chart

/-! ### Thin rectangles with a fixed face interpolant -/

lemma high (k : ℕ) : 1 ≤ (order k : ℕ∞) := by
  exact_mod_cast show 1 ≤ order k by unfold order; omega

lemma seg_tube {R : Rect} {x y : Shell}
    (hy : y ∈ tube R.region) (hx : x ∈ tube R.region) (heq : y.2 = x.2) :
    segment ℝ y x ⊆ tube R.region := by
  rintro _ ⟨a, b, ha, hb, he, rfl⟩
  have hc : Convex ℝ R.region := (convex_Icc ..).prod (convex_Icc ..)
  refine ⟨hc hy.1 hx.1 ha hb he, ?_⟩
  change ‖a • y.2 + b • x.2‖ = 1
  rw [heq, ← add_smul, he, one_smul, hx.2]

/-- Extend the scaled defect off shell by subtracting the defect at the
face. Preserves on-shell values by the tangential PDE. -/
def lift (C : Chart) (R : Rect) (w : DN.Field) (p : Shell) : DN.State :=
  let x := C.go R p
  ((C.e*C.r) • (defect w x - defect w (toIn R x)).1,
   (C.e*C.s) • (defect w x - defect w (toOut R x)).2)

section

variable {C : ℋ Chart} {R : ℋ Rect} {w : ℋ DN.Field} {k : ℕ}

lemma lift_bound (h : Frame C R) {n : ℕ∞}
    (hw : ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB (n+1) (defect w) x 1)
    (p : ℋ Shell) (hp : Ev (p ∈ tube C.box)) :
    OB n (C.lift R w) p (C.r*C.s) := by
  have hg := h.go n hp
  -- Width controls the difference.
  have est (f : ℋ (Shell → Shell)) {t : ℋ ℝ} (ht : t ≪₀ 1)
      (hf : Ev (segment ℝ (f p) (C.go R p) ⊆ tube R.region))
      (hd : OB n (fun q => C.go R q - f q) p t) :
      OB n (fun q => defect w (C.go R q) - defect w (f q)) p t := by
    have hb : OB n f p 1 := by
      simpa only [sub_sub_cancel] using hg.sub (hd.mono ht)
    refine Gauge.Sym.comp_sub_one hd hg.drift hb.drift fun x hx => (hw x ?_).drift
    evt [hx, hf]
    exact hf hx
  have hy := est (fun q => toIn R (C.go R q)) h.s
    ((h.mem hp).mono fun h => seg_tube (in_region (toIn_face h)) h rfl)
  have hu := est (fun q => toOut R (C.go R q)) h.r
    ((h.mem hp).mono fun h => seg_tube (out_region (toOut_face h)) h rfl)
  have i := ob_id n (h.box_dom p hp)
  have er := h.e.qunitmul (Gauge.Dom.refl (a := C.r))
  have es := h.e.qunitmul (Gauge.Dom.refl (a := C.s))
  refine ((Gauge.Sym.const er).smul (hy ?_).fst).prodMk
    (((Gauge.Sym.const es).smul (hu ?_).snd).mono (by dominance only))
  · simp only [go, toIn, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
    exact (Gauge.Sym.zero.prodMk (stretch h.dy i.fst.snd)).prodMk Gauge.Sym.zero
  · simp only [go, toOut, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
    exact ((stretch h.du i.fst.fst).prodMk Gauge.Sym.zero).prodMk Gauge.Sym.zero

/-- Face interpolant gives automatically small defect on thin
rectangles: u-defect vanishes at incoming face, gaining y-width
(up to extension); u-width also pays from scaling. Symmetrically
for the other defect, so one thin direction is enough. -/
lemma Frame.thin (h : Frame C R) (hk : 3 ≤ k) (hδ : Char.Small (C.r*C.s))
    (hf : Ev (Faces R w w))
    (hw : ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB (order k) w x 1) :
    Ev (∃ v, Development k R w w v ∧ (Radial w → Radial v)) := by
  have he (x : ℋ Shell) (hx : Ev (x ∈ tube R.region)) :
      OB ((cost k : ℕ∞) + 1) (defect w) x 1 :=
    ob_defect (h.region_dom x hx) ((hw x hx).lower ((add_assoc ..).le.trans (cost_room k)))
  have ha : Ev (∀ p ∈ tube C.box, C.lift R w p = C.rhsScale (defect w (C.go R p))) := by
    evt [h.good, hf] with g hf
    intro p hp
    have hx := (g.mem p).mpr hp
    dsimp only [lift]
    rw [Prod.fst_sub, Prod.snd_sub,
      defect_fst (hf.onIn _ (toIn_face hx)).pde, defect_snd (hf.onOut _ (toOut_face hx)).pde,
      sub_zero, sub_zero]
    rfl
  obtain ⟨v, hv, _⟩ := h.solve hf hk (show _ ≤ cost k from le_rfl) hδ
    (fun x hx => (hw x hx).lower (cost_room' k)) (lift_bound h he) ha
    (o := fun _ => 0) (i := fun _ => 0)
    (fun _ _ => Gauge.Sym.zero) (fun _ _ => Gauge.Sym.zero)
    (Ev.all (by simp)) (Ev.all (by simp))
  exact hv.mono fun h => ⟨_, h⟩

end

/-! ### Applying to shrinking rectangles -/

def shrink : ℋ ℝ := 1 / (Cur.n + 1 : ℝ)

lemma shrink_mem [Cur] : shrink ∈ Ioc 0 1 := by
  unfold shrink
  exact ⟨by positivity, div_le_self zero_le_one (by simp)⟩

lemma shrink_small : Char.Small shrink := by
  have hc : Cv shrink 0 := tendsto_one_div_add_atTop_nhds_zero_nat.comp follows_n
  exact ⟨Ev.all shrink_mem.1, fun _ ha => hc.ev (gt_mem_nhds ha)⟩

/-- Interpolate the two faces, with radial extension in quaternion. -/
lemma interpolate {R : Rect} {vo vi : DN.Field} (hf : Faces R vo vi)
    {k : ℕ∞} (ho : COn k vo (tube R.onOut)) (hi : COn k vi (tube R.onIn)) :
    ∃ w : DN.Field, Radial w ∧ COn k w (tube R.region) ∧
      EqOn w vo (tube R.onOut) ∧ EqOn w vi (tube R.onIn) := by
  let f : DN.Field := fun x => vo (toOut R x) + vi (toIn R x) - vi (toIn R (toOut R x))
  refine ⟨radial f, radial_radial f, COn.radial ?_, ?_, ?_⟩
  · intro x hx
    exact (((ho _ (toOut_face hx)).chain contDiff_toOut.contDiffAt).add
      ((hi _ (toIn_face hx)).chain contDiff_toIn.contDiffAt)).sub
      ((hi _ (corner_in (toIn_corner (toOut_face hx)))).chain
        (f := toIn R ∘ toOut R)
        (contDiff_toIn.comp contDiff_toOut).contDiffAt)
  · intro x hx
    rw [radial_eq hx.2]
    simp [f, toOut_eq hx]
  · intro x hx
    rw [radial_eq hx.2]
    have he : toIn R (toOut R x) = toOut R x := toIn_eq (corner_in (toOut_corner hx))
    simp [f, hf.agree (toOut_corner hx), he, toIn_eq hx]

namespace Thin

variable (R : Rect)

def strip : ℋ Rect := {R with y₁ := R.y₀ + (R.y₁-R.y₀)*shrink^2}

def frame : ℋ Chart := {standard R with s := shrink}

lemma mem [Cur] : (strip R).y₁ ∈ uIcc R.y₀ R.y₁ := by
  change R.y₀ + (R.y₁-R.y₀)*shrink^2 ∈ _
  rw [← segment_eq_uIcc]
  exact ⟨1-shrink^2, shrink^2, by price [shrink_mem], sq_nonneg _, sub_add_cancel .., by
    simp only [smul_eq_mul]; ring⟩

lemma sub [Cur] : (strip R).region ⊆ R.region :=
  fun _ hx => ⟨hx.1, uIcc_subset_uIcc left_mem_uIcc (mem R) hx.2⟩

lemma out [Cur] : tube (strip R).onOut ⊆ tube R.onOut :=
  fun _ hx => ⟨⟨sub R hx.1.1, hx.1.2⟩, hx.2⟩

lemma inc [Cur] : tube (strip R).onIn ⊆ tube R.onIn :=
  fun _ hx => ⟨⟨sub R hx.1.1, hx.1.2⟩, hx.2⟩

lemma faces [Cur] {vo vi : DN.Field} (hf : Faces R vo vi) :
    Faces (strip R) vo vi :=
  ⟨fun x hx => hf.out_smooth x (out R hx), fun x hx => hf.in_smooth x (inc R hx),
    fun x hx => hf.onOut x (out R hx), fun x hx => hf.onIn x (inc R hx),
    hf.agree, hf.corner⟩

lemma good [Cur] (h : R.Ok) : (frame R).Good (strip R) := by
  have g := standard_good h
  refine ⟨g.e, g.r, shrink_mem, g.pEnd, g.qEnd, g.u, ?_⟩
  have hy : R.y₁-R.y₀ = (standard R).dyScale * (standard R).qEnd :=
    sub_eq_iff_eq_add'.mpr g.y.symm
  change R.y₀ + -((standard R).e * shrink * shrink) * (standard R).qEnd =
    R.y₀ + (R.y₁-R.y₀)*shrink^2
  rw [hy]
  unfold dyScale
  rw [show (standard R).s = 1 from rfl]
  ring

end Thin

end Rescale.Chart

-- end internal

/-! ## Results -/

namespace DN

/-- Uniqueness given incoming components on initial faces. -/
public theorem unique {R : Rect} (hR : R.Ok)
    {v w : Field}
    (hv : COn 1 v (tube R.region)) (hw : COn 1 w (tube R.region))
    (hv' : ∀ x ∈ tube R.region, Sat v x)
    (hw' : ∀ x ∈ tube R.region, Sat w x)
    (ho : ∀ x ∈ tube R.onOut, (v x).1 = (w x).1)
    (hi : ∀ x ∈ tube R.onIn, (v x).2 = (w x).2) :
    Set.EqOn v w (tube R.region) := /-impl-/
  Char.unique hR Rescale.coeff_C1 Rescale.coeff_pos hv hw
    (fun x hx => Or.inr ⟨(hv' x hx).1, (hw' x hx).1⟩)
    (fun x hx => Or.inr ⟨(hv' x hx).2, (hw' x hx).2⟩) ho hi

/-- Stability on bounded rectangles. The incoming components of the
new face data need only admit small extensions relative to a bounded
reference solution; no smallness requirement on the remaining
components given on the faces. -/
public theorem exists_on_compare {R : ℋ Rect} (hR : Ev (R.Ok))
    {M : ℝ} (hb : Ev (∀ z ∈ R.region, ‖z‖ ≤ M))
    {vo vi : ℋ Field} (hf : Ev (Faces R vo vi))
    {δ : ℋ ℝ} (hδ : Char.Small δ)
    {k : ℕ} (hk : 3 ≤ k)
    {w : ℋ Field}
    (hw : Ev (∀ x ∈ tube R.region, Sat w x))
    (hw' : ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB (Char.order k) w x 1)
    {a : ℋ (Shell → A)} {b : ℋ (Shell → B)}
    (ha : Ev (∀ x ∈ tube R.onOut, (vo x).1 - (w x).1 = a x))
    (hb' : Ev (∀ x ∈ tube R.onIn, (vi x).2 - (w x).2 = b x))
    (hoa : ∀ x : ℋ Shell, Ev (x ∈ tube R.onOut) → OB (Char.order k) a x δ)
    (hib : ∀ x : ℋ Shell, Ev (x ∈ tube R.onIn) → OB (Char.order k) b x δ) :
    ∃ v : ℋ Field,
      (Ev (Development k R vo vi v ∧ (Radial w → Radial v))) ∧
      ∀ x : ℋ Shell, Ev (x ∈ tube R.region) → OB k (v - w) x δ := /-impl-/ by
  have hc : (cost k : ℕ∞) ≤ order k := le_self_add.trans (cost_room k)
  obtain ⟨v, hv, hbnd⟩ := (standard_frame hR hb).solve hf hk
    (show _ ≤ cost k from le_rfl) hδ
    (fun x hx => (hw' x hx).lower (cost_room' k))
    (a := fun _ => 0) (fun _ _ => Gauge.Sym.zero) (by
      evt [hw, hR]
      intro p hp
      have he := hw _ (((standard_good hR).mem p).mpr hp)
      simp only [rhsScale, defect_fst he.1, defect_snd he.2, smul_zero]
      rfl)
    (fun x hx => (hoa x hx).lower hc) (fun x hx => (hib x hx).lower hc)
    (ha.mono fun h x hx => (h x hx).trans (one_smul ℝ _).symm)
    (hb'.mono fun h x hx => (h x hx).trans (one_smul ℝ _).symm)
  exact ⟨v, hv, hbnd (Ev.all ⟨rfl, rfl⟩)⟩

/-- Existence on rectangles long in u. -/
public theorem exists_on_short_y {R : Rect} (hR : R.Ok)
    {vo vi : Field} (hf : Faces R vo vi)
    {k : ℕ} (hk : 3 ≤ k)
    (ho : COn (Char.order k) vo (tube R.onOut))
    (hi : COn (Char.order k) vi (tube R.onIn)) :
    ∃ y ∈ Set.uIcc R.y₀ R.y₁, ∃ v : Field, Radial v ∧
      Rect.Ok {R with y₁ := y} ∧ Development k {R with y₁ := y} vo vi v := /-impl-/ by
  obtain ⟨w, wr, hw, hwo, hwi⟩ := interpolate hf ho hi
  have hf' := Rescale.faces_same hR hf (hw.lower (high k)) hwo hwi
  have frame : Frame (Thin.frame R) (Thin.strip R) :=
    ⟨Ev.all (Thin.good R hR), Gauge.Dom.const _, Gauge.Dom.const _,
      Gauge.Dom.const _, Gauge.Dom.const _⟩
  have hs : Char.Small (1 * shrink) := by simpa using shrink_small
  have hc := isCompact_tube (s := R.region) (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨_, v, hv, vr⟩ := (frame.thin hk hs (Ev.all (Thin.faces R hf'))
    (fun x hx => ob_compact hc (hx.mono fun h => ⟨Thin.sub R h.1, h.2⟩) hw)).exists
  exact ⟨(Thin.strip R).y₁, Thin.mem R, v, vr wr, (Thin.good R hR).ok, hv.toSol,
    hv.onOut.trans (hwo.mono (Thin.out R)), hv.onIn.trans (hwi.mono (Thin.inc R))⟩

/-- A short collar across a given u value, using a family of
outgoing faces, as in [V, Q4.1]. -/
public theorem exists_on_short_u (u : ℝ) {r c d : ℝ} (hr : 0 < r) (hcd : c < d)
    {s} (hs : s = Set.Icc (u-r) (u+r) ×ˢ Set.Icc c d)
    {k : ℕ} (hk : 3 ≤ k) {w : Field}
    (hw : COn (Char.order k) w (tube s))
    (ho : ∀ x ∈ tube s, OutAt w x)
    (hi : ∀ x ∈ tube s, x.1.2 = d → Perfect w x) :
    ∃ a ∈ Set.Ioc 0 r, ∃ v, Development k ⟨u-a, u+a, d, c⟩ w w v := /-impl-/ by
  let a : ℋ ℝ := r * shrink^2
  have ha [Cur] : a ∈ Ioc 0 r :=
    ⟨mul_pos hr (sq_pos_of_pos shrink_mem.1),
      mul_le_of_le_one_right hr.le (by price only [shrink_mem])⟩
  let R : ℋ Rect := ⟨u-a, u+a, d, c⟩
  let C : ℋ Rescale.Chart := ⟨1, shrink, 1, 2*r, d-c⟩
  have hrange [Cur] : u-a < u+a := by price only [ha]
  have hsub [Cur] : tube R.region ⊆ tube s := by
    rw [hs]
    rintro x ⟨⟨hu, hy⟩, hx⟩
    change _ ∈ uIcc (u-a) (u+a) at hu
    change _ ∈ uIcc d c at hy
    rw [uIcc_of_le hrange.le] at hu
    rw [uIcc_of_ge hcd.le] at hy
    refine ⟨⟨⟨?_, ?_⟩, hy⟩, hx⟩ <;> price only [ha, hu]
  have g [Cur] : C.Good R := by
    refine ⟨abs_one, shrink_mem, ⟨zero_lt_one, le_rfl⟩, mul_pos (by norm_num) hr,
      sub_pos.mpr hcd, ?_, ?_⟩
    · dsimp only [duScale, R, C, a]; ring
    · dsimp only [dyScale, R, C]; ring
  have frame : Frame C R := by
    refine ⟨Ev.all g, ?_, Gauge.Dom.const d, Gauge.Dom.const _, Gauge.Dom.const _⟩
    change u - r * shrink^2 ≪₀ 1
    dominance only [small_dom shrink_small]
  have hf [Cur] : Faces R w w := by
    have sm := hw.lower (high k)
    have hp (x) (hx : x ∈ tube R.onIn) := hi x (hsub (in_region hx)) hx.1.2
    exact ⟨fun x hx => sm x (hsub (out_region hx)), fun x hx => sm x (hsub (in_region hx)),
      fun x hx => ho x (hsub (out_region hx)), fun x hx => (hp x hx).inc,
      fun _ _ => rfl, fun x hx => (hp x (corner_in hx)).corner⟩
  have hd : Char.Small (shrink * 1) := by simpa using shrink_small
  have hc : IsCompact (tube s) := by
    rw [hs]
    exact isCompact_tube (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨_, v, hv, _⟩ := (frame.thin hk hd (Ev.all hf)
    (fun x hx => ob_compact hc (hx.mono fun h => hsub h) hw)).exists
  exact ⟨a, ha, v, hv⟩

end DN

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
