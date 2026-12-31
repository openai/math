module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale

-- internal

/-!
# Local transport

* Wind field: Hamilton equations in coordinates (with time component
  adjoined). `wind_eq`: read wind as a smooth function `gust` of momentum
  and first-order metric data. `dtr_eq`: gust formula for the variation
  of transport in the metric.
* Scaling and homogeneity (even without regularity), linearity.
* Transport output converges locally in jets given input convergence
  with one extra derivative. Also for its variation.

The limit hypotheses require only that the *limit* be temporal, so we
can't automatically extend this to the sequence (symmetry issue). For
the continuity proof we use open regularity conditions `GustReady` on
which formulas still hold.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Filter Topology -- internal

section Formulae
open Extensions

variable {g h : Met} {x : X 4} {b : Br}

-- begin internal

variable {m : Mat 4} {p : X 3}

private def nullHam (z : Mat 4 × X 3) := Ray.ham z.1 0 z.2

private theorem smoothHam (hm : Temporal m) (hp : p ≠ 0) :
    CAt ⊤ nullHam (m, p) :=
  (Ray.ham_reg hm ((Ray.radicand_zero_pos hm).mpr hp)).comp
    (f := fun z : Mat 4 × X 3 => (z.1, (0 : ℝ), z.2)) (m, p) (by fun_prop)

-- end internal

theorem gust_reg (j : Mat 4 × Arr3 4) (hj : Temporal j.1) {p : X 3} (hp : p ≠ 0) :
    CAt ⊤ (Function.uncurry gust) (j, p) := /-impl-/ by
  let fd := fun w : Mat 4 × X 3 => fderiv ℝ (fun m => Ray.ham m 0 w.2) w.1
  let fd' := fun w : Mat 4 × X 3 => fderiv ℝ (Ray.ham w.1 0) w.2
  have hd : CAt ⊤ fd (j.1, p) := (smoothHam hj hp).fderiv_fst le_top
  have hd' : CAt ⊤ fd' (j.1, p) := (smoothHam hj hp).fderiv_snd le_top
  change CAt ⊤ (fun z : (Mat 4 × Arr3 4) × X 3 =>
    (X.cons 1 (fun i => fd' (z.1.1, z.2) (axis (X 3) i)),
     fun (i : Fin 3) => -fd (z.1.1, z.2) (z.1.2 i.succ))) _
  est

-- begin internal

private def Ham (g : Met) (z : RayPt) := Ray.ham (g z.1) 0 z.2

private theorem regHam {n : ℕ∞} (hg : CAt n g x)
    (hk : CAt n nullHam (g x, p)) :
    CAt n (Ham g) (x, p) :=
  hk.comp (f := fun z => (g z.1, z.2)) (x, p) (by change CAt n _ _; est)

private theorem windHam (d : CAt 1 (Ham g) (x, p)) :
    wind g x p =
      (X.cons 1 (fun i => pd (.inr i) (Ham g) (x, p)),
        fun i => -pd (.inl i.succ) (Ham g) (x, p)) := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, x = X.cons t y := ⟨_, _, (X.cons_tail x).symm⟩
  have dh : CAt 1 (Ray.H g 0 t) (y, p) :=
    d.comp (f := fun z => (X.cons t z.1, z.2)) (y, p) (by change CAt 1 _ _; est)
  unfold wind Ray.rhs Ray.hamil
  rw [X.cons_zero, X.tail_cons]
  simp only [pd_inr _ d.diff1, pd_inr _ dh.diff1, pd_inl _ d.diff1, pd_inl _ dh.diff1]
  exact Prod.ext rfl (funext fun i => congrArg Neg.neg (pd_slice i d.left.diff1))

private theorem wind_gust (hg : CAt 1 g x)
    (hk : CAt 1 nullHam (g x, p)) :
    wind g x p = gust (air g x) p := by
  have d := regHam hg hk
  rw [windHam d]
  have cx := hk.left
  simp only [pd_inr _ d.diff1, pd_inl _ d.diff1]
  exact Prod.ext rfl (funext fun i => congrArg Neg.neg (pd_chain i.succ cx.diff1 hg.diff1))

-- end internal

theorem wind_eq (hg : TemporalAt 1 g x) {p : X 3} (hp : p ≠ 0) :
    wind g x p = gust (air g x) p := /-impl-/
  wind_gust hg.smooth ((smoothHam hg.temporal hp).lower le_top)

-- begin internal
-- Remove the radial weight on the gas brightness.

private def dark (b : Br) (z : RayPt) := (len z.1)⁻¹ ^ 2 * b z.1 z.2

private theorem shade_reg {n : ℕ∞} (hx : x ≠ 0) :
    CAt n (fun z : RayPt => (len z.1)⁻¹ ^ 2) (x, p) := by
  est
  exact len_ne_zero.mpr hx

-- Conditions to compute using gust. No metric symmetry required.

private structure GustReady (g h : Met) (x : X 4) (p : X 3) : Prop where
  pne : p ≠ 0
  g1 : CAt 1 g x
  h1 : CAt 1 h x
  hamilton : CAt 1 nullHam (g x, p)
  model : CAt 1 (uncurry gust) (air g x, p)

private theorem gustReady (t : Temporal (g x)) (hp : p ≠ 0)
    (hg : CAt 1 g x) (hh : CAt 1 h x) :
    GustReady g h x p :=
  ⟨hp, hg, hh, (smoothHam t hp).lower le_top, (gust_reg _ t hp).lower le_top⟩

private theorem GustReady.line (r : GustReady g h x p) :
    (fun z : ℝ × X 3 => tr (g + z.1 • h) b x z.2) =ᶠ[𝓝 (0, p)]
      fun z => len x ^ 3 * fderiv ℝ (dark b) (x, z.2)
        (gust (air g x + z.1 • air h x) z.2) := by
  have c : Tendsto (fun z : ℝ × X 3 => (g x + z.1 • h x, z.2)) (𝓝 (0, p)) (𝓝 (g x, p)) := by
    simpa using (show ContinuousAt (fun z => (g x + z.1 • h x, z.2)) ((0 : ℝ), p)
      by fun_prop).tendsto
  filter_upwards [c.eventually (r.hamilton.ev (by simp)), continuousAt_snd.eventually_ne r.pne]
    with z hz hp
  have g1 : CAt 1 (g + z.1 • h) x := r.g1.add (contDiffAt_const.smul r.h1)
  rw [tr, ite_eq_right hp, wind_gust g1 hz, air_line _ r.g1 r.h1]; rfl

private theorem GustReady.dtr_eq (r : GustReady g h x p) :
    dtr g h b x p = len x ^ 3 * fderiv ℝ (dark b) (x, p)
      (fderiv ℝ (fun j => gust j p) (air g x) (air h x)) := by
  have d := r.model.left.diff1.along_line (air h x)
  have d' := (fderiv ℝ (dark b) (x, p)).hasFDerivAt.comp_hasDerivAt _ d
  rw [dtr, pd_real]
  exact ((d'.const_mul _).congr_of_eventuallyEq
    ((continuousAt_id.prodMk continuousAt_const) (r.line (b := b)))).deriv

-- end internal

theorem dtr_eq (hg : TemporalAt 1 g x) (hh : CAt 1 h x)
    {p : X 3} (hp : p ≠ 0) :
    dtr g h b x p = (len x)^3 * fderiv ℝ
      (fun z : RayPt => (len z.1)⁻¹ ^ 2 * b z.1 z.2) (x, p)
      (fderiv ℝ (fun j => gust j p) (air g x) (air h x)) := /-impl-/ by
  exact (gustReady hg.temporal hp hg.smooth hh).dtr_eq

end Formulae

section Dilation

variable {g h : Met} {b : Br} {t : ℝ}

-- begin internal

variable {a r : ℝ}

private theorem wind_stretch (ha : 0 < a) (hr : 0 < r) (x : X 4) (p : X 3) :
    (wind g (a • x) (r • p)).1 = (wind (Gear.scale a g) x p).1 ∧
    a • (wind g (a • x) (r • p)).2 = r • (wind (Gear.scale a g) x p).2 := by
  let f := Ray.H g 0 ((a • x) 0)
  let f' := Ray.H (Gear.scale a g) 0 (x 0)
  have hf : ∀ᶠ z in 𝓝 (x.tail, p), f (a • z.1, r • z.2) = r • f' z := by
    refine .of_forall fun z => ?_
    simp only [smul_eq_mul, f, f', Ray.H, Ray.event, Pi.zero_apply]
    rw [Pi.smul_apply, smul_eq_mul, X.cons_smul]
    simpa only [mul_zero] using! Ray.ham_dil (Gear.scale a g (X.cons (x 0) z.1)) 0 hr.le z.2
  have eq := fderiv_rescale_prod ha.ne' hr.ne' hf
  simp only [wind, Ray.rhs, Ray.hamil, pd, X.tail_smul]
  constructor
  · apply congrArg (X.cons 1)
    funext i
    apply mul_left_cancel₀ hr.ne'
    rw [← smul_eq_mul, ← map_smul]
    simpa only [axis_inr, smul_zero, Prod.smul_mk] using! eq (axis _ (.inr i))
  · funext i
    simp only [Pi.smul_apply, smul_neg, neg_inj]
    rw [← map_smul]
    simpa only [axis_inl, smul_zero, Prod.smul_mk] using! eq (axis _ (.inl i))

private theorem tr_stretch (ha : 0 < a) (hr : 0 < r) {c : ℝ} {b' : Br}
    (hb : ∀ x p, b (a • x) (r • p) = c * b' x p)
    (x : X 4) (p : X 3) :
    tr g b (a • x) (r • p) = c * tr (Gear.scale a g) b' x p := by
  by_cases hp : p = 0
  · simp [tr, hp]
  have h : ∀ᶠ z in 𝓝 (x, p), dark b (a • z.1, r • z.2) = (a⁻¹ ^ 2 * c) • dark b' z := by
    refine .of_forall fun z => ?_
    simp only [smul_eq_mul, dark, len_smul, abs_of_pos ha, mul_inv, hb]
    ring
  have W := wind_stretch (g := g) ha hr x p
  have e := fderiv_rescale_prod ha.ne' hr.ne' h (wind (Gear.scale a g) x p)
  rw [← W.1, ← W.2, ← Prod.smul_mk, Prod.mk.eta, map_smul, smul_eq_mul, smul_eq_mul] at e
  rw [tr, ite_eq_right (smul_ne_zero hr.ne' hp), tr, ite_eq_right hp, len_smul, abs_of_pos ha]
  field_simp at e
  unfold dark at e
  linear_combination (len x)^3 * e

-- end internal

theorem tr_scale (ht : 0 < t) :
    tr (Gear.scale t g) (Gear.scale t b) = Gear.scale t (tr g b) := /-impl-/ by
  funext x p
  simpa only [one_smul, one_mul] using! (tr_stretch (b' := Gear.scale t b)
    (g := g) (b := b) (c := 1) ht one_pos (fun x p => by rw [one_smul, one_mul]; rfl) x p).symm

theorem dtr_scale (ht : 0 < t) :
    dtr (Gear.scale t g) (Gear.scale t h) (Gear.scale t b) = Gear.scale t (dtr g h b) := /-impl-/ by
  funext x p
  change pd () (fun s : ℝ => tr (Gear.scale t (g + s • h)) _ x p) 0 =
    pd () (fun s : ℝ => tr (g + s • h) b (t • x) p) 0
  simp only [tr_scale ht]
  rfl

-- begin internal

private theorem trZero {x : X 4} {p : X 3} (e : x = 0 ∨ p = 0) : tr g b x p = 0 := by
  rcases e with rfl | rfl <;> simp [tr]

private theorem dtrZero {x : X 4} {p : X 3} (e : x = 0 ∨ p = 0) : dtr g h b x p = 0 := by
  simp [dtr, trZero e]

-- end internal

theorem RepGas.tr {w : ℕ} (hb : RepGas w b) : RepGas w (tr g b) := /-impl-/ by
  refine ⟨fun _ => trZero (.inl rfl), fun _ => trZero (.inr rfl), fun x p t ht => ?_⟩
  simpa only [one_smul, Gear.scale_one] using tr_stretch (b' := b) (g := g) (b := b) (c := t⁻¹^w)
    one_pos ht (fun x p => by rw [one_smul]; exact hb.hom x p _ ht) x p

theorem RepGas.dtr {w : ℕ} (hb : RepGas w b) : RepGas w (dtr g h b) := /-impl-/ by
  refine ⟨fun _ => dtrZero (.inl rfl), fun _ => dtrZero (.inr rfl), fun x p t ht => ?_⟩
  simp only [Red.dtr, hb.tr.hom x p t ht]
  exact congrFun (pd_const_real_smul ..) _

end Dilation

section Linearity

variable {g h k : Met} {b c : Br} {x : X 4} {p : X 3}

theorem tr_lin (s t : ℝ)
    (hb : x ≠ 0 → p ≠ 0 → DifferentiableAt ℝ (Function.uncurry b) (x, p))
    (hc : x ≠ 0 → p ≠ 0 → DifferentiableAt ℝ (Function.uncurry c) (x, p)) :
    tr g (s • b + t • c) x p = s * tr g b x p + t * tr g c x p := /-impl-/ by
  by_cases e : x = 0 ∨ p = 0
  · simp only [trZero e, mul_zero, add_zero]
  push Not at e
  have r := shade_reg (n := 1) (p := p) e.1
  have db : DifferentiableAt ℝ (dark b) (x, p) := r.diff1.mul (hb e.1 e.2)
  have dc : DifferentiableAt ℝ (dark c) (x, p) := r.diff1.mul (hc e.1 e.2)
  have E : dark (s • b + t • c) = s • dark b + t • dark c := by
    funext z
    simp only [dark, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have T (b : Br) : tr g b x p = (len x)^3 * fderiv ℝ (dark b) (x, p) (wind g x p) :=
    ite_eq_right e.2
  rw [T, T, T, E, fderiv_add (db.const_smul s) (dc.const_smul t), fderiv_const_smul_field,
    fderiv_const_smul_field]
  simp only [add_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

theorem dtr_lin (s t : ℝ)
    (hg : x ≠ 0 → TemporalAt 1 g x)
    (hh : x ≠ 0 → CAt 1 h x) (hk : x ≠ 0 → CAt 1 k x) :
    dtr g (s • h + t • k) b x p = s * dtr g h b x p + t * dtr g k b x p := /-impl-/ by
  by_cases e : x = 0 ∨ p = 0
  · simp only [dtrZero e, mul_zero, add_zero]
  push Not at e
  have H := lin_reg s t hh hk e.1
  specialize hg e.1
  specialize hh e.1
  specialize hk e.1
  rw [dtr_eq hg H e.2, dtr_eq hg hh e.2, dtr_eq hg hk e.2, air_lin _ _ hh hk]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

end Linearity

section Limits

variable {n : ℕ∞} {g h : ℋ Met} {g₀ h₀ : Met} {b : ℋ Br} {b₀ : Br}

-- begin internal

private theorem GustReady.eventually {g h : Met} {x : X 4} {p : X 3} (r : GustReady g h x p) :
    ∀ᶠ z in 𝓝 (x, p), GustReady g h z.1 z.2 := by
  have a : CAt 0 (air g) x := (cv_air (n := 0) (CvJet.fixed r.g1 cv_const)).reg
  have c : ContinuousAt (fun z : RayPt => (air g z.1, z.2)) (x, p) :=
    (a.continuousAt.comp (x := (x, p)) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [
    continuousAt_snd.eventually_ne r.pne,
    continuousAt_fst.eventually (r.g1.ev (by decide)),
    continuousAt_fst.eventually (r.h1.ev (by decide)),
    (c.fst.fst.prodMk c.snd).eventually (r.hamilton.ev (by decide)),
    c.eventually (r.model.ev (by decide))] using fun _ => GustReady.mk

-- Local convergence, given CvJet on each input at the appropriate argument.

private theorem forecast {z : ℋ RayPt} {y : RayPt} (cz : Cv z y)
    (hg : CvJet (n+1) g z.1 g₀ y.1) (t : Temporal (g₀ y.1)) (hp : y.2 ≠ 0)
    (hh : CvJet (n+1) h z.1 h₀ y.1) :
    Ev (∀ᶠ q in 𝓝 z, GustReady g h q.1 q.2) ∧ (∀ᶠ q in 𝓝 y, GustReady g₀ h₀ q.1 q.2) := by
  have le : 1 ≤ n+1 := by simp
  have r := gustReady t hp (hg.reg.lower le) (hh.reg.lower le)
  refine ⟨?_, r.eventually⟩
  evt [cz.snd_nhds.eventually_ne hp, hg.uc 1 le, hh.uc 1 le,
    (hg.val.prodMk_nhds cz.snd_nhds).eventually (r.hamilton.ev (by decide)),
    ((cv_air hg).val.prodMk_nhds cz.snd_nhds).eventually (r.model.ev (by decide))]
    with pne g' h' k d
  exact GustReady.eventually ⟨pne, g', h', k, d⟩

private theorem cvWind {z : ℋ RayPt} {y : RayPt} (cz : Cv z y)
    (hg : CvJet (n+1) g z.1 g₀ y.1) (t : Temporal (g₀ y.1)) (hp : y.2 ≠ 0) :
    CvJet n (uncurry (wind g)) z (uncurry (wind g₀)) y := by
  obtain ⟨s, r⟩ := forecast cz hg t hp hg
  have i := CvJet.id (k := n) cz
  exact ((((cv_air hg).comp i.fst).prodMk i.snd).smooth ((gust_reg _ t hp).lower le_top)).congr
    (s.mono fun e => e.mono fun _ h => wind_gust h.g1 h.hamilton)
    (r.mono fun _ h => wind_gust h.g1 h.hamilton)

private theorem cvDark {z : ℋ RayPt} {y : RayPt} (cz : Cv z y) (hx : y.1 ≠ 0)
    (hb : CvJet n (uncurry b) z (uncurry b₀) y) :
    CvJet n (dark b) z (dark b₀) y :=
  (CvJet.fixed (shade_reg hx) cz).mul hb

private theorem glow_reg (n : ℕ∞) {y : RayPt} (hx : y.1 ≠ 0) :
    CAt n (fun z : RayPt => len z.1 ^ 3) y := by est

-- end internal

theorem Thaws.tr (hb : Thaws (n+1) b b₀)
    (hg : Frost (n+1) g g₀) (ht : Temp g₀) :
    Thaws n (tr g b) (tr g₀ b₀) := /-impl-/ by
  intro x p hx hp _ _ cx cp
  have cz := cx.prodMk_nhds cp
  have w := cvWind cz (hg x hx _ cx) (ht x hx) hp
  have d := (cvDark cz hx (hb _ _ hx hp _ _ cx cp)).fderivJet (l := n) le_rfl
  exact ((CvJet.fixed (glow_reg n hx) cz).mul (d.eval w)).congr
    ((cp.eventually_ne hp).mono fun _ h => (continuousAt_snd.eventually_ne h).mono
      fun _ h => ite_eq_right h)
    ((continuousAt_snd.eventually_ne hp).mono fun _ h => ite_eq_right h)

theorem Thaws.dtr (hb : Thaws (n+1) b b₀)
    (hg : Frost (n+1) g g₀) (ht : Temp g₀)
    (hh : Frost (n+1) h h₀) :
    Thaws n (dtr g h b) (dtr g₀ h₀ b₀) := /-impl-/ by
  intro x p hx hp _ _ cx cp
  have cz := cx.prodMk_nhds cp
  have d := (cvDark cz hx (hb _ _ hx hp _ _ cx cp)).fderivJet (l := n) le_rfl
  have g' := hg _ hx _ cx
  have h' := hh _ hx _ cx
  have i := CvJet.id (k := n) cz
  have j := ((cv_air g').comp i.fst).prodMk i.snd
  have v := (j.smooth ((gust_reg _ (ht _ hx) hp).fderiv_fst le_top)).eval
    ((cv_air h').comp i.fst)
  obtain ⟨s, r⟩ := forecast cz g' (ht _ hx) hp h'
  exact ((CvJet.fixed (glow_reg n hx) cz).mul (d.eval v)).congr
    (s.mono fun e => e.mono fun _ h => h.dtr_eq)
    (r.mono fun _ h => h.dtr_eq)

end Limits

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
