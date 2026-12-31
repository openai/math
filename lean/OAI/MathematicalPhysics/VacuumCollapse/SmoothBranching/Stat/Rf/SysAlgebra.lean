module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Algebra of macro fields and homogeneous symbols

The consequences of macroscopic smoothness and symbolic regularity
for the Rf system. This file also contains the Taylor expansion of
the coefficients with sharp macro bounds to standard orders, the
algebraic Taylor identity with remainder, and reality.

* `Macro`, `MacroParam`: algebra and regularity of macroscopic fields.
* `HomGood`: homogeneous symbols; algebra and testing at scaled
  frequencies (including `scaled`, `test`, `zoom`); time derivative;
  properties of the cutoff including `cut_sym`. `Good` provides
  homogeneous symbol bounds for all derived symbols (e.g. `Good.G`).
* Hadamard secants (version for macro fields, and in matrix form
  for the coefficients). `Good` gives bounds for all Taylor coefficients.
* `Good.taylor`: expansion, with an explicit four-input remainder.
* `Good.flip_*`: conjugation equivariance on total arrays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Grow

open Micro Ultra Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F H : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

section

variable {b : Budget} {A : Hy ℝ}

/-- A helper for substitution in smooth parameters: derivative bounds
without any bound on the value. -/
def ShiftJet (b : Budget) (f : Hy (E → F)) (x : Hy E) : Prop :=
  AllJetAt b 1 (fun y => f y - f x) x

namespace ShiftJet

variable {x : Hy E} {f g : Hy (E → F)}

theorem of_jet (h : AllJetAt b 1 f x) : ShiftJet b f x :=
  h.sub (.const h.val)

theorem post (hf : ShiftJet b f x) {g : Hy (F → H)}
    (hg : AllJetAt b A g (f x)) :
    AllJetAt b A (fun y => g (f y)) x :=
  hg.comp_centered hf

theorem comp {g : Hy (F → H)} (hg : ShiftJet b g (f x)) (hf : ShiftJet b f x) :
    ShiftJet b (fun y => g (f y)) x :=
  hf.post hg

theorem id : ShiftJet b (fun y => y) x := by
  simpa only [ShiftJet, sub_eq_neg_add] using
    AllJetAt.comp_add_left (-x) (x := x) (b := b) (.id (by
      simp only [neg_add_cancel, norm_zero]
      exact .const _))

theorem const {c : Hy F} : ShiftJet b (fun _ => c) x := by
  simp only [ShiftJet, sub_self]
  exact .zero

theorem add (hf : ShiftJet b f x) (hg : ShiftJet b g x) :
    ShiftJet b (fun y => f y + g y) x := by
  unfold ShiftJet at *
  exact (hf.add hg).congr (.of_forall (.of_forall fun y => add_sub_add_comm ..))

theorem csmul (hf : ShiftJet b f x) {c : Hy ℝ} (hc : c ≲[b] 1) :
    ShiftJet b (fun y => c • f y) x := by
  unfold ShiftJet at *
  simpa only [smul_sub, mul_one] using hf.const_smul hc

theorem prodMk {g : Hy (E → H)} (hf : ShiftJet b f x) (hg : ShiftJet b g x) :
    ShiftJet b (fun y => (f y, g y)) x :=
  AllJetAt.prodMk hf hg

theorem fst {f : Hy (E → F × H)} (hf : ShiftJet b f x) :
    ShiftJet b (fun y => (f y).1) x :=
  AllJetAt.fst hf

theorem snd {f : Hy (E → F × H)} (hf : ShiftJet b f x) :
    ShiftJet b (fun y => (f y).2) x :=
  AllJetAt.snd hf

end ShiftJet

theorem postShift (f : Hy (E → F)) {x : Hy E} {g : Hy (F → H)}
    (hf : ShiftJet b f x) (hg : AllJetAt b A g (f x)) :
    AllJetAt b A (fun y => g (f y)) x :=
  hf.post hg

private theorem smooth_of_jet {f : Hy (E → F)} (h : ∀ x : Hy E, AllJetAt b A f x)
    (k : ℕ) : Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun x => (h x k).cd

end

/-- Partial time derivative. -/
def dtime {Y : Type} (f : ℝ → Y → E) : ℝ → Y → E :=
  fun t y => deriv (fun t => f t y) t

theorem hasDerivAt_dtime {f : ℝ → F → E} {t : ℝ} {y : F}
    (h : DifferentiableAt ℝ (fun z : ℝ × F => f z.1 z.2) (t, y)) :
    HasDerivAt (fun t => f t y) (dtime f t y) t :=
  (h.comp t (f := fun t => (t, y))
    (differentiableAt_id.prodMk (differentiableAt_const y))).hasDerivAt

theorem jet_dtime {b : Budget} {A : Hy ℝ} {f : Hy (ℝ → F → E)} {z : Hy (ℝ × F)}
    (h : AllJetAt b A (fun z => f z.1 z.2) z) :
    AllJetAt b A (fun z => dtime f z.1 z.2) z := by
  have := h.fderiv.clm_apply_const (c := (1, 0)) (.const _)
  simp only [one_mul] at this
  refine this.congr ?_
  filter_upwards [(h 1).cd] with _ hc
  filter_upwards [hc.eventually (by simp)] with w hw
  exact ((hw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w.1
    (f := fun t => (t, w.2)) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ w.2))).deriv

/-! ## Macro fields -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Macro

variable {f g : Hy (ℝ → V 3 → E)}

theorem smooth (h : Macro f) (k : ℕ) :
    Ev (ContDiff ℝ k (fun z : ℝ × V 3 => f z.1 z.2)) :=
  smooth_of_jet h.jet k

theorem val (h : Macro f) (t : Hy ℝ) (x : Hy (V 3)) :
    ‖f t x‖ ≲[sharp] 1 :=
  (h.jet (t, x)).val

theorem slice (h : Macro f) (t : Hy ℝ) (x : Hy (V 3)) :
    AllJetAt sharp 1 (f t) x :=
  postShift (fun y => (t, y)) (.prodMk .const .id) (h.jet _)

theorem congr (h : Macro f) (e : Ev (f = g)) : Macro g where
  per := filter_all _i => ¡e ▸ ¡(h.per)
  jet z := (h.jet z).congr (e.mono fun hi => by rw [hi])

theorem const {c : Hy E} (hc : ‖c‖ ≲[sharp] 1) : Macro (fun _ _ => c) where
  per := .of_forall fun _ _ _ => rfl
  jet _ := .const hc

theorem map (h : Macro f) (L : E →L[ℝ] F) : Macro (fun t x => L (f t x)) where
  per := h.per.mono fun hi t x k => congrArg L (hi t x k)
  jet z := (h.jet z).map L

theorem add (h : Macro f) (g' : Macro g) : Macro (fun t x => f t x + g t x) where
  per := filter_all _i => fun t x k => congrArg₂ _ ((¡(h.per)) t x k) ((¡(g'.per)) t x k)
  jet z := (h.jet z).add (g'.jet z)

theorem bilinear (B : E →L[ℝ] F →L[ℝ] H) {g : Hy (ℝ → V 3 → F)}
    (hf : Macro f) (hg : Macro g) : Macro (fun t x => B (f t x) (g t x)) where
  per := filter_all _i => fun t x k => by
    simp only [(¡(hf.per)) t x k, (¡(hg.per)) t x k]
  jet z := by simpa only [mul_one] using (hf.jet z).bilinear B (hg.jet z)

theorem dtime (h : Macro f) : Macro (dtime f) where
  per := by
    filter_upwards [h.per] with _ hi t x k
    simp only [Rf.dtime, hi _ x k]
  jet z := jet_dtime (h.jet z)

theorem deriv (h : Macro f) :
    Ev (∀ t x, HasDerivAt (fun s => f s x) (Rf.dtime f t x) t) :=
  (h.smooth 1).mono fun hi _ _ => hasDerivAt_dtime (hi.differentiable (by simp) _)

theorem param (h : Macro f) : MacroParam (fun t x (_ : P) => f t x) where
  per := h.per.mono fun hi t x k => funext fun _ => hi t x k
  jet _ := postShift Prod.fst (.fst .id) (h.jet _)

end Macro

namespace MacroParam

variable {f g : Hy (ℝ → V 3 → P → E)}

theorem smooth (h : MacroParam f) (k : ℕ) :
    Ev (ContDiff ℝ k (fun z : (ℝ × V 3) × P => f z.1.1 z.1.2 z.2)) :=
  smooth_of_jet h.jet k

theorem slice (h : MacroParam f) (k : ℕ) :
    Ev (∀ t x, ContDiff ℝ k (f t x)) :=
  (h.smooth k).mono fun hi t x => hi.comp
    (f := fun p => ((t, x), p)) (contDiff_const.prodMk contDiff_id)

theorem slice_one (h : MacroParam f) :
    Ev (∀ t x, ContDiff ℝ 1 (f t x)) := by
  simpa only [Nat.cast_one] using h.slice 1

theorem freeze (h : MacroParam f) (p : Hy P) : Macro (fun t x => f t x p) where
  per := h.per.mono fun hi t x k => congrFun (hi t x k) p
  jet _ := postShift (fun z => (z, p)) (.prodMk .id .const) (h.jet _)

theorem val (h : MacroParam f) (t : Hy ℝ) (x : Hy (V 3)) (p : Hy P) :
    ‖f t x p‖ ≲[sharp] 1 :=
  (h.freeze p).val t x

theorem congr (h : MacroParam f) (e : Ev (f = g)) : MacroParam g where
  per := filter_all _i => ¡e ▸ ¡(h.per)
  jet z := (h.jet z).congr (e.mono fun hi => by rw [hi])

theorem map (h : MacroParam f) (L : E →L[ℝ] F) :
    MacroParam (fun t x p => L (f t x p)) where
  per := h.per.mono fun hi t x k => funext fun p => congrArg L (congrFun (hi t x k) p)
  jet z := (h.jet z).map L

theorem add (hf : MacroParam f) (hg : MacroParam g) :
    MacroParam (fun t x p => f t x p + g t x p) where
  per := filter_all _i => fun t x k => by
    simp only [(¡(hf.per)) t x k, (¡(hg.per)) t x k]
  jet z := (hf.jet z).add (hg.jet z)

theorem bilinear (B : E →L[ℝ] F →L[ℝ] H) {g : Hy (ℝ → V 3 → P → F)}
    (hf : MacroParam f) (hg : MacroParam g) :
    MacroParam (fun t x p => B (f t x p) (g t x p)) where
  per := filter_all _i => fun t x k => by
    simp only [(¡(hf.per)) t x k, (¡(hg.per)) t x k]
  jet z := by simpa only [mul_one] using (hf.jet z).bilinear B (hg.jet z)

end MacroParam

/-! ## Homogeneous symbols -/

private theorem eucl3_zero : eucl (0 : V 3) = 0 := by simp [eucl]

private theorem eucl3_pos {ξ : V 3} : 0 < eucl ξ ↔ ξ ≠ 0 :=
  ⟨fun h e => h.ne' (e ▸ eucl3_zero), fun h => (norm_pos_iff.mpr h).trans_le (norm_le_eucl ξ)⟩

private theorem eucl3_unit {ξ : V 3} (h : eucl ξ = 1) : ξ ≠ 0 :=
  eucl3_pos.mp (h.symm ▸ zero_lt_one)

private theorem eucl3_cont : Continuous (eucl (n := 3)) :=
  (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt

variable {m n : ℝ}

namespace HomGood

variable {a a' : Hy (P → PS 3 → E)}

/-- Changing a homogeneous symbol on the zero section has no effect. -/
theorem congr (h : HomGood m a)
    (e : Ev (∀ p x ξ, ξ ≠ 0 → a p (x, ξ) = a' p (x, ξ))) :
    HomGood m a' where
  hom := by
    filter_upwards [h.hom, e] with _ hi ei p x ξ hn r hr
    rw [← ei p x ξ hn, ← ei _ _ _ (smul_ne_zero hr.ne' hn), hi p x ξ hn r hr]
  per := by
    filter_upwards [h.per, e] with _ hi ei p ξ hn
    simpa only [ei p _ ξ hn] using hi p ξ hn
  jet z hz := by
    refine (h.jet z hz).congr ?_
    filter_upwards [e, hz] with _ ei hi
    exact (continuous_snd.snd.continuousAt.eventually_ne (eucl3_unit hi)).mono
      (fun w hw => (ei w.1 w.2.1 w.2.2 hw).symm)

theorem cong_degree (h : HomGood m a) (e : m = n) : HomGood n a := e ▸ h

theorem zero : HomGood m (fun (_ : P) _ => (0 : E)) where
  hom := .of_forall fun _ _ _ _ _ _ => (smul_zero _).symm
  per := .of_forall fun _ _ _ _ _ => rfl
  jet _ _ := .zero

theorem const {c : Hy E} (hc : ‖c‖ ≲[sharp] 1) :
    HomGood 0 (fun (_ : P) _ => c) where
  hom := .of_forall fun _ _ _ _ _ _ => by rw [Real.rpow_zero, one_smul]
  per := .of_forall fun _ _ _ _ _ => rfl
  jet _ _ := .const hc

theorem add (ha : HomGood m a) (ha' : HomGood m a') :
    HomGood m (fun p z => a p z + a' p z) where
  hom := by
    filter_upwards [ha.hom, ha'.hom] with _ h g p x ξ hn r hr
    rw [h _ _ ξ hn r hr, g _ _ ξ hn r hr, smul_add]
  per := filter_all _i => fun p ξ hn x k =>
    congrArg₂ _ ((¡(ha.per)) p ξ hn x k) ((¡(ha'.per)) p ξ hn x k)
  jet z hz := (ha.jet z hz).add (ha'.jet z hz)

theorem map (ha : HomGood m a) (L : E →L[ℝ] F) :
    HomGood m (fun p z => L (a p z)) where
  hom := by
    filter_upwards [ha.hom] with _ h p x ξ hn r hr
    rw [h _ _ ξ hn r hr, map_smul]
  per := filter_all _i => fun p ξ hn x k => congrArg L ((¡(ha.per)) p ξ hn x k)
  jet z hz := (ha.jet z hz).map L

theorem bilinear {b : Hy (P → PS 3 → F)} (L : E →L[ℝ] F →L[ℝ] H)
    (ha : HomGood m a) (hb : HomGood n b) :
    HomGood (m + n) (fun p z => L (a p z) (b p z)) where
  hom := by
    filter_upwards [ha.hom, hb.hom] with _ h g p x ξ hn r hr
    rw [h _ _ ξ hn r hr, g _ _ ξ hn r hr, Real.rpow_add hr, mul_smul, map_smul L,
      smul_apply, map_smul]
  per := filter_all _i => fun p ξ hn x k =>
    congrArg₂ (fun u v => L u v) ((¡(ha.per)) p ξ hn x k) ((¡(hb.per)) p ξ hn x k)
  jet z hz := by simpa only [mul_one] using (ha.jet z hz).bilinear L (hb.jet z hz)

/-- Change the parameters. -/
theorem param (h : HomGood m a) (f : Hy (F → P))
    (hf : ∀ q : Hy F, ShiftJet sharp f q) :
    HomGood m (fun q => a (f q)) where
  hom := h.hom.mono fun hi q => hi (f q)
  per := h.per.mono fun hi q => hi (f q)
  jet z hz := postShift (x := z) (fun z => (f z.1, z.2))
    (.prodMk (g := Prod.snd) ((hf z.1).comp (x := z) (f := Prod.fst) (.fst .id)) (.snd .id))
    (h.jet (f z.1, z.2) hz)

private theorem unit (ξ : V 3) (h : ξ ≠ 0) : eucl ((eucl ξ)⁻¹ • ξ) = 1 := by
  have hp := eucl3_pos.mpr h
  rw [eucl_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

/-- All jets after scaling. This formulation just uses a point with unit
frequency; the scaling factor can be arbitrarily small or large. -/
theorem scaled (h : HomGood m a) (r : Hy ℝ) (hr : Ev (0 < r))
    (z : Hy (P × PS 3)) (hz : Ev (eucl z.2.2 = 1)) :
    AllJetAt sharp (r ^ m) (fun w => a w.1 (w.2.1, r • w.2.2)) z := by
  have := (h.jet z hz).const_smul (.refl (r ^ m))
  simp only [mul_one] at this
  refine this.congr ?_
  filter_upwards [h.hom, hr, hz] with _ hi hr' hz'
  exact (continuous_snd.snd.continuousAt.eventually_ne (eucl3_unit hz')).mono
    fun w hw => hi w.1 w.2.1 w.2.2 hw r hr'

/-- Full smoothness to each standard order. -/
theorem smooth (h : HomGood m a) (k : ℕ) :
    Ev (∀ z : P × PS 3, z.2.2 ≠ 0 → ContDiffAt ℝ k (fun w => a w.1 w.2) z) := by
  rw [ev_forall]
  intro z
  rw [ev_imp]
  intro hn
  let r : Hy ℝ := eucl z.2.2
  have hr : Ev (0 < r) := hn.mono fun h => eucl3_pos.mpr h
  filter_upwards [hr, (h.scaled r hr (z.1, z.2.1, r⁻¹ • z.2.2)
    (hn.mono (unit _)) k).cd] with _ hr' hc
  simpa only [Function.comp_def, smul_inv_smul₀ hr'.ne', Prod.mk.eta] using
    hc.comp z (f := fun w => (w.1, w.2.1, r⁻¹ • w.2.2)) (contDiffAt_fst.prodMk
      (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.const_smul r⁻¹)))

/-- A convenient way of testing the estimates at arbitrary scales
by substitution. Frequency variation should be comparable to the
base frequency; other variations should be bounded.
-/
theorem test (h : HomGood m a) (p : Hy (F → P)) (x ξ : Hy (F → V 3)) {y : Hy F}
    (hn : Ev (ξ y ≠ 0)) (hp : ShiftJet sharp p y) (hx : ShiftJet sharp x y)
    (hξ : ShiftJet sharp (fun w => (eucl (ξ y))⁻¹ • ξ w) y) :
    AllJetAt sharp (eucl (ξ y) ^ m) (fun w => a (p w) (x w, ξ w)) y := by
  let r : Hy ℝ := eucl (ξ y)
  have hr : Ev (0 < r) := hn.mono fun h => eucl3_pos.mpr h
  refine (postShift (fun w => (p w, x w, r⁻¹ • ξ w)) (hp.prodMk (hx.prodMk hξ))
    (h.scaled r hr _ (hn.mono (unit _)))).congr ?_
  exact hr.mono fun hi => .of_forall fun _ => by simp only [smul_inv_smul₀ hi.ne']

theorem zoom (h : HomGood m a) (p : Hy P) (x ξ : Hy (V 3))
    (hn : Ev (ξ ≠ 0)) (r : Hy ℝ) (hr : r ≲[sharp] eucl ξ) :
    AllJetAt sharp (eucl ξ ^ m) (fun w => a w.1 (w.2.1, ξ + r • w.2.2)) (p, x, 0) := by
  have hp : Ev (0 < eucl ξ) := hn.mono fun h => eucl3_pos.mpr h
  have hb : (eucl ξ)⁻¹ * r ≲[sharp] 1 := by ugrow [hp, hr]
  have := h.test (y := (p, x, (0 : V 3))) Prod.fst (fun w => w.2.1) (fun w => ξ + r • w.2.2)
  simp only [smul_zero, add_zero, smul_add, ← mul_smul] at this
  exact this hn (.fst .id) (.fst (.snd .id)) (.add .const (.csmul (.snd (.snd .id)) hb))

theorem val (h : HomGood m a) (p : Hy P) (x ξ : Hy (V 3)) (hn : Ev (ξ ≠ 0)) :
    ‖a p (x, ξ)‖ ≲[sharp] eucl ξ ^ m := by
  simpa only [smul_zero, add_zero] using (h.zoom p x ξ hn _ (.refl _)).val

variable {A : Hy (ℝ → PS 3 → E)}

theorem deriv (h : HomGood m A) :
    Ev (∀ t z, z.2 ≠ 0 → HasDerivAt (fun s => A s z) (dtime A t z) t) :=
  (h.smooth 1).mono fun hi t z hn => hasDerivAt_dtime ((hi (t, z) hn).differentiableAt (by simp))

theorem dtime (h : HomGood m A) : HomGood m (dtime A) where
  hom := by
    filter_upwards [h.hom, h.deriv] with _ hi hd t x ξ hn r hr
    simp only [Rf.dtime, hi _ x ξ hn r hr]
    exact ((hd t (x, ξ) hn).const_smul (r ^ m)).deriv
  per := by
    filter_upwards [h.per] with _ hi t ξ hn x k
    simp only [Rf.dtime, hi _ ξ hn x k]
  jet z hz := jet_dtime (h.jet z hz)

end HomGood

theorem HomGood₂.freeze {a : Hy (ℝ → P → PS 3 → E)}
    (h : HomGood₂ m a) (p : Hy P) : HomGood m (fun t => a t p) :=
  h.param (fun t => (t, p)) fun _ => .prodMk .id .const

theorem HomGood.lift {a : Hy (ℝ → PS 3 → E)} (h : HomGood m a) :
    HomGood₂ m (fun t (_ : P) => a t) :=
  h.param Prod.fst fun _ => .fst .id

theorem MacroParam.hom {a : Hy (ℝ → V 3 → P → E)} (h : MacroParam a) :
    HomGood₂ 0 (fun t p z => a t z.1 p) where
  hom := .of_forall fun _ _ _ _ _ _ => by rw [Real.rpow_zero, one_smul]
  per := h.per.mono fun hi p _ _ x k => congrFun (hi p.1 x k) p.2
  jet z _ := by
    have i := ShiftJet.id (b := sharp) (x := z)
    exact ((i.fst.fst.prodMk i.snd.fst).prodMk i.fst.snd).post (h.jet _)

theorem Macro.hom {a : Hy (ℝ → V 3 → E)} (h : Macro a) :
    HomGood 0 (fun t z => a t z.1) :=
  h.param.hom.freeze (P := ℝ) 0

/-! ## Cutoff at the zero section -/

section

variable {a : PS 3 → E} {z : PS 3}

theorem homCut_apply (a : PS 3 → E) (z : PS 3) :
    homCut a z = (1 - lpLowSym 1 z.2) • a z := rfl

theorem homCut_zero (hz : eucl z.2 ≤ 1) : homCut a z = 0 := by
  rw [homCut_apply, lpLowSym_one_small hz, sub_self, zero_smul]

theorem homCut_eq (hz : 2 ≤ eucl z.2) : homCut a z = a z := by
  rw [homCut_apply, lpLowSym_one_large hz, sub_zero, one_smul]

theorem homCut_origin (hz : z.2 = 0) : homCut a z = 0 :=
  homCut_zero (by rw [hz, eucl3_zero]; exact zero_le_one)

end

namespace HomGood

variable {a : Hy (P → PS 3 → E)}

theorem cut_per (h : HomGood m a) :
    Ev (∀ p ξ, TPer fun x => homCut (a p) (x, ξ)) := by
  filter_upwards [h.per] with _ hi p ξ x k
  beta_reduce
  by_cases hn : ξ = 0
  · rw [homCut_origin, homCut_origin] <;> exact hn
  · simp only [homCut_apply, hi p ξ hn x k]

theorem cut_deriv {a : Hy (ℝ → PS 3 → E)} (h : HomGood m a) :
    Ev (∀ t z, HasDerivAt (fun s => homCut (a s) z) (homCut (Rf.dtime a t) z) t) := by
  filter_upwards [h.deriv] with _ hi t z
  by_cases hn : z.2 = 0
  · simp only [homCut_origin hn]
    exact hasDerivAt_const _ _
  · exact (hi t z hn).const_smul _

theorem cut_smooth (h : HomGood m a) (k : ℕ) :
    Ev (ContDiff ℝ k (fun z : P × PS 3 => homCut (a z.1) z.2)) := by
  filter_upwards [h.smooth k] with _ hi
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hn : z.2.2 = 0
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    have h0 : eucl z.2.2 < 1 := by rw [hn, eucl3_zero]; exact zero_lt_one
    exact (((eucl3_cont.comp continuous_snd.snd).continuousAt (x := z)).eventually
      (ge_mem_nhds h0)).mono fun _ hw => homCut_zero hw
  · have hd : ContDiff ℝ k (lpLowSym (n := 3) 1) :=
      (contDiff_lpLowSym 1).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((contDiffAt_const (c := (1 : ℝ))).sub
      (hd.comp_contDiffAt z contDiffAt_snd.snd)).smul (hi z hn)

/-- Joint jets after cutoff, varying frequency at bracket scale. -/
theorem cut_zoom (h : HomGood m a) (p : Hy P) (x ξ : Hy (V 3)) :
    AllJetAt sharp (brk ξ ^ m)
      (fun w => homCut (a w.1) (w.2.1, ξ + brk ξ • w.2.2)) (p, x, 0) := by
  have hc : Ev (Continuous (fun w : P × PS 3 => eucl (ξ + brk ξ • w.2.2))) :=
    .of_forall (eucl3_cont.comp (continuous_const.add (continuous_snd.snd.const_smul (brk ξ))))
  have he : Ev (eucl ξ < 1) ∨ Ev (1 ≤ eucl ξ) := ev_or.mp (.of_forall (lt_or_ge ..))
  rcases he with he | he
  · refine AllJetAt.zero.congr ?_
    filter_upwards [he, hc] with _ hi hc'
    exact ((hc'.continuousAt (x := (p, x, 0))).eventually
      (ge_mem_nhds (by simpa using hi))).mono fun _ hw => homCut_zero hw
  have he0 : Ev (0 < eucl ξ) := he.mono (lt_of_lt_of_le zero_lt_one)
  have hb : brk ξ ≲[sharp] 1 + eucl ξ :=
    .of_le (.of_forall (brk_pos _).le) (.of_forall (brk_le_one_add_eucl _))
  have hs : eucl ξ ≐[sharp] brk ξ :=
    ⟨.of_le (.of_forall (eucl_nonneg _)) (.of_forall (eucl_le_brk _)),
      hb.trans ((Budget.Bound.of_le (.of_forall zero_le_one) he).add (.refl _))⟩
  have j := (h.zoom p x ξ (he0.mono eucl3_pos.mp) _ hs.2).mono
    (rpow_same hs he0 (brk_ev _) m).1
  have hd : Ev (2 < eucl ξ) ∨ Ev (eucl ξ ≤ 2) := ev_or.mp (.of_forall (lt_or_ge ..))
  rcases hd with hd | hd
  · refine j.congr ?_
    filter_upwards [hd, hc] with _ hi hc'
    exact ((hc'.continuousAt (x := (p, x, 0))).eventually
      (le_mem_nhds (by simpa using hi))).mono fun _ hw => homCut_eq hw
  have hb' : brk ξ ≲[sharp] 1 :=
    hs.2.trans ((Budget.Bound.of_le (.of_forall (eucl_nonneg _)) hd).trans (.const _))
  have hlp : AllJetAt sharp 1
      (fun w : P × PS 3 => lpLowSym 1 (ξ + brk ξ • w.2.2)) (p, x, 0) := by
    refine postShift (g := lpLowSym 1) (fun w : P × PS 3 => ξ + brk ξ • w.2.2)
      (.add .const (.csmul (.snd (.snd .id)) hb')) ?_
    simp only [smul_zero, add_zero]
    exact .of_compact (isCompact_closedBall 0 2) (fun _ _ => (contDiff_lpLowSym 1).contDiffAt)
      (hd.mono fun hi => mem_closedBall_zero_iff.mpr ((norm_le_eucl _).trans hi))
  simpa only [homCut, one_mul] using
    ((AllJetAt.const (.const ‖(1 : ℝ)‖)).sub hlp).smul j

/-- Each parameter slice after cutoff is in the standard symbol class. -/
theorem cut_sym (h : HomGood m a) (p : Hy P) :
    Symb sharp 1 0 m (homCut (a p)) where
  periodic _ := h.cut_per.mono fun hi => hi p
  jetAt z _ k _ := by
    have i := ShiftJet.id (b := sharp) (E := PS 3) (x := 0)
    have hs := (ShiftJet.const (c := p)).prodMk
      (((ShiftJet.const (c := z.1)).add i.fst).prodMk i.snd)
    have hj := (h.cut_zoom p z.1 z.2).congr_point (y := (p, z.1 + 0, 0))
      (.of_forall (by simp))
    simpa only [symZoom, Micro.zoom, neg_zero, Real.rpow_zero, Real.rpow_one, one_smul] using
      hs.post hj k

end HomGood

theorem eucl_ge_of_high {b : Budget} {ξ : Hy (V 3)} (h : 1 ≺[b] brk ξ) (c : ℝ) :
    Ev (c ≤ eucl ξ) := by
  have : Ev (c ≤ eucl ξ) ∨ Ev (eucl ξ ≤ c) := ev_or.mp (.of_forall (le_total ..))
  refine this.resolve_right fun hi => h ?_
  have hb : brk ξ ≲[b] 1 + c :=
    .of_le (.of_forall (brk_pos _).le)
      (hi.mono fun he => (brk_le_one_add_eucl _).trans (by gcongr))
  exact hb.trans (.const _)

theorem ne_zero_of_high {b : Budget} {ξ : Hy (V 3)} (h : 1 ≺[b] brk ξ) : Ev (ξ ≠ 0) :=
  (eucl_ge_of_high h 1).mono fun hi => eucl3_pos.mp (zero_lt_one.trans_le hi)

theorem homCut_high (a : Hy (PS 3 → E)) {b : Budget} {z : Hy (PS 3)}
    (hz : 1 ≺[b] brk z.2) : Ev (homCut a z = a z) :=
  (eucl_ge_of_high hz 2).mono fun hi => homCut_eq hi

theorem HomGood.high {a : Hy (P → PS 3 → E)} (h : HomGood m a) (p : Hy P) :
    HighJet sharp 1 0 m ⊤ (a p) :=
  (h.cut_sym p).high.congr_high fun _ hz => homCut_high _ hz

theorem Macro.sym {a : Hy (ℝ → V 3 → E)} (h : Macro a) (t : Hy ℝ) :
    Symb sharp 1 0 0 (fun z => a t z.1) :=
  .position le_rfl (fun _ => h.per.mono fun hi => hi t)
    (fun x k _ => h.slice t x k)

/-! ## Matrix operations -/

variable {I J K : Type} {X : Indices}
section

variable [Fintype I] [Fintype J] [Fintype K]

def extendB [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) : E →L[ℝ] F →L[ℝ] H :=
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).toContinuousLinearMap

def mmB : Matrix I J ℂ →L[ℝ] Matrix J K ℂ →L[ℝ] Matrix I K ℂ :=
  extendB (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
    (fun _ _ _ => Matrix.mul_smul ..))

def mvB : Matrix I J ℂ →L[ℝ] Arr J →L[ℝ] Arr I :=
  extendB (Matrix.mulVecBilin ℝ ℝ)

def outerB : Arr I →L[ℝ] Arr J →L[ℝ] Arr (I × J) :=
  extendB (LinearMap.mk₂ ℝ (fun u v => outer u v)
    (fun _ _ _ => funext fun _ => add_mul ..)
    (fun c u v => funext fun p => smul_mul_assoc c (u p.1) (v p.2))
    (fun _ _ _ => funext fun _ => mul_add ..)
    (fun c u v => funext fun p => mul_smul_comm c (u p.1) (v p.2)))

def adjL : Matrix I J ℂ →L[ℝ] Matrix J I ℂ :=
  (Matrix.conjTransposeLinearEquiv I J ℝ ℂ).toLinearMap.toContinuousLinearMap

theorem mmB_apply (a : Matrix I J ℂ) (b : Matrix J K ℂ) : mmB a b = a * b := rfl

theorem mvB_apply (a : Matrix I J ℂ) (b : Arr J) : mvB a b = a *ᵥ b := rfl

theorem outerB_apply (a : Arr I) (b : Arr J) : outerB a b = outer a b := rfl

theorem adjL_apply (a : Matrix I J ℂ) : adjL a = aᴴ := rfl

attribute [irreducible] mmB mvB outerB adjL

theorem HomGood.mm {a : Hy (P → MSym 3 J I)} {b : Hy (P → MSym 3 K J)}
    (ha : HomGood m a) (hb : HomGood n b) :
    HomGood (m + n) (fun p z => a p z * b p z) := by
  simpa only [mmB_apply] using ha.bilinear mmB hb

theorem HomGood.adj {a : Hy (P → MSym 3 J I)} (h : HomGood m a) :
    HomGood m (fun p z => (a p z)ᴴ) := by
  simpa only [adjL_apply] using h.map adjL

namespace Good

variable {s : Hy (Sys I X)}

theorem symm (h : Good s) : HomGood₂ 0 s.symm :=
  (h.R.adj.mm h.R).cong_degree (zero_add _)

theorem G (h : Good s) : HomGood₂ 1 s.G :=
  (((h.V₁.top.lift.mm h.c₀.toMacroParam.hom).mm h.U₀.top.lift).cong_degree (by norm_num)).add
    (((h.V₀.top.lift.mm h.c₁.toMacroParam.hom).mm h.U₁.top.lift).cong_degree (by norm_num))

end Good

/-- Euclidean norm as a homogeneous symbol. -/
theorem homGood_eucl : HomGood 1 (fun (_ : P) z => eucl z.2) where
  hom := .of_forall fun _ _ ξ _ r hr => by
    rw [eucl_smul, abs_of_pos hr, Real.rpow_one, smul_eq_mul]
  per := .of_forall fun _ _ _ _ _ => rfl
  jet z hz := by
    have K : IsCompact {ξ : V 3 | eucl ξ = 1} :=
      (isCompact_closedBall 0 1).of_isClosed_subset
        (isClosed_eq eucl3_cont continuous_const)
        fun ξ h => mem_closedBall_zero_iff.mpr ((norm_le_eucl _).trans (le_of_eq h))
    have i := ShiftJet.id (x := z) (b := sharp)
    refine i.snd.snd.post (AllJetAt.of_compact (f := eucl) K ?_ hz)
    intro ξ (he : eucl ξ = 1)
    refine ContDiffAt.sqrt ?_ ?_
    · exact ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ ℝ i ξ).pow _
    · rw [← eucl_sq, he]
      simp

theorem HomGood.ofReal {a : Hy (P → PS 3 → ℝ)} (h : HomGood m a) :
    HomGood m (fun p z => (a p z : ℂ)) :=
  h.map Complex.ofRealCLM

theorem HomGood.cmul {a : Hy (P → PS 3 → ℂ)} (h : HomGood m a)
    {c : Hy ℂ} (hc : ‖c‖ ≲[sharp] 1) : HomGood m (fun p z => c * a p z) :=
  ((HomGood.const hc).bilinear (ContinuousLinearMap.mul ℝ ℂ) h).cong_degree (zero_add _)

theorem Modes.proj {s : Hy (Sys I X)} (h : Modes s) (i : X.Cluster) :
    HomGood 0 (s.proj i) := by
  cases i with
  | inl i => exact (h.wave i).freeze 0
  | inr i => exact h.damp i

theorem Modes.eig {s : Hy (Sys I X)} (h : Modes s) (i : X.Cluster) : HomGood 1 (s.eig i) := by
  cases i with
  | inl i => exact ((h.phase i).freeze 0).ofReal.cmul (.const _)
  | inr i =>
    refine h.length.hom.ofReal.cmul (c := -(s.rate i : ℂ)) ?_
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    ugrow [(h.rate i).2.1]

namespace Good

variable {s : Hy (Sys I X)}

theorem modes (h : Good s) : Modes s where
  phase := h.phase
  wave := h.wave
  damp := h.damp
  rate := h.rate
  diagonal := h.diagonal
  dispersion := h.dispersion
  length := {
    hom := homGood_eucl.congr (h.length.mono fun e _ _ _ _ => (e _).symm)
    nonneg := h.length.mono fun e z => (e z).symm ▸ eucl_nonneg z.2
    elliptic z := .of_ev_eq (h.length.mono fun e => (e z).symm)
  }

theorem proj (h : Good s) (i : X.Cluster) : HomGood 0 (s.proj i) := h.modes.proj i

theorem eig (h : Good s) (i : X.Cluster) : HomGood 1 (s.eig i) := h.modes.eig i

end Good

/-! ## Coefficient expansion and its estimates

For `c(b)` depending on lower arguments we use `hadamard` (smooth
division of the difference from the value at zero). Its joint macro
estimates hold globally in the lower arguments if the original ones do:
the unit-interval integration is over functions of affine interpolations,
and needs no bounds on derivatives with respect to the interpolation parameter.
-/

open MeasureTheory Set

theorem hadamard_diag [CompleteSpace F] (f : E → F) (x : E) :
    hadamard f x x = fderiv ℝ f x := by
  simp [hadamard]

private theorem segment_derivative {f : E → F} (hf : ContDiff ℝ 1 f) (x y : E) :
    Continuous (fun t : ℝ => fderiv ℝ f (x + t • (y - x))) :=
  (hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))

theorem hadamard_apply_sub [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (x y : E) :
    hadamard f x y (y - x) = f y - f x := by
  let z (t : ℝ) := x + t • (y - x)
  have hd (t) : HasDerivAt (fun s => f (z s)) (fderiv ℝ f (z t) (y - x)) t :=
    (hf.differentiable one_ne_zero (z t)).hasFDerivAt.comp_hasDerivAt t (f := z)
      (by simpa only [one_smul, id_eq, z] using
        ((hasDerivAt_id t).smul_const (y - x)).const_add x)
  have hc : Continuous (fun t => fderiv ℝ f (z t)) :=
    segment_derivative hf x y
  change (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (z t)) (y - x) = _
  rw [ContinuousLinearMap.integral_apply (hc.intervalIntegrable 0 1).1,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hc.clm_apply continuous_const).intervalIntegrable ..)]
  simp [z]

theorem hadamard_apply [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (x : E) :
    hadamard f 0 x x = f x - f 0 := by
  simpa only [sub_zero] using hadamard_apply_sub hf 0 x

private theorem slice_deriv {f : E → P → F} (h : Differentiable ℝ (Function.uncurry f))
    (z : E × P) :
    fderiv ℝ (f z.1) z.2 =
      (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inr ℝ E P) :=
  ((h z).hasFDerivAt.comp z.2 (f := fun p => (z.1, p))
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))).fderiv

theorem MacroParam.fderiv {f : Hy (ℝ → V 3 → P → E)} (h : MacroParam f) :
    MacroParam (fun t x => fderiv ℝ (f t x)) where
  per := h.per.mono fun hi t x k => by simp only [hi t x k]
  jet z := by
    let L := (ContinuousLinearMap.compL ℝ P _ E).flip
      (ContinuousLinearMap.inr ℝ (ℝ × V 3) P)
    refine ((h.jet z).fderiv.map L).congr ?_
    filter_upwards [h.smooth 1] with _ hi
    exact .of_forall (slice_deriv (f := fun w : ℝ × V 3 => f w.1 w.2) (hi.differentiable (by simp)))

private theorem MacroParam.average {f : Hy (ℝ → V 3 → P → E)} (h : MacroParam f) :
    MacroParam (fun t x p => ∫ r in Icc (0 : ℝ) 1, f t x (r • p)) where
  per := h.per.mono fun hi t x k => by simp only [hi t x k]
  jet z k := by
    refine (JetAt.setIntegral_compact' (μ := volume)
      (f := fun (w : (ℝ × V 3) × P) r => f w.1.1 w.1.2 (r • w.2))
      (K := Icc (0 : ℝ) 1) (.of_forall fun [_] => isCompact_Icc) ?_ ?_).mono
        (A := 1 * volume.real (Icc (0 : ℝ) 1)) (.const _)
    · intro r _
      filter_upwards [h.smooth k] with _ hi
      exact hi.comp_contDiffAt (z, r) (f := fun wr => (wr.1.1, wr.2 • wr.1.2))
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.smul contDiffAt_fst.snd))
    · intro r hr
      have i := ShiftJet.id (x := z) (b := sharp)
      have hb : r ≲[sharp] 1 := .of_le (hr.mono fun hi => hi.1) (hr.mono fun hi => hi.2)
      exact (i.fst.prodMk (i.snd.csmul hb)).post (h.jet _) k

/-- Sharp estimates for the coefficients of Hadamard division. -/
theorem MacroParam.hadamard {f : Hy (ℝ → V 3 → P → E)} (h : MacroParam f) :
    MacroParam (fun t x p => hadamard (f t x) 0 p) := by
  simpa only [Rf.hadamard, sub_zero, zero_add, integral_Icc_eq_integral_Ioc] using
    h.fderiv.average

theorem hadamard_map [CompleteSpace F] [CompleteSpace H] {f : E → F}
    (hf : ContDiff ℝ 1 f) (L : F →L[ℝ] H) (x y : E) :
    hadamard (fun z => L (f z)) x y = L.comp (hadamard f x y) := by
  have dg (z) : fderiv ℝ (fun z => L (f z)) z = L.comp (fderiv ℝ f z) :=
    (L.hasFDerivAt.comp z (hf.differentiable one_ne_zero z).hasFDerivAt).fderiv
  simp only [hadamard, dg]
  exact (ContinuousLinearMap.compL ℝ _ _ _ L).integral_comp_comm
    ((segment_derivative hf x y).intervalIntegrable (μ := volume) 0 1).1

theorem hadamard_ker [CompleteSpace F] [CompleteSpace H] {f : E → F}
    (hf : ContDiff ℝ 1 f) (L : F →L[ℝ] H) (h : ∀ x, L (f x) = 0) (x y v : E) :
    L (hadamard f x y v) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, ← hadamard_map hf]
  simp [h, hadamard]

section Divide

variable {c : (K → ℝ) → Matrix J I ℂ}

theorem real_divide (hc : ContDiff ℝ 1 c) (hr : ∀ b, RealMatrix (c b)) (b) :
    RealMatrix (divide c b) := by
  intro j ⟨k, i⟩
  rw [divide, Complex.conj_eq_iff_im]
  let L := Complex.imCLM.comp (Matrix.entryLinearMap ℝ ℂ j i).toContinuousLinearMap
  exact hadamard_ker hc L (fun x => Complex.conj_eq_iff_im.mp (hr x j i)) ..

/-- Read the new slot using a real argument. -/
theorem divide_mulVec (c : (K → ℝ) → Matrix J I ℂ) (b v : K → ℝ) (u : Arr I) :
    divide c b *ᵥ outer (fun k => (v k : ℂ)) u = hadamard c 0 b v *ᵥ u := by
  classical
  have exp : ∑ k, v k • (Pi.single k 1 : K → ℝ) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have eh : ∑ k, v k • hadamard c 0 b (Pi.single k 1) = hadamard c 0 b v := by
    simpa only [map_sum, map_smul] using congrArg (hadamard c 0 b) exp
  funext j
  rw [divide, ← eh]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, outer_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem divide_zero_mulVec (c : (K → ℝ) → Matrix J I ℂ) (v : K → ℝ) (u : Arr I) :
    divide c 0 *ᵥ outer (fun k => (v k : ℂ)) u = fderiv ℝ c 0 v *ᵥ u := by
  rw [divide_mulVec, hadamard_diag]

theorem expand_mulVec (hc : ContDiff ℝ 1 c) (b : K → ℝ) (u : Arr I) :
    c b *ᵥ u = c 0 *ᵥ u + divide c b *ᵥ outer (fun k => (b k : ℂ)) u := by
  rw [divide_mulVec, hadamard_apply hc, Matrix.sub_mulVec]
  abel

end Divide

private def reindexDivide :
    ((K → ℝ) →L[ℝ] Matrix J I ℂ) →L[ℝ] Matrix J (K × I) ℂ := by
  classical
  exact LinearMap.toContinuousLinearMap {
    toFun d := Matrix.of fun j ki => d (Pi.single ki.1 1) j ki.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

theorem MacroParam.divide {c : Hy (ℝ → V 3 → (K → ℝ) → Matrix J I ℂ)}
    (h : MacroParam c) :
    MacroParam (fun t x => divide (c t x)) := by
  unfold Rf.divide
  exact h.hadamard.map reindexDivide

theorem CoeffGood.divide {c : Hy (Coeff X I J)} (h : CoeffGood c) :
    CoeffGood (fun t x => divide (c t x)) where
  toMacroParam := h.toMacroParam.divide
  real := filter_all _i => fun t x => real_divide ((¡(h.slice_one)) t x) ((¡(h.real)) t x)

theorem Good.coat {s : Hy (Sys I X)} (h : Good s) : Coat .std s :=
  ⟨h.d, h.L.weak, h.U₀.weak, h.U₁.weak, h.V₀.weak, h.V₁.weak, h.c₀, h.c₁, h.c₂⟩

namespace Coat

variable {paint : Paint} {s : Hy (Sys I X)}

theorem q₀ (h : Coat paint s) : Macro s.q₀ := h.c₀.divide.freeze 0
theorem q₁ (h : Coat paint s) : Macro s.q₁ := h.c₁.divide.freeze 0
theorem q₂ (h : Coat paint s) : Macro s.q₂ := h.c₂.freeze 0

theorem t₀ (h : Coat paint s) : Macro s.t₀ := h.c₀.divide.divide.freeze 0
theorem t₁ (h : Coat paint s) : Macro s.t₁ := h.c₁.divide.divide.freeze 0
theorem t₂ (h : Coat paint s) : Macro s.t₂ := h.c₂.divide.freeze 0

theorem rem₀ (h : Coat paint s) : CoeffGood s.rem₀ := h.c₀.divide.divide.divide
theorem rem₁ (h : Coat paint s) : CoeffGood s.rem₁ := h.c₁.divide.divide.divide
theorem rem₂ (h : Coat paint s) : CoeffGood s.rem₂ := h.c₂.divide.divide

end Coat

namespace Good

variable {s : Hy (Sys I X)}

theorem q₀ (h : Good s) : Macro s.q₀ := h.coat.q₀
theorem q₁ (h : Good s) : Macro s.q₁ := h.coat.q₁
theorem q₂ (h : Good s) : Macro s.q₂ := h.coat.q₂

theorem t₀ (h : Good s) : Macro s.t₀ := h.coat.t₀
theorem t₁ (h : Good s) : Macro s.t₁ := h.coat.t₁
theorem t₂ (h : Good s) : Macro s.t₂ := h.coat.t₂

theorem rem₀ (h : Good s) : CoeffGood s.rem₀ := h.coat.rem₀
theorem rem₁ (h : Good s) : CoeffGood s.rem₁ := h.coat.rem₁
theorem rem₂ (h : Good s) : CoeffGood s.rem₂ := h.coat.rem₂

end Good

end

/-! ## Taylor expansion of the equation -/

/-- Deliver a pointwise product through the coefficient and output slot. -/
def Slot.deliver [Fintype I] (S : Slot J K) (t : ℝ) (a : V 3 → Matrix J I ℂ)
    (v : V 3 → Arr I) : FSeq 3 K :=
  S.op t (vanalyze (fieldMul a v))

/-- Evaluate a coefficient at the lower fields. -/
def Sys.coeff (s : Sys I X) (t : ℝ) (u : FSeq 3 I) (c : Coeff X J K)
    (x : V 3) : Matrix K J ℂ :=
  c t x (s.b t u x)

/-- Evaluate a coefficient at lower arguments zero. -/
def cold (c : Coeff X J K) (t : ℝ) (x : V 3) : Matrix K J ℂ := c t x 0

theorem CoeffGood.cold [Fintype J] [Fintype K] {c : Hy (Coeff X J K)}
    (h : CoeffGood c) : Macro (cold c) :=
  h.freeze 0

local infixr:70 " ⊠ " => fieldBox

namespace Sys

variable (s : Sys I X)

/-- Alternative to H using pointwise products instead of convolution.
Used first so that Taylor algebra is on total arrays without conditions. -/
def linear (t : ℝ) (u : FSeq 3 I) : FSeq 3 I :=
  s.V₁.deliver t (cold s.c₀ t) (s.U₀.read t u) +
  s.V₀.deliver t (cold s.c₁ t) (s.U₁.read t u)

/-- Fourth-order remainder. -/
def rem (t : ℝ) (u : FSeq 3 I) : FSeq 3 I :=
  let w := s.L.read t u
  let v := s.U₀.read t u
  s.V₁.deliver t (s.coeff t u s.rem₀) (w ⊠ w ⊠ w ⊠ v) +
  s.V₀.deliver t (s.coeff t u s.rem₁) (w ⊠ w ⊠ w ⊠ s.U₁.read t u) +
  s.V₀.deliver t (s.coeff t u s.rem₂) (w ⊠ w ⊠ v ⊠ v)

theorem F_deliver (t u) : s.F t u =
    s.d t +
    s.V₁.deliver t (s.coeff t u s.c₀) (s.U₀.read t u) +
    s.V₀.deliver t (s.coeff t u s.c₁) (s.U₁.read t u) +
    s.V₀.deliver t (s.coeff t u s.c₂) (s.U₀.read t u ⊠ s.U₀.read t u) := by
  conv_rhs => rw [add_assoc]
  rw [F]
  unfold Slot.deliver
  rw [← map_add, ← map_add]
  rfl

theorem rawQ_deliver (t u v) : s.rawQ t u v =
    s.V₁.deliver t (s.q₀ t) (s.L.read t u ⊠ s.U₀.read t v) +
    s.V₀.deliver t (s.q₁ t) (s.L.read t u ⊠ s.U₁.read t v) +
    s.V₀.deliver t (s.q₂ t) (s.U₀.read t u ⊠ s.U₀.read t v) := by
  simp only [rawQ, LinearMap.add_apply, atom₂_apply]
  rfl

theorem rawT_deliver (t u v w) : s.rawT t u v w =
    s.V₁.deliver t (s.t₀ t) (s.L.read t u ⊠ s.L.read t v ⊠ s.U₀.read t w) +
    s.V₀.deliver t (s.t₁ t) (s.L.read t u ⊠ s.L.read t v ⊠ s.U₁.read t w) +
    s.V₀.deliver t (s.t₂ t) (s.L.read t u ⊠ s.U₀.read t v ⊠ s.U₀.read t w) := by
  simp only [rawT, LinearMap.add_apply, atom₃_apply]
  rfl

end Sys

theorem Slot.star_read (S : Slot I J) {t : ℝ} (hr : RealOp (S.op t)) (u : FSeq 3 I) :
    star (S.read t u) = S.read t (vflipConj u) := by
  rw [Slot.read, Slot.read, ← vsynth_vflipConj, hr]

theorem Sys.cast_b (s : Sys I X) {t : ℝ} (hr : RealOp (s.L.op t))
    {u : FSeq 3 I} (hu : vflipConj u = u) (x : V 3) :
    (fun i => (s.b t u x i : ℂ)) = s.L.read t u x := by
  have h := s.L.star_read hr u
  rw [hu] at h
  exact funext fun i => Complex.conj_eq_iff_re.mp (congrFun (congrFun h x) i)

theorem fieldBox_apply (u : V 3 → Arr I) (v : V 3 → Arr J) (x) :
    (u ⊠ v) x = outer (u x) (v x) := rfl

theorem fieldMul_apply [Fintype I] (a : V 3 → Matrix J I ℂ) (u) (x) :
    fieldMul a u x = a x *ᵥ u x := rfl

theorem Slot.expand [Fintype J] [Fintype K] (S : Slot K I) (s : Sys I X) (t : ℝ)
    (u : FSeq 3 I) (hr : RealOp (s.L.op t)) (hu : vflipConj u = u) {c : Coeff X J K}
    (hc : ∀ t x, ContDiff ℝ 1 (c t x)) (v) :
    S.deliver t (s.coeff t u c) v =
    S.deliver t (cold c t) v +
      S.deliver t (s.coeff t u (fun t x => divide (c t x))) (s.L.read t u ⊠ v) := by
  unfold Slot.deliver
  rw [← map_add, ← map_add]
  refine congrArg _ (congrArg _ (funext fun x => ?_))
  rw [Pi.add_apply, fieldMul_apply, fieldMul_apply, fieldMul_apply, fieldBox_apply,
    Sys.coeff, Sys.coeff, cold, expand_mulVec (hc t x), s.cast_b hr hu]

attribute [irreducible] Slot.deliver

private theorem combine₁ {T : Type} [AddCommMonoid T] {x y z a b c : T}
    (h : x = a + y) (h' : y = b + z) (h'' : z = c) :
    x = a + (b + c) := by rw [h, h', h'']

private theorem combine {T : Type} [AddCommMonoid T] {x y z a b c d e f g h i j k : T} (u : T)
    (hx : x = a + (c + (f + i))) (hy : y = b + (d + (g + j))) (hz : z = e + (h + k)) :
    u + x + y + z = u + (a + b) + (c + d + e) + (f + g + h) + (i + j + k) := by
  rw [hx, hy, hz]
  ac_rfl

/-- Exact Taylor identity; using pointwise products for the linear
part, so only reality (not regularity) of the state is needed here. -/
theorem Coat.taylor [Fintype I] {paint : Paint} {s : Hy (Sys I X)} (h : Coat paint s) :
    Ev (∀ t u, vflipConj u = u →
      s.F t u = s.d t + s.linear t u + s.Q t u u + s.T t u u u + s.rem t u) := by
  filter_upwards [h.L.real,
    h.c₀.slice_one, h.c₀.divide.slice_one, h.c₀.divide.divide.slice_one,
    h.c₁.slice_one, h.c₁.divide.slice_one, h.c₁.divide.divide.slice_one,
    h.c₂.slice_one, h.c₂.divide.slice_one] with _ l a b c d e f g k t u hu
  have r := l t
  rw [s.F_deliver, Sys.Q, sym₂_diag, s.rawQ_deliver, Sys.T, sym₃_diag, s.rawT_deliver]
  exact combine _
    (combine₁ (s.V₁.expand s t u r hu a _) (s.V₁.expand s t u r hu b _)
      (s.V₁.expand s t u r hu c _))
    (combine₁ (s.V₀.expand s t u r hu d _) (s.V₀.expand s t u r hu e _)
      (s.V₀.expand s t u r hu f _))
    (combine₁ (s.V₀.expand s t u r hu g _) (s.V₀.expand s t u r hu k _) rfl)

theorem Good.taylor [Fintype I] {s : Hy (Sys I X)} (h : Good s) :
    Ev (∀ t u, vflipConj u = u →
      s.F t u = s.d t + s.linear t u + s.Q t u u + s.T t u u u + s.rem t u) :=
  h.coat.taylor

attribute [irreducible] Sys.linear Sys.rem

/-! ## Reality -/

theorem RealMatrix.star_mulVec [Fintype I] {a : Matrix J I ℂ} (ha : RealMatrix a)
    (v : Arr I) : star (a *ᵥ v) = a *ᵥ star v := by
  ext j : 1
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Complex.star_def,
    ha _ _]

theorem star_fieldMul [Fintype I] {a : V 3 → Matrix J I ℂ} (ha : ∀ x, RealMatrix (a x))
    (u) : star (fieldMul a u) = fieldMul a (star u) :=
  funext fun x => (ha x).star_mulVec (u x)

theorem star_fieldBox (u : V 3 → Arr I) (v : V 3 → Arr J) :
    star (u ⊠ v) = star u ⊠ star v :=
  funext fun _ => funext fun _ => star_mul' ..

namespace RealOp

theorem id : RealOp (I := I) LinearMap.id := fun _ => rfl

theorem comp {A : FOp 3 I J} {B : FOp 3 J K} (hB : RealOp B) (hA : RealOp A) :
    RealOp (B ∘ₗ A) :=
  fun u => (hB (A u)).trans (congrArg B (hA u))

theorem add {A B : FOp 3 I J} (hA : RealOp A) (hB : RealOp B) : RealOp (A + B) := by
  intro u
  rw [LinearMap.add_apply, map_add, hA, hB, LinearMap.add_apply]

theorem sub {A B : FOp 3 I J} (hA : RealOp A) (hB : RealOp B) : RealOp (A - B) := by
  intro u
  rw [LinearMap.sub_apply, map_sub, hA, hB, LinearMap.sub_apply]

theorem vmul [Fintype I] {a : V 3 → Matrix J I ℂ} (ha : ∀ x, RealMatrix (a x)) :
    RealOp (vmulOp a) := by
  have eq : (fun x => (a x).map conj) = a := funext fun x => Matrix.ext (ha x)
  intro u
  rw [vflipConj_vmulOp, eq]

theorem mmul [Fintype I] {a : Λ 3 → Matrix J I ℂ}
    (ha : ∀ k, (a (-k)).map conj = a k) :
    RealOp (mmulOp a) := by
  intro u
  rw [vflipConj_mmulOp, funext ha]

end RealOp

theorem Slot.flip_deliver [Fintype I] (S : Slot J K) {t : ℝ}
    (hr : RealOp (S.op t)) {a : V 3 → Matrix J I ℂ} (ha : ∀ x, RealMatrix (a x)) (v) :
    vflipConj (S.deliver t a v) = S.deliver t a (star v) := by
  rw [Slot.deliver, Slot.deliver, hr, vflipConj_vanalyze, star_fieldMul ha]

theorem Sys.coeff_flip (s : Sys I X) {t : ℝ} (hr : RealOp (s.L.op t))
    (u : FSeq 3 I) (c : Coeff X J K) :
    s.coeff t (vflipConj u) c = s.coeff t u c := by
  funext x
  unfold Sys.coeff Sys.b
  rw [← s.L.star_read hr]
  rfl

namespace Coat

variable {paint : Paint} [Fintype I] {s : Hy (Sys I X)}

theorem flip_F (h : Coat paint s) :
    Ev (∀ t u, vflipConj (s.F t u) = s.F t (vflipConj u)) := by
  filter_upwards [h.d.real, h.L.real, h.U₀.real, h.U₁.real, h.V₀.real, h.V₁.real, h.c₀.real,
    h.c₁.real, h.c₂.real] with _ d l u₀ u₁ v₀ v₁ a b c t u
  rw [s.F_deliver, s.F_deliver, map_add, map_add, map_add, d,
    s.V₁.flip_deliver (v₁ t), s.V₀.flip_deliver (v₀ t), s.V₀.flip_deliver (v₀ t)]
  · rw [star_fieldBox, s.U₀.star_read (u₀ t), s.U₁.star_read (u₁ t),
      s.coeff_flip (l t), s.coeff_flip (l t), s.coeff_flip (l t)]
  · exact fun x => c t x _
  · exact fun x => b t x _
  · exact fun x => a t x _

theorem flip_H (h : Coat paint s) : Ev (∀ t, RealOp (s.H t)) := by
  filter_upwards [h.U₀.real, h.U₁.real, h.V₀.real, h.V₁.real, h.c₀.real, h.c₁.real] with
    _ u₀ u₁ v₀ v₁ a b t
  rw [Sys.H]
  exact .add (.comp (v₁ t) (.comp (.vmul fun x => a t x 0) (u₀ t)))
    (.comp (v₀ t) (.comp (.vmul fun x => b t x 0) (u₁ t)))

theorem flip_rawQ (h : Coat paint s) :
    Ev (∀ t u v, vflipConj (s.rawQ t u v) = s.rawQ t (vflipConj u) (vflipConj v)) := by
  filter_upwards [h.L.real, h.U₀.real, h.U₁.real, h.V₀.real, h.V₁.real,
    h.c₀.divide.real, h.c₁.divide.real, h.c₂.real] with _ l u₀ u₁ v₀ v₁ a b c t u v
  rw [s.rawQ_deliver, s.rawQ_deliver, map_add, map_add,
    s.V₁.flip_deliver (v₁ t), s.V₀.flip_deliver (v₀ t), s.V₀.flip_deliver (v₀ t)]
  · simp only [star_fieldBox, s.L.star_read (l t), s.U₀.star_read (u₀ t), s.U₁.star_read (u₁ t)]
  · exact fun x => c t x _
  · exact fun x => b t x _
  · exact fun x => a t x _

theorem flip_rawT (h : Coat paint s) :
    Ev (∀ t u v w, vflipConj (s.rawT t u v w) =
      s.rawT t (vflipConj u) (vflipConj v) (vflipConj w)) := by
  filter_upwards [h.L.real, h.U₀.real, h.U₁.real, h.V₀.real, h.V₁.real, h.c₀.divide.divide.real,
    h.c₁.divide.divide.real, h.c₂.divide.real] with _ l u₀ u₁ v₀ v₁ a b c t u v w
  rw [s.rawT_deliver, s.rawT_deliver, map_add, map_add,
    s.V₁.flip_deliver (v₁ t), s.V₀.flip_deliver (v₀ t), s.V₀.flip_deliver (v₀ t)]
  · simp only [star_fieldBox, s.L.star_read (l t), s.U₀.star_read (u₀ t), s.U₁.star_read (u₁ t)]
  · exact fun x => c t x _
  · exact fun x => b t x _
  · exact fun x => a t x _

omit [Fintype I] in
private theorem flip_smul (z : ℂ) (u : FSeq 3 I) :
    vflipConj (z • u) = conj z • vflipConj u :=
  funext fun _ => map_mul conj _ _

theorem flip_Q (h : Coat paint s) :
    Ev (∀ t u v, vflipConj (s.Q t u v) = s.Q t (vflipConj u) (vflipConj v)) := by
  filter_upwards [h.flip_rawQ] with _ hi t u v
  simp only [Sys.Q, sym₂_apply, flip_smul, map_inv₀, map_ofNat, map_add, hi]

theorem flip_T (h : Coat paint s) :
    Ev (∀ t u v w, vflipConj (s.T t u v w) =
      s.T t (vflipConj u) (vflipConj v) (vflipConj w)) := by
  filter_upwards [h.flip_rawT] with _ hi t u v w
  simp only [Sys.T, sym₃_apply, flip_smul, map_inv₀, map_ofNat, map_add, hi]

end Coat

namespace Good

variable [Fintype I] {s : Hy (Sys I X)}

theorem flip_F (h : Good s) :
    Ev (∀ t u, vflipConj (s.F t u) = s.F t (vflipConj u)) :=
  h.coat.flip_F

theorem flip_H (h : Good s) : Ev (∀ t, RealOp (s.H t)) := h.coat.flip_H

theorem flip_rawQ (h : Good s) :
    Ev (∀ t u v, vflipConj (s.rawQ t u v) = s.rawQ t (vflipConj u) (vflipConj v)) :=
  h.coat.flip_rawQ

theorem flip_rawT (h : Good s) :
    Ev (∀ t u v w, vflipConj (s.rawT t u v w) =
      s.rawT t (vflipConj u) (vflipConj v) (vflipConj w)) :=
  h.coat.flip_rawT

theorem flip_Q (h : Good s) :
    Ev (∀ t u v, vflipConj (s.Q t u v) = s.Q t (vflipConj u) (vflipConj v)) :=
  h.coat.flip_Q

theorem flip_T (h : Good s) :
    Ev (∀ t u v w, vflipConj (s.T t u v w) =
      s.T t (vflipConj u) (vflipConj v) (vflipConj w)) :=
  h.coat.flip_T

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
