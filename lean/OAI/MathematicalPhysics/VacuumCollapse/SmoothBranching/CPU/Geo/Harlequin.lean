module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Marquee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonFactory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Faces at unmarked transitions

Passing from Ce2 to the cuts of Cj, Vd.
`Harlequin.show_pair`: given a step in the reference, with its
two shots visible at a cut, in a good tube, produce the two
foils (page with actual face) of that cut.

1. Choosing transverse coordinates for a pair of local phases
   in the reference. Arbitrary common transverse coordinates
   first (linear); use freedom to change basis there so the
   last coordinate detects rank of the mismatch. See
   `Holo.screen` (abstract), `full_screen` (`Scene.Tracing`).
   We also get full rank if the left (= unstable) shot is traced.
2. Convergence (`Draw`, `Line`). Pass phases from reference to
   clean and actual. The chosen coordinates work here, and the
   mismatch function converges in the required regularity.
3. `Exhibit`: fix a reader passing in the reference (exists
   by good tube, `Curtain`). See `Stencil.line` for convergence
   of associated detuned (clean) phases. Apply 1/2. Form
   the foils; on their pages we can see the two shots, except
   the shot may have been re-addressed without changing its
   relevant properties (`Posts`). In summary:

   * `Poster`: Echo, time and shot of each.
   * `Diptych`: Unmarked step and rank data
     (through sprocket condition if left-traced).
   * `pair`: Common centers/sides for both actual and clean.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar
open Ultra Param Code Set Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] makeBadges
open scoped CabinActual Marquee
open Generic

/-! ## Choosing transverse coordinates in the reference -/

namespace Holo
open SmoothBranching.Extensions
open Function

lemma both_ne {E : Type*} [AddCommGroup E] (f g : E →+ ℝ)
    (h : ∃ x, f x ≠ 0) (k : ∃ y, g y ≠ 0) : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  by_cases a : g x ≠ 0
  · exact ⟨x, hx, a⟩
  by_cases b : f y ≠ 0
  · exact ⟨y, b, hy⟩
  exact ⟨x+y, by simpa only [map_add, not_ne_iff.mp b, add_zero],
    by simpa only [map_add, not_ne_iff.mp a, zero_add]⟩

lemma invert {n : ℕ} {F : V n →L[ℝ] V n} (h : ∀ x, F x = 0 → x = 0) :
    F.IsInvertible :=
  have i : Injective F.toLinearMap := (injective_iff_map_eq_zero _).mpr h
  ⟨(LinearEquiv.ofBijective F.toLinearMap
    ⟨i, LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv, rfl⟩

lemma turn {n : ℕ} {x y : V n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ T : V n ≃L[ℝ] V n, T x = y := by
  have h {x : V n} (h : x ≠ 0) : ∃ f : V n →L[ℝ] ℝ, f x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨.proj i, hi⟩
  obtain ⟨f, a, b⟩ := both_ne
    (ContinuousLinearMap.apply ℝ ℝ x).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ ℝ y).toAddMonoidHom (h hx) (h hy)
  let g := (f x)⁻¹ • f
  have u : g x = 1 := inv_mul_cancel₀ a
  have v : g y ≠ 0 := mul_ne_zero (inv_ne_zero a) b
  let F := ContinuousLinearMap.id ℝ _ + g.smulRight (y-x)
  obtain ⟨T, ht⟩ := invert (F := F) fun w e => by
    change w + g w • _ = _ at e
    have c := congrArg g e
    simp only [map_add, map_smul, map_sub, u, map_zero, smul_eq_mul] at c
    have d : g w * g y = 0 := by linarith
    simpa only [((mul_eq_zero.mp d).resolve_right v), zero_smul, add_zero] using e
  refine ⟨T, ?_⟩
  change T.toContinuousLinearMap x = y
  rw [ht]; change x + g x • _ = _
  rw [u, one_smul, add_sub_cancel]

abbrev Sheet := V 3 →L[ℝ] V 2

def plane (n : ℕ) : V n →L[ℝ] V (n+1) :=
  (txCLE n).toContinuousLinearMap.comp (.inr ..)

structure Phase (α : V 4 → ℝ) : Prop where
  cd : ContDiffAt ℝ 2 α 0
  zero : α 0 = 0
  active : ∃ x, fderiv ℝ α 0 (tx 0 x) ≠ 0

variable {α β : V 4 → ℝ} {s : Sheet}

def Free (α : V 4 → ℝ) (s : Sheet) : Prop :=
  ∀ x, fderiv ℝ α 0 (tx 0 x) = 0 → s x = 0 → x = 0

lemma free (a : Phase α) (b : Phase β) : ∃ s, Free α s ∧ Free β s := by
  obtain ⟨x, g, h⟩ := both_ne ((fderiv ℝ α 0).comp (plane 3)).toAddMonoidHom
    ((fderiv ℝ β 0).comp (plane 3)).toAddMonoidHom a.active b.active
  obtain ⟨T, e⟩ := turn (x := x) (y := tx 1 0) (by rintro rfl; exact g (map_zero _))
    (fun e => one_ne_zero (congrFun e 0))
  suffices w : ∀ {γ}, fderiv ℝ γ 0 (tx 0 x) ≠ 0 →
      Free γ ((spCLM 2).comp T.toContinuousLinearMap) from ⟨_, w g, w h⟩
  intro γ hx y hy z
  have k : y = (T y 0) • x := T.injective (by
    change sp (T y) = 0 at z
    rw [map_smul, e, ← tx_smul, smul_zero, mul_one]
    exact ((tx_sp _).symm.trans (congrArg _ z)))
  change fderiv ℝ γ 0 (plane 3 y) = 0 at hy
  rw [k, map_smul, map_smul] at hy
  rw [k, (smul_eq_zero.mp hy).resolve_right hx, zero_smul]

def chart (α : V 4 → ℝ) (s : Sheet) (x : V 4) := tx (x 0) (tx (α x) (s (sp x)))

lemma Phase.chart_zero (a : Phase α) (s : Sheet) : chart α s 0 = 0 := by
  simp [chart, a.zero]

lemma Phase.chart_cd (a : Phase α) (s : Sheet) : ContDiffAt ℝ 2 (chart α s) 0 :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt.tx
    (a.cd.tx (s.comp (spCLM 3)).contDiff.contDiffAt)

lemma Phase.D (a : Phase α) (s : Sheet) (x : V 4) :
    fderiv ℝ (chart α s) 0 x =
      tx (x 0) (tx (fderiv ℝ α 0 x) (s (sp x))) := by
  have d := (txCLE 3).hasFDerivAt.comp 0
    ((ContinuousLinearMap.proj 0).hasFDerivAt.prodMk
      ((txCLE 2).hasFDerivAt.comp 0
        (((a.cd.differentiableAt (by decide)).hasFDerivAt).prodMk
          (s.comp (spCLM 3)).hasFDerivAt)))
  exact DFunLike.congr_fun d.fderiv x

lemma Free.inv (h : Free α s) (a : Phase α) :
    (fderiv ℝ (chart α s) 0).IsInvertible := by
  apply invert
  intro x e
  rw [a.D] at e
  have z : x 0 = 0 := congrFun e 0
  have u : tx 0 (sp x) = x := by rw [← z, tx_sp]
  have p := congrArg sp e
  rw [sp_tx] at p
  have k := h (sp x) (by rw [u]; exact congrFun p 0)
    (by simpa only [sp_tx, sp_zero] using congrArg sp p)
  rw [← u, k, tx_zero_zero]

structure Loc (α : V 4 → ℝ) (s : Sheet) (j : V 4 → V 4) : Prop where
  cd : ContDiffAt ℝ 2 j 0
  zero : j 0 = 0
  left : ∀ᶠ x in 𝓝 0, j (chart α s x) = x
  right : ∀ᶠ y in 𝓝 0, chart α s (j y) = y

lemma Free.loc (h : Free α s) (a : Phase α) : ∃ j, Loc α s j := by
  obtain ⟨_, j, t, -, l, -, r⟩ :=
    ((a.chart_cd s).tendsCAt (l := pure ())).exists_inverse (by decide) (h.inv a)
  have e := l.self_of_nhds
  rw [a.chart_zero] at t e r
  exact ⟨_, t.contDiffAt, e, l, r⟩

def mismatch (β : V 4 → ℝ) (j : V 4 → V 4) (z : V 3) := β (j (tx 0 z)) - z 0

variable {j : V 4 → V 4}

lemma Loc.slice (l : Loc α s j) :
    ContDiffAt ℝ 2 (fun z => j (plane 3 z)) 0 ∧ j (plane 3 0) = 0 :=
  ⟨ContDiffAt.comp _ (by rw [map_zero]; exact l.cd) ((plane 3).contDiff.contDiffAt),
    by rw [map_zero, l.zero]⟩

lemma Loc.mismatch_cd (l : Loc α s j) (b : Phase β) :
    ContDiffAt ℝ 2 (mismatch β j) 0 :=
  (ContDiffAt.comp (g := β) _ (by rw [l.slice.2]; exact b.cd) l.slice.1).sub
    (ContinuousLinearMap.proj 0 : V 3 →L[ℝ] ℝ).contDiff.contDiffAt

lemma Loc.tooth (l : Loc α s j) (a : Phase α) (b : Phase β) (f : Free β s) :
    gear (mismatch β j) 0 ≠ 0 := by
  let e : V 3 := Pi.single 0 1
  let v := fderiv ℝ j 0 (plane 3 e)
  have ge : gear (mismatch β j) 0 = fderiv ℝ β 0 v := by
    have dj := HasFDerivAt.comp (g := j) 0
      (by rw [map_zero]; exact (l.cd.differentiableAt (by decide)).hasFDerivAt)
      (plane 3).hasFDerivAt
    have db := (b.cd.differentiableAt (by decide)).hasFDerivAt
    have dm := ((show HasFDerivAt β (fderiv ℝ β 0) (j (plane 3 0)) from
      by rwa [l.slice.2]).comp (f := j ∘ plane 3) 0 dj).sub
        (ContinuousLinearMap.proj 0 : V 3 →L[ℝ] ℝ).hasFDerivAt
    change HasFDerivAt (mismatch β j) _ _ at dm
    rw [gear, pd, dm.fderiv]
    change 1 + (fderiv ℝ β 0 v - e 0) = _
    simp [e]
  rw [ge]
  have ident : fderiv ℝ (chart α s) 0 v = plane 3 e := by
    have d := ((a.chart_cd s).differentiableAt (by decide)).hasFDerivAt
    have r := ((show HasFDerivAt (chart α s) (fderiv ℝ (chart α s) 0) (j 0) from by rwa [l.zero]).comp
      _ (l.cd.differentiableAt (by decide)).hasFDerivAt).unique
        ((hasFDerivAt_id ..).congr_of_eventuallyEq l.right)
    exact DFunLike.congr_fun r _
  rw [a.D] at ident
  intro h
  have d : fderiv ℝ (chart β s) 0 v = 0 := by
    have t : v 0 = 0 := congrFun ident 0
    have y := congrArg sp (congrArg sp (show _ = tx 0 e from ident))
    simp only [sp_tx, e, sp_single_zero] at y
    rw [b.D, t, h, y, tx_zero_zero, tx_zero_zero]
  have hv := (f.inv b).injective (d.trans (map_zero _).symm)
  simp [hv] at ident

  have := congrFun (congrArg sp (show tx 0 e = _ from ident.symm)) 0
  simp [e] at this

def H {n : ℕ} (u : V n → ℝ) := fderiv ℝ (fderiv ℝ u) 0

variable {m n : ℕ} {u : V n → ℝ}

lemma D2 (h : ContDiffAt ℝ 2 u 0) :
    HasFDerivAt (fderiv ℝ u) (H u) 0 :=
  ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt

lemma H_turn (h : ContDiffAt ℝ 2 u 0) (T : V m →L[ℝ] V n) (x y : V m) :
    H (u ∘ T) x y = H u (T x) (T y) := by
  have d : HasFDerivAt (fderiv ℝ u) (H u) (T 0) := by rw [map_zero]; exact D2 h
  have t := ((ContinuousLinearMap.compL ℝ (V m) (V n) ℝ).flip T).hasFDerivAt.comp
    _ (d.comp _ T.hasFDerivAt)
  have k : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [map_zero] using T.continuous.tendsto 0
  have b := t.congr_of_eventuallyEq (f₁ := fderiv ℝ (u ∘ T))
    ((k.eventually (h.eventually (by decide))).mono fun _ h =>
      ((h.differentiableAt (by decide)).hasFDerivAt.comp _ T.hasFDerivAt).fderiv)
  rw [H, b.fderiv]
  rfl

lemma H_diag (h : ContDiffAt ℝ 2 u 0) (e : H u ≠ 0) :
    ∃ x, H u x x ≠ 0 := by
  by_contra! g
  apply e
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  have p : H u y x = H u x y := h.isSymmSndFDerivAt (by simp) _ _
  have t := g (x+y)
  rw [map_add (H u), add_apply, map_add, map_add, g, g, p] at t
  change H u x y = 0
  linarith

def spanY : (V 3 →L[ℝ] ℝ) →L[ℝ] V 2 :=
  .pi fun i => .apply ℝ ℝ (Pi.single i.succ 1)

def tilt (f : V 3 → ℝ) := (fderiv ℝ (gradY f) 0).comp (plane 2)

variable {f : V 3 → ℝ}

lemma tilt_inv (h : ContDiffAt ℝ 2 f 0) (inj : Injective (H (f ∘ plane 2))) :
    (tilt f).IsInvertible := by
  have d : fderiv ℝ (gradY f) 0 = spanY.comp (H f) :=
    (spanY.hasFDerivAt.comp _ (D2 h)).fderiv
  refine invert fun x k => inj ?_
  rw [tilt, d] at k
  rw [map_zero]
  suffices t : (H (f ∘ plane 2) x).toLinearMap = 0 from
    ContinuousLinearMap.ext fun y => DFunLike.congr_fun t y
  apply (Pi.basisFun ℝ (Fin 2)).ext
  intro i
  change H (f ∘ plane 2) x _ = 0
  rw [H_turn h, Pi.basisFun_apply]
  change H f _ (tx 0 (Pi.single i 1)) = 0
  rw [tx_single_succ]
  exact congrFun k i

def test (f : V 3 → ℝ) := pd 2 (pd 2 f) 0

lemma test_eq (h : ContDiffAt ℝ 2 f 0) :
    test f = H (f ∘ plane 2) (Pi.single 1 1) (Pi.single 1 1) := by
  rw [H_turn h, show plane 2 (Pi.single 1 1) = Pi.single 2 1 from tx_single_succ 1 1]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 3) 1)).hasFDerivAt.comp
    _ (D2 h)).pd

def roll (R : V 2 ≃L[ℝ] V 2) (x : V 4) :=
  tx (x 0) (tx (sp x 0) (R (sp (sp x))))

lemma roll_zero (R : V 2 ≃L[ℝ] V 2) : roll R 0 = 0 := by simp [roll]

lemma roll_sheet (R : V 2 ≃L[ℝ] V 2) (x : V 2) :
    roll R (tx 0 (tx 0 x)) = tx 0 (tx 0 (R x)) := by simp [roll]

def swing (s : Sheet) (R : V 2 ≃L[ℝ] V 2) : Sheet :=
  R.symm.toContinuousLinearMap.comp s

lemma Free.swing (f : Free α s) (R : V 2 ≃L[ℝ] V 2) : Free α (swing s R) :=
  fun x u v => f x u (R.symm.injective (v.trans (map_zero _).symm))

lemma Loc.roll_loc (l : Loc α s j) (R : V 2 ≃L[ℝ] V 2) :
    Loc α (swing s R) (j ∘ roll R) := by
  have r : ContDiffAt ℝ 2 (roll R) 0 :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt.tx
      (((ContinuousLinearMap.proj 0).comp (spCLM 3)).contDiff.contDiffAt.tx
        (((R.contDiff.comp contDiff_sp).comp contDiff_sp).contDiffAt))
  have t : Tendsto (roll R) (𝓝 0) (𝓝 0) := by simpa only [roll_zero] using r.continuousAt.tendsto
  have e (y) : chart α (swing s R) y = roll R.symm (chart α s y) := by
    simp only [chart, roll, sp_tx, tx_zero]
    rfl
  refine ⟨ContDiffAt.comp _ (by rw [roll_zero]; exact l.cd) r, ?_, ?_, ?_⟩
  · rw [comp_apply, roll_zero, l.zero]
  · filter_upwards [l.left] with y h
    simpa [e, roll] using h
  · filter_upwards [t.eventually l.right] with y h
    rw [comp_apply, e, h]
    simp [roll]

structure Screen (α β : V 4 → ℝ) (full : Prop) (s : Sheet) (j : V 4 → V 4) : Prop where
  alpha : Phase α
  beta : Phase β
  free : Free α s
  also : Free β s
  loc : Loc α s j
  hit : test (mismatch β j) ≠ 0
  through : full → (tilt (mismatch β j)).IsInvertible

lemma screen (a : Phase α) (b : Phase β) (full : Prop)
    (rank : ∀ {s j}, Loc α s j →
      let h := H ((mismatch β j) ∘ plane 2)
      h ≠ 0 ∧ (full → Bijective h)) :
    ∃ s j, Screen α β full s j := by
  obtain ⟨s, fa, fb⟩ := free a b
  obtain ⟨j, l⟩ := fa.loc a
  have c : ContDiffAt ℝ 2 ((mismatch β j) ∘ plane 2) 0 :=
    .comp _ (by rw [map_zero]; exact l.mismatch_cd b) (plane 2).contDiff.contDiffAt
  obtain ⟨x, hx⟩ := H_diag c (rank l).1
  obtain ⟨R, e⟩ := turn (x := Pi.single 1 1) (y := x) (by simp) (by rintro rfl; simp at hx)
  have m := l.roll_loc R
  have d := m.mismatch_cd b
  refine ⟨_, _, a, b, fa.swing R, fb.swing R, m, ?_, fun f => tilt_inv d ((rank m).2 f).1⟩
  have t : mismatch β (j ∘ roll R) ∘ plane 2 =
      ((mismatch β j) ∘ plane 2) ∘ R.toContinuousLinearMap := by
    funext y
    change β (j (roll R (tx 0 (tx 0 y)))) - 0 = β (j (tx 0 (tx 0 (R y)))) - 0
    rw [roll_sheet]
  rw [test_eq d, t, H_turn c]
  exact congrArg (fun x => H ((mismatch β j) ∘ plane 2) x x ≠ 0) e ▸ hx

def sectionAt (α : V 4 → ℝ) (v x : V 3) := α (tx 0 (x-v))

lemma test_sheet {d : Scene} {s₁ : End} {x y : Shot} {full : Prop}
    (h : d.RankTest s₁ x y full) {v : V 3} (hv : v = (d.dir s₁ x).1)
    (r : d.PhaseAt s₁ x (sectionAt α v))
    (t : d.PhaseAt (flipEnd s₁) y (sectionAt β v)) (l : Loc α s j) :
    let h := H ((mismatch β j) ∘ plane 2)
    h ≠ 0 ∧ (full → Bijective h) := by
  let k := (plane 3).comp (plane 2)
  let χ := fun y => sp (j (k y)) + v
  have c : ContDiffAt ℝ 2 χ 0 :=
    (ContDiffAt.comp (g := j) _ (by rw [map_zero]; exact l.cd)
      k.contDiff.contDiffAt).sp.add contDiffAt_const
  have p : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [map_zero] using k.continuous.tendsto 0
  have e : ∀ᶠ y in 𝓝 0, s (χ y - v) = y ∧ sectionAt α v (χ y) = 0 ∧
      sectionAt β v (χ y) = mismatch β j (plane 2 y) := by
    filter_upwards [p.eventually l.right] with y a
    change tx _ _ = tx 0 (tx 0 y) at a
    have q : tx 0 (χ y - v) = j (k y) := by
      rw [show χ y - v = sp (j (k y)) by simp [χ],
        ← show j (k y) 0 = 0 from congrFun a 0, tx_sp]
    have f := congrArg sp a
    rw [sp_tx, sp_tx] at f
    rw [sectionAt, sectionAt, q]
    refine ⟨?_, congrFun f 0, (sub_zero _).symm⟩
    simpa [χ] using congrArg sp f
  have inj : Injective (fderiv ℝ χ 0) := by
    have g := (s.hasFDerivAt.comp _
      ((c.differentiableAt (by decide)).hasFDerivAt.sub_const v)).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (e.mono fun _ a => a.1))
    exact LeftInverse.injective (g := s) (DFunLike.congr_fun g)
  have a := h _ _ r t _ _ c inj (by simpa [χ, l.zero]) (e.mono fun _ a =>
    a.2.1.trans e.self_of_nhds.2.1.symm)
  have b : (sectionAt β v ∘ χ) =ᶠ[𝓝 0] (mismatch β j) ∘ plane 2 :=
    e.mono fun _ a => a.2.2
  rw [b.fderiv.fderiv_eq] at a
  exact a

end Holo

/-! ## Tending charts -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local convergence at zero with standard reference. -/
structure Draw (k : Hy ℕ) (f : Hy (E → F)) (g : Hy (E → F)) : Prop where
  std : Std YY g
  plot : Ev (TendsCAt k (onFiber YY) @f g 0)

variable {k : Hy ℕ} {f g : Hy (E → F)}

lemma Draw.of_le (h : Draw k f g) {n : Hy ℕ} (l : Ev (n ≤ k)) : Draw n f g :=
  ⟨h.std, filter_all _ => (¡(h.plot)).of_le (Nat.cast_le.mpr ¡l)⟩

lemma Draw.rename (h : Draw k f g) {w : Hy (E → F)} (e : Ev (w = f)) : Draw k w g :=
  ⟨h.std, filter_all _ => (¡(h.plot)).congr (tendsto_fst.eventually ¡(e.fiber YY) |>.mono
    fun _ p => congrFun p.symm _) (.of_forall fun _ => rfl)⟩

lemma Draw.deriv (h : Draw k f g) (l : Ev (1 ≤ k)) :
    Bud (fderiv ℝ g 0) (fderiv ℝ f 0) := by
  refine Bud.make (h.std.map (fun g => fderiv ℝ g 0)) ?_
  filter_upwards [h.plot, l] with _ t l
  exact (t.tendsto_fderiv (by exact_mod_cast l)).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma Draw.jet (h : Draw k f g) (s : Std YY k) {x : Hy E} (a : ‖x‖ ≺[ly] 1) :
    JetAt ly k 1 f x := by
  have n : InHalo YY (onFiber YY) (fun [i : UIdx] => i) :=
    ⟨std_onFiber, (fiber_near std_onFiber).mp (.of_forall fun [_i : UIdx] => tendsto_id)⟩
  exact (n.nearJet s (.const @f) h.std ((NearStd.iff_dist (.const 0)).mpr
    (by simpa only [dist_zero_right] using a)) h.plot).jet

omit [NormedSpace ℝ E] in
lemma joint_ball (p : Hy (E → Prop)) (h : ∀ x : Hy E, ‖x‖ ≺[ly] 1 → Ev (p x)) :
    Ev (∀ᶠ z in (onFiber YY) ×ˢ 𝓝 0, @p z.1 z.2) := by
  obtain ⟨r, s, g, a⟩ := ball (x := 0) p fun x k => h x (by simpa only [sub_zero] using k.tiny)
  filter_upwards [s.fiber_eq, g, a.fiber YY] with _ e g a
  have n : ∀ᶠ x : E in 𝓝 0, ‖x-0‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      (show ∀ᶠ x : E in 𝓝 0, x ∈ Metric.closedBall 0 r from Metric.closedBall_mem_nhds 0 g)
  filter_upwards [tendsto_fst.eventually e, tendsto_fst.eventually a, tendsto_snd.eventually n]
    with z e a n
  exact a _ (by rwa [e])

lemma Draw.wash (h : Draw 5 f g) {w : Hy (E → F)} {d : Hy ℝ} (t : d ≺[ly] 1)
    (p : ∀ x : Hy E, ‖x‖ ≺[ly] 1 →
      Ev (ContDiffAt ℝ 5 (w - f) x ∧ jnorm 5 (w - f) x ≤ d)) : Draw 5 w g := by
  refine ⟨h.std, ?_⟩
  have j := joint_ball (fun x => ContDiffAt ℝ 5 (w - f) x ∧ jnorm 5 (w - f) x ≤ d) p
  filter_upwards [h.plot, j, fiber_zero.mpr t] with i a b c
  have r : TendsCAt (↑(5:ℕ)) (onFiber YY) (fun _ : UIdx => w - f) (fun _ => 0) 0 := by
    refine ⟨contDiffAt_const, fun hk _ => b.mono fun _ h => h.1.of_le (by simpa using hk),
      fun k l => ?_⟩
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply]
    exact squeeze_zero_norm' (b.mono fun _ h =>
      (iteratedFDeriv_le_jnorm (Nat.cast_le.mp l)).trans h.2) (c.comp tendsto_fst)
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using r.add a

end

namespace Holo
open scoped Ultra.Grow

/-- Coordinates centered at center; standard linear side, phase tends. -/
def ink (x : Face) (v : V 4) := x.phase (x.center + v)

structure Line (k : Hy ℕ) (α : Hy (V 4 → ℝ)) (s : Hy Sheet) (x : Hy Face) : Prop where
  std : Std YY s
  draw : Draw k (ink x) α
  side : Ev (∀ v, x.side v = s (v - sp x.center))

variable {k : Hy ℕ} {α β : Hy (V 4 → ℝ)} {s : Hy Sheet} {x y : Hy Face}
    {j : Hy (V 4 → V 4)}

namespace Line

lemma mono (h : Line k α s x) {n : Hy ℕ} (l : Ev (n ≤ k)) : Line n α s x :=
  ⟨h.std, h.draw.of_le l, h.side⟩

lemma source (h : Line k α s x) : Draw k x.source (chart α s) := by
  refine ⟨h.draw.std.map₂ h.std chart, ?_⟩
  filter_upwards [h.draw.plot, h.std.fiber_eq, h.side.fiber YY] with _ p e a
  have v := tendsCAt_id (x := (0 : V 4)) (l := onFiber YY) (n := k)
  have t := ((v.apply 0).prodMk ((p.prodMk (v.clm (s.comp (spCLM 3)))).clm
    (txCLE 2).toContinuousLinearMap)).clm (txCLE 3).toContinuousLinearMap
  refine t.congr ?_ (.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually e, tendsto_fst.eventually a] with z e a
  rw [Face.source, Face.chart, Pi.add_apply, add_sub_cancel_left, Face.uv, a,
    sp_add, add_sub_cancel_left, e]
  rfl

open scoped ContDiff in
lemma smooth (h : Line k α s x) :
    OnPatch YY (sp x.center) (fun v =>
      Ev (ContDiffAt ℝ ∞ x.side v) ∧
      ∀ m : Hy ℕ, Std YY m → JetAt ly m 1 x.side v) := by
  refine OnPatch.lim.mono fun v hv => ⟨?_, fun m _ => ?_⟩
  · filter_upwards [h.side] with _ e
    rw [funext e]
    exact s.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  · have w := ((JetAt.id (k := m) hv).clm_comp
      (L := s) (h.std.map _).level_bound)
    have w := JetAt.comp_add_left (-sp x.center)
      (w.congr_point (x := v - sp x.center) (y := -sp x.center + v) (.of_forall (by intro; abel)))
    simp only [neg_add_eq_sub, mul_one] at w
    exact w.congr (h.side.mono fun e => .of_forall e)

lemma raw (h : Line k α s x) (ph : Ev (Phase α ∧ Free α s))
    (z : ‖sp x.center‖ ≲[ly] 1) (sk : Std YY k) (l : Ev (1 ≤ k)) :
    Face.Raw x k where
  center := z
  phase_center := by
    refine fiber_zero.mp ?_
    filter_upwards [h.draw.plot, ph] with _ p a
    simpa only [ink, add_zero, a.1.zero] using! p.tendsto_apply tendsto_const_nhds
  side_center := by
    filter_upwards [h.side] with _ e
    rw [e, sub_self, map_zero]
  phase v a := by
    have b : ‖-x.center + v‖ ≺[ly] 1 := by simpa only [neg_add_eq_sub]
    simpa only [ink, add_neg_cancel_left] using! (h.draw.jet sk b).comp_add_left (-x.center)
  side _ a := (h.smooth.halo a).2 k sk
  det := by
    have d := (h.source.deriv l).map_const ContinuousLinearMap.continuous_det
    have g := d.order_one (ph.mono fun a => by
      obtain ⟨T, e⟩ := a.2.inv a.1
      rw [← e]
      have z := T.toLinearEquiv.det.ne_zero
      rw [LinearEquiv.coe_det] at z
      exact z)
    simpa only [FaceJac.fderiv_det_eq, Face.jacmat_source, add_zero] using g

lemma shift (h : Line 5 α s x) (r : SharpFace x) (sj : Std YY j)
    (ph : Ev (Phase α ∧ Free α s ∧ Loc α s j)) : Draw 5 x.shift j := by
  have l := joint_ball (fun v => x.shift (x.source v) = v) fun v g => by
    have c := r.left.halo (y := x.center+v) (by simpa only [add_sub_cancel_left])
    filter_upwards [c] with _ c
    rw [Face.shift, Face.source, c, add_sub_cancel_left]
  refine ⟨sj, ?_⟩
  filter_upwards [h.source.plot, l, ph] with _ t l ⟨a,f,g⟩
  simpa only [a.chart_zero] using! t.inverse (by norm_num) (f.inv a) l g.left

lemma mismatch_plot (h : Line 5 α s x) (r : SharpFace x) (g : Line 5 β s y)
    (e : Ev (x.center = y.center)) (sj : Std YY j)
    (ph : Ev (Phase α ∧ Free α s ∧ Loc α s j)) :
    Draw 5 (x.diff y) (mismatch β j) := by
  apply Draw.rename (f := mismatch (ink y) x.shift)
  · refine ⟨g.draw.std.map₂ sj mismatch, ?_⟩
    filter_upwards [(h.shift r sj ph).plot, g.draw.plot, ph] with _ t b a
    have v := tendsCAt_id (x := (0 : V 3)) (l := onFiber YY) (n := ↑(5:ℕ))
    have j' := (v.clm (plane 3)).andThen (by rwa [map_zero] : TendsCAt _ _ (fun _ : UIdx => x.shift) j _)
    exact (j'.andThen (by rwa [map_zero, a.2.2.zero])).sub (v.apply 0)
  · filter_upwards [e] with _ e
    funext z
    rw [mismatch, ink, Face.shift, e, add_sub_cancel]
    rfl

lemma soft [Scale] (h : Line 5 α s x) (v : Veneer y x)
    (e : Ev (x.center = y.center ∧ x.side = y.side)) : Line 5 α s y := by
  refine ⟨h.std, h.draw.wash (d := hh ^ (A:ℝ)) ?_ ?_, ?_⟩
  · exact fun g => v.ok.strict_rpow (by upar) (by upar) (g.mono level_le_sub)
  · intro z hz
    have w := v.near.phase.halo (y := y.center + z) (by simpa only [add_sub_cancel_left])
    have w : JetAt sub 5 (hh ^ (3*(A:ℝ))) (ink y - ink x) z := by
      refine ((w.of_le (by upar)).comp_add_left y.center).congr ?_
      filter_upwards [e] with _ e
      filter_upwards with u
      simp only [Pi.sub_apply, ink, e.1]
    refine (by simpa only [Nat.cast_ofNat] using w.cd : Ev _).and ?_
    have d : hh ^ (3*(A:ℝ)) ≺[sub] hh ^ (A:ℝ) :=
      (v.ok.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
    ugrow [d, w.bound, v.ok.rpow_pos A]
  · filter_upwards [e, h.side] with _ e t
    rwa [← e.1, ← e.2]

end Line

variable {f g : Hy (V 3 → ℝ)}

lemma draw_test (h : Draw 5 f g) : Bud (test g) (test f) := by
  refine Bud.make (h.std.map test) ?_
  filter_upwards [h.plot] with _ p
  let e := ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 3) 1 : V 3)
  exact ((((p.fderiv_right (m := 1) (by decide)).clm e).fderiv_right
    (m := 0) (by decide)).clm e).tendsto_apply tendsto_const_nhds

lemma draw_gear (h : Draw 5 f g) : Bud (gear g 0) (gear f 0) :=
  (h.deriv (.of_forall (by intro; decide))).map_const
    ((continuous_const (y := 1)).add (ContinuousLinearMap.apply ℝ ℝ
      (Pi.single (0 : Fin 3) 1 : V 3)).continuous)

lemma draw_tilt (h : Draw 5 f g) : Bud (tilt g) (tilt f) := by
  refine Bud.make (h.std.map tilt) ?_
  filter_upwards [h.plot] with _ p
  exact ((((p.fderiv_right (m := 1) (by decide)).clm spanY).fderiv_right
    (m := 0) (by decide)).clm ((ContinuousLinearMap.compL ℝ _ _ _).flip (plane 2))
    ).tendsto_apply tendsto_const_nhds

lemma slope (h : Draw 5 f g) (u : Ev (tilt g).IsInvertible) (y : Hy (V 2)) :
    ‖y‖ ≲[ly] ‖tilt f y‖ := by
  have k := draw_tilt h
  have w : UnitOn ly (tilt g) :=
    ⟨u, (k.std.map fun t => ‖t.inverse‖).level_bound⟩
  have d := w.perturb k.limit
  have l : Ev (‖y‖ ≤ ‖(tilt f).inverse‖ * ‖tilt f y‖) := by
    filter_upwards [d.isInvertible] with _ i
    simpa only [i.inverse_apply_self] using ((tilt f).inverse.le_opNorm (tilt f y))
  ugrow [d.bound, l]

lemma junction [Scale] {full : Hy Prop}
    (h : Line 5 α s x) (sh : SharpFace x) (g : Line 5 β s y)
    (e : Ev (x.center = y.center)) (sj : Std YY j) (m : Ev (Screen α β full s j)) :
    Ranks y x ∧ (Ev full → Sprocket (x.diff y)) := by
  have d := h.mismatch_plot sh g e sj (m.mono fun a => ⟨a.alpha, a.free, a.loc⟩)
  refine ⟨(draw_test d).order_one (m.mono Screen.hit), fun p => ?_⟩
  exact ⟨fun _ k => d.jet (.const _) k,
    ((draw_gear d).order_one (m.mono fun a => a.loc.tooth a.alpha a.beta a.also)).2,
    .inr (slope d (filter_all _ => (¡m).through ¡p))⟩

end Holo

/-! ## Applying to phases from readers -/

def centered (z : V 4) (m : ℝ) (f : V 4 → ℝ) (x : V 4) := m * (f (z+x) - f z)

lemma center_plot {ι : Type} {l : Filter ι} {n : ℕ} {f : ι → V 4 → ℝ} {g : V 4 → ℝ}
    {z : V 4} {m : ι → ℝ} {b : ℝ} (p : TendsCAt n l f g z) (q : Tendsto m l (𝓝 b)) :
    TendsCAt n l (fun i => centered z (m i) (f i)) (centered z b g) 0 :=
  (tendsCAt_const q).mul
    (((tendsCAt_fixed.add tendsCAt_id).andThen (by simpa)).sub (tendsCAt_fixed.andThen p))

lemma center_phase {z : V 4} {f : V 4 → ℝ} {m : ℝ}
    (a : ContDiffAt ℝ 2 f z) (d : sp (grad f z) ≠ 0) (p : 0 < m) :
    Holo.Phase (centered z m f) where
  cd := contDiffAt_const.mul ((ContDiffAt.comp (g := f) _ (by simpa)
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const)
  zero := by simp [centered]
  active := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp d
    refine ⟨Pi.single i 1, ?_⟩
    change fderiv ℝ (m • fun x => f (z+x) - f z) 0 _ ≠ _
    rw [tx_single_succ, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_sub_const, fderiv_comp_add_left, add_zero]
    exact mul_ne_zero p.ne' hi

def cue (d : Scene) (e : End) (x : Shot) (z : V 4) (M : Reader) (m : ℝ) :=
  centered z m (M.phase (d.cell x.node) d.P d.g e 0)

def Paint (d : Scene) (e : End) (x : Shot) (z : V 4) (α : V 4 → ℝ) : Prop :=
  d.event e x = z ∧ Holo.Phase α ∧ d.PhaseAt e x (Holo.sectionAt α (sp z))

lemma paint [CellAPI] {d : Scene} {e : End} {x : Shot} {z : V 4} {M : Reader} {m : ℝ}
    (a : M.Pass (d.cell x.node) d.P d.g e z)
    (k : M.address (d.cell x.node) d.P d.g e z = x.a)
    (g : (d.cell x.node).Valid d.P d.g) (p : 0 < m) :
    Paint d e x z (cue d e x z M m) := by
  let f := M.phase (d.cell x.node) d.P d.g e 0
  have r := (g.facts.reader a).reads 0
  have h := g.facts.visible a.visible
  have c : 0 ∈ Icc 0 (d.cell x.node).win.bound := ⟨le_rfl, g.chart.bound.le⟩
  have cd := h.cd c r
  have s := h.grad c r
  rw [a.event] at cd s
  have w := a.visible.valid
  have b := (g.facts.good w.good).momentum_ne (w.onClock c)
  have t := a.event
  rw [k] at r t
  refine ⟨t, center_phase cd (by rw [s, sp_cov]; exact b) p, _, r,
    m, -(m*f z), p, .of_forall fun y => ?_⟩
  change m * (f (z + tx 0 (y-sp z)) - f z) = _
  rw [show z + tx 0 (y-sp z) = tx x.time y from by
    rw [← t, Address.event, sp_tx, ← tx_add, add_zero, add_sub_cancel]; rfl, mul_sub]
  rfl

def launches (d : Scene) (e : End) (x : Shot) : Prop :=
  d.Trace e x.node (d.label e x)

lemma full_screen {d : Scene} {x y : Shot} {z : V 4} {α β : V 4 → ℝ}
    (h : d.Tracing) (step : d.Step .unstable x y)
    (a : Paint d .stable y z α) (b : Paint d .unstable x z β) :
    ∃ s j, Holo.Screen α β (launches d .unstable x) s j :=
  Holo.screen a.2.1 b.2.1 _ (Holo.test_sheet (h.rank step).2
    (by rw [← a.1, Scene.event, sp_tx]; rfl) a.2.2 b.2.2)

namespace Reel

def printBase (r : Reel) (e : End) (z : V 4) (M : Reader) (i : ℤ) (s : Holo.Sheet) : Face :=
  { (default : Face) with
    center := z + r.lift i
    phase := fun y => r.μ * (r.caption e M (y - r.lift i) - r.caption e M z)
    side := fun v => s (v - sp (z + r.lift i)) }

def printRun (r : Reel) (e : End) (z : V 4) (M : Reader) (i : ℤ) (s : Holo.Sheet) : Sash :=
  ⟨(r.printBase e z M i s).complete,
    r.μ * (r.caption e M z + r.P * (r.offset e + i))⟩

lemma cover (r : Reel) (e : End) (z : V 4) (M : Reader) (i : ℤ) (s : Holo.Sheet) :
    Caption r e M i (r.printRun e z M i s) := by
  intro v
  simp only [printRun, Face.complete, printBase, add_sub_cancel_right]
  ring

def preview (r : Reel) (e : End) (z : V 4) (M : Reader) (m : ℝ) :=
  centered z m (M.phase r.base r.P r.ref e 0)

end Reel

variable {e : End} {z : Hy (V 4)} {r : Hy Reel} {M : Hy Reader} {m : Hy ℝ}
    {s : Hy Holo.Sheet}

lemma Stencil.line [Scale] [CellAPI] (h : Stencil r e M z) (k : SharpReel r)
    (n : Bud m r.μ) (ss : Std YY s) (i : Hy ℤ) :
    Holo.Line (2 * J) (r.preview e z M m) s (r.printBase e z M i s) := by
  refine ⟨ss, ⟨?_, ?_⟩, .of_forall (fun _ => rfl)⟩
  · unfold Reel.preview
    ustd [k.std_base, k.std_P, k.std_ref, n.std, h.center, h.reader]
  filter_upwards [h.plot k, k.base_valid, fiber_zero.mpr k.D, k.opening.fiber YY, n.fiber,
    h.reader.fiber_eq, h.center.fiber_eq, k.std_P.fiber_eq] with _ p g t pos u b z' P
  have v := p.phase t (pos.mono fun _ a => a.1.le) zero_lt_one
    (by rw [zero_mul]; exact ⟨le_rfl, g.chart.bound.le⟩)
  have a := (tendsCAt_fixed.prodMk (tendsCAt_fixed.prodMk tendsCAt_id)).andThen v
  simp only [mul_one] at a
  refine (center_plot a u).congr ?_ (.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually b, tendsto_fst.eventually z', tendsto_fst.eventually P]
    with y b z' P
  simp only [centered, Holo.ink, Reel.printBase, Reel.caption, b, z', P, add_right_comm _ (Reel.lift _ _),
    add_sub_cancel_right]

/-! ## Replacing a shot by the one yielded by the stencil -/

structure Curtain (d : Scene) (e : End) (x : Shot) : Prop where
  visible : x.a.Visible (d.cell x.node) d.P d.g e
  within : x.a.within (d.cell x.node) d.P d.g e (tube 0.1327)
  inward : OpenDeep (d.cell x.node) d.P d.g e x.a

structure WindowPaint (d : Scene) (e : End) (x : Shot) (z : V 4) (M : Reader) : Prop where
  pass : M.Pass (d.cell x.node) d.P d.g e z
  within : M.within (d.cell x.node) d.P d.g e (tube 0.1327)
  pick : M.address (d.cell x.node) d.P d.g e z = x.a
  inward : OpenDeep (d.cell x.node) d.P d.g e (M.address (d.cell x.node) d.P d.g e z)

lemma Curtain.pick [CellAPI] {d : Scene} {x : Shot} {z : V 4}
    (k : Curtain d e x) (g : (d.cell x.node).Valid d.P d.g)
    (p : d.event e x = z) :
    ∃ M, WindowPaint d e x z M := by
  subst z
  obtain ⟨M, a, b, c⟩ := (g.facts.visible k.visible).exists_reader (U := tube 0.1327)
    (by rw [tube_interior]; exact k.within)
  exact ⟨_, a, b, c, by erw [c]; exact k.inward⟩

structure Posts (d : Scene) (e : End) (x w : Shot) : Prop where
  time : w.time = x.time
  dir : d.dir e w = d.dir e x
  label : d.label e w = d.label e x
  node : w.node = x.node
  far : d.Far e w
  visible : w.a.Visible (d.cell w.node) d.P d.g e

namespace Posts
variable {d : Scene} {x x' y y' : Shot}

lemma launch (p : Posts d e x x') : launches d e x' ↔ launches d e x := by
  unfold launches
  rw [p.node, p.label]

lemma step (p : Posts d e x x') (q : Posts d (flipEnd e) y y')
    (h : d.Step e x y) : d.Step e x' y' :=
  ⟨⟨p.far, q.far, by rw [p.time, q.time, h.join.time], by rw [p.dir, q.dir, h.join.dir]⟩,
    by rw [p.time, p.dir]; exact h.unmarked, by rw [p.time]; exact h.rational,
    p.visible, q.visible⟩

end Posts

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Scope] [Stone]

omit [Scope] in
lemma Photo.posts [UIdx] {x : Shot} {M : Reader} {z : V 4} {i : ℤ} {s : Sash} {p : Page}
    (a : Photo e x.node M z i s p) (w : WindowPaint sky e x z M) :
    Posts sky e x p.still.shot := by
  have v := w.pass.event
  rw [w.pick] at v
  refine ⟨?_, ?_, ?_, a.node, a.far, ?_⟩
  · simpa only [Scene.event, Address.event, tx_zero] using! congrFun (a.event.trans v.symm) 0
  · rw [a.dir]; erw [w.pick]; rfl
  · rw [a.label, Reader.phase]; erw [w.pick]; rfl
  · rw [a.node]; exact a.reads.visible

def Foil.timed (p : Foil) : Prop := p.page.time = p.time

def Foil.gild (p : Foil) : Prop :=
  p.clean.center = p.face.center ∧ p.clean.side = p.face.side

def Foil.pair (x y : Foil) : Prop :=
  x.timed ∧ y.timed ∧
  x.clean.center = y.clean.center ∧ x.clean.side = y.clean.side ∧
  x.face.center = y.face.center ∧ x.face.side = y.face.side

structure Poster [UIdx] (i : ℤ) (e : End) (x : Shot) (p : Foil) : Prop where
  posts : Posts sky e x p.still.shot
  anchor : p.still.anchor = i
  time : p.time = x.time + i * cal.P

structure Diptych [Scale] (p q : Hy Foil) : Prop where
  step : Ev (sky.Step .unstable p.still.shot q.still.shot)
  ranks : Ranks p.face q.face
  turn : Ev (launches sky .unstable p.still.shot) → Sprocket (q.clean.diff p.clean)

variable [Cal.Program]

class Harlequin : Prop where
  show_pair [Scale] {τ : Hy Trial} {x y : Hy Shot} (l : Trial.Live τ)
    (sx : Std YY x) (sy : Std YY y)
    (hx : Ev (Curtain sky .unstable x)) (hy : Ev (Curtain sky .stable y))
    (step : Ev (sky.Step .unstable x y)) (i : Hy ℤ) :
    ∃ p q : Hy Foil, Coat .unstable τ x.node p ∧ Coat .stable τ y.node q ∧
      Diptych p q ∧ Ev (p.pair q) ∧ Ev (Poster i .unstable x p ∧ Poster i .stable y q)

end

/-! ## Assembling -/

attribute [local instance] makeStone

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Display]

def rangeInk [UIdx] (e : End) (x : Shot) (z : V 4) (M : Reader) :=
  cue sky e x z M (refHue.μ x.node)

variable {x y : Hy Shot}

structure Exhibit (e : End) (x : Hy Shot) (z : Hy (V 4)) (M : Hy Reader) : Prop where
  std : Std YY x
  reader : Std YY M
  node : Ev (x.node ∈ circuit.nodes)
  paint : Ev (WindowPaint sky e x z M)
  event : Ev (sky.event e x = z)

variable [Cal.Program] [Scope] [Bindery] [Sky] [Scale] {τ : Hy Trial}

namespace Exhibit

variable (a : Exhibit e x z M)
include a

omit [Cal.Program] [Scope] [Bindery] [Scale] in
lemma center : Std YY z :=
  (Sky.std.map₂ a.std fun d => d.event e).congr a.event

omit [Cal.Program] [Scale] [Bindery] in
lemma stencil (τ : Hy Trial) : Stencil (reel τ x.node) e M z :=
  ⟨a.reader, a.center, a.paint.mono WindowPaint.pass, a.paint.mono WindowPaint.within⟩

omit [Scale] in
lemma ink_std : Std YY (rangeInk e x z M) := by
  unfold rangeInk
  ustd [a.std, a.center, a.reader, Bindery.ref_std, Sky.std]

variable (l : Trial.Live τ)
include l

omit [Sky] in
lemma speed : Bud (refHue.μ x.node) (reel τ x.node).μ :=
  Bud.join (.refl (Bindery.ref_std.map₂ a.std fun h x => h.μ x.node))
    ((Bindery.leaf l).speed a.node)

omit [Sky] in
lemma sharp : SharpReel (reel τ x.node) :=
  (Bindery.leaf l).sharp a.node

variable [CellAPI]

omit [Sky] in
lemma ink_paint : Ev (Paint sky e x z (rangeInk e x z M)) := by
  filter_upwards [a.paint, (a.sharp l).base_valid, Bindery.master, a.node] with _ p k b n
  exact Geo.paint p.pass p.pick k (b.pitch n)

omit a in
lemma get (sx : Std YY x) (k : Ev (Curtain sky e x)) (p : Ev (sky.event e x = z))
    (n : Ev (x.node ∈ circuit.nodes)) :
    ∃ M, Exhibit e x z M := by
  have q := filter_all _ => (¡k).pick ¡(((Bindery.leaf l).sharp n).base_valid) ¡p
  have sz : Std YY z := (Sky.std.map₂ sx fun d => d.event e).congr p
  change Ev _ at q
  rw [Std.ev_exists (k := YY)] at q
  · obtain ⟨M, s, w⟩ := q
    exact ⟨M, sx, s, n, w, p⟩
  · ustd [sx, sz, Sky.std]

variable [Silk] [Silk.OK] [TailAPI] [ReelAPI]

lemma build (ss : Std YY s) (ph : Ev (Holo.Free (rangeInk e x z M) s)) (i : Hy ℤ) :
    ∃ p : Hy Foil, Coat e τ x.node p ∧ Ev (Poster i e x p) ∧
      Holo.Line 5 (rangeInk e x z M) s p.clean ∧
      Ev (p.clean.center = z + tx (i * cal.P) 0 ∧ p.gild) := by
  let u : Hy Face := (reel τ x.node).printBase e z M i s
  have b : Holo.Line (2 * J) (rangeInk e x z M) s u :=
    (a.stencil τ).line (a.sharp l) (a.speed l) ss i
  have raw := b.raw (((a.ink_paint l).mono fun p => p.2.1).and ph)
    (by simpa only [u, Reel.printBase, Reel.lift, sp_add, sp_tx, add_zero]
        using (a.center.map fun z => ‖sp z‖).level_bound)
    (by upar) (by upar)
  have sharp := (raw.mono (by upar)).sharp
  let y : Hy Face := polish τ.req.h u
  obtain ⟨soft, near, -⟩ := Silk.OK.success l.ok l.huge_ticket l.h l.h_pos raw b.smooth
  have k : Print (reel τ x.node) e M z z i ((reel τ x.node).printRun e z M i s) :=
    ⟨⟨a.stencil τ, .refl a.center, sharp, .of_forall rfl, .of_forall (Reel.cover _ _ _ _ _ _)⟩,
      a.paint.mono WindowPaint.inward⟩
  obtain ⟨p, sealedP, q⟩ := k.page (a.sharp l) a.node
  have eq : Ev (u.complete = p.face) :=
    q.mono fun t => (congrArg Sash.face t.sash).symm
  have b' := b.mono (n := 5) (by upar)
  refine ⟨⟨p, y⟩, ⟨sealedP, l.ok, soft, sealedP.read.sharp, ?_⟩, ?_, ⟨ss, ?_, ?_⟩, ?_⟩
  · exact (near.congr (.of_forall rfl) eq).mono
      ((l.ok.rpow_le_rpow (by upar) (by upar)).mpr (by upar))
  · filter_upwards [q, a.paint, a.event] with _ q w d
    refine ⟨q.posts w, q.anchor, ?_⟩
    change z 0 + tx (i * cal.P) (0 : V 3) 0 = _
    rw [← d, Scene.event, tx_zero, tx_zero]
  · exact b'.draw.rename (eq.mono fun e => congrArg (a₂ := u.complete) Holo.ink e.symm)
  · filter_upwards [eq, b.side] with _ e g
    dsimp only [Foil.clean]
    rw [← e]; exact g
  · filter_upwards [eq] with _ e
    dsimp only [Foil.gild, Foil.clean]
    rw [← e]; exact ⟨rfl, rfl, rfl⟩

variable [ClearDay] {N : Hy Reader}
omit a in
lemma joint (a : Exhibit .unstable x z M) (b : Exhibit .stable y z N)
    (step : Ev (sky.Step .unstable x y)) (i : Hy ℤ) :
    ∃ p q : Hy Foil, Coat .unstable τ x.node p ∧ Coat .stable τ y.node q ∧
      Diptych p q ∧ Ev (p.pair q) ∧ Ev (Poster i .unstable x p ∧ Poster i .stable y q) := by
  have t := filter_all _ => full_screen (¡ClearDay.clear).toTracing ¡step
    ¡(b.ink_paint l) ¡(a.ink_paint l)
  change Ev _ at t
  rw [Std.ev_exists (k := YY)] at t
  swap; · ustd [a.ink_std, b.ink_std, Sky.std, a.std]
  obtain ⟨s, ss, t⟩ := t
  rw [Std.ev_exists (k := YY)] at t
  swap; · ustd [a.ink_std, b.ink_std, Sky.std, a.std, ss]
  obtain ⟨j, sj, t⟩ := t
  obtain ⟨p, cp, ap, lp, gp⟩ := a.build l ss (t.mono Holo.Screen.also) i
  obtain ⟨q, cq, bq, lq, gq⟩ := b.build l ss (t.mono Holo.Screen.free) i
  have c : Ev (q.clean.center = p.clean.center) :=
    filter_all _ => (¡gq).1.trans (¡gp).1.symm
  have d : Ev (q.face.center = p.face.center) :=
    filter_all _ => (¡gq).2.1.symm.trans ((¡c).trans (¡gp).2.1)
  have w := Holo.junction (lq.soft cq.veneer gq.right) cq.veneer.soft.sharp
    (lp.soft cp.veneer gp.right) d sj t
  have v := Holo.junction lq cq.veneer.sharp lp c sj t
  refine ⟨p, q, cp, cq, ⟨?_, w.1, fun k => v.2 ?_⟩, ?_, ap.and bq⟩
  · exact filter_all _ => (¡ap).posts.step (¡bq).posts ¡step
  · exact filter_all _ => (¡ap).posts.launch.mp ¡k
  · filter_upwards [gp, gq, c, d, lp.side, lq.side] with _ f g c d r u
    have e : p.clean.side = q.clean.side := funext fun v => by rw [r, u, c]
    exact ⟨congrFun f.2.1 _, congrFun g.2.1 _, c.symm, e, d.symm,
      f.2.2.symm.trans (e.trans g.2.2)⟩

end Exhibit

omit [Scale] in
theorem makeHarlequin [CellAPI] [TailAPI] [ReelAPI] [ClearDay] [Silk] [Silk.OK] : Harlequin where
  show_pair l sx sy hx hy step i := by
    rename_i x y
    obtain ⟨M, a⟩ := Exhibit.get l sx hx (.of_forall rfl) (step.mono fun p => p.join.left.mem)
    obtain ⟨N, b⟩ := Exhibit.get (z := sky.event .unstable x) l sy hy (step.mono fun p => by
      symm; rw [Scene.event, p.join.time, p.join.dir]; rfl) (step.mono fun p => p.join.right.mem)
    exact a.joint l b step i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeHarlequin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
