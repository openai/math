module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet

/-!
# Face factory

* `inverse_patch`: on an input halo assume jet and determinant bounds.
  On a patch the inverse given by `nearRoot` is honest with jet bounds.
* `Face.Raw` constructor for `SharpFace`. We also show how to pass
  `Typed` through the inversion.
* Interface `Silk`: manufacture suaver faces from the sharp ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow
open Ultra Filter Topology
open scoped FastInstances FastInstances.Normed ContDiff

/-! ### Determinant criterion -/

namespace Ultra.UnitOn
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma of_det {L : Hy (E →L[ℝ] E)} {k : ℕ} (h : ‖L‖ ≲[Budget.level k] 1)
    (hd : L.det ≐[Budget.level k] 1) : UnitOn (Budget.level k) L := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real (E →L[ℝ] E)
  obtain ⟨A, ha⟩ := NearStd.of_bounded h
  have hn : L.det - A.det ≺[Budget.level k] 1 :=
    (nearAt_real_iff (ha.std.map _)).mp (ha.map_const continuous_det).near
  have hn' : Ev (A.det ≠ 0) := by ugrow [hd, hn]
  have hu : UnitOn (Budget.level k) A :=
    ⟨hn'.mono (fun hi => ⟨(LinearMap.equivOfDetNeZero _ hi).toContinuousLinearEquiv, rfl⟩),
      (ha.std.map fun A => ‖A.inverse‖).level_bound⟩
  exact hu.perturb (by simpa only [dist_eq_norm] using ha.close)

end Ultra.UnitOn

/-! ### Inverse jet estimate -/

namespace Ultra.JetAt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : Budget} {k : Hy ℕ} {y : Hy E} {f g : Hy (E → E)}

lemma local_inverse (hf : JetAt b k 1 f (g y)) (hy : ‖y‖ ≲[b] 1) (hv : ‖g y‖ ≲[b] 1)
    (hd : UnitOn b (fderiv ℝ f (g y)))
    (hc : Ev (ContinuousAt g y)) (hr : Ev (∀ᶠ z in 𝓝 y, f (g z) = z))
    (hk : Ev (1 ≤ k)) (hp : b.PowClosed k) :
    JetAt b k 1 g y := by
  have hj : JetAt b k 1 (fun p : E × E => f p.2 - p.1) (y, g y) := by
    have hb : ‖(y, g y)‖ ≲[b] 1 := hy.max hv
    have hi := JetAt.id (k := k) hb
    exact (hi.snd.comp_left hf hp).sub hi.fst
  have hs : JetAt b k 1 (fun z => g z - g y) y := by
    refine hj.implicit_hyper hk (hd.congr ?_) hc
      (hr.mono fun hr => hr.mono fun _ hz => sub_eq_zero.mpr hz) hp
    filter_upwards [hf.cd, hk] with i hi hk
    have de : HasFDerivAt f (fderiv ℝ f (y, g y).2) (y, g y).2 :=
      (hi.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hk)).hasFDerivAt
    have he := ((de.comp (y, g y) hasFDerivAt_snd).sub hasFDerivAt_fst).fderiv
    change fderiv ℝ (fun p : E × E => f p.2 - p.1) _ = _ at he
    rw [he]
    ext; simp
  simpa only [sub_add_cancel] using hs.add (.const hv)

end Ultra.JetAt

/-! ### Halo inversion -/

namespace CPU
open scoped FilterAll
open Code Ultra Param FacePatch
local notation "yc" => Budget.level YY

structure InversePatch (k : Hy ℕ) (f g : Hy (V 4 → V 4)) : Prop where
  std : Std YY k
  h2 : Ev (2 ≤ k)
  jet_f : OnPatch YY 0 (JetAt yc k 1 f)
  jet : OnPatch YY 0 (JetAt yc k 1 g)
  left : OnPatch YY 0 (fun x : Hy (V 4) => Ev (g (f x) = x))
  right : OnPatch YY 0 (fun x : Hy (V 4) => Ev (f (g x) = x))
  zero_f : ‖f 0‖ ≺[yc] 1
  zero : ‖g 0‖ ≺[yc] 1

lemma cd_of_inverse {f g : V 4 → V 4} {y : V 4} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f (g y)) (hn : n ≠ 0) (hi : (fderiv ℝ f (g y)).IsInvertible)
    (hl : ∀ᶠ x in 𝓝 (g y), g (f x) = x) (hr : f (g y) = y) : ContDiffAt ℝ n g y := by
  obtain ⟨e, he⟩ := hi
  have hd := he.symm ▸ (hf.differentiableAt hn).hasFDerivAt
  rw [← hr]
  exact (hf.to_localInverse hd hn).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt' hd hn).localInverse_unique hl)
variable {k : Hy ℕ} {f g : Hy (V 4 → V 4)} {x y : Hy (V 4)}

namespace RootPatch
open Ultra.Move.Est

local notation "tiny " x:max => ‖x‖ ≺[yc] 1

lemma sub0 {E : Type} [NormedAddCommGroup E] {x : Hy E} :
    (tiny (x - 0)) ↔ (tiny x) := by simp only [sub_zero]

lemma zero : tiny (0 : V 4) := sub0.mp (small_self _)

lemma map (hj : OnPatch YY 0 (JetAt yc 1 1 f)) (h0 : tiny (f 0)) (hx : tiny x) :
    tiny (f x) := sub0.mp (halo_map_jet (fun _ => hj.halo) (sub0.mpr h0) (sub0.mpr hx))

structure Good (f : Hy (V 4 → V 4)) : Prop where
  jet : OnPatch YY 0 (JetAt yc 2 1 f)
  small : tiny (f 0)
  unit : UnitOn yc (fderiv ℝ f 0)

namespace Good
variable (h : Good f)
include h

lemma jet1 : OnPatch YY 0 (JetAt yc 1 1 f) :=
  h.jet.mono fun _ hx => hx.of_le (.of_forall (by intro; decide))

private lemma chord_near (hx : tiny x) (hy : tiny y) :
    tiny (SmoothBranching.chord f (x, y) - fderiv ℝ f 0) := by
  refine halo_map_jet (f := SmoothBranching.chord f) (y := (x, y)) (x := (0, 0)) ?_ ?_ ?_
  · intro z hz
    refine JetAt.chord (x := z.1) (y := z.2) fun w hw =>
      h.jet.halo (halo_segment ?_ ?_ hw)
    · exact strict_cut (major (.of_forall (le_max_left ..)) .rfl) hz
    · exact strict_cut (major (.of_forall (le_max_right ..)) .rfl) hz
  · simp only [chord_diag]
    exact small_self _
  · suffices hs : ‖x‖ + ‖y‖ ≺[yc] 1 from sub0.mpr
      (strict_cut (major (.of_forall (max_le
        (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))) .rfl) hs)
    ugrow [hx, hy]

lemma deriv_near (hx : tiny x) : tiny (fderiv ℝ f x - fderiv ℝ f 0) := by
  simpa only [chord_diag] using h.chord_near hx hx

lemma inj (hx : tiny x) (hy : tiny y) (he : Ev (f x = f y)) : Ev (x = y) := by
  have hc : Ev (∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => by
      simpa only [Nat.cast_one] using
        (h.jet1.halo (halo_segment (sub0.mpr hx) (sub0.mpr hy) hz)).cd
  filter_upwards [hc, he, (h.unit.perturb (h.chord_near hx hy)).isInvertible] with i hc he hi
  rw [← sub_eq_zero, ← hi.inverse_apply_self (x-y), chord_apply_sub hc, he, sub_self, map_zero]

lemma left (hx : tiny x) : Ev (nearRoot f (f x) = x) := by
  have hu : Ev (∀ z, f z = f x → ‖z‖ ≤ ‖x‖ → z = x) :=
    ev_forall.mpr fun z => ev_imp.mpr fun he => ev_imp.mpr fun hz =>
      h.inj (strict_cut (major hz .rfl) hx) hx he
  refine hu.mono fun hu => ?_
  have he : f (nearRoot f (f x)) = f x ∧
      ∀ z, f z = f x → ‖nearRoot f (f x)‖ ≤ ‖z‖ := by
    refine Classical.epsilon_spec (p := fun w => f w = f x ∧ ∀ z, f z = f x → ‖w‖ ≤ ‖z‖) ?_
    refine ⟨x, rfl, fun z hz => ?_⟩
    rcases le_total ‖x‖ ‖z‖ with h | h
    · exact h
    · rw [hu z hz h]
  exact hu _ he.1 (he.2 _ rfl)

lemma right (hy : tiny y) : Ev (f (nearRoot f y) = y) ∧ (tiny (nearRoot f y)) := by
  have hs : tiny (f 0 - y) :=
    small_trans (sub0.mpr h.small) (small_symm (sub0.mpr hy))
  obtain ⟨x, he, hx, -⟩ := h.unit.solve (f := fun z => f z - y) (y := 0)
    (f' := fderiv ℝ f) .rfl (fun z hz =>
      have ht := sub0.mp (strict_cut hz hs)
      ⟨(h.jet1.halo_zero ht).cd.mono (fun hi =>
        (hi.differentiableAt (by simp)).hasFDerivAt.sub_const _), h.deriv_near ht⟩)
  have ht := sub0.mp (strict_cut hx hs)
  have hr : Ev (nearRoot f y = x) := filter_all _ => by rw [← sub_eq_zero.mp ¡he, ¡(h.left ht)]
  exact ⟨filter_all _ => by rw [¡hr, sub_eq_zero.mp ¡he],
    small_congr ht (hr.mono fun hi => by rw [hi])⟩

lemma left_patch : OnPatch YY 0 (fun x : Hy (V 4) => Ev (nearRoot f (f x) = x)) :=
  .of_ev (p := fun x => nearRoot f (f x) = x) fun _ hx => h.left (sub0.mp hx)

lemma right_patch : OnPatch YY 0 (fun y : Hy (V 4) => Ev (f (nearRoot f y) = y)) :=
  .of_ev (p := fun y => f (nearRoot f y) = y) fun _ hy => (h.right (sub0.mp hy)).1

lemma inverse (hk : Std YY k) (h2 : Ev (2 ≤ k)) (hj : OnPatch YY 0 (JetAt yc k 1 f)) :
    InversePatch k f (nearRoot f) := by
  refine ⟨hk, h2, hj, OnPatch.of_jet (fun y hy => ?_), h.left_patch, h.right_patch,
    h.small, (h.right zero).2⟩
  obtain ⟨hr, hs⟩ := h.right (sub0.mp hy)
  have hd := h.unit.perturb (h.deriv_near hs)
  refine (hj.halo_zero hs).local_inverse (sub0.mp hy).bound hs.bound hd ?_
    ((h.right_patch.germ (p := fun y => f (nearRoot f y) = y)).halo hy)
    (h2.mono fun _ => by omega) (Budget.level_powers _ hk)
  have hl := (h.left_patch.germ (p := fun x => nearRoot f (f x) = x)).halo_zero hs
  exact filter_all _ => (cd_of_inverse ¡(h.jet1.halo_zero hs).cd (by simp)
    ¡(hd.isInvertible) ¡hl ¡hr).continuousAt

end Good

end RootPatch
open RootPatch (sub0)

theorem inverse_patch (hk : Std YY k) (h2 : Ev (2 ≤ k))
    (hj : ∀ x : Hy (V 4), ‖x‖ ≺[yc] 1 → JetAt yc k 1 f x)
    (h0 : ‖f 0‖ ≺[yc] 1)
    (hd : (jacmat f 0).det ≐[yc] 1) :
    InversePatch k f (nearRoot f) := by
  have hp : OnPatch YY 0 (JetAt yc k 1 f) := .of_jet fun x hx => hj x (sub0.mp hx)
  refine RootPatch.Good.inverse
    ⟨hp.mono (fun _ h => h.of_le h2), h0, UnitOn.of_det ?_ ?_⟩ hk h2 hp
  · exact ((hp.center.of_le h2).fderiv (k := 1)).val
  · simpa only [FaceJac.fderiv_det_eq] using hd

namespace InversePatch
variable (h : InversePatch k f g)
include h

lemma symm : InversePatch k g f :=
  ⟨h.std, h.h2, h.jet, h.jet_f, h.right, h.left, h.zero, h.zero_f⟩

lemma jet1 : OnPatch YY 0 (JetAt yc 1 1 g) :=
  h.jet.mono fun _ hx => hx.of_le (h.h2.mono fun _ => by omega)

lemma small (hy : ‖y‖ ≺[yc] 1) : ‖g y‖ ≺[yc] 1 :=
  RootPatch.map h.jet1 h.zero hy

lemma lip (hx : ‖x‖ ≺[yc] 1) (hy : ‖y‖ ≺[yc] 1) :
    ‖f x - f y‖ ≲[yc] ‖x - y‖ :=
  halo_lipschitz (fun _ => h.symm.jet1.halo) (sub0.mpr hx) (sub0.mpr hy)

lemma gap (hx : ‖x‖ ≺[yc] 1) (hy : ‖y‖ ≺[yc] 1) :
    ‖f x - f y‖ ≐[yc] ‖x - y‖ :=
  ⟨h.lip hx hy, lim_congr (h.symm.lip (h.symm.small hx) (h.symm.small hy))
    (filter_all _ => by rw [¡(h.left.halo_zero hx), ¡(h.left.halo_zero hy)])⟩

lemma left_germ : OnPatch YY 0 (fun x : Hy (V 4) => Ev (∀ᶠ z in 𝓝 x, g (f z) = z)) :=
  h.left.germ (p := fun x => g (f x) = x)

lemma right_germ : OnPatch YY 0 (fun y : Hy (V 4) => Ev (∀ᶠ z in 𝓝 y, f (g z) = z)) :=
  h.symm.left_germ

lemma pull {p : Hy (V 4) → Prop} (hp : OnPatch YY 0 p) :
    OnPatch YY 0 (fun y : Hy (V 4) => p (g y)) :=
  hp.pull (f := g) fun _ hy => sub0.mpr (h.small (sub0.mp hy))

lemma diff : OnPatch YY 0 (fun y : Hy (V 4) => Ev (DifferentiableAt ℝ g y)) :=
  h.jet1.mono fun _ hy => hy.cd.mono fun hi => hi.differentiableAt (by simp)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise in
lemma det : OnPatch YY 0 (fun y : Hy (V 4) => (jacmat g y).det ≐[yc] 1) :=
  (h.right_germ.and ((h.diff.and h.jet1).and (h.pull (h.symm.diff.and h.symm.jet1)))).mono
    fun _ ⟨hr, ⟨dg, jg⟩, df, jf⟩ =>
      FaceJac.det_pair ((jg.jacmat (k := 0)).val) ((jf.jacmat (k := 0)).val)
        (filter_all _ => FaceJac.jacmat_inverse ¡dg ¡df ¡hr)

lemma unit : OnPatch YY 0 (fun y : Hy (V 4) => UnitOn yc (fderiv ℝ g y)) :=
  (h.jet1.and h.det).mono fun _ hy => .of_det ((hy.1.fderiv (k := 0)).val)
    (by simpa only [FaceJac.fderiv_det_eq] using hy.2)

lemma cd {n : ℕ∞ω} (hn : n ≠ 0)
    (hf : OnPatch YY 0 (fun x : Hy (V 4) => Ev (ContDiffAt ℝ n f x))) :
    OnPatch YY 0 (fun y : Hy (V 4) => Ev (ContDiffAt ℝ n g y)) :=
  (h.right.and (h.pull (hf.and (h.left_germ.and h.symm.unit)))).mono
    fun _ ⟨hr, cd, hl, u⟩ =>
      filter_all _ => cd_of_inverse ¡cd hn ¡(u.isInvertible) ¡hl ¡hr

end InversePatch

/-! ### Typed inverse -/

namespace InvZoom
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f g : E → E} {y : E}

def lens (f : E → E) (y : E) (r : ℝ) (z : E) := r⁻¹ • (f (y + r • z) - f y)

lemma zero : lens g y r 0 = 0 := by simp only [lens, smul_zero, add_zero, sub_self]

lemma right (hr : r ≠ 0) (h : ∀ᶠ z in 𝓝 y, f (g z) = z) :
    ∀ᶠ z in 𝓝 0, lens f (g y) r (lens g y r z) = z := by
  have ht : Tendsto (fun z => y + r • z) (𝓝 0) (𝓝 y) := by
    have hc : Continuous (fun z => y + r • z) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually h] with z hz
  rw [lens, lens, smul_inv_smul₀ hr, add_sub_cancel, hz, h.self_of_nhds,
    add_sub_cancel_left, inv_smul_smul₀ hr]

lemma deriv (hr : r ≠ 0) (hd : DifferentiableAt ℝ g y) :
    HasFDerivAt (lens g y r) (fderiv ℝ g y) 0 := by
  have dg : HasFDerivAt g (fderiv ℝ g y) (y + r • 0) := by simpa using hd.hasFDerivAt
  convert! ((dg.comp (f := fun z => y + r • z) 0
    (((hasFDerivAt_id ..).const_smul r).const_add y)).sub_const (g y)).const_smul r⁻¹
  ext; simp [inv_smul_smul₀ hr]

end InvZoom

namespace InvZoom
variable [Scale] [Fact Scale.Ok]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Hy ℝ} {f g : Hy (E → E)} {y : Hy E}

lemma jet_iff : Jet k p p (fun z => f z - f y) y ↔ JetAt sub k 1 (lens f y (hh ^ p)) 0 := by
  have hr : Ev (hh ^ p ≠ 0) := (scaleOk.rpow_pos _).mono fun h => h.ne'
  constructor
  · intro h
    exact (h.zoom.const_smul (Budget.Bound.refl (hh ^ p)⁻¹)).mono
      (.of_ev_eq (hr.mono fun h => inv_mul_cancel₀ h))
  · intro h
    refine Jet.of_zoom (jet_congr
      ((h.const_smul (Budget.Bound.refl (hh ^ p))).mono
        (.of_ev_eq (.of_forall (mul_one _)))) ?_)
    exact hr.mono fun h => funext fun z => smul_inv_smul₀ h _

lemma typed [CompleteSpace E] (hf : Typed p p (fun z => f z - f (g y)) (g y))
    (hd : UnitOn sub (fderiv ℝ f (g y)))
    (df : Ev (DifferentiableAt ℝ f (g y))) (dg : Ev (DifferentiableAt ℝ g y))
    (hr : Ev (∀ᶠ z in 𝓝 y, f (g z) = z)) :
    Typed p p (fun z => g z - g y) y := by
  have hn : Ev (hh ^ p ≠ 0) := (scaleOk.rpow_pos _).mono fun h => h.ne'
  intro k hk
  have hs := hk.map (· + 1)
  have hj := jet_iff.mp (hf.jet hs)
  have hz : ‖(0 : E)‖ ≲[sub] 1 := by simp only [norm_zero]; exact .zero
  refine jet_iff.mpr (JetAt.of_le
    (JetAt.local_inverse
      (hj.congr_point (.of_forall zero.symm)) hz ?_ (hd.congr ?_) ?_ ?_
      (.of_forall (Nat.succ_pos _)) (sub_powers hs)) (.of_forall (Nat.le_succ _)))
  · simpa only [zero] using hz
  · exact filter_all _ => by rw [zero, (deriv ¡hn ¡df).fderiv]
  · exact filter_all _ => (deriv ¡hn ¡dg).continuousAt
  · exact filter_all _ => right ¡hn ¡hr

end InvZoom

namespace InversePatch
variable [Scale] [Fact Scale.Ok] {p q : Hy ℝ}

lemma typed_centered (h : InversePatch k f g)
    (hf : OnPatch YY 0 (fun x : Hy (V 4) => Typed p p (fun z => f z - f x) x)) :
    OnPatch YY 0 (fun y : Hy (V 4) => Typed p p (fun z => g z - g y) y) :=
  (h.diff.and (h.right_germ.and (h.pull (hf.and (h.symm.unit.and h.symm.diff))))).mono
    fun _ ⟨dg, hr, tf, u, df⟩ =>
      InvZoom.typed tf ⟨u.isInvertible, u.bound.mono level_le_sub⟩ df dg hr

lemma typed (h : InversePatch k f g) (hp : Ev (0 ≤ q)) (hq : Ev (2 * p ≤ q))
    (hf : OnPatch YY 0 (Typed p 0 f)) :
    OnPatch YY 0 (Typed q 0 g) := by
  have ht := h.typed_centered ((hf.and h.symm.jet1).mono fun _ hx => hx.1.push_center
    (((hx.2.fderiv (k := 0)).val).mono level_le_sub) hp hq)
  refine (ht.and h.jet).mono fun y hy => ?_
  simpa only [sub_add_cancel] using (hy.1.mono_cost hp).add (.const_of_lim hy.2.val)

end InversePatch

lemma InversePatch.congr (h : InversePatch k f g) {u : Hy (V 4 → V 4)}
    (hu : OnPatch YY 0 (fun x : Hy (V 4) => Ev (u x = g x))) :
    InversePatch k f u where
  std := h.std
  h2 := h.h2
  jet_f := h.jet_f
  jet := (h.jet.and (hu.germ (p := fun x => u x = g x))).mono fun _ hx => hx.1.congr hx.2
  left := (h.left.and (h.symm.pull hu)).mono fun _ hx =>
    filter_all _ => by rw [¡(hx.2), ¡(hx.1)]
  right := (h.right.and hu).mono fun _ hx => filter_all _ => by rw [¡(hx.2), ¡(hx.1)]
  zero_f := h.zero_f
  zero := small_congr h.zero (hu.center.mono fun hi => by rw [hi])

/-! ### Completing faces -/

namespace Face

structure Raw (f : Hy Face) (k : Hy ℕ) : Prop where
  center : ‖sp f.center‖ ≲[yc] 1
  phase_center : f.phase f.center ≺[yc] 1
  side_center : Ev (f.side (sp f.center) = 0)
  phase : ∀ x : Hy (V 4), ‖x - f.center‖ ≺[yc] 1 → JetAt yc k 1 f.phase x
  side : ∀ x : Hy (V 3), ‖x - sp f.center‖ ≺[yc] 1 → JetAt yc k 1 f.side x
  det : (jacmat f.chart f.center).det ≐[yc] 1

def source (f : Face) (x : V 4) := f.chart (f.center + x)

lemma jacmat_source (f : Face) (x : V 4) :
    jacmat f.source x = jacmat f.chart (f.center + x) := by
  unfold source jacmat pd
  simp only [fderiv_comp_add_left]

lemma shift_root {f : Face} {x : V 4} (h : f.source (nearRoot f.source x) = x) :
    f.complete.shift x = nearRoot f.source x := by
  rw [Face.shift, sub_eq_iff_eq_add, add_comm]
  change tx (f.center 0 + x 0)
    (sp f.center + sp (nearRoot f.source (tx (x 0) (sp x)))) =
      f.center + nearRoot f.source x
  have ht : nearRoot f.source x 0 = x 0 := by
    have ht := congrFun h 0
    rwa [source, time_chart, Pi.add_apply, add_sub_cancel_left] at ht
  rw [tx_sp, ← ht, tx_add, tx_sp, tx_sp]

namespace Raw
variable {f : Hy Face}

lemma mono (h : Raw f k) {j : Hy ℕ} (hj : Ev (j ≤ k)) : Raw f j :=
  ⟨h.center, h.phase_center, h.side_center,
    fun x hx => (h.phase x hx).of_le hj,
    fun x hx => (h.side x hx).of_le hj, h.det⟩

lemma inverse (h : Raw f k) (hk : Std YY k) (h2 : Ev (2 ≤ k)) :
    InversePatch k f.source (nearRoot f.source) := by
  apply inverse_patch hk h2
  · intro x hx
    have h' : ‖(f.center + x) - f.center‖ ≺[yc] 1 := by
      simpa only [add_sub_cancel_left] using hx
    exact JetAt.comp_add_left _ (jet_chart (Budget.level_powers _ hk)
      (h.phase _ h') (h.side _ (small_sp_sub h')) h'.bound)
  · simpa only [source, add_zero] using small_chart_center h.phase_center h.side_center
  · simpa only [jacmat_source, add_zero] using h.det

lemma inverse_shift (h : Raw f k) (hk : Std YY k) (h2 : Ev (2 ≤ k)) :
    InversePatch k f.source f.complete.shift :=
  (h.inverse hk h2).congr ((h.inverse hk h2).right.mono fun _ hx => hx.mono shift_root)

lemma inverse_J (h : Raw f J) : InversePatch J f.source f.complete.shift :=
  h.inverse_shift J_std ((Std.const (k := 0) 1).lt_giant (by decide))

theorem sharp (h : Raw f J) : SharpFace f.complete := by
  have hi := h.inverse_J
  refine .mk h.center h.phase_center h.side_center hi.zero ?_ ?_
    (.of_jet h.phase) (.of_jet h.side) hi.jet
  · refine (hi.left.pull (f := fun x => x - f.center) (fun _ hx => sub0.mpr hx)).mono
      fun x hx => hx.mono fun he => ?_
    rw [source, add_sub_cancel, shift] at he
    exact sub_left_injective he
  · refine hi.right.mono fun x hx => hx.mono fun he => ?_
    change f.chart (f.complete.center + (f.complete.loc x - f.complete.center)) = x at he
    rw [add_sub_cancel] at he
    exact he
variable [Scale] [Fact Scale.Ok]

theorem soft (h : Raw f J) {p : Hy ℝ} (hp : Ev (0 ≤ p)) (hq : Ev (2 * p ≤ b0/10))
    (hf : OnPatch YY f.center (fun x : Hy (V 4) =>
      Ev (ContDiffAt ℝ ∞ f.phase x) ∧ Typed p 0 f.phase x))
    (hs : OnPatch YY (sp f.center) (fun x : Hy (V 3) =>
      Ev (ContDiffAt ℝ ∞ f.side x) ∧ Typed p 0 f.side x)) : SoftFace f.complete := by
  have hp' : Ev (p ≤ b0/10) := filter_all _ => le_trans (le_mul_of_one_le_left ¡hp
    (by norm_num)) ¡hq
  have hq' : Ev (0 ≤ b0/10) := filter_all _ => le_trans ¡hp ¡hp'
  have ht : OnPatch YY 0 (fun x : Hy (V 4) =>
      Ev (ContDiffAt ℝ ∞ f.source x) ∧ Typed p 0 f.source x) := by
    refine ((OnPatch.lim.and (hf.and (hs.pull (f := sp) (fun _ => small_sp_sub)))).pull
      (f := fun x => f.center + x) (fun _ hx => by
        simpa only [add_sub_cancel_left] using sub0.mp hx)).mono ?_
    rintro x ⟨hx, ⟨cf, tf⟩, cs, ts⟩
    exact ⟨filter_all _ => (f.cd_chart ¡cf ¡cs).comp (f := fun z => f.center + z) x
      (contDiffAt_const.add contDiffAt_id), (chart_typed hp hx tf ts).shift⟩
  exact .mk' h.sharp
    (hf.mono fun _ hx => ⟨hx.1, hx.2.mono_p hp'⟩)
    (hs.mono fun _ hx => ⟨hx.1, hx.2.mono_p hp'⟩)
    ((h.inverse_J.cd (by simp) (ht.mono fun _ => And.left)).and
      (h.inverse_J.typed hq' hq (ht.mono fun _ => And.right)))

end Raw

end Face

lemma SharpFace.raw {f : Hy Face} (h : SharpFace f) : Face.Raw f J :=
  ⟨h.center, h.phase_center, h.side_center, fun _ => h.phase.halo, fun _ => h.side.halo,
    h.chart_det.center⟩

/-! ### Polishing interface -/

class Silk where
  brush : Hy (ℝ → (V 4 → ℝ) → V 4 → V 4 → ℝ)

def polish [Silk] : Hy (ℝ → Face → Face) :=
  fun h f => ({f with phase := Silk.brush h f.phase f.center}).complete

class Silk.OK [Silk] : Prop where
  success [Scale] (hok : Scale.Ok) (ht : Huge TicketLvl hh⁻¹) {h : Hy ℝ}
    (hh' : h ≐[yc] hh) (hp : Ev (0 < h)) {f : Hy Face}
    (hf : Face.Raw f (2*J))
    (side : OnPatch YY (sp f.center) fun x : Hy (V 3) =>
      Ev (ContDiffAt ℝ ∞ f.side x) ∧
      ∀ k : Hy ℕ, Std YY k → JetAt yc k 1 f.side x) :
    SoftFace (polish h f) ∧
      NearFace (polish h f) f.complete (400*A) ∧
      Ev (jnorm J ((polish h f).phase - f.phase) f.center = 0)

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
