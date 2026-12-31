module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Marks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Phase space

For ADS ysetup. We work with panels giving pairs of smooth completions
with matching values in seam regions.

* The deck is an ambient coordinate space, very convenient for expressing
  phase-space functions and differentiating them. We connect this formulation
  with the symbol and bracket in `RM`.
* Fundamental compact set for the standard-periodic geometry.
* `act` is the Poisson action of a scalar on a vector-valued symbol,
  expressed by direction of differentiation on the deck.
* Panel calculus: build and differentiate `Ink` panels; close under
  `act` given the seam condition on the differentials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace ADS.Leak.Rays
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra RM Action Years Matrix WGeo.Ray
open _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {A B : Hy ℝ} {m n : ℤ}

section

lemma unit_eq (q : V 4) : WGeo.Ray.unit q = sph.toSph q := by
  by_cases h : q = 0
  · rw [WGeo.Ray.unit, sph.toSph, dite_eq_left h, dite_eq_right (not_not.mpr h)]
    apply Subtype.ext
    apply Qext
    · rw [S3.val_one, oneQ, imQ_packQ]
      exact funext fun i => (sph.pole_castSucc _ i).symm
    · exact (sph.pole_last true).symm
  rw [WGeo.Ray.unit, sph.toSph, dite_eq_right h, dite_eq_left h]

def spread (f : Panel E) : Split E := fun s p ζ => f ⟨s,p,ζ⟩

namespace Ink
variable [HPeriod] {f : Hy (Panel E)}

lemma homog (hf : Ink b A m f) (s : Bool) :
    Ev (FrameHomog m (spread f s)) := by
  filter_upwards [hf.law] with _ hf
  intro p ζ hx r hr
  rw [Real.rpow_intCast]
  exact hf.dil (x := ⟨s,p,ζ⟩) hx hr

lemma symbol [SymbolAlg] (hf : Ink b A m f) (s : Bool) :
    Symbol b A m (spread f s) := by
  refine .of_ambient ?_ (hf.homog _) fun p ζ h => ?_
  · filter_upwards [hf.law] with _ hf
    intro ζ h p
    exact hf.shift (x := ⟨s,p,ζ⟩) (norm_pos_iff.mp (zero_lt_one.trans h))
  simp_rw [← unit_eq]
  exact hf.jet ⟨s,p,ζ⟩ (h.mono fun h => rad_eq_one.mpr h)

lemma twin [SymbolAlg] (hf : Ink b A 0 f) :
    Twin b A (spread f) where
  symbol s := by simpa using hf.symbol s
  seam := hf.law.mono fun hf p ζ hx hs =>
    hf.seam (x := ⟨false,p,ζ⟩) hx hs _

end Ink

/-! ## Basic deck operations and compact set -/

open scoped Real

/-- A mark period. -/
def Lap (a : ℝ) : Prop := ∃ n : ℤ, a = n • (2*π)

lemma lap_len [Request] [Design] [Moment] : Lap Period.len := by
  rw [len_eq, Yperiod, Yradius, mul_comm, ← nsmul_eq_mul]
  exact ⟨_, (natCast_zsmul ..).symm⟩

lemma Lap.sin {a : ℝ} (ha : Lap a) (t : ℝ) : Real.sin (t+a) = Real.sin t := by
  obtain ⟨n, rfl⟩ := ha
  exact Real.sin_periodic.zsmul n t

lemma Lap.cos {a : ℝ} (ha : Lap a) (t : ℝ) : Real.cos (t+a) = Real.cos t := by
  obtain ⟨n, rfl⟩ := ha
  exact Real.cos_periodic.zsmul n t

def rise (a : ℝ) : Deck := ((a,0),0)

def Spot.later (x : Spot) (a : ℝ) : Spot := { x with p := ESU.shift a x.p }

lemma rise_add (a : ℝ) (z : Deck) : rise a + z = ((z.1.1+a,z.1.2),z.2) := by
  exact Prod.ext (Prod.ext (add_comm ..) (zero_add _)) (zero_add _)

lemma read_rise (s : Bool) (a : ℝ) (z : Deck) :
    readSpot s (rise a + z) = (readSpot s z).later a := by
  rw [rise_add]; rfl

lemma place_later (x : Spot) (a : ℝ) :
    place (x.later a) = rise a + place x := by
  rw [rise_add]; rfl

def dial : Set Deck :=
  (Icc 0 (2*π) ×ˢ {q | rad q = 1}) ×ˢ {ζ | rad ζ = 1}

lemma compact_dial : IsCompact dial :=
  (isCompact_Icc.prod (isCompact_rad_eq 1)).prod (isCompact_rad_eq 1)

lemma hit_dial {x : Spot} (h : x.unit) :
    ∃ a, Lap a ∧ rise a + place x ∈ dial := by
  obtain ⟨n,h₀,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x.p.1 0
  rw [zero_add] at h₀
  refine ⟨_, ⟨n,rfl⟩, ?_⟩
  rw [rise_add]
  exact ⟨⟨Ico_subset_Icc_self h₀, rad_eq_one.mpr x.p.2.2⟩, h⟩

lemma dial_ne {z : Deck} (h : z ∈ dial) : z.1.2 ≠ 0 ∧ z.2 ≠ 0 :=
  ⟨rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm h.1.2)),
   rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm h.2))⟩

lemma dial_jet {f : Deck → E}
    (hc : ∀ z ∈ dial, ContDiffAt ℝ ∞ f z)
    (hp : ∀ a, Lap a → ∀ z, f (rise a + z) = f z)
    {x : Hy Spot} (hx : Ev x.unit) :
    AllJetAt b 1 f (place x) := by
  obtain ⟨a, ha⟩ := ev_exists.mp (hx.mono fun h => hit_dial h)
  refine (AllJetAt.comp_add_left (rise a)
    (.of_compact compact_dial hc (ha.mono fun h => h.2))).congr ?_
  exact ha.mono fun h => Eventually.of_forall fun z => (hp a h.1 z).symm

lemma unit_cd {q : V 4} (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => (WGeo.Ray.unit v).1) q :=
  (contDiffAt_dir hq).congr_of_eventuallyEq
    ((eventually_ne_nhds hq).mono fun _ hv => unit_val hv)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.comp_offset {g : Hy (F → G)} {f : Hy (E → F)}
    {x : Hy E} (hg : AllJetAt b A g (f x)) (c : Hy F)
    (hf : AllJetAt b 1 (fun y => c + f y) x) : AllJetAt b A (fun y => g (f y)) x := by
  refine hg.comp_centered ?_
  simpa only [add_sub_add_left_eq_sub] using hf.sub (.const hf.val)

/-- If a function is covariant up to a constant offset, it's still uniformly
tractable for composition. -/
lemma dial_center {f : Deck → E} (hc : ∀ z ∈ dial, ContDiffAt ℝ ∞ f z)
    (hp : ∀ a, Lap a → ∃ c, ∀ z, f (rise a + z) = c + f z)
    {x : Hy Spot} (hx : Ev x.unit) :
    AllJetAt b 1 (fun z => f z - f (place x)) (place x) := by
  obtain ⟨a, ha⟩ := ev_exists.mp (hx.mono fun h => hit_dial h)
  have h : AllJetAt b 1 (fun z => f (rise a + z)) (place x) :=
    AllJetAt.comp_add_left (rise a) (.of_compact compact_dial hc (ha.mono fun h => h.2))
  refine (h.sub (.const h.val)).congr ?_
  filter_upwards [ha] with _ ha
  obtain ⟨c,hc⟩ := hp _ ha.1
  exact Eventually.of_forall (by intro z; simp only [hc,add_sub_add_left_eq_sub])

namespace Spot

def view (x : Spot) : Spot := { x with ζ := dir x.ζ }

lemma view_unit {x : Spot} (h : x.valid) : x.view.unit := rad_dir h

lemma dil_restore (x : Spot) : x.view.dil (rad x.ζ) = x := by
  simp [dil, view]

lemma view_eq {x : Spot} (h : x.unit) : x.view = x := by
  rw [view, dir_eq h]

lemma view_dil (x : Spot) {r : ℝ} (hr : 0 < r) : (x.dil r).view = x.view := by
  simp [dil, view, dir_smul hr]

end Spot

lemma Law.view [Period] {f : Panel E} (hf : Law m f)
    {x : Spot} (hx : x.valid) :
    (rad x.ζ ^ m) • f x.view = f x := by
  rw [← hf.dil (Spot.view_unit hx).valid (rad_pos_iff.mpr hx), Spot.dil_restore]

lemma Law.same [Period] {f : Panel E} (hf : Law 0 f)
    {x y : Spot} {r : ℝ} (hx : x.valid) (hy : x.Link y r) :
    f y = f x := by simpa using hf hx hy

lemma Law.unit [Period] {f : Panel E} (hf : Law 0 f) {x : Spot} (hx : x.valid) :
    f x.view = f x := by simpa using hf.view hx

namespace Ink
variable [HPeriod]

lemma covector : Ink b 1 1 Spot.ζ where
  law := .of_forall (by
    intro _ x y r _ h
    cases h
    · rw [zpow_one]; rfl
    all_goals rw [one_zpow, one_smul]; rfl)
  jet _ hx := dial_jet (f := Prod.snd) (fun _ _ => contDiffAt_snd)
    (fun _ _ _ => by rw [rise_add]) hx

lemma radius : Ink b 1 1 (fun x => rad x.ζ) := by
  refine (Ink.covector.dot Ink.covector).sqrt ?_
  intro x hx
  have e : Ev (x.ζ ⬝ᵥ x.ζ = 1) := hx.mono fun h => rad_eq_one.mp h
  exact ⟨by ugrow [e], e.mono fun h => h.symm ▸ zero_lt_one⟩

lemma invRadius : Ink b 1 (-1) (fun x => (rad x.ζ)⁻¹) :=
  Ink.radius.inv fun x hx => by ugrow [show Ev (rad x.ζ = 1) from hx]

lemma scale {f : Hy (Panel ℝ)} {g : Hy (Panel E)}
    (hf : Ink b 1 m f) (hg : Ink b A n g) :
    Ink b A (m+n) (fun x => f x • g x) :=
  (hf.bilinear hg (.lsmul ℝ ℝ)).mono (by ugrow [])

lemma times {f g : Hy (Panel ℝ)}
    (hf : Ink b 1 m f) (hg : Ink b A n g) :
    Ink b A (m+n) (fun x => f x * g x) :=
  hf.scale hg

lemma view {f : Hy (Panel E)} (hf : Ink b A 1 f) :
    Ink b A 0 (fun x => f x.view) := by
  refine (Ink.invRadius.scale hf).congr ?_
  filter_upwards [hf.law] with _ h
  intro x hx
  simpa only [zpow_one] using! (h.dil hx (inv_pos.mpr (rad_pos_iff.mpr hx))).symm

end Ink

/-! ## Phase action -/

def slope (f : Panel E) (x : Spot) : Deck →L[ℝ] E :=
  fderiv ℝ (look x.side f) (place x)

def C1 (f : Panel E) (x : Spot) : Prop :=
  ContDiffAt ℝ 1 (look x.side f) (place x)

lemma C1.has {f : Panel E} {x : Spot} (h : C1 f x) :
    HasFDerivAt (look x.side f) (slope f x) (place x) :=
  ((show ContDiffAt .. from h).differentiableAt (by simp)).hasFDerivAt

lemma valid_nhds {x : Spot} (hx : x.valid) :
    ∀ᶠ z in 𝓝 (place x), (readSpot x.side z).valid :=
  continuousAt_snd.eventually_ne hx

lemma Law.view_c1 [Period] {f : Panel E} (hf : Law m f)
    {x : Spot} (hx : x.valid) (hc : C1 f x.view) : C1 f x := by
  let r := rad x.ζ
  have hr : 0 < r := rad_pos_iff.mpr hx
  let a (z : Deck) := (z.1, r⁻¹ • z.2)
  have h : ContDiffAt ℝ 1 (fun z => r ^ m • look x.side f (a z)) (place x) :=
    contDiffAt_const.smul ((show ContDiffAt ℝ 1 (look x.side f) (a (place x)) from hc).comp
      _ (by unfold a; fun_prop))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [valid_nhds hx] with z hz
  change f _ = _ • f ((readSpot x.side z).dil _)
  rw [hf.dil hz (inv_pos.mpr hr), smul_smul, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hr.ne'),
    one_smul]

def Regular (f : Panel E) : Prop := ∀ x, x.valid → C1 f x

lemma Ink.reg [HPeriod] {f : Hy (Panel E)} (hf : Ink b A m f) :
    Ev (Regular f) := by
  apply ev_forall.mpr
  intro x
  refine ev_imp.mpr fun hx => ?_
  filter_upwards [hf.law, hx, (hf.jet x.view (hx.mono fun h => Spot.view_unit h) 1).cd]
    with _ h hx hc
  exact h.view_c1 hx (by simpa [C1] using hc)

def riding (q : S3) : V 4 →L[ℝ] ℝ × V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (v 0, S3.basisAt q (space v))
      map_add' := fun _ _ => Prod.ext rfl (S3.basis_add ..)
      map_smul' := fun _ _ => Prod.ext rfl (S3.basis_smul ..) }

/-- Tangent deck vector; displacement `v` in frame components and covector variation `w`. -/
def move (x : Spot) (v w : V 4) : Deck := (riding x.p.2 v, w)

def horiz (f : Panel E) (x : Spot) (i : Fin 4) : E :=
  slope f x (move x (Pi.single i 1) 0)

def vert (f : Panel E) (x : Spot) (i : Fin 4) : E :=
  slope f x (0, Pi.single i 1)

lemma expand {ι : Type} [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] E) (v : ι → ℝ) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma slope_move (f : Panel E) (x : Spot) (v w : V 4) :
    slope f x (move x v w) =
      (∑ i, v i • horiz f x i) + ∑ i, w i • vert f x i := by
  have h : move x v w = move x v 0 + (0,w) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [h,map_add]
  exact congrArg₂ (· + ·)
    (expand ((slope f x).comp ((riding x.p.2).prod 0)) v)
    (expand ((slope f x).comp (.inr ..)) w)

def swirl (v ζ : V 4) : V 4 :=
  vecT 0 ((2 : ℝ) • cross3 (space v) (space ζ))

lemma swirl_swap (u v ζ : V 4) :
    u ⬝ᵥ swirl v ζ = -(v ⬝ᵥ swirl u ζ) := by
  simp only [swirl, dot_vecT, mul_zero, zero_add, dotProduct_smul, ← cross3_dot]
  rw [cross3_swap (space u), neg_dotProduct, smul_neg]

/-- Phase space vector field of a Hamiltonian symbol. -/
def wind (a : Panel ℝ) (x : Spot) : Deck :=
  move x (vert a x) (swirl (vert a x) x.ζ - horiz a x)

/-- Action = Poisson bracket. -/
def act (a : Panel ℝ) (f : Panel E) (x : Spot) : E :=
  slope f x (wind a x)

lemma act_form (a f : Panel ℝ) (x : Spot) :
    act a f x = vert a x ⬝ᵥ horiz f x - vert f x ⬝ᵥ horiz a x +
      vert f x ⬝ᵥ swirl (vert a x) x.ζ := by
  rw [sub_add_eq_add_sub, add_sub_assoc, ← dotProduct_sub, dotProduct_comm (vert f x)]
  exact slope_move ..

lemma act_swap (a f : Panel ℝ) (x : Spot) :
    act a f x = -(act f a x) := by
  rw [act_form, act_form, swirl_swap]
  abel

lemma act_self (a : Panel ℝ) (x : Spot) : act a a x = 0 := by
  linarith only [act_swap a a x]

def skew (ζ : V 4) (i j : Fin 3) : ℝ :=
  -2 * (space ζ ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))

lemma swirl_succ (v ζ : V 4) (j : Fin 3) :
    swirl v ζ j.succ = ∑ i, skew ζ i j * v i.succ := by
  have h (a : V 3) (k : Fin 3) : a k = a ⬝ᵥ Pi.single k 1 := by
    rw [dotProduct_single, mul_one]
  rw [swirl, vecT_succ, Pi.smul_apply, smul_eq_mul, h (cross3 _ _),
    cross3_dot, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (cross3 _ _), cross3_dot, skew, cross3_swap, dotProduct_neg]
  change 2 * (v i.succ * _) = _
  ring

lemma act_expand (a : Panel ℝ) (f : Panel E) (x : Spot) :
    act a f x =
      (∑ i, (vert a x i • horiz f x i - horiz a x i • vert f x i)) +
      ∑ i, ∑ j, skew x.ζ i j • (vert a x i.succ • vert f x j.succ) := by
  rw [act, wind, slope_move]
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  refine congrArg (_ + ·) (congrArg (· - _) ?_)
  rw [Fin.sum_univ_succ, show swirl (vert a x) x.ζ 0 = 0 from rfl,
    zero_smul, zero_add, Finset.sum_comm]
  simp only [swirl_succ, Finset.sum_smul, mul_smul]

namespace C1

variable {x : Spot} {f : Panel E}

lemma frame (hf : C1 f x) (i : Fin 4) :
    Ederiv i (fun p => spread f x.side p x.ζ) x.p = horiz f x i := by
  have hc : CmAt ESU 1 ESU.incl x.p := ESU.cm_incl _
  have he : (fun p => spread f x.side p x.ζ) =
      (fun p => look x.side f (ESU.incl p, x.ζ)) :=
    funext fun p => (look_place ⟨_,_,_⟩ _).symm
  have hi : frD ESU ESU.frame i ESU.incl x.p = riding x.p.2 (Pi.single i 1) :=
    Ederiv_incl ..
  rw [he, Ederiv, frD_postcomp _ (hc.prodMk cmAt_const) hf.has.differentiableAt,
    frD_prodMk _ hc cmAt_const, frD_const, hi]
  rfl

lemma freq (hf : C1 f x) (i : Fin 4) :
    pd i (spread f x.side x.p) x.ζ = vert f x i := by
  have he : spread f x.side x.p =
      (look x.side f ∘ (fun ζ => (ESU.incl x.p, ζ))) :=
    funext fun ζ => (look_place ⟨_,_,_⟩ _).symm
  have h : HasFDerivAt (fun ζ => (ESU.incl x.p, ζ)) (.inr ℝ _ _) x.ζ :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hf' := hf.has.comp (f := fun ζ => (ESU.incl x.p, ζ)) x.ζ h
  rw [he, pd, hf'.fderiv]
  rfl

end C1

lemma poisson_eq {a : Panel ℝ} {f : Panel E} {x : Spot}
    (ha : C1 a x) (hf : C1 f x) :
    poissonAct (spread a x.side) (spread f x.side) x.p x.ζ = act a f x := by
  rw [poissonAct, act_expand]
  simp only [poisson, ha.freq, hf.freq, ha.frame, hf.frame]
  rfl

/-! ## Differentiating laws -/

def run (x : Spot) (v : Deck) (t : ℝ) : Spot :=
  readSpot x.side (place x + t • v)

@[simp] lemma run_zero (x : Spot) (v : Deck) : run x v 0 = x := by simp [run]

lemma C1.line {x : Spot} {f : Panel E} (hf : C1 f x) (v : Deck) :
    HasDerivAt (fun t => f (run x v t)) (slope f x v) 0 := by
  exact HasFDerivAt.comp_hasDerivAt (l := look x.side f)
    (f := fun t => place x + t • v) _ (by simpa using hf.has)
    (by simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (place x)))

lemma valid_run {x : Spot} (hx : x.valid) (v : Deck) :
    ∀ᶠ t in 𝓝 0, (run x v t).valid := by
  have h : Tendsto (fun t : ℝ => place x + t • v) (𝓝 0) (𝓝 (place x)) :=
    by simpa using (show ContinuousAt (fun t : ℝ => place x + t • v) 0 by fun_prop).tendsto
  exact h.eventually (valid_nhds hx)

lemma run_dil (x : Spot) (r : ℝ) (v : ℝ × V 4) (w : V 4) (t : ℝ) :
    run (x.dil r) (v,r • w) t = (run x (v,w) t).dil r := by
  unfold run
  change (⟨_,_, r • x.ζ + t • r • w⟩ : Spot) = ⟨_,_, r • (x.ζ + t • w)⟩
  rw [smul_add, smul_comm r]
  rfl

lemma run_shift [Period] (x : Spot) (v : Deck) (t : ℝ) :
    run x.shift v t = (run x v t).shift := by
  change readSpot x.side (place (x.later _) + _) = _
  rw [place_later, add_assoc, read_rise]
  rfl

/-- The differentials of two completions agree at the seam. -/
def Lined (f : Panel E) : Prop :=
  ∀ x, x.valid → x.seam → ∀ s, slope f (x.along s) = slope f x

lemma Lined.of_indep {f : Panel E}
    (h : ∀ x : Spot, ∀ s, f (x.along s) = f x) : Lined f := by
  intro x _ _ s
  have : look (x.along s).side f = look x.side f :=
    funext fun z => h (readSpot x.side z) s
  rw [slope, slope, this]
  rfl

namespace Law
variable [Period] {f : Panel E}

lemma slope_eq (hf : Law m f) (hc : Regular f) (hs : Lined f)
    {x y : Spot} {r : ℝ} (hx : x.valid) (hy : x.Link y r)
    (v : ℝ × V 4) (w : V 4) :
    slope f y (v,r • w) = (r ^ m) • slope f x (v,w) := by
  have cx := (hc x hx).line (v,w)
  have cy := (hc y (hy.valid hx)).line (v,r • w)
  cases hy with
  | seam s h => rw [hs _ hx h, one_smul, one_zpow, one_smul]
  | shift =>
      rw [one_smul] at cy
      rw [one_smul, one_zpow, one_smul]
      refine cy.unique (cx.congr_of_eventuallyEq ?_)
      filter_upwards [valid_run hx (v,w)] with t ht
      simp only [run_shift, hf.shift ht]
  | dil r hr =>
      refine cy.unique ((cx.const_smul (r ^ m)).congr_of_eventuallyEq ?_)
      filter_upwards [valid_run hx (v,w)] with t ht
      simp only [run_dil, hf.dil ht hr, Pi.smul_apply]

lemma horizon (hf : Law m f) (hc : Regular f) (hs : Lined f) : Law m (horiz f) := by
  intro x y r hx hy
  funext i
  have he : y.p.2 = x.p.2 := by cases hy <;> rfl
  rw [Pi.smul_apply, horiz, horiz, move, he]
  simpa only [smul_zero] using! hf.slope_eq hc hs hx hy (riding x.p.2 (Pi.single i 1)) 0

lemma vertical (hf : Law m f) (hc : Regular f) (hs : Lined f) :
    Law (m - 1) (vert f) := by
  intro x y r hx hy
  funext i
  rw [Pi.smul_apply, vert, vert]
  apply smul_right_injective _ hy.pos.ne'
  dsimp only
  rw [← map_smul, smul_smul, mul_comm r, ← zpow_add_one₀ hy.pos.ne', sub_add_cancel]
  convert hf.slope_eq hc hs hx hy 0 (Pi.single i 1) using 2
  exact Prod.ext (smul_zero _) rfl

end Law

namespace Ink

private def seated (z : Deck) : Deck := ((z.1.1,(WGeo.Ray.unit z.1.2).1),z.2)

private lemma seated_jet {x : Hy Spot} (hx : Ev x.unit) :
    AllJetAt b 1 (fun z => seated z - seated (place x)) (place x) :=
  dial_center (fun z hz => (contDiffAt_fst.fst.prodMk
    ((unit_cd (dial_ne hz).1).comp z contDiffAt_fst.snd)).prodMk contDiffAt_snd)
    (fun a _ => ⟨rise a, fun z => by rw [rise_add,rise_add]; rfl⟩) hx

private lemma riding_jet {x : Hy Spot} (hx : Ev x.unit) (v : V 4) :
    AllJetAt b 1 (fun z => riding (WGeo.Ray.unit z.1.2) v) (place x) := by
  apply dial_jet _ (fun a _ z => by rw [rise_add]) hx
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun z => (WGeo.Ray.unit z.1.2).1) z :=
    (unit_cd (dial_ne hz).1).comp (f := fun x => x.1.2) z contDiffAt_fst.snd
  have h' := (mulQL (packQ (space v) 0)).contDiff.comp_contDiffAt z h
  exact contDiffAt_const.prodMk h'

variable [HPeriod] {f : Hy (Panel E)}

lemma slope_jet (hf : Ink b A m f) {x : Hy Spot} (hx : Ev x.unit) :
    AllJetAt b A (look x.side (slope f)) (place x) := by
  have h : AllJetAt b A (fderiv ℝ (look x.side f)) (seated (place x)) := by
    simpa only [seated, place, unit_of_sphere] using (hf.jet x hx).fderiv
  exact h.comp_centered (seated_jet hx)

lemma horizon (hf : Ink b A m f) (hs : Ev (Lined f)) :
    Ink b A m (horiz f) where
  law := by
    filter_upwards [hf.law, hf.reg, hs] with _ hf hc hs
    exact hf.horizon hc hs
  jet x hx := AllJetAt.pi fun i =>
    ((hf.slope_jet hx).clm_apply ((riding_jet hx (Pi.single i 1)).prodMk
      (.zero (F := V 4)))).mono (by ugrow [])

lemma vertical (hf : Ink b A m f) (hs : Ev (Lined f)) :
    Ink b A (m-1) (vert f) where
  law := by
    filter_upwards [hf.law, hf.reg, hs] with _ hf hc hs
    exact hf.vertical hc hs
  jet _ hx := AllJetAt.pi fun i =>
    ((hf.slope_jet hx).clm_apply_const
      (c := (0,Pi.single i 1)) (.const _)).mono (by ugrow [])

lemma skew_entry (i j : Fin 3) :
    Ink b 1 1 (fun x => skew x.ζ i j) := by
  have h : Ink b 1 1 (fun x => space x.ζ) :=
    .pi fun k => covector.apply k.succ
  exact (fixed (-2 : ℝ)).times (h.dot (.fixed _))

lemma action {a : Hy (Panel ℝ)}
    (ha : Ink b 1 1 a) (hf : Ink b A m f)
    (sa : Ev (Lined a)) (sf : Ev (Lined f)) :
    Ink b A m (act a f) := by
  suffices Ink b A m (fun x => act a f x) from this
  simp only [act_expand]
  refine .add (.sum fun i _ => .sub ?_ ?_) (.sum fun i _ => .sum fun j _ => ?_)
  · simpa only [sub_self, zero_add] using
      ((ha.vertical sa).apply i).scale ((hf.horizon sf).apply i)
  · simpa only [add_sub_cancel] using
      ((ha.horizon sa).apply i).scale ((hf.vertical sf).apply i)
  · simpa only [sub_self, zero_add, add_sub_cancel] using
      (skew_entry i j).scale
        (((ha.vertical sa).apply i.succ).scale ((hf.vertical sf).apply j.succ))

end Ink

end

/-!
# Division in the radial ideal

For ADS ysetup. The radial set is defined by vanishing of the
empty half-wave dispersion and of the three boost symbols.
We do exact smooth symbol division: a symbol (order 1) vanishing
there is a combination of these constraints, with symbol coefficients
(order 0). We care about costs (jet estimates) and matching between
the two smooth completions, as expressed by `Ink`.

* Off the radial set we can divide using sums of squares.
* Near, we divide by integrating first derivatives along a homotopy;
  an explicit choice makes compatibility with the wall transparent.
* Also works if the constraint considered is just the dispersion.

All these statements for the empty dispersion will suffice to treat the
actual metric (indeed it has **the same** radial constraints up to invertible
recombination; see the applications).
-/

/-! ## The defining symbols -/

lemma TwoPi.lap {E : Type} {f : ESU → E} (hf : TwoPi f) {a : ℝ} (ha : Lap a) (p : ESU) :
    f (ESU.shift a p) = f p := by
  obtain ⟨n,rfl⟩ := ha
  exact (hf.periodic p.2).zsmul n p.1

lemma SmoothTwo.ext_cd {f : ESU → E} (hf : SmoothTwo f)
    {y : ℝ × V 4} (hy : y.2 ≠ 0) :
    ContDiffAt ℝ ∞ (lift f) y := by
  have h : CdAt (flat 4) S3 ∞ WGeo.Ray.unit y.2 := by
    rw [funext unit_eq]; exact sph.cdAt_toSph hy
  have h' : CdAt (line ×ᵐ flat 4) ESU ∞ (Prod.map id WGeo.Ray.unit) y :=
    (reg_line _).prodMap (N := flat 4) (P := S3) y h
  have h'' := hf.cm.cmAt.comp (M := line ×ᵐ flat 4) y h'
  exact (cmAt_iff_contDiffAt (line ×ᵐ flat 4)).mp h''

lemma SmoothTwo.ink [Request] [Design] [Scene] {f : ESU → E} (hf : SmoothTwo f) :
    Ink b 1 0 (fun x => f x.p) where
  law := .of_forall (by
    intro _ x y r _ h
    rw [zpow_zero, one_smul]
    cases h with
    | shift => exact hf.per.per _
    | _ => rfl)
  jet _ hx :=
    dial_jet (f := fun z => lift f z.1)
      (fun z hz => (hf.ext_cd (dial_ne hz).1).comp z contDiffAt_fst)
      (by intro a ha z; rw [rise_add]; exact hf.per.lap ha (z.1.1, WGeo.Ray.unit _)) hx

def sigil (k : ZIdx) (x : Spot) : ℝ := x.ζ ⬝ᵥ Z k x.p

def badge (x : Spot) : V 3 := boosts x.p x.ζ

lemma ink_sigil [Request] [Design] [Scene] (k : ZIdx) : Ink b 1 1 (sigil k) :=
  Ink.covector.dot (Z_smooth k).ink

lemma ink_badge [Request] [Design] [Scene] : Ink b 1 1 badge :=
  .pi fun i => ink_sigil (.boost i)

lemma badge_lap {a : ℝ} (ha : Lap a) (x : Spot) :
    badge (x.later a) = badge x := by
  funext i
  exact congrArg (x.ζ ⬝ᵥ ·) ((Z_smooth (.boost i)).per.lap ha x.p)

lemma badge_dil (x : Spot) (r : ℝ) : badge (x.dil r) = r • badge x :=
  funext fun i => smul_dotProduct r x.ζ (Z (.boost i) x.p)

lemma badge_cd (s : Bool) {z : Deck} (hz : z.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (look s badge) z :=
  contDiffAt_pi.mpr fun i =>
    contDiffAt_snd.dotProduct (((Z_smooth (.boost i)).ext_cd hz).comp z contDiffAt_fst)

def chalk (s : Sense) (x : Spot) : ℝ := free s x.p x.ζ

section

variable [DispersionAPI]

lemma eta_disp : Dispersion ESU.eta := DispersionAPI.dispersion.self_of_nhds

lemma chalk_cd (s : Sense) (u : Bool) {z : Deck} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (look u (chalk s)) z :=
  (eta_disp.smooth s _ hz).comp (f := fun z : Deck => (ESU.eta,z.2)) z
    (contDiffAt_const.prodMk contDiffAt_snd)

lemma chalk_dil (s : Sense) (x : Spot) {r : ℝ} (hr : 0 < r) :
    chalk s (x.dil r) = r * chalk s x :=
  dPi_smul _ _ _ hr

lemma ink_chalk [HPeriod] (s : Sense) : Ink b 1 1 (chalk s) where
  law := .of_forall (by
    intro _ x y r _ h
    rw [zpow_one]
    cases h with
    | dil r hr => exact chalk_dil _ _ hr
    | _ => rw [one_smul]; rfl)
  jet _ hx :=
    dial_jet (f := look true (chalk s)) (fun _ hz => chalk_cd _ _ (dial_ne hz).2)
      (by intro _ _ z; rw [rise_add]; rfl) hx

lemma chalk_zero (s : Sense) (x : Spot) :
    chalk s x = 0 ↔ x.ζ 0 = -(s.val * rad (space x.ζ)) := by
  rw [chalk, free, eta_disp.zero, rootCov, hroot_eta]
  exact ⟨fun h => congrFun h 0, fun h => by rw [← h, vecT_space]⟩

end

/-- A convenient open conic neighborhood of the characteristic. -/
def Lit (s : Sense) (ζ : V 4) : Prop :=
  |s.val * (-ζ 0) - rad (space ζ)| < rad (space ζ) / 2

lemma lit_nhds {s : Sense} {ζ : V 4} (h : Lit s ζ) : ∀ᶠ p in 𝓝 ζ, Lit s p :=
  have hc : Continuous (fun ζ : V 4 => rad (space ζ)) :=
    continuous_rad.comp (by unfold space; fun_prop)
  (isOpen_lt ((continuous_const.mul (continuous_apply _).neg).sub hc).abs
    (hc.div_const 2)).mem_nhds h

lemma Lit.nz {s : Sense} {ζ : V 4} (h : Lit s ζ) : space ζ ≠ 0 :=
  rad_pos_iff.mp (by
    have h' := (abs_nonneg _).trans_lt h
    linarith only [h'])

lemma Lit.high {s : Sense} {ζ : V 4} (h : Lit s ζ) : ‖ζ‖/100 < |ζ 0| := by
  have ha : _ ≤ |ζ 0| :=
    le_trans (le_abs_self (s.val * (-ζ 0))) (by simp)
  have hb : rad (space ζ) < 2 * |ζ 0| := by linarith only [ha, (abs_lt.mp h).1]
  have hc : ‖ζ‖ ≤ 2 * |ζ 0| :=
    by
      nth_rw 1 [← vecT_space ζ]
      exact vecT_le (by linarith only [abs_nonneg (ζ 0)])
        ((norm_le_rad _).trans hb.le)
  linarith only [hb,hc,rad_nonneg (space ζ)]

lemma Lit.eqn [DispersionAPI] {s : Sense} {ζ : V 4} (h : Lit s ζ) (g : Mat 4 4) :
    dPi g s ζ = s.val * (-ζ 0) - hroot g s (space ζ) :=
  dPi_cone _ _ _ (h.le.trans (by linarith only [rad_nonneg (space ζ)]))

lemma Lit.chalk [DispersionAPI] {s : Sense} {x : Spot} (h : Lit s x.ζ) :
    chalk s x = s.val * (-x.ζ 0) - rad (space x.ζ) := by
  rw [Rays.chalk, free, h.eqn, hroot_eta]

lemma lit_chalk [DispersionAPI] {s : Sense} {x : Spot} (hx : x.valid) (h : chalk s x = 0) :
    Lit s x.ζ := by
  have h₀ := (chalk_zero ..).mp h
  have hn : space x.ζ ≠ 0 := fun e => hx (by
    rw [← vecT_space x.ζ, h₀, e, rad_zero, mul_zero, neg_zero, vecT_zero_zero])
  rw [Lit, h₀, neg_neg, ← mul_assoc, ← sq, val_sq, one_mul, sub_self, abs_zero]
  exact half_pos (rad_pos_iff.mpr hn)

/-- Spatial direction corresponding to a half-wave covector in the empty metric. -/
def bearing (s : Sense) (x : Spot) : V 3 :=
  s.val • dir (space x.ζ)

def tone (s : Sense) (x : Spot) : ℝ :=
  s.val * rad (space x.ζ)

lemma tone_bearing (s : Sense) (x : Spot) :
    tone s x • bearing s x = space x.ζ := by
  rw [tone, bearing, smul_smul, mul_right_comm, ← sq, val_sq, one_mul, rad_smul_dir]

lemma empty_form (s : Sense) (x : Spot) :
    tone s x • vecT (-1) (bearing s x) = vecT (-(tone s x)) (space x.ζ) := by
  rw [← vecT_smul, mul_neg_one, tone_bearing]

lemma rad_bearing (s : Sense) {x : Spot} (h : space x.ζ ≠ 0) :
    rad (bearing s x) = 1 := by
  rw [bearing, rad_smul, Sense.abs_val, one_mul, rad_dir h]

lemma tone_ne (s : Sense) {x : Spot} (h : space x.ζ ≠ 0) : tone s x ≠ 0 :=
  mul_ne_zero (val_ne s) (rad_pos_iff.mpr h).ne'

lemma badge_at_chalk_zero [DispersionAPI] {s : Sense} {x : Spot}
    (h : chalk s x = 0) :
    badge x = tone s x • beta x.p (bearing s x) := by
  funext i
  rw [Pi.smul_apply, beta, ← smul_dotProduct, empty_form, tone,
    ← (chalk_zero ..).mp h, vecT_space]
  rfl

lemma beta_at_zero [DispersionAPI] {s : Sense} {x : Spot} (hx : x.valid)
    (h : chalk s x = 0) (hb : badge x = 0) :
    beta x.p (bearing s x) = 0 := by
  rw [badge_at_chalk_zero h] at hb
  exact (smul_eq_zero.mp hb).resolve_left (tone_ne _ (lit_chalk hx h).nz)

namespace Division

/-- Constraint vector (dispersion alone if `joint` is false). -/
def test (s : Sense) (joint : Bool) (x : Spot) : V 4 :=
  vecT (chalk s x) (if joint then badge x else 0)

lemma test_zero (s : Sense) (j : Bool) (x : Spot) :
    test s j x = 0 ↔ chalk s x = 0 ∧ (j = true → badge x = 0) := by
  constructor
  · intro h
    refine ⟨congrFun h 0, fun hj => ?_⟩
    rw [test, ite_eq_left hj] at h
    have e := congrArg space h
    rw [space_vecT] at e
    exact e
  · rintro ⟨hc,hb⟩
    rw [test,hc]
    split
    · rw [hb (by assumption), vecT_zero_zero]
    · exact vecT_zero_zero

lemma test_lap {a : ℝ} (ha : Lap a) (s : Sense) (j : Bool) (x : Spot) :
    test s j (x.later a) = test s j x := by
  rw [test, badge_lap ha]
  rfl

lemma test_cd [DispersionAPI] (s : Sense) (j u : Bool) {z : Deck} (hz : z ∈ dial) :
    ContDiffAt ℝ ∞ (look u (test s j)) z := by
  refine cd_vecT (chalk_cd s u (dial_ne hz).2) ?_
  cases j
  · exact contDiffAt_const
  · exact badge_cd u (dial_ne hz).1

lemma test_ink [DispersionAPI] [Request] [Design] [Scene] (s : Sense) (j : Bool) :
    Ink b 1 1 (test s j) := by
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact ink_chalk s
  | succ i =>
    simp only [test, vecT_succ]
    cases j
    · exact Ink.zero
    · exact ink_badge.apply i

/-! ### Near the zero set -/

structure Basin (s : Sense) (j : Bool) (x : Spot) : Prop where
  lit : Lit s x.ζ
  corner_ne : j = true → corner x.p (bearing s x) ≠ 0

lemma Basin.of_zero [DispersionAPI] {s : Sense} {j : Bool} {x : Spot}
    (hx : x.valid) (h : test s j x = 0) : Basin s j x := by
  obtain ⟨hc,hb⟩ := (test_zero ..).mp h
  have hl := lit_chalk hx hc
  refine ⟨hl, fun hj h₀ => ?_⟩
  have he := corner_eq (rad_bearing s hl.nz) x.p
  rw [beta_at_zero hx hc (hb hj), h₀, rad_zero] at he
  norm_num at he

lemma polar_lap {a : ℝ} (ha : Lap a) (t : ℝ) (n : V 3) :
    polar (t+a) n = polar t n := by
  rw [polar, ha.sin, ha.cos]; rfl

lemma corner_lap {a : ℝ} (ha : Lap a) (p : ESU) (n : V 3) :
    corner (ESU.shift a p) n = corner p n := by
  rw [corner, foot, polar, Real.sin_neg, Real.cos_neg, ESU.shift, ha.sin, ha.cos,
    corner, foot, polar, Real.sin_neg, Real.cos_neg]

lemma Basin.lap {a : ℝ} (ha : Lap a) {s : Sense} {j : Bool} {x : Spot} :
    Basin s j (x.later a) ↔ Basin s j x := by
  have e : corner (x.later a).p (bearing s (x.later a)) = corner x.p (bearing s x) :=
    corner_lap ha _ _
  exact ⟨fun h => ⟨h.lit, fun hj => e ▸ h.corner_ne hj⟩,
    fun h => ⟨h.lit, fun hj => e.symm ▸ h.corner_ne hj⟩⟩

/-! Some ambient calculus. -/
section

variable {e : E}

lemma cd_pack {n : E → V 3} {t : E → ℝ}
    (hn : ContDiffAt ℝ ∞ n e) (ht : ContDiffAt ℝ ∞ t e) :
    ContDiffAt ℝ ∞ (fun y => packQ (n y) (t y)) e := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.lastCases with
  | last => exact ht
  | cast i => simp only [packQ_castSucc]; exact contDiffAt_pi.mp hn i

lemma cd_mul {f g : E → V 4}
    (hf : ContDiffAt ℝ ∞ f e) (hg : ContDiffAt ℝ ∞ g e) :
    ContDiffAt ℝ ∞ (fun y => mulQ (f y) (g y)) e :=
  (mulQL.contDiff.comp_contDiffAt e hf).clm_apply hg

lemma cd_polar {n : E → V 3} {t : E → ℝ}
    (ht : ContDiffAt ℝ ∞ t e) (hn : ContDiffAt ℝ ∞ n e) :
    ContDiffAt ℝ ∞ (fun y => polar (t y) (n y)) e :=
  cd_pack (ht.sin.smul hn) ht.cos

lemma cd_unit {f : E → V 4} (hf : ContDiffAt ℝ ∞ f e) (hn : f e ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (WGeo.Ray.unit (f y)).1) e :=
  (unit_cd hn).comp (f := f) e hf

lemma cd_dir {k : ℕ} {f : E → V k} (hf : ContDiffAt ℝ ∞ f e) (hn : f e ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => dir (f y)) e :=
  (contDiffAt_dir hn).comp e hf

structure SmoothAt (f : E → Spot) (e : E) : Prop where
  time : ContDiffAt ℝ ∞ (fun y => (f y).p.1) e
  pos : ContDiffAt ℝ ∞ (fun y => (f y).p.2.1) e
  freq : ContDiffAt ℝ ∞ (fun y => (f y).ζ) e

namespace SmoothAt
variable {f : E → Spot}

lemma deck (hf : SmoothAt f e) :
    ContDiffAt ℝ ∞ (fun y => place (f y)) e :=
  (hf.time.prodMk hf.pos).prodMk hf.freq

lemma view (hf : SmoothAt f e) (hv : (f e).valid) : SmoothAt (fun y => (f y).view) e :=
  ⟨hf.time,hf.pos,cd_dir hf.freq hv⟩

lemma read {g : E → Deck} (hg : ContDiffAt ℝ ∞ g e) (hne : (g e).1.2 ≠ 0) (u : Bool) :
    SmoothAt (fun y => readSpot u (g y)) e :=
  ⟨hg.fst.fst, cd_unit hg.fst.snd hne, hg.snd⟩

lemma xy (hf : SmoothAt f e) : ContDiffAt ℝ ∞ (fun y => x (f y).p) e :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mp hf.pos i.castSucc

lemma cd_bearing (hf : SmoothAt f e) (hn : space (f e).ζ ≠ 0) (s : Sense) :
    ContDiffAt ℝ ∞ (fun y => bearing s (f y)) e :=
  (contDiffAt_const (c := s.val)).smul (cd_dir (cd_space hf.freq) hn)

lemma cd_tone (hf : SmoothAt f e) (hn : space (f e).ζ ≠ 0) (s : Sense) :
    ContDiffAt ℝ ∞ (fun y => tone s (f y)) e :=
  contDiffAt_const.mul ((contDiffAt_rad hn).comp (g := rad) e (cd_space hf.freq))

lemma cd_corner (hf : SmoothAt f e) {n : E → V 3} (hn : ContDiffAt ℝ ∞ n e) :
    ContDiffAt ℝ ∞ (fun y => corner (f y).p (n y)) e :=
  contDiffAt_pi.mp (cd_mul (cd_polar hf.time.neg hn) hf.pos) 3

lemma basin_open (hf : SmoothAt f e) {s : Sense} {j : Bool} (hb : Basin s j (f e)) :
    ∀ᶠ y in 𝓝 e, Basin s j (f y) := by
  have l := hf.freq.continuousAt.eventually (lit_nhds hb.lit)
  by_cases hj : j = true
  · have c := hf.cd_corner (hf.cd_bearing hb.lit.nz s)
    filter_upwards [l, c.continuousAt.eventually_ne (hb.corner_ne hj)] with y l c
    exact ⟨l, fun _ => c⟩
  · exact l.mono fun _ l => ⟨l,fun h => (hj h).elim⟩

end SmoothAt
end

def size (s : Sense) (j : Bool) (x : Spot) := test s j x ⬝ᵥ test s j x

lemma size_cd [DispersionAPI] (s : Sense) (j u : Bool) {z : Deck} (hz : z ∈ dial) :
    ContDiffAt ℝ ∞ (look u (size s j)) z :=
  (test_cd s j u hz).dotProduct (test_cd s j u hz)

structure Cutoff (s : Sense) (j : Bool) (δ : ℝ) : Prop where
  pos : 0 < δ
  at_unit {x} : x.unit → size s j x ≤ δ → Basin s j x

lemma exists_cutoff [DispersionAPI] (s : Sense) (j : Bool) :
    ∃ δ, Cutoff s j δ := by
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u, ∀ z ∈ dial,
      size s j (readSpot u z) ≤ δ → Basin s j (readSpot u z) := by
    refine eventually_all.mpr fun u =>
      compact_dial.eventually_forall_of_forall_eventually fun z hz => ?_
    by_cases h₀ : test s j (readSpot u z) = 0
    · have sm : SmoothAt (readSpot u) z := .read contDiffAt_id (dial_ne hz).1 _
      filter_upwards [continuousAt_snd.eventually
        (sm.basin_open (.of_zero (dial_ne hz).2 h₀))] with y hy
      exact fun _ => hy
    · have hp : 0 < size s j (readSpot u z) := by
        rw [size, ← rad_sq]
        exact sq_pos_of_pos (rad_pos_iff.mpr h₀)
      have hc := (size_cd s j u hz).continuousAt
      have hc' : ContinuousAt (look u (size s j) ∘ Prod.snd) ((0 : ℝ),z) :=
        ContinuousAt.comp hc continuousAt_snd
      filter_upwards [continuousAt_fst.eventually_lt hc' hp] with y hy
      exact fun h => (hy.not_ge h).elim
  obtain ⟨δ,hδ,hp⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨δ,hp, fun {x} hx hx' => ?_⟩
  obtain ⟨a,ha,hz⟩ := hit_dial hx
  have h₀ := hδ x.side _ hz
  rw [read_rise, readSpot_place, Basin.lap ha, size, test_lap ha] at h₀
  exact h₀ hx'

/-! ### Homotopy -/

/-- Convert a pair (dispersion, boost) to a normalized boost displacement. -/
def kick (s : Sense) (y : Spot) (u : V 4) : V 3 :=
  (tone s y)⁻¹ • (space u +
    (s.val * u 0) • (Real.cos y.p.1 • x y.p))

def slide (p : ESU) (n b : V 3) : ESU :=
  (slideTime p n b, WGeo.Ray.unit (slideSpace p n b))

def via (s : Sense) (j : Bool) (x : Spot) (u : V 4) : Spot where
  side := x.side
  p := if j then slide x.p (bearing s x) (kick s x u) else x.p
  ζ := vecT (x.ζ 0 + s.val * u 0) (space x.ζ)

/-- Start from the normalized point, and normalize again at the end. -/
def path (s : Sense) (j : Bool) (x : Spot) (u : V 4) : Spot :=
  (via s j x.view u).view

variable {s : Sense} {j : Bool} {y : Spot}

lemma time_correct [DispersionAPI] (h : Lit s y.ζ) :
    y.ζ 0 + s.val * chalk s y = -(tone s y) := by
  rw [h.chalk, tone, mul_sub, ← mul_assoc, ← sq, val_sq, one_mul,
    ← add_sub_assoc, add_neg_cancel, zero_sub]

lemma via_freq [DispersionAPI] (h : Lit s y.ζ) :
    (via s j y (test s j y)).ζ = tone s y • vecT (-1) (bearing s y) := by
  rw [empty_form, ← time_correct h]
  rfl

lemma beta_shift [DispersionAPI] (h : Lit s y.ζ) :
    tone s y • beta y.p (bearing s y) =
      badge y + (s.val * chalk s y) • (Real.cos y.p.1 • x y.p) := by
  funext i
  rw [Pi.smul_apply, beta, ← smul_dotProduct, empty_form, ← time_correct h, Pi.add_apply]
  change _ = (y.ζ ⬝ᵥ boost y.p i) + _
  rw [boost, dot_vecT, vecT_zero, space_vecT, dot_vecT,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma kick_eq [DispersionAPI] (h : Lit s y.ζ) :
    kick s y (test s true y) = beta y.p (bearing s y) := by
  rw [kick, test, space_vecT, vecT_zero, ite_eq_left rfl, ← beta_shift h,
    smul_smul, inv_mul_cancel₀ (tone_ne _ h.nz), one_smul]

lemma slide_space_ne {p : ESU} {n : V 3} (hn : rad n = 1)
    (hc : corner p n ≠ 0) (b : V 3) : slideSpace p n b ≠ 0 :=
  rad_pos_iff.mp ((abs_pos.mpr hc).trans_le (slideSpace_rad p hn b))

lemma slide_beta {p : ESU} {n : V 3} (hn : rad n = 1)
    (hc : corner p n ≠ 0) : beta (slide p n (beta p n)) n = 0 := by
  obtain ⟨a,ha⟩ := slideSpace_beta hn hc
  apply (beta_zero hn _).mpr
  unfold slide
  rw [unit_val (slide_space_ne hn hc _), dir, ha, smul_smul]
  exact ⟨_,rfl⟩

lemma test_via [DispersionAPI] (h : Basin s j y) :
    test s j (via s j y (test s j y)) = 0 := by
  let z := via s j y (test s j y)
  have hs : space z.ζ = space y.ζ := space_vecT ..
  have hc : chalk s z = 0 := (chalk_zero ..).mpr (by rw [hs]; exact time_correct h.lit)
  refine (test_zero _ _ z).mpr ⟨hc, fun hj => ?_⟩
  subst j
  have hp : z.p = slide y.p (bearing s y) (beta y.p (bearing s y)) := by
    rw [← kick_eq h.lit]; rfl
  have he : bearing s z = bearing s y := by rw [bearing, hs]; rfl
  rw [badge_at_chalk_zero hc, hp, he, slide_beta (rad_bearing _ h.lit.nz) (h.corner_ne rfl),
    smul_zero]

lemma Basin.valid (h : Basin s j y) (u : V 4) : (via s j y u).valid :=
  fun hz => h.lit.nz
    (show _ from (space_vecT ..).symm.trans (congrArg space hz))

lemma path_unit (h : Basin s j y.view) (u : V 4) : (path s j y u).unit :=
  Spot.view_unit (h.valid _)

lemma test_path [DispersionAPI] (h : Basin s j y.view) :
    test s j (path s j y (test s j y.view)) = 0 := by
  obtain ⟨hc,hb⟩ := (test_zero ..).mp (test_via h)
  have hr := inv_pos.mpr (rad_pos_iff.mpr (h.valid (test s j y.view)))
  refine (test_zero ..).mpr ⟨(chalk_dil _ _ hr).trans (by rw [hc,mul_zero]), fun hj => ?_⟩
  exact (badge_dil _ _).trans (by rw [hb hj, smul_zero])

lemma via_zero (s : Sense) (j : Bool) (x : Spot) : via s j x 0 = x := by
  have hk : kick s x 0 = 0 := by
    have hz : space (0 : V 4) = 0 := rfl
    rw [kick,hz,Pi.zero_apply,mul_zero,zero_smul,add_zero,smul_zero]
  simp [via,hk,slide,slideTime_zero,slideSpace_zero,vecT_space]

lemma path_zero (s : Sense) (j : Bool) (x : Spot) : path s j x 0 = x.view := by
  simp [path, via_zero, Spot.view]

lemma path_wall (h : Basin s j y.view) (hw : ESU.z y.p = 0) (u : V 4) :
    ESU.z (path s j y u).p = 0 := by
  cases j
  · exact hw
  have hn := rad_bearing s h.lit.nz
  change reQ (WGeo.Ray.unit (slideSpace _ _ _)).1 = 0
  rw [unit_val (slide_space_ne hn (h.corner_ne rfl) _), dir, reQ_smul, slideSpace_wall _ hn,
    show z y.view.p = 0 from hw, mul_zero]

lemma kick_lap {a : ℝ} (ha : Lap a) (s : Sense) (y : Spot) (u : V 4) :
    kick s (y.later a) u = kick s y u := by
  rw [kick, Spot.later, ESU.shift, ha.cos]; rfl

lemma slide_lap {a : ℝ} (ha : Lap a) (p : ESU) (n b : V 3) :
    slide (ESU.shift a p) n b = ESU.shift a (slide p n b) := by
  rw [slide, slideTime, corner_lap ha, slideSpace, ESU.shift, polar_lap ha, add_sub_right_comm]
  rfl

lemma path_lap {a : ℝ} (ha : Lap a) (s : Sense) (j : Bool) (y : Spot) (u : V 4) :
    path s j (y.later a) u = (path s j y u).later a := by
  cases j
  · rfl
  change (via s true (y.view.later a) u).view = _
  rw [via, ite_eq_left rfl, kick_lap ha, Spot.later, slide_lap ha]
  rfl

lemma wall_of_seam (h : Lit s y.view.ζ) (hs : y.seam) : ESU.z y.p = 0 := by
  rcases hs with h|h'
  · exact h
  exfalso
  apply h.high.not_ge
  dsimp only [Spot.view, dir]
  rw [Pi.smul_apply, norm_smul, mul_div_assoc, smul_eq_mul,
    abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)

lemma path_link [Request] [Design] [Moment] (h : Basin s j y.view)
    {r : ℝ} {z : Spot} (hz : y.Link z r) (u : V 4) :
    (path s j y u).Link (path s j z u) 1 := by
  cases hz with
  | dil r hr =>
    unfold path
    rw [Spot.view_dil y hr]
    have e (x : Spot) : x.dil 1 = x := by simp [Spot.dil]
    simpa only [e] using
      (Spot.Link.dil (x := (via s j y.view u).view) _ zero_lt_one)
  | shift =>
    change Spot.Link _ (path s j (y.later _) u) 1
    rw [path_lap lap_len]
    exact .shift
  | seam b hs =>
    exact .seam b (.inl (path_wall h (wall_of_seam h.lit hs) u))

namespace SmoothAt

variable {e : E} {f : E → Spot} {u : E → V 4}

lemma kick_cd (hf : SmoothAt f e) (hu : ContDiffAt ℝ ∞ u e)
    (h : Lit s (f e).ζ) :
    ContDiffAt ℝ ∞ (fun y => kick s (f y) (u y)) e :=
  ((hf.cd_tone h.nz s).inv (tone_ne _ h.nz)).smul
    ((cd_space hu).add (((contDiffAt_const (c := s.val)).mul (contDiffAt_pi.mp hu 0)).smul
      (hf.time.cos.smul hf.xy)))

lemma via_cd (hf : SmoothAt f e) (hu : ContDiffAt ℝ ∞ u e)
    (h : Basin s j (f e)) :
    SmoothAt (fun y => via s j (f y) (u y)) e := by
  have hn := hf.cd_bearing h.lit.nz s
  have hb := hf.kick_cd hu h.lit
  have hd := hn.dotProduct hb
  refine ⟨?_, ?_, cd_vecT ((contDiffAt_pi.mp hf.freq 0).add
    (contDiffAt_const.mul (contDiffAt_pi.mp hu 0))) (cd_space hf.freq)⟩
  · cases j
    · exact hf.time
    exact hf.time.sub (hd.div (hf.cd_corner hn) (h.corner_ne rfl)).arctan
  · cases j
    · exact hf.pos
    exact cd_unit (hf.pos.add (cd_mul (cd_polar hf.time hn)
      (cd_pack (hb.sub (hd.smul hn)) contDiffAt_const)))
      (slide_space_ne (rad_bearing s h.lit.nz) (h.corner_ne rfl) _)

lemma path_cd (hf : SmoothAt f e) (hu : ContDiffAt ℝ ∞ u e)
    (hv : (f e).valid) (h : Basin s j (f e).view) :
    SmoothAt (fun y => path s j (f y) (u y)) e :=
  ((hf.view hv).via_cd hu h).view (h.valid _)

end SmoothAt

def child (s : Sense) (j : Bool) (z : Deck × V 4) : Deck :=
  place (path s j (readSpot true z.1) z.2)

variable {δ : ℝ}

lemma child_jet [DispersionAPI] (cut : Cutoff s j δ)
    {x : Hy Spot} (hx : Ev x.unit) (hd : Ev (size s j x ≤ δ))
    {u : Hy (V 4)} (hu : ‖u‖ ≲[.base] 1) :
    AllJetAt .base 1 (fun z => child s j z - child s j (place x,u)) (place x,u) := by
  obtain ⟨a,ha⟩ := ev_exists.mp (hx.mono fun h => hit_dial h)
  obtain ⟨R,hR⟩ := bound_one_iff.mp (Budget.bound_base.mp hu)
  let k := dial ∩ (look true (size s j)) ⁻¹' Iic δ
  have hc : IsCompact k :=
    compact_dial.of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed
        (fun _ hz => (size_cd s j true hz).continuousAt.continuousWithinAt)
        compact_dial.isClosed isClosed_Iic) inter_subset_left
  have sm (z : Deck × V 4) (hz : z.1 ∈ k) : ContDiffAt ℝ ∞ (child s j) z := by
    have hz' : (readSpot true z.1).unit := hz.1.2
    exact ((SmoothAt.read contDiffAt_fst (dial_ne hz.1).1 true).path_cd
      contDiffAt_snd hz'.valid (by
        rw [Spot.view_eq hz']; exact cut.at_unit hz' hz.2)).deck
  have h : AllJetAt .base 1 (child s j) ((rise a,0) + (place x,u)) := by
    refine .of_compact (hc.prod (isCompact_closedBall 0 R)) (fun z hz => sm z hz.1) ?_
    filter_upwards [ha,hR,hd] with _ ha hR hd
    rw [Prod.mk_add_mk, zero_add]
    refine ⟨⟨ha.2,?_⟩, mem_closedBall_zero_iff.mpr ((le_abs_self _).trans hR)⟩
    change size s j (readSpot x.side (rise a + place x)) ≤ δ
    rw [read_rise, readSpot_place, size, test_lap ha.1]
    exact hd
  refine ((h.comp_add_left _).sub (.const h.val)).congr ?_
  filter_upwards [ha] with _ ha
  exact Eventually.of_forall (by
    rintro ⟨z,v⟩
    simp only [Prod.mk_add_mk, zero_add, child, read_rise, path_lap ha.1, place_later,
      add_sub_add_left_eq_sub])

/-! ### Localized family -/

def bump (δ r : ℝ) := Real.smoothTransition (2 - 2*δ⁻¹*r)

lemma bump_off (hp : 0 < δ) {r : ℝ} (h : δ < r) : bump δ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have h₀ := mul_le_mul_of_nonneg_left h.le (inv_pos.mpr hp).le
    rw [inv_mul_cancel₀ hp.ne'] at h₀
    rw [mul_assoc]; linarith only [h₀])

lemma bump_on (hp : 0 < δ) {r : ℝ} (h : r ≤ δ/2) : bump δ r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h₀ := mul_le_mul_of_nonneg_left h (inv_pos.mpr hp).le
    rw [← mul_div_assoc, inv_mul_cancel₀ hp.ne'] at h₀
    rw [mul_assoc]; linarith only [h₀])

lemma denom_lb (hp : 0 < δ) {r : ℝ} (h : 0 ≤ r) :
    min (δ/2) 1 ≤ bump δ r + r := by
  rcases le_total r (δ/2) with h'|h'
  · rw [bump_on hp h']
    exact (min_le_right ..).trans (le_add_of_nonneg_right h)
  · exact (min_le_left ..).trans (h'.trans
      (le_add_of_nonneg_left (Real.smoothTransition.nonneg _)))

def gate (s : Sense) (j : Bool) (δ : ℝ) (x : Spot) : ℝ :=
  bump δ (size s j x.view)

def thread (s : Sense) (j : Bool) (δ : ℝ) (f : Panel ℝ) (x : Spot) (u : V 4) : ℝ :=
  gate s j δ x * f (path s j x u)

lemma jet_center (x : Hy E) : AllJetAt b 1 (fun y => y - x) x := by
  have h : AllJetAt b 1 (fun y => y) (-x + x) :=
    .id (by simp only [neg_add_cancel, norm_zero]; exact .const _)
  simpa only [neg_add_eq_sub] using h.comp_add_left (-x)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.pull_fst {f : Hy (E → G)} {x : Hy E}
    (hf : AllJetAt b A f x) (y : Hy F) :
    AllJetAt b A (fun z => f z.1) (x,y) :=
  AllJetAt.comp_centered (f := Prod.fst) hf (jet_center (x,y)).fst

abbrev Family := Spot → V 4 → ℝ

def starLook (s : Bool) (f : Family) (z : Deck × V 4) : ℝ :=
  f (readSpot s z.1) z.2

structure Weave [HPeriod] (A : Hy ℝ) (f : Hy Family) : Prop where
  same : Ev (∀ (x y : Spot) (r : ℝ), x.valid → x.Link y r → f y = f x)
  jet (x : Hy Spot) (hx : Ev x.unit) (u : Hy (V 4)) (hu : ‖u‖ ≲[.base] 1) :
    AllJetAt .base A (starLook x.side f) (place x,u)

lemma gate_basin (cut : Cutoff s j δ) {x : Spot} (hx : x.valid)
    (hn : gate s j δ x ≠ 0) : Basin s j x.view :=
  cut.at_unit (Spot.view_unit hx) (le_of_not_gt (fun h => hn (bump_off cut.pos h)))

section
variable [DispersionAPI] [Request] [Design] [Scene]

lemma size_ink (s : Sense) (j : Bool) : Ink .base 1 0 (fun x => size s j x.view) :=
  (test_ink s j).view.dot (test_ink s j).view

lemma gate_ink (s : Sense) (j : Bool) (δ : ℝ) : Ink .base 1 0 (gate s j δ) :=
  ((Ink.fixed (2:ℝ)).sub ((Ink.fixed _).mul (size_ink s j))).transition

lemma path_jet (cut : Cutoff s j δ) {f : Hy (Panel ℝ)} (hf : Ink .base A 1 f)
    {x : Hy Spot} (hx : Ev x.unit) (hd : Ev (size s j x ≤ δ))
    {u : Hy (V 4)} (hu : ‖u‖ ≲[.base] 1) :
    AllJetAt .base A (fun z : Deck × V 4 => f (path s j (readSpot x.side z.1) z.2))
      (place x,u) := by
  have vun : Ev (path s j x u).unit := by
    filter_upwards [hx, hd] with _ hx hd
    exact path_unit (by rw [Spot.view_eq hx]; exact cut.at_unit hx hd) _
  have ch (b : Bool) (z : Deck × V 4) :
      child s j z = place (path s j (readSpot b z.1) z.2) := rfl
  have h : AllJetAt .base A (look x.side f) (child s j (place x,u)) := by
    refine (hf.jet _ vun).congr_point (.of_forall ?_)
    intro _
    rw [ch x.side, readSpot_place]
  refine (h.comp_centered (child_jet cut hx hd hu)).congr (.of_forall ?_)
  intro _
  exact Eventually.of_forall fun z =>
    (look_place (path s j (readSpot x.side z.1) z.2) f).symm

lemma thread_weave (cut : Cutoff s j δ) {f : Hy (Panel ℝ)} (hf : Ink .base A 1 f) :
    Weave A (thread s j δ f) where
  same := by
    filter_upwards [hf.law,(gate_ink s j δ).law] with _ hf hg
    intro x y r hx hxy
    funext u
    rw [thread, thread, hg.same hx hxy]
    by_cases hz : gate s j δ x = 0
    · simp [hz]
    have h := gate_basin cut hx hz
    rw [hf (path_unit h u).valid (path_link h hxy u), one_zpow, one_smul]
  jet x hx u hu := by
    rcases ev_or.mp (.of_forall (le_or_gt (size s j x) δ)) with h|h
    · exact ((((gate_ink s j δ).jet x hx).pull_fst u).mul
        (path_jet cut hf hx h hu)).mono (by ugrow [])
    refine AllJetAt.zero.congr ?_
    filter_upwards [hx,h, ((((size_ink s j).jet x hx).pull_fst u) 1).cd] with _ hx h hc
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
      (by simpa only [look, readSpot_place, Spot.view_eq hx] using h))] with z hz
    rw [starLook, thread, gate]
    exact mul_eq_zero_of_left (bump_off cut.pos hz) _

end

/-! ### Extracting the coefficients -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fderiv_second {f : Hy (E × F → G)} {x : Hy (E × F)}
    (hf : AllJetAt b A f x) :
    AllJetAt b A (fun z => fderiv ℝ (fun v => f (z.1,v)) z.2) x := by
  refine (hf.fderiv.map ((ContinuousLinearMap.inr ℝ E F).precomp G)).congr ?_
  filter_upwards [(hf 1).cd] with _ hc
  filter_upwards [hc.eventually (by simp)] with z hz
  have hp : HasFDerivAt (fun v => (z.1,v)) (.inr ℝ E F) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun v => (z.1,v)) _ hp).fderiv

namespace Weave

open MeasureTheory

def back (f : V 4 → ℝ) (u : V 4) : V 4 →L[ℝ] ℝ :=
  -(∫ t in Icc (0 : ℝ) 1, fderiv ℝ f (t • u))

lemma back_apply {f : V 4 → ℝ} {u : V 4}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (t • u)) :
    back f u u = f 0 - f u := by
  have hs (t : ℝ) : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  have hc : ContinuousOn (fun t => fderiv ℝ f (t • u)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((((hf t ht).fderiv_right (show 0+1 ≤ (1 : ℕ∞ω) by simp)).continuousAt).comp
      (f := fun s : ℝ => s • u) (hs t).continuousAt).continuousWithinAt
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (s • u)) (fderiv ℝ f (t • u) u) t := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((hf t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hs t)
  rw [back, _root_.neg_apply,
    ContinuousLinearMap.integral_apply (hc.integrableOn_compact isCompact_Icc),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one),
    neg_sub, one_smul, zero_smul]

variable [HPeriod] {f : Hy Family} {c : Hy (Panel (V 4))}

omit [HPeriod] in
lemma one_bound {t : Hy ℝ} (ht : Ev (t ∈ Icc (0 : ℝ) 1)) : t ≲[.base] 1 :=
  .of_le (ht.mono fun h => h.1) (ht.mono fun h => h.2)

lemma bounded (hc : Ink .base 1 0 c) {x : Hy Spot} (hx : Ev x.unit)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (0 : ℝ) 1)) : ‖t • c x‖ ≲[.base] 1 := by
  simp only [norm_smul]
  ugrow [hc.val x hx, one_bound ht]

lemma back_val (hf : Weave A f) (hc : Ink .base 1 0 c) :
    Ev (∀ x : Spot, x.unit → back (f x) (c x) (c x) = f x 0 - f x (c x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  suffices h : Ev (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (f x) (t • c x)) from
    h.mono fun h => back_apply h
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  filter_upwards [(hf.jet x hx _ (bounded hc hx ht) 1).cd] with _ h
  have h' := h.comp (f := fun v => (place x,v)) _ (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [Function.comp_def, starLook, readSpot_place, Nat.cast_one] using h'

lemma back_ink (hf : Weave A f) (hc : Ink .base 1 0 c) :
    Ink .base A 0 (fun x => back (f x) (c x)) where
  law := by
    filter_upwards [hf.same,hc.law] with _ hf hc
    intro x y r hx hxy
    simp only [zpow_zero, one_smul, hf _ _ _ hx hxy, hc.same hx hxy]
  jet x hx := by
    let g : Hy (Deck → ℝ → V 4 →L[ℝ] ℝ) := fun z t =>
      fderiv ℝ (f (readSpot x.side z)) (t • look x.side c z)
    suffices h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) →
        AllJetAt .base A (Function.uncurry g) (place x,t) from
      ((AllJetAt.setIntegral_compact (μ := volume) (f := g) (K := Icc 0 1)
        (.of_forall (by intro _; exact isCompact_Icc)) h).mono (by ugrow [])).neg
    intro t ht
    let u : Hy (Deck × ℝ → V 4) := fun z => z.2 • look x.side c z.1
    have htj : AllJetAt .base 1 Prod.snd (place x,t) :=
      by
        change AllJetAt .base 1 (fun z => ContinuousLinearMap.snd ℝ Deck ℝ z) _
        refine .of_clm (.const _) ?_
        change ‖t‖ ≲[.base] 1
        ugrow [one_bound ht]
    have hu : AllJetAt .base 1 u (place x,t) :=
      (htj.smul ((hc.jet x hx).pull_fst _)).mono (by ugrow [])
    exact ((hf.jet x hx _ hu.val).fderiv_second.comp_centered
      (f := fun z => (z.1,u z)) (x := (place x,t)) ((jet_center (place x,t)).fst.prodMk
        (hu.sub (.const hu.val))))

lemma extract (hf : Weave A f) (hc : Ink .base 1 0 c) :
    ∃ h : Hy (Panel (V 4)), Ink .base A 0 h ∧
      Ev (∀ x : Spot, x.unit → h x ⬝ᵥ c x = f x 0 - f x (c x)) := by
  refine ⟨fun x i => back (f x) (c x) (Pi.single i 1),
    .pi fun i => (hf.back_ink hc).map (.apply ℝ ℝ (Pi.single i 1)), ?_⟩
  filter_upwards [hf.back_val hc] with _ he
  intro x hx
  rw [dotProduct_comm, ← he x hx]
  exact (expand _ _).symm

end Weave

/-- Smooth division in the cone (optionally jointly with the boost ideal). -/
lemma divide [DispersionAPI] [Request] [Design] [Scene] (s : Sense) (j : Bool)
    {f : Hy (Panel ℝ)} (hf : Ink .base A 1 f)
    (van : Ev (∀ x : Spot, x.valid → test s j x = 0 → f x = 0)) :
    ∃ a : Hy (Panel (V 4)), Ink .base A 0 a ∧
      Ev (∀ x : Spot, x.valid → f x = a x ⬝ᵥ test s j x) := by
  obtain ⟨δ,cut⟩ := exists_cutoff s j
  have it := test_ink (b := .base) s j
  obtain ⟨h,ih,he⟩ := (thread_weave cut hf).extract it.view
  let d : Panel ℝ := fun x => gate s j δ x + size s j x.view
  have dlo (x : Spot) : min (δ/2) 1 ≤ d x :=
    denom_lb cut.pos (by rw [size, ← rad_sq]; exact sq_nonneg _)
  have lo : 0 < min (δ/2) 1 := lt_min (half_pos cut.pos) zero_lt_one
  have ink : Ink .base 1 0 d := (gate_ink s j δ).add (size_ink s j)
  have inv := ink.inv (by
    intro x _
    have l : Ev (min (δ/2) 1 ≤ d x) := .of_forall (dlo _)
    ugrow [l,lo])
  obtain ⟨a,ia,ae⟩ : ∃ a : Hy (Panel (V 4)), Ink .base A 0 a ∧
      Ev (∀ x : Spot, x.unit → a x ⬝ᵥ test s j x = f x) := by
    refine ⟨_, inv.scale (ih.add (hf.view.smul it.view)), ?_⟩
    filter_upwards [van,he] with _ van he
    intro x hx
    have hz : thread s j δ f x (test s j x.view) = 0 := by
      rw [thread]
      by_cases hn : gate s j δ x = 0
      · rw [hn, zero_mul]
      · have hb := gate_basin cut hx.valid hn
        rw [van _ (path_unit hb _).valid (test_path hb), mul_zero]
    have hd := he x hx
    rw [hz, sub_zero, thread, path_zero] at hd
    have hv := Spot.view_eq hx
    simp only [hv] at hd ⊢
    rw [smul_dotProduct, add_dotProduct, hd, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (lo.trans_le (dlo x)).ne']
    simp only [d, hv, size]
    ring
  refine ⟨a,ia,?_⟩
  filter_upwards [ia.law,ae,it.law,hf.law] with _ ia ae it hf
  intro x hx
  rw [← hf.view hx, ← it.view hx, ← ia.unit hx,
    ← ae _ (Spot.view_unit hx), dotProduct_smul]

end Division

namespace Ink

lemma by_chalk [DispersionAPI] [Request] [Design] [Scene] (s : Sense)
    {f : Hy (Panel ℝ)} (hf : Ink .base A 1 f)
    (van : Ev (∀ x : Spot, x.valid → chalk s x = 0 → f x = 0)) :
    ∃ a : Hy (Panel ℝ), Ink .base A 0 a ∧
      Ev (∀ x : Spot, x.valid → f x = a x * chalk s x) := by
  obtain ⟨a,ha,he⟩ := Division.divide s false hf
    (van.mono fun h x hx h₀ => h x hx ((Division.test_zero ..).mp h₀).1)
  refine ⟨_, ha.apply 0, he.mono fun he x hx => ?_⟩
  rw [he x hx, Division.test, dot_vecT, ite_eq_right (by decide), dotProduct_zero, add_zero]

lemma by_joint [DispersionAPI] [Request] [Design] [Scene] (s : Sense)
    {f : Hy (Panel ℝ)} (hf : Ink .base A 1 f)
    (van : Ev (∀ x : Spot, x.valid → chalk s x = 0 → badge x = 0 → f x = 0)) :
    ∃ (a : Hy (Panel (V 3))) (c : Hy (Panel ℝ)), Ink .base A 0 a ∧ Ink .base A 0 c ∧
      Ev (∀ x : Spot, x.valid → f x = a x ⬝ᵥ badge x + c x * chalk s x) := by
  obtain ⟨a,ha,he⟩ := Division.divide s true hf (by
    filter_upwards [van] with _ van
    intro x hx h
    obtain ⟨h₁,h₂⟩ := (Division.test_zero ..).mp h
    exact van x hx h₁ (h₂ rfl))
  refine ⟨fun x => space (a x), _, .pi fun i => ha.apply i.succ, ha.apply 0,
    he.mono fun he x hx => ?_⟩
  rw [he x hx, Division.test, dot_vecT, ite_eq_left rfl, add_comm]

end Ink
/-! ## Empty bracket identities

For a boost, conformality implies that its symbol almost commutes with
the empty dispersion: the bracket should be divisible by the dispersion.
Since we use a global extended dispersion, we use division to state this
in symbol classes with uniform estimates. -/

lemma sigil_c1 (k : ZIdx) (x : Spot) : C1 (sigil k) x := by
  have hc : ContDiffAt ℝ ∞ (look x.side (sigil k)) (place x) :=
    contDiffAt_snd.dotProduct
      (((Z_smooth k).ext_cd (y := (place x).1) (sph.incl_ne_zero x.p.2)).comp _ contDiffAt_fst)
  exact hc.of_le (by simp)

lemma badge_c1 (x : Spot) : C1 badge x :=
  contDiffAt_pi.mpr fun i => sigil_c1 (.boost i) x

lemma C1.act_map {f : Panel E} {x : Spot} (h : C1 f x)
    (L : E →L[ℝ] F) (a : Panel ℝ) :
    act a (fun y => L (f y)) x = L (act a f x) := by
  change fderiv ℝ (L ∘ look x.side f) _ _ = _
  rw [(L.hasFDerivAt.comp _ h.has).fderiv]
  rfl

lemma act_badge (a : Panel ℝ) (x : Spot) (i : Fin 3) :
    act a badge x i = act a (sigil (.boost i)) x :=
  ((badge_c1 x).act_map (.proj i) _).symm

lemma horiz_sigil (k : ZIdx) (x : Spot) (v : V 4) :
    v ⬝ᵥ horiz (sigil k) x =
      x.ζ ⬝ᵥ (jZ x.p k v + twist v (Z k x.p)) := by
  have h : Along x.p v (fun p => spread (sigil k) x.side p x.ζ)
      (x.ζ ⬝ᵥ (jZ x.p k v + twist v (Z k x.p))) :=
    (dZ x.p v k).lin (x.ζ ⬝ᵥ ·) (fun _ _ => dotProduct_add ..) (fun _ _ => dotProduct_smul ..)
  rw [← h.sum]
  simp only [(sigil_c1 k x).frame]
  rfl

lemma vert_sigil (k : ZIdx) (x : Spot) : vert (sigil k) x = Z k x.p := by
  let L : V 4 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := (· ⬝ᵥ Z k x.p)
        map_add' := fun _ _ => add_dotProduct ..
        map_smul' := fun _ _ => smul_dotProduct .. }
  funext i
  rw [← (sigil_c1 k x).freq, pd]
  change fderiv ℝ L _ _ = _
  rw [L.hasFDerivAt.fderiv]
  change Pi.single i 1 ⬝ᵥ Z k x.p = _
  rw [single_dotProduct, one_mul]

lemma swirl_twist (u v ζ : V 4) :
    v ⬝ᵥ swirl u ζ = -2 * (ζ ⬝ᵥ twist u v) := by
  rw [swirl, twist, dot_vecT, mul_zero, zero_add, dot_vecT, mul_zero, zero_add,
    dotProduct_smul, ← cross3_dot, cross3_swap, neg_dotProduct, dotProduct_comm,
    smul_eq_mul, neg_mul, mul_neg]

lemma act_sigils (k l : ZIdx) (x : Spot) :
    act (sigil k) (sigil l) x = x.ζ ⬝ᵥ jBracket x.p k l := by
  rw [act_form, vert_sigil, vert_sigil, horiz_sigil, horiz_sigil, swirl_twist,
    twist_swap (Z l x.p), jBracket,
    dotProduct_add, dotProduct_add, dotProduct_neg, dotProduct_sub]
  ring

section
variable [DispersionAPI]

lemma sigil_zero {s : Sense} {x : Spot} (hx : x.valid) (hd : chalk s x = 0)
    (hb : badge x = 0) (k : ZIdx) : sigil k x = 0 := by
  have he : tone s x • vecT (-1) (bearing s x) = x.ζ := by
    rw [empty_form, tone, ← (chalk_zero ..).mp hd, vecT_space]
  rw [sigil, ← he, smul_dotProduct, Z_dot_zero (rad_bearing s (lit_chalk hx hd).nz)
    (beta_at_zero hx hd hb), smul_zero]

lemma act_sigils_zero {s : Sense} {x : Spot} (hx : x.valid) (hd : chalk s x = 0)
    (hb : badge x = 0) (k l : ZIdx) : act (sigil k) (sigil l) x = 0 := by
  have h (i) : x.ζ ⬝ᵥ Z i x.p = 0 := sigil_zero hx hd hb i
  rw [act_sigils]
  apply jBracket_closed (fun f => x.ζ ⬝ᵥ f x.p = 0) h _ _ _ k l
      <;> simp only [dotProduct_smul,dotProduct_sub,h]
      <;> simp +contextual

lemma Lit.d_pi {s : Sense} {ζ : V 4} (h : Lit s ζ)
    {g : Mat 4 4} (hg : RootReg g) (v : V 4) :
    fderiv ℝ (dPi g s) ζ v = -s.val * (v ⬝ᵥ rootRay g s (space ζ)) := by
  have he : dPi g s =ᶠ[𝓝 ζ] fun y => -s.val * (y 0 + s.val * hroot g s (space y)) := by
    filter_upwards [lit_nhds h] with y hy
    rw [hy.eqn, mul_add, ← mul_assoc, neg_mul _ s.val, ← sq, val_sq]
    ring
  have hp : HasTan ζ v space (space v) := (HasTan.id ζ v).sp
  have dh := tan_signed s (HasTan.const ζ v g) hp hg h.nz transpose_zero
  rw [readReal_zero, sub_zero] at dh
  have ht := ((HasTan.const _ _ (-s.val)).mul (((HasTan.id ζ v).eval 0).add dh)).eq
  rw [zero_mul, zero_add] at ht
  rw [he.fderiv_eq, ht]
  conv_rhs =>
    rw [← vecT_space (rootRay g s (space ζ)), dot_vecT, hg.base.time_rootRay _ h.nz, mul_one]

lemma Lit.vert_pi {s : Sense} {x : Spot} (h : Lit s x.ζ)
    {a : Panel ℝ} (ha : C1 a x) {g : Mat 4 4}
    (hg : RootReg g) (he : spread a x.side x.p = dPi g s) :
    vert a x = (-s.val) • rootRay g s (space x.ζ) := by
  funext i
  rw [← ha.freq, pd, he, h.d_pi hg, single_dotProduct, one_mul]
  rfl

lemma chalk_c1 (s : Sense) {x : Spot} (hx : x.valid) : C1 (chalk s) x :=
  (chalk_cd s x.side (z := place x) hx).of_le (by simp)

lemma vert_chalk {s : Sense} {x : Spot} (hx : x.valid) (h : Lit s x.ζ) :
    vert (chalk s) x = (-s.val) • vecT 1 (bearing s x) := by
  rw [h.vert_pi (chalk_c1 _ hx) eta_reg rfl,
    ← vecT_space (rootRay ESU.eta s (space x.ζ)), eta_reg.base.time_rootRay _ h.nz,
    space_rootRay_eta]
  rfl

lemma horiz_chalk (s : Sense) {x : Spot} (hx : x.valid) : horiz (chalk s) x = 0 := by
  funext i
  rw [← (chalk_c1 _ hx).frame]
  exact frD_const ESU.frame i (chalk s x) x.p

lemma chalk_boost_zero {s : Sense} {x : Spot} (hx : x.valid)
    (hd : chalk s x = 0) (i : Fin 3) :
    act (chalk s) (sigil (.boost i)) x = 0 := by
  have h := lit_chalk hx hd
  let v := vecT 1 (bearing s x)
  have hv (a : ℝ) : swirl (a • v) x.ζ = 0 := by
    rw [swirl, space_smul, space_vecT, ← tone_bearing s x,
      smul_cross3, cross3_smul, cross3_self, smul_zero, smul_zero, smul_zero, vecT_zero_zero]
  have ht (w : V 4) : x.ζ ⬝ᵥ twist v w = 0 := by
    have he := swirl_twist v w x.ζ
    have hz : swirl v x.ζ = 0 := by simpa using hv 1
    rw [hz,dotProduct_zero] at he
    linarith only [he]
  have hb : x.ζ ⬝ᵥ jBoost x.p i v = 0 := by
    have hf := boost_conformal x.p i _ (rad_eq_one.mp (rad_bearing s h.nz))
      (tone s x) (tone s x)
    rw [tone_bearing, tone, ← (chalk_zero ..).mp hd, vecT_space, sub_self, zero_mul] at hf
    exact hf
  rw [act_form, vert_chalk hx h, horiz_chalk s hx, hv, dotProduct_zero,
    smul_dotProduct, horiz_sigil, dotProduct_add, ht]
  change (-s.val) • ((x.ζ ⬝ᵥ jBoost x.p i v) + 0) - 0 + 0 = 0
  simp [hb]

lemma conformal_ink [Request] [Design] [Scene] (s : Sense) :
    ∃ a : Hy (Panel (V 3)), Ink .base 1 0 a ∧
      Ev (∀ x : Spot, x.valid → act (chalk s) badge x = chalk s x • a x) := by
  have hf : Ink .base 1 1 (act (chalk s) badge) :=
    (ink_chalk s).action ink_badge (.of_forall (by intro; exact .of_indep fun _ _ => rfl))
      (.of_forall (by intro; exact .of_indep fun _ _ => rfl))
  have h (i : Fin 3) := (hf.apply i).by_chalk s
    (.of_forall (by intro _ x hx hd; rw [act_badge]; exact chalk_boost_zero hx hd i))
  choose a ha he using h
  have he' : Ev (∀ i, ∀ x : Spot, x.valid → act (chalk s) badge x i = a i x * chalk s x) :=
    eventually_all.mpr he
  exact ⟨fun x i => a i x, .pi ha, he'.mono fun he x hx =>
    funext fun i => (he i x hx).trans (mul_comm ..)⟩

lemma conformal [SymbolAlg] [Request] [Design] [Scene] (s : Sense) :
    ∃ c : Hy (Profile (V 3)), Symbol .base 1 0 c ∧
      Ev (∀ p ζ, ζ ≠ 0 → poissonAct (free s) boosts p ζ = free s p ζ • c p ζ) := by
  obtain ⟨a,ha,he⟩ := conformal_ink s
  refine ⟨_,ha.twin.symbol true,?_⟩
  filter_upwards [he] with _ he
  intro p ζ h
  let x : Spot := ⟨true,p,ζ⟩
  exact (poisson_eq (x := x) (chalk_c1 s h) (badge_c1 x)).trans (he x h)

end
end ADS.Leak.Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
