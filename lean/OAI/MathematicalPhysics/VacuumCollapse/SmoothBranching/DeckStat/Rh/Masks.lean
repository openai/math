module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Glass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Effective masks, ink and sharp estimates

Deterministic part:

* The torus radius `reach`, the masks `X Y Z turn sew` and
  repair shell `yard` (with `Room` for the construction).
* `Scene`: effective snapshot. Slab bottom has gas charge
  in the gap. Scene ink is the hard gas ink, and `scale` is
  the (signed) response Gram. The `gain` multiplier prescribes
  exactly the ink needed in the fresh-wave region.
* `Track`: the effective family as offset varies;
  `plot` a uniform patch with `rail` the thresholded inverse Gram.

Estimates:

* `Tempo`: such a family, standard (level 2), and a choice of
  internal day. Gives sharp estimates including macro rail.
* `dose_fidelity`: matching brightness implies matching charge
  up to sharp error.
* Helpers with `Ink.Good`.

The disk-side background data, exact data, and disk ink are
handled later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open scoped _root_.Matrix ComplexConjugate Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat _root_.Filter Constraint Stat.Rf CEFE Plane
open Constraint.Change (Jet)
open CEFE.Wave (Pol)
open Bichar (Met)
open PDE (reduce)
open _root_.Set
local notation "G4" => Mat 4 4

local notation "N" => Freq.N
local infixr:25 " ⟶ᵣ " => Line
local notation "M" => Mat 3 3

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

open scoped QuickFinite
/-! ## Representative and seam radius -/

lemma per_reduce : TPer reduce := PDE.isPeriodic_reduce

lemma per_rep {E : Type} {f : V 3 → E} (hf : TPer f) (x : V 3) : f (reduce x) = f x :=
  PDE.IsPeriodic.reduce hf x

def reach (P : Plan) (x : V 3) : ℝ := P.ρ (reduce x)

lemma per_reach (P : Plan) : TPer (reach P) :=
  fun _ _ => congrArg P.ρ (per_reduce ..)

lemma ct_rad_reduce : Continuous (fun x => rad (reduce x)) := by
  have hi (i : Fin 3) : Continuous (fun x => |reduce x i|) := by
    have e (x : V 3) : |reduce x i| = ‖reduce (fun _ => x i)‖ :=
      (pi_norm_const (ι := Fin 3) (reduce x i)).symm
    simp only [e]
    exact PDE.continuous_norm_reduce.comp
      (continuous_pi fun _ => continuous_apply i)
  unfold rad dotProduct
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  have : Continuous (fun x => |reduce x i| ^ 2) := (hi i).pow 2
  simpa only [sq_abs, ← sq] using this

lemma ct_reach (P : Plan) : Continuous (reach P) := by
  unfold reach Plan.ρ
  simp only [rad_smul]
  exact continuous_const.mul ct_rad_reduce

structure Room (P : Plan) : Prop where
  D : 0 < P.D
  gap : 20*P.D < P.R

namespace Room

variable {P : Plan} (h : Room P) {x : V 3}
include h

lemma R : 0 < P.R := by rarith [h.D,h.gap]

lemma rep (hx : P.ρ x ≤ P.R) : reduce x = x :=
  PDE.reduce_eq ((P.tiny h.R hx).trans (by norm_num))

lemma reach_eq (hx : P.ρ x ≤ P.R) : reach P x = P.ρ x :=
  congrArg _ (h.rep hx)

lemma cd_rep (hx : reach P x ≤ P.R) : ContDiffAt ℝ ∞ reduce x := by
  have ht := P.tiny h.R hx
  obtain ⟨n,hn⟩ := PDE.exists_reduce x
  rw [hn] at ht
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    (PDE.reduce_eventuallyEq (ht.trans (by norm_num)))

lemma cd_reach (hx : reach P x ≤ P.R) (hy : 0 < reach P x) :
    ContDiffAt ℝ ∞ (reach P) x :=
  (contDiffAt_rad (rad_pos_iff.mp hy)).comp
    (f := fun y => P.W • reduce y) x ((h.cd_rep hx).const_smul _)

end Room

/-! ## Masks

`X` for chamber disk, `Y` for fresh waves, `Z` for exterior charge,
`sew` as solve cutoff, `turn` for rotation. `yard` is the repair annulus.
-/

open Real (smoothTransition)

def ramp (P : Plan) (a b : ℝ) (x : V 3) : ℝ :=
  smoothTransition ((reach P x - a) / (b-a))

section
variable (P : Plan)

def polar (x : V 3) := Real.pi/2 * ramp P (5*P.D/2) (3*P.D) x
def fade (x : V 3) := Real.pi/2 * ramp P (P.R/4) (11*P.R/40) x

def X (x : V 3) := Real.cos (polar P x)
def Y (x : V 3) := Real.sin (polar P x) * Real.cos (fade P x)
def Z (x : V 3) := 1 - X P x ^ 2 - Y P x ^ 2
def turn (x : V 3) := 1 - ramp P (11*P.R/40) (3*P.R/10) x
def sew (x : V 3) := ramp P (9*P.D/4) (5*P.D/2) x * turn P x

def yard : Set (V 3) :=
  reach P ⁻¹' Icc (9*P.D/4) (3*P.R/10)

lemma per_X : TPer (X P) := by
  intro x k; simp only [X,polar,ramp,per_reach P x k]
lemma per_Y : TPer (Y P) := by
  intro x k; simp only [Y,polar,fade,ramp,per_reach P x k]
lemma per_Z : TPer (Z P) := by
  intro x k; rw [Z,Z,per_X P x k,per_Y P x k]
lemma per_turn : TPer (turn P) := by
  intro x k; simp only [turn,ramp,per_reach P x k]
lemma per_sew : TPer (sew P) := by
  intro x k; simp only [sew,turn,ramp,per_reach P x k]

lemma closed_yard : IsClosed (yard P) :=
  isClosed_Icc.preimage (ct_reach P)

end

namespace Room

variable {P : Plan} {x : V 3} {a b : ℝ}

lemma ramp_zero (hab : a < b) (hx : reach P x ≤ a) : ramp P a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

lemma ramp_one (hab : a < b) (hx : b ≤ reach P x) : ramp P a b x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (by rarith [hx]))

variable (h : Room P)
include h

lemma cd_ramp (ha : 0 < a) (hab : a < b) (hb : b ≤ P.R) :
    ContDiff ℝ ∞ (ramp P a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge (reach P x) a with hx | hx
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [(ct_reach P).continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact ramp_zero hab hy.le
  rcases lt_or_ge b (reach P x) with hx' | hx'
  · apply (contDiffAt_const (c := 1)).congr_of_eventuallyEq
    filter_upwards [(ct_reach P).continuousAt.eventually (lt_mem_nhds hx')] with y hy
    exact ramp_one hab hy.le
  · exact Real.smoothTransition.contDiff.comp_contDiffAt _
      (((h.cd_reach (hx'.trans hb) (ha.trans_le hx)).sub contDiffAt_const).div_const _)

lemma cd_polar : ContDiff ℝ ∞ (polar P) :=
  contDiff_const.mul (by apply h.cd_ramp <;> rarith [h.D,h.gap])

lemma cd_fade : ContDiff ℝ ∞ (fade P) :=
  contDiff_const.mul (by apply h.cd_ramp <;> rarith [h.R])

lemma cd_X : ContDiff ℝ ∞ (X P) := h.cd_polar.cos

lemma cd_Y : ContDiff ℝ ∞ (Y P) := h.cd_polar.sin.mul h.cd_fade.cos

lemma cd_Z : ContDiff ℝ ∞ (Z P) :=
  (contDiff_const.sub (h.cd_X.pow 2)).sub (h.cd_Y.pow 2)

lemma cd_turn : ContDiff ℝ ∞ (turn P) :=
  contDiff_const.sub (by apply h.cd_ramp <;> rarith [h.R])

lemma cd_sew : ContDiff ℝ ∞ (sew P) := by
  refine ContDiff.mul ?_ h.cd_turn
  apply h.cd_ramp <;> rarith [h.D,h.gap]

lemma polar_low (hx : reach P x ≤ 5*P.D/2) : polar P x = 0 := by
  rw [polar, ramp_zero (by rarith [h.D]) hx, mul_zero]

lemma polar_high (hx : 3*P.D ≤ reach P x) : polar P x = Real.pi/2 := by
  rw [polar, ramp_one (by rarith [h.D]) hx, mul_one]

lemma fade_low (hx : reach P x ≤ P.R/4) : fade P x = 0 := by
  rw [fade, ramp_zero (by rarith [h.R]) hx, mul_zero]

lemma fade_high (hx : 11*P.R/40 ≤ reach P x) : fade P x = Real.pi/2 := by
  rw [fade, ramp_one (by rarith [h.R]) hx, mul_one]

lemma X_low (hx : reach P x ≤ 5*P.D/2) : X P x = 1 := by
  rw [X,h.polar_low hx,Real.cos_zero]

lemma X_high (hx : 3*P.D ≤ reach P x) : X P x = 0 := by
  rw [X,h.polar_high hx,Real.cos_pi_div_two]

lemma Y_low (hx : reach P x ≤ 5*P.D/2) : Y P x = 0 := by
  rw [Y,h.polar_low hx,Real.sin_zero,zero_mul]

lemma Y_high (hx : 11*P.R/40 ≤ reach P x) : Y P x = 0 := by
  rw [Y,h.fade_high hx,Real.cos_pi_div_two,mul_zero]

lemma Y_mid (hx : reach P x ∈ Icc (3*P.D) (P.R/4)) : Y P x = 1 := by
  rw [Y,h.polar_high hx.1,h.fade_low hx.2]; simp

lemma Z_low (hx : reach P x ≤ P.R/4) : Z P x = 0 := by
  rw [Z,X,Y,h.fade_low hx,Real.cos_zero,mul_one,
    sub_eq_zero, sub_eq_iff_eq_add,Real.sin_sq_add_cos_sq]

lemma far (hx : 11*P.R/40 ≤ reach P x) : 3*P.D ≤ reach P x := by
  rarith [h.D,h.gap,hx]

lemma Z_high (hx : 11*P.R/40 ≤ reach P x) : Z P x = 1 := by
  rw [Z,h.X_high (h.far hx), h.Y_high hx]; norm_num

lemma turn_low (hx : reach P x ≤ 11*P.R/40) : turn P x = 1 := by
  rw [turn,ramp_zero (by rarith [h.R]) hx, sub_zero]

lemma turn_high (hx : 3*P.R/10 ≤ reach P x) : turn P x = 0 := by
  rw [turn,ramp_one (by rarith [h.R]) hx, sub_self]

lemma sew_mid (hx : reach P x ∈ Icc (5*P.D/2) (11*P.R/40)) : sew P x = 1 := by
  rw [sew,ramp_one (by rarith [h.D]) hx.1, h.turn_low hx.2,mul_one]

lemma X_on (hx : X P x ≠ 0) : reach P x < 3*P.D :=
  lt_of_not_ge fun hh => hx (h.X_high hh)

lemma Y_on (hx : Y P x ≠ 0) : reach P x ∈ Ioo (5*P.D/2) (11*P.R/40) :=
  ⟨lt_of_not_ge fun hh => hx (h.Y_low hh), lt_of_not_ge fun hh => hx (h.Y_high hh)⟩

lemma Z_on (hx : Z P x ≠ 0) : P.R/4 < reach P x :=
  lt_of_not_ge fun hh => hx (h.Z_low hh)

lemma sew_Y (hx : Y P x ≠ 0) : sew P x = 1 :=
  h.sew_mid (Ioo_subset_Icc_self (h.Y_on hx))

lemma sew_supp : Function.support (sew P) ⊆ yard P := by
  intro x hn
  constructor
  · by_contra! hx
    exact hn (show sew P x = 0 by
      rw [sew,ramp_zero (by rarith [h.D]) hx.le,zero_mul])
  · by_contra! hx
    exact hn (show sew P x = 0 by rw [sew,h.turn_high hx.le,mul_zero])

lemma Y_supp : Function.support (Y P) ⊆ yard P :=
  fun _ hx => h.sew_supp (show _ ≠ 0 from (h.sew_Y hx).symm ▸ one_ne_zero)

lemma yard_root (hx : x ∈ yard P) :
    reach P x ∈ Icc (2*P.D) (P.R/3) := by
  constructor <;> rarith [h.D,h.R,hx.1,hx.2]

lemma yard_gap (hx : x ∈ yard P) : reach P x ∈ Icc P.D P.R := by
  constructor <;> rarith [h.D,h.R,hx.1,hx.2]

lemma yard_near (hx : reach P x ≤ 2*P.D) : x ∉ yard P := by
  intro hy; rarith [h.D,hx,hy.1]

lemma yard_far (hx : P.R/3 ≤ reach P x) : x ∉ yard P := by
  intro hy; rarith [h.R,hx,hy.2]

lemma yard_interior (hx : reach P x ∈ Icc (3*P.D) (P.R/4)) :
    yard P ∈ 𝓝 x :=
  (ct_reach P).continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (by rarith [h.D,hx.1]) (by rarith [h.R,hx.2]))

lemma within {z : Pair} (hz : ∀ y, Y P y = 0 → z y = 0) :
    WithinCut (sew P) (X P) (Z P) z := by
  intro x hs
  rcases lt_or_ge (reach P x) (5*P.D/2) with hx | hx
  · have nh := (ct_reach P).continuousAt.eventually (gt_mem_nhds hx)
    exact ⟨nh.mono fun _ hy => hz _ (h.Y_low hy.le),
      .inl ⟨nh.mono fun _ hy => h.X_low hy.le, h.Z_low (by rarith [hx,h.D,h.gap])⟩⟩
  · have hx' : 11*P.R/40 < reach P x :=
      lt_of_not_ge fun hx' => hs (h.sew_mid ⟨hx,hx'⟩)
    have nh := (ct_reach P).continuousAt.eventually (lt_mem_nhds hx')
    exact ⟨nh.mono fun _ hy => hz _ (h.Y_high hy.le),
      .inr ⟨nh.mono fun _ hy => h.X_high (h.far hy.le), h.Z_high hx'.le⟩⟩

lemma shell : Column.Shell (yard P) := by
  left
  have w := P.W_pos h.R
  let a := 9*P.D/4
  let b := 3*P.R/10
  have ab : a < b := by unfold a b; rarith [h.D,h.gap]
  have bR : b ≤ P.R := by unfold b; rarith [h.R]
  refine ⟨a/P.W,b/P.W, div_pos (by unfold a; rarith [h.D]) w,
    div_lt_div_of_pos_right ab w,
    (div_lt_iff₀ w).mpr (by unfold Plan.W; rarith [bR,h.R]),?_⟩
  have iff (x : V 3) :
      (a/P.W ≤ rad x ∧ rad x ≤ b/P.W) ↔ P.ρ x ∈ Icc a b := by
    rw [P.ρ_mul h.R, div_le_iff₀' w, le_div_iff₀' w]
    rfl
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := PDE.exists_reduce x
    exact ⟨k, (iff _).mpr (show P.ρ (x + PDE.latt k) ∈ _ from hk ▸ hx)⟩
  · rintro ⟨k,hk⟩
    have hx := (iff _).mp hk
    change reach P x ∈ Icc _ _
    rw [← per_reach P x k,h.reach_eq (hx.2.trans bR)]
    exact hx

end Room

/-! ## Periods -/

section
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma loop_pd {f : V n → E} {a} (hf : ∀ x, f (x+a) = f x) (i) (x) :
    pd i f (x+a) = pd i f x := by
  rw [pd,pd,← fderiv_comp_add_right,funext hf]

lemma per_pd {f : V n → E} (hf : TPer f) (i) : TPer (pd i f) :=
  fun _ k => loop_pd (fun _ => hf _ k) _ _

lemma slab_parts {g : V 4 → E} (hg : Slab.periodic g) : Slab.periodic (parts g) := by
  intro t x k
  have hh (z : V 4) : g (z + tx 0 (grid k)) = g z := by
    rw [← tx_sp z, ← tx_add,add_zero]
    exact hg _ _ k
  dsimp only
  rw [show tx t (x + grid k) = tx t x + tx 0 (grid k) by rw [← tx_add,add_zero]]
  exact funext fun _ => loop_pd hh _ _

end

lemma Mill.per_demand (P : Mill) {d : Pair} (hd : TPer d) : TPer (P.demand d) := by
  have h : TPer (fst d) := fun _ _ => congrArg Prod.fst (hd ..)
  have g : TPer (snd d) := fun _ _ => congrArg Prod.snd (hd ..)
  intro x k
  simp only [demand,Pi.add_apply,L,lower,Function.comp_apply,Change.jet,
    hd x k,per_pd h _ x k,per_pd (per_pd h _) _ x k,per_pd g _ x k]

lemma valid_iff {d : Data} : Constraint.Valid d ↔ ∀ x, d.ValidAt x :=
  ⟨fun h x => ⟨h.2 x,(h.1 x).2⟩,
   fun h => ⟨fun x => ⟨(h x).pos.isSymm,(h x).symm⟩, fun x => (h x).pos⟩⟩

/-! ## Scene

An effective setup and its plan; we use bottom fields as functions on
the spatial torus. -/

structure Scene extends Setup where
  P : Plan

namespace Scene

variable (s : Scene) (i : Side)

def base : Data := (s.slab i).data
def a : Pair := encode (s.base i)

def G (x : V 3) := (s.slab i).g (tx 0 x)
def H (x : V 3) := sliceMetric (s.G i x)
def I (x : V 3) := ((s.slab i).u (tx 0 x)).I
def B (x : V 3) := (s.slab i).f (tx 0 x)
def ink (x : V 3) := gasInk (s.B i x)
def pay (x : V 3) := dose (s.H i x) (s.ink i x)

/-- The fresh-waves response Gram (including scaling by the mask). -/
def scale (x : V 3) : Gram :=
  ((-2:ℝ) * Y s.P x^2) • gram (s.H .past x) (s.ink .past x)

lemma H_eq (x) : (s.base i x).1 = s.H i x := rfl

/-- At least the fixed regularity needed for the deterministic
background identities. -/
def Sound : Prop :=
  ∃ ℓ δ zone g b, s.toSetup.Good 6 s.P ℓ δ zone g b

lemma sound {s : Scene} {n ℓ δ zone g b}
    (h : s.toSetup.Good n s.P ℓ δ zone g b) (hn : 6 ≤ n) : s.Sound :=
  ⟨_,_,_,_,_,h.mono hn (h.slabs .past).pos le_rfl⟩

namespace Sound

variable {s} (hs : s.Sound) {x : V 3}
include hs

lemma room : Room s.P := by
  obtain ⟨_,_,_,_,_,h⟩ := hs; exact ⟨h.D_pos,h.D_lt⟩

lemma slab : ∃ δ, (s.slab i).Good 6 δ := by
  obtain ⟨_,_,_,_,_,h⟩ := hs; exact ⟨_,h.slabs i⟩

lemma bottom (x) : (s.slab i).Solves 6 (tx 0 x) :=
  (hs.slab i).choose_spec.bottom _

lemma sliced (x) : Sliced (s.G i x) := (hs.bottom i x).sliced

lemma pos (x) : (s.H i x).PosDef := (hs.sliced i x).sliceMetric_posDef

lemma valid [SecondAPI] : Constraint.Valid (s.base i) :=
  valid_iff.mpr ((hs.slab i).choose_spec.valid (by decide))

lemma cd_base [SecondAPI] : ContDiff ℝ 2 (s.base i) :=
  (hs.slab i).choose_spec.cdData (k := 2) (by decide)

lemma clear (x) : Clear (s.B i x) :=
  fun _ he => ((hs.bottom i x).radiant.cd he).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

lemma band (x) : Band (s.ink i x) := (hs.clear i x).band

lemma homo (x) : Render.Gas.Homo (-4) (s.B i x) :=
  (hs.bottom i x).radiant.homo

lemma per_g : Slab.periodic (s.slab i).g :=
  fun t x k => congrArg Raw.metric ((hs.slab i).choose_spec.per t x k)

lemma per_G : TPer (s.G i) := hs.per_g i 0

lemma per_H : TPer (s.H i) :=
  fun x k => congrArg sliceMetric (hs.per_G i x k)

lemma per_B : TPer (s.B i) := (hs.slab i).choose_spec.perF 0

lemma per_I : TPer (s.I i) :=
  fun x k => congrArg Raw.I ((hs.slab i).choose_spec.per 0 x k)

lemma per_ink : TPer (s.ink i) :=
  fun x k => congrArg gasInk (hs.per_B i x k)

lemma per_scale : TPer s.scale := by
  intro x k; rw [scale,scale,hs.per_H .past x k,hs.per_ink .past x k,per_Y _ x k]

lemma per_pay : TPer (s.pay i) := by
  intro x k; rw [pay,pay,hs.per_H i x k,hs.per_ink i x k]

lemma per_base [Plane.API] : TPer (s.base i) := by
  intro x k
  have pp : parts (s.slab i).g (tx 0 (x+grid k)) = parts (s.slab i).g (tx 0 x) :=
    slab_parts (hs.per_g i) 0 x k
  have pg : (s.slab i).g (tx 0 (x+grid k)) = (s.slab i).g (tx 0 x) := hs.per_G i x k
  unfold base Slab.data
  rw [sliceData_eq _ _ _ (hs.bottom i _).sliced,
    sliceData_eq _ _ _ (hs.bottom i _).sliced,pp,pg]

lemma per_a [Plane.API] : TPer (s.a i) :=
  fun x k => congrArg enc (hs.per_base i x k)

lemma physical (hx : reach s.P x ≤ s.P.R) : s.I i x = (1,0,0) := by
  rw [← per_rep (hs.per_I i)]
  obtain ⟨_,_,_,_,_,h⟩ := hs
  exact ((h.base i).one hx).self_of_nhds.1

lemma dark (hx : s.P.R/4 ≤ reach s.P x) : s.B i x = 0 := by
  rw [← per_rep (hs.per_B i)]
  obtain ⟨_,_,_,_,_,h⟩ := hs
  exact (h.base i).dark hx ((PDE.norm_reduce_le x).trans (by norm_num))

lemma Z_dark (x) (η) : Z s.P x * s.B i x η = 0 := by
  by_cases hz : Z s.P x = 0
  · rw [hz, zero_mul]
  rw [hs.dark i (hs.room.Z_on hz).le,Pi.zero_apply,mul_zero]

lemma H_common (hx : reach s.P x ∈ Icc s.P.D s.P.R) :
    s.H .future x = s.H .past x := by
  rw [← per_rep (hs.per_H .future), ← per_rep (hs.per_H .past)]
  obtain ⟨_,_,_,_,_,h⟩ := hs
  exact congrArg Prod.fst (h.common hx).1

lemma B_common (hx : reach s.P x ∈ Icc s.P.D s.P.R) (η) :
    s.B .future x η = s.B .past x (-η) := by
  rw [← per_rep (hs.per_B .future), ← per_rep (hs.per_B .past)]
  obtain ⟨_,_,_,_,_,h⟩ := hs
  exact (h.common hx).2 η

lemma root (hx : x ∈ yard s.P) {η} (he : η ≠ 0) :
    s.B .past x η = s.root (reduce x) η ^ 2 := by
  rw [← per_rep (hs.per_B .past)]
  have hr := hs.room.yard_root hx
  obtain ⟨_,_,_,_,_,h⟩ := hs
  exact (h.rooted hr he).2

lemma demand_pay [SecondAPI] [InitialAPI] [Plane.API] [Change.API]
    (hx : reach s.P x ∈ Icc s.P.D s.P.R) :
    Cof.mill.demand (s.a i) x = s.pay i x := by
  rw [← per_rep (Cof.mill.per_demand (hs.per_a i)),
      ← per_rep (hs.per_pay i), a,
      Cof.demand_encode (hs.valid i) (hs.cd_base i).contDiffAt,
      ← vat_charge (valid_iff.mp (hs.valid i) _)]
  have e : charge 0 (s.base i) (reduce x) =
      send (sliceCoframe (s.G i (reduce x))) ((s.slab i).gas (tx 0 (reduce x))) := by
    rw [G, ← (hs.bottom i _).cof]
    obtain ⟨_,_,_,_,_,h⟩ := hs
    exact h.charge_gap (by decide) i hx
  rw [e]
  exact dose_vat (hs.sliced i _) (hs.clear i _)

lemma scale_bright (hx : reach s.P x ∈ Icc (3*s.P.D) (s.P.R/4))
    {p} (hb : 0 < s.B .past x p) : 0 < (s.scale x).test := by
  have hz := (hs.bottom .past x).radiant.zero
  have hn : 0 ≤ s.B .past x := by
    intro η
    by_cases he : η = 0
    · exact he.symm ▸ hz.ge
    · rw [hs.root (mem_of_mem_nhds (hs.room.yard_interior hx)) he]
      exact sq_nonneg _
  apply (test_pos _).mpr
  apply Gram.rank
  rw [scale,hs.room.Y_mid hx,one_pow,mul_one]
  intro a b hab
  exact gas_gram_inj (hs.pos .past x) (hs.clear .past x)
    (hs.homo .past x) hn hz hb (smul_right_injective _ (show (-2:ℝ) ≠ 0 by norm_num) hab)

end Sound

end Scene

/-! ## Fresh gain

Spatial multiplier on the *positive* fresh waves, before applying
the fresh-wave mask. The two sides use opposite signs, so to use
the gain at $η$ on the future side we evaluate at $-η$. -/

open Render.Gas

lemma cell_pos : 0 < cell := by unfold cell; positivity

def bias : Side → Bool
  | .past => false
  | .future => true

def snow (η : V 3) : ℝ := Render.Gas.mask (rad η)^2 / (2 * cell)

lemma snow_rev (m : Bool) (η) : snow (rev m η) = snow η := by
  rw [snow,snow,rad_rev]

lemma snow_zero : snow 0 = 0 := by simp [snow]

lemma den_neg (h : M) (η : V 3) : den h (-η) = den h η := by
  rw [den,den,size_neg]

lemma den_rev (m : Bool) (h : M) (η : V 3) :
    den h (rev m η) = den h η := by
  cases m
  · rfl
  · exact den_neg ..

namespace Scene

variable (s : Scene)

def gain (x η : V 3) : ℝ :=
  chi (rad η) * (sew s.P x * (s.root (reduce x) η *
    √(2 * cell / mass / den (s.H .past x) η)))

lemma gain_zero (x) : s.gain x 0 = 0 := by simp [gain]

lemma gain_chi {x η} (hn : s.gain x η ≠ 0) : chi (rad η) ≠ 0 :=
  fun hz => hn (by rw [gain,hz,zero_mul])

namespace Sound

variable {s} (hs : s.Sound)
include hs

lemma per_gain : TPer s.gain := by
  intro x k
  funext η
  rw [gain,gain,per_sew _ x k,per_reduce x k,hs.per_H .past x k]

lemma gain_sq {x} (hx : Y s.P x ≠ 0) (η) :
    snow η * (s.gain x η)^2 = s.ink .past x η / den (s.H .past x) η := by
  rw [gain,hs.room.sew_Y hx,one_mul,ink,gasInk]
  by_cases h : chi (rad η) = 0
  · simp [h]
  have he := collar_ne (chi_collar h)
  have d := den_pos (hs.pos .past x) he
  have a := mass_pos
  have b := cell_pos
  rw [snow,mask_one_of_chi h,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    ← hs.root (hs.room.Y_supp hx) he]
  field_simp

lemma gain_bias (i : Side) {x} (hx : Y s.P x ≠ 0) (η) :
    snow η * (s.gain x (rev (bias i) η))^2 =
      s.ink i x η / den (s.H i x) η := by
  rw [← snow_rev (bias i), hs.gain_sq hx, den_rev]
  cases i
  · rfl
  · have hy := hs.room.yard_gap (hs.room.Y_supp hx)
    rw [hs.H_common hy, ink,ink,gasInk,gasInk, hs.B_common hy, rad_rev]; rfl

end Sound
end Scene

/-! ## Families and a fixed response patch -/

structure Track where
  P : Plan
  f : ℝ → Setup
  δ : ℝ

namespace Track

variable (t : Track)

def showAt (ℓ : ℝ) : Scene := ⟨t.f ℓ, t.P⟩

def span : Set ℝ := Icc (-t.δ) t.δ

lemma compact_span : IsCompact t.span := isCompact_Icc

def Sound (n : ℕ) : Prop :=
  ∃ zone g b, Setup.Family t.f n t.P t.δ zone g b

def patch (a : ℝ) : Set (V 3) :=
  {x | ∀ ℓ ∈ t.span, 2*a ≤ ((t.showAt ℓ).scale x).test}

def Fits (a : ℝ) : Prop :=
  0 < a ∧ Column.Patch (yard t.P) (t.patch a)

open Classical in
def bar : ℝ :=
  if h : ∃ a, t.Fits a then h.choose else 0

def plot := t.patch t.bar

def rail (i : Tap) (ℓ : ℝ) (x : V 3) : Debit :=
  row t.bar i ((t.showAt ℓ).scale x)

namespace Sound

variable {t} {n : ℕ} (ht : t.Sound n) (hn : 6 ≤ n)
include ht

lemma pos : 0 < t.δ := by
  obtain ⟨_,_,_,h⟩ := ht; exact h.pos

lemma center : 0 ∈ t.span := ⟨neg_nonpos.mpr ht.pos.le, ht.pos.le⟩

lemma at_span (hn : 6 ≤ n) {ℓ} (hℓ : ℓ ∈ t.span) : (t.showAt ℓ).Sound := by
  obtain ⟨_,_,_,h⟩ := ht
  exact Scene.sound (h.good (abs_le.mpr hℓ)) hn

lemma slabs (i) : Slab.Family (fun ℓ => (t.showAt ℓ).slab i) n t.δ := by
  obtain ⟨_,_,_,h⟩ := ht; exact h.slabs i

lemma room (hn : 6 ≤ n) : Room t.P :=
  (ht.at_span hn ht.center).room

section
variable {ℓ} (hℓ : ℓ ∈ t.span)
include hℓ

lemma cd_G (i) (x) : ContDiffAt ℝ n (fun z => (t.showAt z.1).G i z.2) (ℓ,x) :=
  ((ht.slabs i).cdG (abs_le.mpr hℓ) (Slab.margin_tx ht.pos.le x)).comp
    (f := fun z => (z.1,tx 0 z.2)) (ℓ,x)
    (contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd))

lemma cd_base [SecondAPI] {k : ℕ} (hk : k+1 ≤ n) (i) (x) :
    ContDiffAt ℝ k (fun z => (t.showAt z.1).base i z.2) (ℓ,x) :=
  (ht.slabs i).cdData (abs_le.mpr hℓ) hk x

lemma cd_B (i) (x) (η) (he : η ≠ 0) :
    ContDiffAt ℝ n (fun z => (t.showAt z.1.1).B i z.1.2 z.2) ((ℓ,x),η) :=
  ((ht.slabs i).cdF (abs_le.mpr hℓ) (Slab.margin_tx ht.pos.le x) he).comp
    (f := fun z => (z.1.1,tx 0 z.1.2,z.2)) ((ℓ,x),η)
    (contDiffAt_fst.fst.prodMk ((contDiffAt_const.tx contDiffAt_fst.snd).prodMk contDiffAt_snd))

lemma cd_H (i) (x) : ContDiffAt ℝ n (fun z => (t.showAt z.1).H i z.2) (ℓ,x) :=
  (ht.cd_G hℓ i x).sliceMetric

omit ht hℓ in
private lemma k_top (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma cd_ink (i) (x) (η) :
    ContDiffAt ℝ n (fun z => (t.showAt z.1.1).ink i z.1.2 z.2) ((ℓ,x),η) :=
  cd_gasInk (x := (ℓ,x)) (B := fun z : ℝ × V 3 => (t.showAt z.1).B i z.2) (k_top n)
    (ht.cd_B hℓ i x) η

include hn

lemma cd_scale (x) :
    ContDiffAt ℝ n (fun z => (t.showAt z.1).scale z.2) (ℓ,x) :=
  (contDiffAt_const.mul ((((ht.room hn).cd_Y.of_le (k_top n)).comp contDiff_snd).contDiffAt.pow
      _)).smul
    (cd_gram (H := fun z : ℝ × V 3 => (t.showAt z.1).H .past z.2)
      (x := (ℓ,x)) (B := fun z : ℝ × V 3 => (t.showAt z.1).B .past z.2) (k_top n)
      ((ht.at_span hn hℓ).pos .past x) (ht.cd_H hℓ .past x) (ht.cd_B hℓ .past x))

private lemma cd_root {x} (hx : x ∈ yard t.P) {η} (he : η ≠ 0) :
    ContDiffAt ℝ n (fun z => (t.showAt z.1.1).root (reduce z.1.2) z.2) ((ℓ,x),η) := by
  have r := ht.room hn
  obtain ⟨_,_,_,h⟩ := ht
  have rr := h.cdRoot (abs_le.mpr hℓ) (r.yard_root hx) he
  exact rr.comp (f := fun z => (z.1.1,reduce z.1.2,z.2)) ((ℓ,x),η)
    (contDiffAt_fst.fst.prodMk
      ((((r.cd_rep (r.yard_gap hx).2).of_le (k_top n)).comp (f := fun z => z.1.2)
          ((ℓ,x),η) contDiffAt_fst.snd).prodMk
        contDiffAt_snd))

omit ht hn hℓ in
private lemma cd_ratio {H : M} {η} (hp : H.PosDef) (he : η ≠ 0) :
    ContDiffAt ℝ n (fun z => √(2 * cell / mass / den z.1 z.2)) (H,η) := by
  have hd := den_pos hp he
  have nn : 2 * cell / mass / den H η ≠ 0 := by
    have := cell_pos
    have := mass_pos
    positivity
  exact (contDiffAt_const.div (cd_den hp he) hd.ne').sqrt nn

private lemma cd_ratio_scene (x) {η} (he : η ≠ 0) :
    ContDiffAt ℝ n
      (fun z => √(2 * cell / mass / den ((t.showAt z.1.1).H .past z.1.2) z.2)) ((ℓ,x),η) := by
  have pos := (ht.at_span hn hℓ).pos .past x
  exact (cd_ratio pos he).comp
    (f := fun z : (ℝ × V 3) × V 3 => ((t.showAt z.1.1).H .past z.1.2,z.2)) ((ℓ,x),η)
    (((ht.cd_H hℓ .past x).comp (f := Prod.fst) ((ℓ,x),η) contDiffAt_fst).prodMk contDiffAt_snd)

lemma cd_gain (x) (η) :
    ContDiffAt ℝ n (fun z => (t.showAt z.1.1).gain z.1.2 z.2) ((ℓ,x),η) := by
  have r := ht.room hn
  by_cases hx : x ∈ yard t.P
  swap
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.snd.eventually
      ((closed_yard t.P).isOpen_compl.eventually_mem hx)] with z hz
    have e : sew (t.showAt z.1.1).P z.1.2 = 0 := not_ne_iff.mp fun h => hz (r.sew_supp h)
    rw [Scene.gain,e,zero_mul,mul_zero]
  unfold Scene.gain
  conv => enter [3,z,1]; rw [← pow_one (chi _)]
  refine contDiffAt_masked (k_top n) (by decide) contDiffAt_snd (fun he => ?_)
  change η ≠ 0 at he
  apply ContDiffAt.mul
  · exact ((r.cd_sew.of_le (k_top n)).comp contDiff_fst.snd).contDiffAt
  apply (ht.cd_root hn hℓ hx he).mul
  exact ht.cd_ratio_scene hn hℓ x he

end

include hn

lemma exists_fits : ∃ a, t.Fits a := by
  have ht' := ht
  obtain ⟨_,_,_,h⟩ := ht'
  obtain ⟨x,p,hx,hb⟩ := h.bright
  have hr := ht.room hn
  have hρ : t.P.ρ x ≤ t.P.R/4 := by linarith only [hx.2,hr.D,hr.gap]
  have hx' : reach t.P x ∈ Icc (3*t.P.D) (t.P.R/4) :=
    (hr.reach_eq (x := x) (by rarith [hρ,hr.R])).symm ▸ ⟨hx.1.le,hρ⟩
  let f (x : V 3) (ℓ : ℝ) := ((t.showAt ℓ).scale x).test
  have pos (ℓ) (hℓ : ℓ ∈ t.span) : 0 < f x ℓ :=
    (ht.at_span hn hℓ).scale_bright hx' (p := p) (hb (abs_le.mpr hℓ))
  have c (ℓ) (hℓ : ℓ ∈ t.span) : ContinuousAt (Function.uncurry f) (x,ℓ) :=
    (cd_test.continuous.continuousAt.comp (ht.cd_scale hn hℓ x).continuousAt).comp
      (f := Prod.swap) (x := (x,ℓ)) (continuousAt_snd.prodMk continuousAt_fst)
  have co : ContinuousOn (f x) t.span := fun _ hℓ =>
    ((c _ hℓ).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨a,ha,low⟩ := t.compact_span.exists_forall_le' co pos
  refine ⟨a/3, by positivity, ?_, x, mem_interior_iff_mem_nhds.mpr
    (inter_mem (hr.yard_interior hx') ?_)⟩
  · intro x k
    unfold patch
    simp only [mem_ofPred_eq]
    exact forall_congr' fun ℓ => imp_congr_right fun hℓ => by
      rw [(ht.at_span hn hℓ).per_scale x k]
  · change ∀ᶠ y in 𝓝 x, ∀ ℓ ∈ t.span, 2*(a/3) ≤ f y ℓ
    refine t.compact_span.eventually_forall_of_forall_eventually fun ℓ hℓ => ?_
    have bound : 2*(a/3) < f x ℓ := by rarith [ha,low ℓ hℓ]
    exact (c _ hℓ).eventually (le_mem_nhds bound)

lemma fits : t.Fits t.bar := by
  rw [bar,dite_eq_left (ht.exists_fits hn)]
  exact (ht.exists_fits hn).choose_spec

lemma plot : Column.Patch (yard t.P) t.plot :=
  (ht.fits hn).2

lemma rank {ℓ} (hℓ : ℓ ∈ t.span) {x} (hx : x ∈ t.plot) (b : Bill) :
    ∑ i, t.rail i ℓ x b • (t.showAt ℓ).scale x (fork i) = b :=
  row_sum (ht.fits hn).1 (hx ℓ hℓ) b

lemma cd_rail (i) {ℓ} (hℓ : ℓ ∈ t.span) (x) :
    ContDiffAt ℝ n (fun z => t.rail i z.1 z.2) (ℓ,x) :=
  ((cd_row (ht.fits hn).1 i).of_le (k_top n)).comp_contDiffAt _ (ht.cd_scale hn hℓ x)

end Sound

end Track

/-! ## Sharp estimates for an internal member of a standard family

We use level 2 as in `sharp` throughout. -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma compact_halo {S : Set F} {K : Hy (Set E)} {f : Hy (E → F)}
    (hk : Std 2 K) (hc : Ev (IsCompact K)) (hf : Std 2 f)
    (hd : Ev (ContinuousOn f K)) (hs : Ev (MapsTo f K S))
    {x : Hy E} (hx : Ev (x ∈ K)) :
    Halo 2 S (f x) :=
  Halo.of_compact_subset (hk.map₂ hf (fun k g => g '' k))
    ((hc.and hd).mono fun h => h.1.image_of_continuousOn h.2)
    (hs.mono fun h => h.image_subset) (hx.mono fun h => mem_image_of_mem _ h)

lemma compact_jet {K : Hy (Set E)} {f : Hy (E → F)}
    (hk : Std 2 K) (hc : Ev (IsCompact K)) (hf : Std 2 f)
    (hd : ∀ n : ℕ, Ev (∀ y ∈ K, ContDiffAt ℝ n f y))
    {x : Hy E} (hx : Ev (x ∈ K)) :
    AllJetAt sharp 1 f x := by
  intro n
  refine .of_bound (compact_halo (S := univ) hk hc (hf.map (jnorm n))
    ((hd n).mono fun h _ hy => (h _ hy).continuousAt_jnorm.continuousWithinAt)
    (.of_forall (fun _ => trivial)) hx).bound ?_
  filter_upwards [hd n,hx] with _ hd hx using ⟨hd _ hx, le_abs_self _⟩

lemma jet_shift {b : Budget} {A : Hy ℝ} {x y : Hy E} {f : Hy (E → F)}
    (h : AllJetAt b A f y) (hp : Ev (∀ z, f (z + (y - x)) = f z)) :
    AllJetAt b A f x :=
  ((h.congr_point (.of_forall (sub_add_cancel ..).symm)).comp_add_left _).congr
    (hp.mono fun h => .of_forall fun z => by dsimp only; rw [add_comm, h])

end

lemma reduce_gap (x : V 3) : ∃ k, reduce x - x = grid k := by
  obtain ⟨k,hk⟩ := PDE.exists_reduce x
  exact ⟨k,by rw [hk,add_sub_cancel_left]; rfl⟩

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Hy ℝ}

lemma jet_rep {x : Hy (V 3)} {f : Stage F}
    (hp : Ev (TPer f)) (h : AllJetAt sharp A f (reduce x)) :
    AllJetAt sharp A f x := by
  refine jet_shift h ?_
  filter_upwards [hp] with _ hp
  obtain ⟨k,hk⟩ := reduce_gap x
  rw [hk]; exact fun _ => hp ..

lemma ps_rep {z : Hy (PS 3)} {f : Hy (PS 3 → F)}
    (hp : Ev (∀ η, TPer fun x => f (x,η)))
    (h : AllJetAt sharp A f (reduce z.1,z.2)) :
    AllJetAt sharp A f z := by
  refine jet_shift h ?_
  filter_upwards [hp] with _ hp
  rintro ⟨x,η⟩
  obtain ⟨k,hk⟩ := reduce_gap z.1
  change f (x + (reduce z.1 - z.1),η + (z.2-z.2)) = _
  rw [hk,sub_self,add_zero]
  exact hp η x k

end

def cube : Set (V 3) := Metric.closedBall 0 (1/2)

lemma rep_cube (x : V 3) : reduce x ∈ cube :=
  Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact PDE.norm_reduce_le x)

/-- A day of the weld. The track is standard; the day needn't be. -/
structure Tempo where
  t : Hy Track
  ℓ : Hy ℝ
  std : Std 2 t
  sound (n : ℕ) : Ev (t.Sound n)
  span : Ev (ℓ ∈ t.span)

namespace Tempo

variable (p : Tempo)

def s : Hy Scene := p.t.showAt p.ℓ

lemma ok : Ev p.s.Sound :=
  ((p.sound 6).and p.span).mono fun h => h.1.at_span le_rfl h.2

lemma room : Ev (Room p.s.P) := p.ok.mono fun h => h.room

lemma std_P : Std 2 p.s.P := p.std.map Track.P

lemma patch : Ev (Column.Patch (yard p.s.P) p.t.plot) :=
  (p.sound 6).mono fun h => h.plot le_rfl

lemma rank :
    Ev (∀ x ∈ p.t.plot, ∀ b : Bill,
      ∑ i, p.t.rail i p.ℓ x b • p.s.scale x (fork i) = b) :=
  ((p.sound 6).and p.span).mono fun h _ hx => h.1.rank le_rfl h.2 hx

lemma ℓ_bd : ‖p.ℓ‖ ≲[sharp] 1 :=
  (Halo.of_compact_subset (p.std.map Track.span) (.of_forall (fun h => p.t.compact_span h))
    (.of_forall (fun _ => mem_univ _)) p.span).bound

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jets {K : Set E} (hk : IsCompact K) (f : Track → ℝ → E → F)
    (hf : ∀ k : ℕ, Ev (∀ ℓ ∈ p.t.span, ∀ y ∈ K,
      ContDiffAt ℝ k (Function.uncurry (f p.t)) (ℓ,y)))
    {x : Hy E} (hx : Ev (x ∈ K)) :
    AllJetAt sharp 1 (f p.t p.ℓ) x :=
  ((AllJetAt.const p.ℓ_bd).prodMk
    (.id (Halo.of_isCompact hk hx).bound)).comp_left
      (compact_jet (p.std.map (fun t => t.span ×ˢ K))
        (.of_forall (fun h => (p.t.compact_span.prod hk) h))
        (p.std.map (fun t => Function.uncurry (f t)))
        (fun k => (hf k).mono fun h _ hy => h _ hy.1 _ hy.2)
        (p.span.and hx))

lemma jets_collar (f : Scene → V 3 → V 3 → F)
    (hf : ∀ k : ℕ, Ev (∀ ℓ ∈ p.t.span, ∀ x η, η ≠ 0 →
      ContDiffAt ℝ k (fun z => f (p.t.showAt z.1.1) z.1.2 z.2) ((ℓ,x),η)))
    (hp : Ev (TPer (f p.s)))
    {z : Hy (PS 3)} (hz : Ev (z.2 ∈ collar)) :
    AllJetAt sharp 1 (Function.uncurry (f p.s)) z := by
  apply ps_rep (hp.mono fun h η x k => congrFun (h x k) η)
  refine p.jets ((isCompact_closedBall 0 (1/2)).prod compact_collar)
    (fun t ℓ => Function.uncurry (f (t.showAt ℓ))) ?_
    (x := (reduce z.1,z.2)) ((Ev.of_forall (rep_cube _)).and hz)
  intro k
  filter_upwards [hf k] with _ h
  rintro ℓ hℓ ⟨x,η⟩ ⟨-,he⟩
  exact (h ℓ hℓ x η (collar_ne he)).comp
    (f := fun z : ℝ × PS 3 => ((z.1,z.2.1),z.2.2)) (ℓ,x,η)
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)

lemma slow [FiniteDimensional ℝ F] [TorBoxAPI] (f : Track → ℝ → V 3 → F)
    (hf : ∀ k : ℕ, Ev (∀ ℓ ∈ p.t.span, ∀ x,
      ContDiffAt ℝ k (Function.uncurry (f p.t)) (ℓ,x)))
    (hp : Ev (TPer (f p.t p.ℓ))) : Macro (f p.t p.ℓ) 1 :=
  Macro.of_jet hp fun _ => jet_rep hp (p.jets (isCompact_closedBall _ _) f
    (fun k => (hf k).mono fun h ℓ hℓ x _ => h ℓ hℓ x) (.of_forall (rep_cube _)))

end

lemma halo (i) (x : Hy (V 3)) : Halo 2 {g | Sliced g} (p.s.G i x) := by
  suffices h : Halo 2 {g | Sliced g} (p.s.G i (reduce x)) from
    h.congr (p.ok.mono fun hs => per_rep (hs.per_G i) _)
  refine compact_halo (p.std.map (fun t => t.span ×ˢ cube))
    (.of_forall (fun h => (p.t.compact_span.prod (isCompact_closedBall _ _)) h))
    (p.std.map (fun t (z : ℝ × V 3) => (t.showAt z.1).G i z.2)) ?_ ?_
    (x := (p.ℓ,reduce x)) (p.span.mono fun h => ⟨h,rep_cube _⟩)
  · filter_upwards [p.sound 0] with _ ht
    exact fun _ hz => (ht.cd_G hz.1 i _).continuousAt.continuousWithinAt
  · filter_upwards [p.sound 6] with _ ht
    exact fun _ hz => (ht.at_span le_rfl hz.1).sliced i _

lemma space (i) : Space (p.s.H i) :=
  fun x => (p.halo i x).map (f := sliceMetric)
    (fun _ _ => (contDiffAt_id (n := 0)).sliceMetric.continuousAt)
    (fun _ h => Sliced.sliceMetric_posDef h)

lemma jets_ink (i) {z : Hy (PS 3)} (hz : Ev (z.2 ∈ collar)) :
    AllJetAt sharp 1 (Function.uncurry (p.s.ink i)) z :=
  p.jets_collar (fun s => s.ink i)
    (fun k => (p.sound k).mono fun ht _ hℓ x η _ => ht.cd_ink hℓ i x η)
    (p.ok.mono fun hs => hs.per_ink i) hz

lemma jets_gain {z : Hy (PS 3)} (hz : Ev (z.2 ∈ collar)) :
    AllJetAt sharp 1 (Function.uncurry p.s.gain) z :=
  p.jets_collar Scene.gain
    (fun k => (p.sound (k+6)).mono fun ht _ hℓ x η _ =>
      (ht.cd_gain (by omega) hℓ x η).of_le (by exact_mod_cast Nat.le_add_right k 6))
    (p.ok.mono fun hs => hs.per_gain) hz

section
variable [TorBoxAPI]

lemma slow_base [Plane.API] [SecondAPI] (i) : Macro (p.s.base i) 1 :=
  p.slow (fun t ℓ => (t.showAt ℓ).base i)
    (fun k => (p.sound (k+1)).mono fun ht _ hℓ => ht.cd_base hℓ le_rfl i)
    (p.ok.mono fun hs => hs.per_base i)

lemma slow_H (i) : Macro (p.s.H i) 1 :=
  p.slow (fun t ℓ => (t.showAt ℓ).H i)
    (fun k => (p.sound k).mono fun ht _ hℓ => ht.cd_H hℓ i)
    (p.ok.mono fun hs => hs.per_H i)

lemma slow_rail (i) : Macro (p.t.rail i p.ℓ) 1 :=
  p.slow (fun t => t.rail i)
    (fun k => (p.sound (k+6)).mono fun ht _ hℓ x =>
      (ht.cd_rail (by omega) i hℓ x).of_le (by exact_mod_cast Nat.le_add_right k 6))
    (p.ok.mono fun hs x k => congrArg (row _ i) (hs.per_scale x k))

lemma slow_mask (f : Plan → V 3 → ℝ) (hp : ∀ P, TPer (f P))
    (hc : ∀ P, Room P → ContDiff ℝ ∞ (f P)) : Macro (f p.s.P) 1 :=
  Smooth.macro_one
    ⟨.of_forall (hp _), fun _ => p.room.mono fun h =>
      (hc _ h).of_le (WithTop.coe_le_coe.mpr le_top)⟩
    (p.std_P.map f)

lemma slow_X : Macro (X p.s.P) 1 :=
  p.slow_mask _ per_X (fun _ h => h.cd_X)

lemma slow_Y : Macro (Y p.s.P) 1 :=
  p.slow_mask _ per_Y (fun _ h => h.cd_Y)

lemma slow_Z : Macro (Z p.s.P) 1 :=
  p.slow_mask _ per_Z (fun _ h => h.cd_Z)

lemma slow_sew : Macro (sew p.s.P) 1 :=
  p.slow_mask _ per_sew (fun _ h => h.cd_sew)

lemma slow_turn : Macro (turn p.s.P) 1 :=
  p.slow_mask _ per_turn (fun _ h => h.cd_turn)

end
end Tempo

/-! ## Charge fidelity -/

open MeasureTheory

lemma dose_fidelity {h : Hy M} {B f : Hy (V 3 → ℝ)} {r : Hy ℝ}
    (hp : Ev h.PosDef) (hh : Halo 2 {z | Matrix.PosDef z} h)
    (hb : Ev (Clear B ∧ Homo (-4) B)) (hf : Ev (Band f))
    (eq : ∀ η : Hy (V 3), Ev (rad η = 1) → radialize f η - B η ≲[sharp] r) :
    ‖dose h f - dose h (gasInk B)‖ ≲[sharp] r := by
  let g : Hy (V 3 → Bill) :=
    fun η => (gasInk (radialize f) η - gasInk B η) • rate h η
  refine Budget.Bound.trans (.of_ev_eq (y := ‖∫ η, g η‖) ?_) ?_
  · filter_upwards [hp,hb,hf] with _ hp hb hf
    rw [← dose_radialize hp hf,dose,dose,
      ← integral_sub (hf.radial_clear.band.smul (clear_rate hp)).int
        (hb.1.band.smul (clear_rate hp)).int]
    simp only [g,sub_smul]
  refine .norm_integral (.of_forall compact_collar.measure_lt_top)
    (.of_forall (fun _ hz => by
      simp only [g,gasInk_out _ hz,sub_self,zero_smul]))
    (fun η hz => ?_)
  have eh := eq (dir η) (hz.mono fun h => rad_dir (collar_ne h))
  let m (η : V 3) := (rad η ^ (-4:ℤ)) * (chi (rad η)^2 / mass)
  have halo : Halo 2 collar η := Halo.of_isCompact compact_collar hz
  have mr : ‖m η‖ ≲[sharp] 1 :=
    (halo.map (f := m) (t := univ)
      (fun η h => (continuous_rad.continuousAt.zpow₀ _
        (.inl (rad_pos_iff.mpr (collar_ne h)).ne')).mul
          ((contDiff_chi_rad.continuous.continuousAt.pow _).div_const _))
      (mapsTo_univ ..)).bound
  have rt : ‖rate h η‖ ≲[sharp] 1 :=
    ((hh.prod halo).allJetAt (f := Function.uncurry rate)
      (fun _ h => cd_rate h.1 (collar_ne h.2))).val
  have d : gasInk (radialize f) η - gasInk B η ≲[sharp] r := by
    refine Budget.Bound.trans (.of_ev_eq
      (y := m η * (radialize f (dir η) - B (dir η))) ?_) ?_
    · filter_upwards [hz,hb] with _ hz hb
      have ne := collar_ne hz
      rw [gasInk,gasInk,(radialize_homo _).dir ne,hb.2.dir ne]
      unfold m; ring
    · fgrow [mr, eh]
  simp only [g,norm_smul]
  fgrow [rt,d]

/-! ## Ink operations -/

lemma jet_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Hy E) :
    AllJetAt sharp 1 (fun y => y - x) x := by
  have h : AllJetAt sharp 1 (fun y => y) (-x+x) :=
    .id (by simp only [neg_add_cancel,norm_zero]; exact .zero)
  exact (h.comp_add_left _).congr
    (.of_forall (.of_forall fun _ => (sub_eq_neg_add ..)))

lemma stage_ps {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TorBoxAPI] {f : Stage E} (hf : Macro f 1)
    (z : Hy (PS 3)) : AllJetAt sharp 1 (fun y => f y.1) z :=
  (hf.jet z.1).comp_centered (f := Prod.fst) (jet_center z).fst

section
variable [Freq] {a b : Hy F.Ink}

lemma ink_band (ha : F.Ink.Good a) : Ev (∀ x, Band (a x)) := by
  obtain ⟨v,hv,-,hh⟩ := ha.hard
  have hc : Ev (∀ z : PS 3, z.2 ≠ 0 → ContinuousAt (Function.uncurry a) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (ha.jet z 0 hz 0).cd.mono fun h => h.continuousAt
  filter_upwards [hv,hh,hc] with _ hp hh hc x
  exact ⟨fun η he => (hc (x,η) he).comp (continuousAt_const.prodMk continuousAt_id),
    _,_,inv_pos.mpr hp,hh x⟩

lemma ink_add (ha : F.Ink.Good a) (hb : F.Ink.Good b) :
    F.Ink.Good (fun x η => a x η + b x η) where
  per := (ha.per.and hb.per).mono fun h η x k =>
    congrArg₂ (· + ·) (h.1 η x k) (h.2 η x k)
  jet z d hz := (ha.jet z d hz).add (hb.jet z d hz)
  hard := by
    obtain ⟨v,hv,vs,hv'⟩ := ha.hard
    obtain ⟨w,hw,ws,hw'⟩ := hb.hard
    refine ⟨v+w, (hv.and hw).mono fun h => add_pos h.1 h.2, vs.add ws, ?_⟩
    filter_upwards [hv,hw,hv',hw'] with _ hv hw va wb x η ne
    by_cases hz : a x η = 0
    · have hb : b x η ≠ 0 := fun h => ne (by rw [hz,h,add_zero])
      have le : w ≤ v+w := le_add_of_nonneg_left hv.le
      exact ⟨(inv_anti₀ hw le |>.trans (wb x η hb).1), (wb x η hb).2.trans le⟩
    · have le : v ≤ v+w := le_add_of_nonneg_right hw.le
      exact ⟨(inv_anti₀ hv le |>.trans (va x η hz).1), (va x η hz).2.trans le⟩

lemma ink_mask [TorBoxAPI] (ha : F.Ink.Good a) {f : Stage ℝ} (hf : Macro f 1) :
    F.Ink.Good (fun x η => f x ^ 2 * a x η) where
  per := (hf.smooth.per.and ha.per).mono fun h η x k =>
    congrArg₂ (fun r s => r^2 * s) (h.1 x k) (h.2 η x k)
  hard := by
    obtain ⟨v,hv,vs,hv'⟩ := ha.hard
    exact ⟨v,hv,vs,hv'.mono fun h x η ne => h x η (right_ne_zero_of_mul ne)⟩
  jet z d hz := by
    simp only [sq]
    have h := stage_ps hf z
    simpa only [one_mul] using (h.mul h).mul (ha.jet z d hz)

lemma Tempo.good_ink (p : Tempo) (i) : F.Ink.Good (p.s.ink i) where
  per := p.ok.mono fun h η x k => congrFun (h.per_ink i x k) η
  hard := ⟨2,.of_forall (by norm_num),.const _,.of_forall (fun _ _ hn => by
    have h := chi_collar (gasInk_chi hn)
    exact ⟨by simpa [one_div] using h.1,h.2⟩)⟩
  jet z d _ := by
    by_cases he : Ev (z.2 ∈ collar)
    · apply (p.jets_ink i he).mono
      have hr η (h : η ∈ collar) := rad_pos_iff.mpr (collar_ne h)
      obtain ⟨c,hc,low⟩ := compact_collar.exists_forall_le'
        (continuous_rad.continuousOn.rpow_const (p := d) (fun η h => .inl (hr η h).ne'))
        (fun η h => Real.rpow_pos_of_pos (hr η h) _)
      have k : 1 ≲[sharp] c := by fgrow [hc]
      exact k.trans (.of_le (.of_forall hc.le) (he.mono fun h => low _ h))
    · refine AllJetAt.zero.congr ?_
      filter_upwards [ev_not.mpr he] with _ h
      exact (continuousAt_snd.eventually
        (compact_collar.isClosed.isOpen_compl.eventually_mem h)).mono
          fun _ hy => gasInk_out _ hy

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
