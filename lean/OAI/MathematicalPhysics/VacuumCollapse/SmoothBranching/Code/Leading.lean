module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeParameters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.DecoderRaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeFaces
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The leading calculus (Co)

Propagate an approximation by scalar spectra through cost `a ≤ .8ι`.
Even for off-model inputs, we pass through a common scalar state `dip`
for all emissions of the same gate. This is used to see alignment.

At a terminal: `Cast` the signal as a tagged scalar.
At an emitting gate: `Drop` to the effective scalar quartic.
After a wire: `Take` delivery of a scalar, to be passed through
`finish` at the terminal (which can be deferred till after summing).

In each case the first argument is the cost, last arguments are the
actual data and the scalar.

Workflow (main results):
* `drop_cast` and `drop_dip`: at a gate, produce `Drop` from `Cast`s at
  the terminals, or from arbitrary signals if no aperture I.
* `rule_play`: an instruction with predictable leading table is governed
  by the rule `Drop` → `Take`.
* `Take.sum`, `.add`, `.add_noise`.
* `Take.cast`: at the receiving terminal produce `Cast` with the
  `finish`ed scalar.

This way masks at intermediate aperture I can be entirely suppressed.
We enforce extra regularity on scalar states as needed, by an invariant
of local constancy through .8ι, `Calm`. This is introduced by the lifts
at non-intermediate apertures, even for quite arbitrary signals.

Throughout, we actually pass between **full masks** (on the real side)
and **compact kernels** (on the scalar side). This is transparent
thanks to the cut-mask estimates on `Band`. Features like `Calm` benefit
from compact kernels too (`low` and `slow_spread`, on bypassing a narrow mask
and on introducing calmness by spreading, respectively).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Leading

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Ultra.LocalTactic Ultra.LocalTools

open Ultra Param Cal CPU CPU.Spec
open Decoder (Slots)

abbrev Aps := Fin 4 → Aperture
abbrev Tag := Chan → ℂ
abbrev Join := Input → ℂ

section
variable [Device] [UIdx]

/-- The actual leading scalar gate response. -/
def dip (y : ℕ) (aps : Aps) (j : Join) (x : Slots) : Spec1 :=
  fun q => ∑ i ∈ inputs, j i * quad (fun s =>
    spread (liftK y (aps s)) (x s (i s)) q)

/-- Source lift, bypassed at I. -/
def rise (y : ℕ) (ap : Aperture) (f : Spec1) : Spec1 :=
  if ap = .I then f else spread (liftK y ap) f

/-- Aligned scalar response. -/
def ringOut (y : ℕ) (aps : Aps) (f : Fin 4 → Spec1) : Spec1 :=
  fun q => quad (fun s => rise y (aps s) (f s) q)

/-- The modulated delivery, after dropping the dilator's scalar price. -/
def send (z : ℕ) (c : ℂ) (d ξ : ℝ) (f : Spec1) : Spec1 :=
  fun q => c * Micro.cis (q/(1+d) * ξ / cal.h z) * f (q/(1+d))

/-- Destination logic mask, bypassed at I. -/
def finish [Shapes] (z : ℕ) (ap : Aperture) (f : Spec1) : Spec1 :=
  if ap = .I then f else spread (logicK z ap) f

def frame (y : ℕ) (aps : Aps) (z : ℕ) (ap : Aperture) (d ξ : ℝ) : Frame where
  h := cal.h z
  hIn := cal.h y
  H := cal.h z ^ apσ ap
  HIn := fun s => cal.h y ^ liftσ (aps s)
  span := cal.h z ^ (e/2)
  d := d
  ξ := ξ

end

def table [Shapes] [UIdx] (j : Join) (ap : Aperture) (t : Tag) (c : ℂ) : Table :=
  fun k i p => if p = 0 then (c * j i * t k) • logicMask ap else 0

section
variable [Scale]

/-- Unit cost signal polarity tags at a terminal. -/
def TagOK (t : Hy Tag) : Prop :=
  ∀ k : Hy Chan, Ev (k ∈ channels) → ‖t k‖ ≲[sub] 1

def JoinOK (j : Hy Join) : Prop :=
  ∀ i : Hy Input, Ev (i ∈ inputs) → ‖j i‖ ≲[sub] 1

structure Dual (j : Hy Join) (ts : Hy (Fin 4 → Tag)) : Prop where
  join : JoinOK j
  tag (s : Hy (Fin 4)) : TagOK (ts s)
  normed : Ev (∑ i ∈ inputs, j i * quad (fun s => ts s (i s)) = 1)

/-- Scalar spectrum of unit cost, measurable bounded but not necessarily rapidly
decaying. -/
structure Pool (f : Hy Spec1) : Prop where
  mb : Ev (MB f)
  bound (q : Hy ℝ) : ‖f q‖ ≲[sub] 1

/-- Stable at the intermediate convolution scales. -/
def Calm (f : Hy Spec1) : Prop :=
  ∀ q q' : Hy ℝ, q - q' ≲[sub] hh ^ (1 - σR / 4) →
    ‖f q - f q'‖ ≲[sub] hh ^ (0.8*ι)

/-- A signal represented as its tag times a scalar. -/
structure Cast (a : Hy ℝ) (ap : Hy Aperture) (t : Hy Tag)
    (u : Hy Signal) (f : Hy Spec1) : Prop where
  unit : SignalOK 0 u
  pool : Pool f
  calm : Ev (ap = .I) → Calm f
  near (k : Hy Chan) (hk : Ev (k ∈ channels)) (q : Hy ℝ) :
    ‖u k q - t k * f q‖ ≲[sub] hh ^ a

variable [Device]

/-- Slot signals mapped by `dip` to the scalar. -/
structure Drop (a : Hy ℝ) (y : Hy ℕ) (aps : Hy Aps) (j : Hy Join)
    (x : Hy Slots) (f : Hy Spec1) : Prop where
  unit (s : Hy (Fin 4)) : SignalOK 0 (x s)
  pool : Pool f
  calm : Calm f
  near (q : Hy ℝ) : ‖dip y aps j x q - f q‖ ≲[sub] hh ^ a

variable [Shapes]

/-- A scalar delivery representing the signal. -/
structure Take (a : Hy ℝ) (z : Hy ℕ) (ap : Hy Aperture) (t : Hy Tag)
    (u : Hy Signal) (g : Hy Spec1) : Prop where
  pool : Pool g
  cast : Cast a ap t u (finish z ap g)

/-- Instruction validation. -/
structure Rule (y : Hy ℕ) (aps : Hy Aps) (j : Hy Join)
    (z : Hy ℕ) (ap : Hy Aperture) (t : Hy Tag)
    (c : Hy ℂ) (d ξ : Hy ℝ) (act : Hy (Slots → Signal)) : Prop where
  pass {a : Hy ℝ} (ha : Ev (a ≤ 0.8*ι))
    {x : Hy Slots} {f : Hy Spec1} (hx : Drop a y aps j x f) :
    Take a z ap t (act x) (send z c d ξ f)

end

/-! ## Locality -/

@[local_rule]
lemma TagOK.loc : local_pred% YY (fun h => @TagOK ⟨h⟩) := by
  show_local

@[local_rule]
lemma JoinOK.loc : local_pred% YY (fun h => @JoinOK ⟨h⟩) := by
  show_local

@[local_rule]
lemma Dual.loc : local_pred% YY (fun h => @Dual ⟨h⟩) := by
  local_fields
  show_local

@[local_rule]
lemma Pool.loc : local_pred% YY (fun h => @Pool ⟨h⟩) := by
  local_fields
  show_local

@[local_rule]
lemma Calm.loc : local_pred% YY (fun h => @Calm ⟨h⟩) := by
  show_local

@[local_rule]
lemma Cast.loc : local_pred% YY (fun h => @Cast ⟨h⟩) := by
  local_fields
  show_local

@[local_rule]
lemma Drop.loc [Device] : local_pred% YY (fun h => @Drop ⟨h⟩ _) := by
  local_fields
  show_local

@[local_rule]
lemma Take.loc [Device] [Shapes] : local_pred% YY (fun h => @Take ⟨h⟩ _ _) := by
  local_fields
  show_local

@[local_rule]
lemma Rule.loc [Device] [Shapes] : local_pred% YY (fun h => @Rule ⟨h⟩ _ _) := by
  local_fields
  show_local

/-! ## Auxiliary bounds -/

open MeasureTheory
open scoped ComplexConjugate

lemma loc_sum {ι X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    {P : Hy X → Hy Y → Prop} (hP : Local₂ YY P) (h0 : P 0 0)
    (hadd : ∀ {x y : Hy X} {u v : Hy Y}, P x u → P y v → P (x + y) (u + v))
    {s : Hy (Finset ι)} (hs : Std YY s)
    {f : Hy (ι → X)} {g : Hy (ι → Y)} (h : ∀ i : Hy ι, Ev (i ∈ s) → P (f i) (g i)) :
    P (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  cases isEmpty_or_nonempty ι
  · uswap h0 using [hP]
    refine .of_forall ?_
    intro
    rw [show s = ∅ by ext i; exact isEmptyElim i, Finset.sum_empty, Finset.sum_empty]
  have hl : Local YY (fun t => P (∑ i ∈ t, f i) (∑ i ∈ t, g i)) := by show_local [hP]
  refine hl.finite_insert_induction (hs.map Finset.card) ?_ ?_ _ (.of_forall (by simp))
  · simpa only [Finset.sum_empty] using h0
  intro i t hi _ hn ht
  uswap hadd (h i hi) ht using [hP]
  filter_upwards [hn] with _ hn
  rw [Finset.sum_insert hn, Finset.sum_insert hn]

section
open scoped Ultra.Grow Ultra.UPar
variable [Scale]

/-- Two unit values agreeing through cost a. -/
structure Tied (a : Hy ℝ) (x y : Hy ℂ) : Prop where
  left : ‖x‖ ≲[sub] 1
  right : ‖y‖ ≲[sub] 1
  near : ‖x - y‖ ≲[sub] hh ^ a

omit [Scale] in
@[local_rule]
lemma Tied.loc : local_pred% YY (fun h => @Tied ⟨h⟩) := by local_fields; show_local

namespace Tied

variable {a : Hy ℝ} {x x' y y' z : Hy ℂ}

lemma refl (hx : ‖x‖ ≲[sub] 1) : Tied a x x :=
  ⟨hx, hx, by simp only [sub_self, norm_zero]; ugrow []⟩

lemma zero : Tied a 0 0 := refl (by simp only [norm_zero]; ugrow [])

lemma symm (h : Tied a x y) : Tied a y x :=
  ⟨h.right, h.left, by simpa only [norm_sub_rev] using h.near⟩

lemma trans (h : Tied a x y) (g : Tied a y z) : Tied a x z :=
  ⟨h.left, g.right, by
    vgrow [h.near, g.near, show Ev (x-z = x-y + (y-z)) from .of_forall (by simp)]⟩

lemma mono (h : Tied a x y) (hok : Scale.Ok) {b : Hy ℝ} (hba : Ev (b ≤ a)) : Tied b x y :=
  ⟨h.left, h.right, h.near.trans (hok.rpow_le hba)⟩

lemma add (h : Tied a x y) (g : Tied a x' y') : Tied a (x+x') (y+y') where
  left := by vgrow [h.left, g.left]
  right := by vgrow [h.right, g.right]
  near := by
    have e : Ev (x+x' - (y+y') = x-y + (x'-y')) := .of_forall (by intro; ring)
    vgrow [e, h.near, g.near]

lemma mul (h : Tied a x y) (g : Tied a x' y') : Tied a (x*x') (y*y') where
  left := by vgrow [h.left, g.left]
  right := by vgrow [h.right, g.right]
  near := by
    have e : Ev (x*x' - y*y' = (x-y)*x' + y*(x'-y')) := .of_forall (by intro; ring)
    vgrow [e, h.near, g.left, h.right, g.near]

lemma «conj» (h : Tied a x y) : Tied a (conj x) (conj y) where
  left := by simpa only [RCLike.norm_conj] using h.left
  right := by simpa only [RCLike.norm_conj] using h.right
  near := by simpa only [← map_sub, RCLike.norm_conj] using h.near

lemma quad {x y : Hy (Fin 4 → ℂ)} (h : ∀ s : Hy (Fin 4), Tied a (x s) (y s)) :
    Tied a (quad x) (quad y) :=
  (((h 0).mul (h 1)).mul (h 2).conj).mul (h 3).conj

lemma sum {ι : Type*} {s : Hy (Finset ι)} (hs : Std YY s)
    {x y : Hy (ι → ℂ)} (h : ∀ i : Hy ι, Ev (i ∈ s) → Tied a (x i) (y i)) :
    Tied a (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  loc_sum (by show_local) zero add hs h

end Tied

variable {a σ : Hy ℝ} {f g k : Hy Spec1} {c : Hy ℂ}

private lemma lev : Budget.level 1300 ≤ sub :=
  (Budget.level_mono (by decide : 1300 ≤ YY)).trans level_le_sub

lemma pool_of_band (h : Band 0 f) : Pool f :=
  ⟨h.rapid.mono Rapid.mb, fun q => by simpa using h.bound q⟩

lemma Pool.zero : Pool 0 :=
  ⟨.of_forall MB.zero, fun _ => Tied.zero (a := 0) |>.left⟩

lemma Pool.tie (h : Pool f) (q : Hy ℝ) : Tied a (f q) (f q) :=
  .refl (h.bound q)

lemma Pool.add (h : Pool f) (j : Pool g) : Pool (f+g) :=
  ⟨(h.mb.and j.mb).mono fun t => t.1.add t.2, fun q => ((h.tie (a := 0) q).add (j.tie q)).left⟩

lemma Pool.smul (h : Pool f) (hc : ‖c‖ ≲[sub] 1) : Pool (c • f) :=
  ⟨h.mb.mono fun e => e.smul _, fun q => ((Tied.refl hc).mul (h.tie (a := 0) q)).left⟩

lemma Pool.spread (h : Pool f) (hk : RefKernel σ k) : Pool (spread k f) where
  mb := by
    filter_upwards [h.mb, hk.cont, hk.int] with _ hf hc hi using hf.spread hc.measurable hi
  bound _ := hk.bound lev (fun x _ => h.bound x)

lemma tied_spread (hk : RefKernel σ k) (hf : Pool f) (hg : Pool g)
    (h : ∀ q : Hy ℝ, Tied a (f q) (g q)) (q : Hy ℝ) :
    Tied a (spread k f q) (spread k g q) := by
  refine ⟨(hf.spread hk).bound q, (hg.spread hk).bound q, ?_⟩
  have e : Ev (spread k f q - spread k g q = spread k (f-g) q) := by
    filter_upwards [hk.int, hf.mb, hg.mb] with _ h1 h2 h3
    rw [spread_sub h1 h2 h3, Pi.sub_apply]
  exact (Budget.Bound.of_ev_eq (e.mono (congrArg norm))).trans
    (hk.bound lev fun x _ => (h x).near)

structure Slow (f : Hy Spec1) : Prop where
  pool : Pool f
  calm : Calm f

omit [Scale] in
@[local_rule]
lemma Slow.loc : local_pred% YY (fun h => @Slow ⟨h⟩) := by local_fields; show_local

namespace Slow

variable {q q' : Hy ℝ}

lemma tie (hf : Slow f) (h : q - q' ≲[sub] hh ^ (1 - σR/4)) :
    Tied (0.8*ι) (f q) (f q') :=
  ⟨hf.pool.bound q, hf.pool.bound q', hf.calm q q' h⟩

lemma zero : Slow 0 :=
  ⟨.zero, fun _ _ _ => Tied.zero.near⟩

lemma add (hf : Slow f) (hg : Slow g) : Slow (f+g) :=
  ⟨hf.pool.add hg.pool, fun _ _ h => ((hf.tie h).add (hg.tie h)).near⟩

lemma smul (hf : Slow f) (hc : ‖c‖ ≲[sub] 1) : Slow (c • f) :=
  ⟨hf.pool.smul hc, fun _ _ h => ((Tied.refl hc).mul (hf.tie h)).near⟩

lemma quad {f : Hy (Fin 4 → Spec1)} (h : ∀ s : Hy (Fin 4), Slow (f s)) :
    Slow (fun q => quad (fun s => f s q)) where
  pool := by
    refine ⟨?_, fun q => (Tied.quad (a := 0) (y := fun s => f s q)
      (fun s => (h s).pool.tie q)).left⟩
    filter_upwards [(h 0).pool.mb, (h 1).pool.mb, (h 2).pool.mb, (h 3).pool.mb] with _ h0 h1 h2 h3
    exact ((h0.mul h1).mul h2.conj).mul h3.conj
  calm := fun _ _ he => (Tied.quad (fun s => (h s).tie he)).near

lemma sum {ι : Type*} {s : Hy (Finset ι)} (hs : Std YY s)
    {f : Hy (ι → Spec1)} (h : ∀ i : Hy ι, Ev (i ∈ s) → Slow (f i)) :
    Slow (∑ i ∈ s, f i) :=
  loc_sum (P := fun x _ => Slow x) (g := f) (by show_local) zero add hs h

/-- Bypass a narrower mask. -/
lemma low (hf : Slow f) (hok : Scale.Ok) (hk : RefKernel σ k)
    (hs : Ev (σ + 2*ι ≤ σR/4)) (q : Hy ℝ) :
    Tied (0.8*ι) (spread k f q) (f q) := by
  refine ⟨(hf.pool.spread hk).bound q, hf.pool.bound q, hk.near lev hf.pool.mb ?_ ?_⟩
  · intro x hx
    refine hf.calm x q ?_
    have h : Ev (|x-q| ≤ hh ^ (1-σ-2*ι)) := by
      filter_upwards [hx, hk.supp] with _ e h
      rw [abs_sub_comm]
      exact h _ e
    exact (Budget.Bound.of_abs_le (h.mono fun h => h.trans (le_abs_self _))).trans
      (hok.rpow_le (hs.mono fun h => by linarith only [h]))
  · ugrow [hf.pool.bound q, hok.rpow_le (by upar : Ev (0.8*ι ≤ 2*ι))]

end Slow

omit [Scale] in
private lemma spread_diff {k f : Spec1} (hk : Integrable k) (hf : MB f)
    {R S B : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hsupp : ∀ x, k x ≠ 0 → |x| ≤ R)
    (hlip : ∀ x y, ‖k x - k y‖ ≤ S * |x-y|)
    (hb : ∀ x, ‖f x‖ ≤ B) (q q' : ℝ) :
    ‖spread k f q - spread k f q'‖ ≤ S * |q-q'| * B * (2*(R+|q-q'|)) := by
  let w := R + |q-q'|
  have hw : 0 ≤ w := by unfold w; positivity
  unfold spread
  rw [← integral_sub (hf.integrable hk q) (hf.integrable hk q')]
  simp only [← sub_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (q-w) (q+w))]
  · have hv : volume.real (Set.Icc (q-w) (q+w)) = 2*w := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith only [hw])]
      ring
    rw [← hv]
    refine norm_setIntegral_le_of_norm_le_const (by simp) (fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (by simpa using hlip (q-x) (q'-x)) (hb x) (norm_nonneg _) (by positivity)
  · intro x hx
    have he (p : ℝ) (h : |q-p| ≤ |q-q'|) : k (p-x) = 0 := by
      by_contra hn
      have hs := hsupp _ hn
      apply hx
      exact ⟨by unfold w; linarith only [(abs_le.mp h).2, (abs_le.mp hs).2],
        by unfold w; linarith only [(abs_le.mp h).1, (abs_le.mp hs).1]⟩
    rw [he q (by simp), he q' le_rfl, sub_self, zero_mul]

/-- A wide mask produces calmness. -/
lemma slow_spread (hok : Scale.Ok) (hk : RefKernel σ k)
    (hs : Ev (σR/4 + 6*ι ≤ σ)) (hf : Pool f) : Slow (spread k f) where
  pool := hf.spread hk
  calm q q' h := by
    obtain ⟨B, hB, -, e⟩ := sub.uniform (fun _ => True) (fun q => ‖f q‖) (fun _ => 1)
      (fun q _ => hf.bound q)
    have h1 : q-q' ≲[sub] hh ^ (1 - σ + 6*ι) :=
      h.trans (hok.rpow_le (hs.mono fun h => by linarith only [h]))
    have h2 := hok.rpow_le (by upar : Ev (0.8*ι ≤ 2*ι))
    refine Budget.Bound.trans (y := hh ^ (-2*(1-σ)-2*ι) * |q-q'| * B *
      (2*(hh ^ (1-σ-2*ι) + |q-q'|))) (.of_le (.of_forall (norm_nonneg _)) ?_) ?_
    · filter_upwards [hok.pos, hk.int, hf.mb, hk.supp, hk.lip, e]
        with _ hp hk hf hs hl e
      exact spread_diff hk hf (by positivity) (by positivity) hs hl (by simpa using e) q q'
    · ugrow [hok.pos, hB, h1, h2]

variable {aps : Hy Aps} {j : Hy Join} {ap : Hy Aperture} {t : Hy Tag} {u : Hy Signal}
  {x : Hy Slots} {y z : Hy ℕ}

omit [Scale] in
lemma input_valid {i : Hy Input} (hi : Ev (i ∈ inputs)) (s : Hy (Fin 4)) :
    Ev (i s ∈ channels) :=
  hi.mono fun h => (mem_inputs _).mp h s

lemma Cast.tie (h : Cast a ap t u f) (ht : TagOK t)
    (k : Hy Chan) (hk : Ev (k ∈ channels)) (q : Hy ℝ) :
    Tied a (u k q) (t k * f q) :=
  ⟨(pool_of_band (h.unit k hk)).bound q, (h.pool.smul (ht k hk)).bound q, h.near k hk q⟩

/-! ## Dropping -/

omit [Scale] in
private lemma lift_high (h : Ev (ap ≠ .I)) : Ev (σR/4 + 6*ι ≤ liftσ ap) := by
  have h1 : Ev (σR/4 + 6*ι ≤ (σI + σR)/2) := by upar
  filter_upwards [h, h1] with _ h h1
  unfold liftσ
  split
  · contradiction
  exact h1

variable [Device]

section
variable [DeviceOK] [KernelsAPI]

lemma Cast.rise_slow (h : Cast a ap t u f) (hy : AliveYear y) :
    Slow (rise y ap f) := by
  by_cases e : Ev (ap = .I)
  · uswap show Slow f from ⟨h.pool, h.calm e⟩
    exact e.mono fun he => by rw [rise, ite_eq_left he]
  have he := ev_not.mpr e
  uswap slow_spread hy.ok (liftK_ok hy ap) (lift_high he) h.pool
  exact he.mono fun he => by rw [rise, ite_eq_right he]

lemma Cast.lift (h : Cast a ap t u f) (ht : TagOK t) (hy : AliveYear y) (ha : Ev (a ≤ 0.8*ι))
    (k : Hy Chan) (hk : Ev (k ∈ channels)) (q : Hy ℝ) :
    Tied a (spread (liftK y ap) (u k) q) (t k * rise y ap f q) := by
  have kl := liftK_ok hy ap
  refine (tied_spread kl (pool_of_band (h.unit k hk)) (h.pool.smul (ht k hk))
    (h.tie ht k hk) q).trans ?_
  simp only [spread_smul, Pi.smul_apply, smul_eq_mul]
  refine (Tied.refl (ht k hk)).mul ?_
  by_cases e : Ev (ap = .I)
  · have hs : Slow f := ⟨h.pool, h.calm e⟩
    have hlo : Ev (liftσ ap + 2*ι ≤ σR/4) := by
      filter_upwards [e, show Ev (liftσ .I + 2*ι ≤ σR/4) by upar] with _ he hv
      rw [he]; exact hv
    uswap (hs.low hy.ok kl hlo q).mono hy.ok ha
    exact e.mono fun he => by rw [rise, ite_eq_left he]
  uswap (h.pool.spread kl).tie (a := a) q
  exact (ev_not.mpr e).mono fun he => by rw [rise, ite_eq_right he]

/-- Aligned case: suppress intermediate lifts; evaluate a scalar quartic. -/
theorem drop_cast (hy : AliveYear y) (ha : Ev (a ≤ 0.8*ι))
    {ts : Hy (Fin 4 → Tag)} (hd : Dual j ts)
    {f : Hy (Fin 4 → Spec1)}
    (hx : ∀ s : Hy (Fin 4), Cast a (aps s) (ts s) (x s) (f s)) :
    Drop a y aps j x (ringOut y aps f) := by
  have sl : Slow (ringOut y aps f) := Slow.quad fun s => (hx s).rise_slow hy
  refine ⟨fun s => (hx s).unit, sl.pool, sl.calm, fun q => Tied.near ?_⟩
  have p : Tied a (dip y aps j x q) (∑ i ∈ inputs,
      j i * quad (fun s => ts s (i s) * rise y (aps s) (f s) q)) :=
    Tied.sum std_inputs fun i hi =>
      (Tied.refl (hd.join i hi)).mul (.quad fun s =>
        (hx s).lift (hd.tag s) hy ha _ (input_valid hi s) q)
  uswap p
  filter_upwards [hd.normed] with _ h
  conv_rhs => rw [← one_mul (ringOut ..), ← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ringOut, quad, map_mul]
  ring

/-- Arbitrary signals, no intermediate apertures. -/
theorem drop_dip (hy : AliveYear y) (hap : Ev (∀ s, aps s ≠ .I)) (hj : JoinOK j)
    (hx : ∀ s : Hy (Fin 4), SignalOK 0 (x s)) (a : Hy ℝ) :
    Drop a y aps j x (dip y aps j x) := by
  have hp : Slow (dip y aps j x) := by
    let g : Hy (Input → Spec1) := fun i q =>
      quad (fun s => spread (liftK y (aps s)) (x s (i s)) q)
    have hg (i : Hy Input) (hi : Ev (i ∈ inputs)) : Slow (g i) :=
      Slow.quad fun s => slow_spread hy.ok (liftK_ok hy _)
        (lift_high (hap.mono (fun h => h s))) (pool_of_band (hx s _ (input_valid hi s)))
    uswap Slow.sum (f := fun i => j i • g i) std_inputs (fun i hi => (hg i hi).smul (hj i hi))
    refine .of_forall ?_
    intro
    funext q; simp [g, dip]
  exact ⟨hx, hp.pool, hp.calm, fun q => (hp.pool.tie q).near⟩

end

/-! ## Sending -/

variable {d ξ : Hy ℝ}
open Micro (cis)

omit [Device] in
lemma dil_den (hok : Scale.Ok) (hd : d ≲[sub] hh ^ e) : 1 + d ≐[sub] 1 := by
  ugrow [hd, hok.strict_rpow (a := e) (by upar) (by upar)]

omit [Device] in
lemma cis_unit (q : Hy ℝ) : ‖cis q‖ ≲[sub] 1 :=
  .of_ev_eq (.of_forall (Micro.norm_cis _))

lemma Slow.send (hf : Slow f) (hz : AliveYear z) (hc : ‖c‖ ≲[sub] 1)
    (hd : d ≲[sub] hh ^ e) (hξ : ξ ≲[sub] hh ^ σR) :
    Slow (send z c d ξ f) where
  pool := by
    refine ⟨?_, fun q => ?_⟩
    · filter_upwards [hf.pool.mb] with _ h
      have ci : MB cis := ⟨Micro.continuous_cis.measurable, 1, fun q => (Micro.norm_cis _).le⟩
      exact ((MB.const _).mul
        (ci.comp (h := fun q => q/(1+d)*ξ/cal.h z) (by fun_prop))).mul
        (h.comp (h := fun q => q/(1+d)) (by fun_prop))
    · exact ((Tied.refl hc).mul (.refl (cis_unit _)) |>.mul
        (hf.pool.tie (a := 0) _)).left
  calm q q' h := by
    have hr : q/(1+d) - q'/(1+d) ≲[sub] hh ^ (1 - σR/4) := by
      simp only [← sub_div]
      ugrow [h, dil_den hz.ok hd]
    unfold Leading.send
    refine Tied.near (((Tied.refl hc).mul ?_).mul (hf.tie hr))
    refine ⟨cis_unit _, cis_unit _, Budget.Bound.trans
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Micro.norm_cis_sub_le ..))) ?_⟩
    simp only [← sub_div, ← sub_mul]
    ugrow [hξ, h, dil_den hz.ok hd, hz.wave.size, hz.ok.pos,
      hz.ok.rpow_le (by upar : Ev (0.8*ι ≤ σR - σR/4))]

/-! ## Normal form of a leading play -/

section
omit [Scale] [Device]

lemma mask_zero (h H : ℝ) (f : Spec1) : mask h H 0 f = 0 := by
  rw [mask_apply]
  change proj h (0 * _) = _
  rw [zero_mul, map_zero]

lemma mask_smul (h H : ℝ) (c : ℂ) (m f : Spec1) :
    mask h H (c • m) f = c • mask h H m f := by
  rw [mask_apply, mask_apply]
  change proj h ((c • fun u => m (u/H)) * _) = _
  rw [smul_mul_assoc, map_smul]

lemma mask_sub (h H : ℝ) (m n f : Spec1) :
    mask h H (m-n) f = mask h H m f - mask h H n f := by
  rw [mask_apply, mask_apply, mask_apply]
  change proj h (((fun u => m (u/H)) - fun u => n (u/H)) * _) = _
  rw [sub_mul, map_sub]

variable [UIdx]

lemma play_sub (F : Frame) (m n : Table) (x : Slots) :
    play F (m-n) x = play F m x - play F n x := by
  funext k
  simp only [play, Pi.sub_apply, Frame.term, Prod.fst_sub, mask_sub, Finset.sum_sub_distrib]

/-- Scalar response, using full masks. -/
def rawDip (F : Frame) (j : Join) (x : Slots) : Spec1 :=
  ∑ i ∈ inputs, j i • fun q => quad (fun s =>
    mask F.hIn (F.HIn s) (moment 0) (x s (i s)) q)

/-- Signal presented to the final mask (again, full masks). -/
def feed (F : Frame) (c : ℂ) (j : Join) (x : Slots) : Spec1 :=
  c • warp F.h F.d F.ξ (rawDip F j x)

lemma feed_eq (F : Frame) (c : ℂ) (j : Join) (x : Slots) :
    feed F c j x = c • ∑ i ∈ inputs, j i • F.pulse 0 (fun s => x s (i s)) := by
  simp [feed, rawDip, map_sum, Frame.pulse]

lemma play_table [Shapes] (F : Frame) (j : Join) (ap : Aperture) (t : Tag)
    (c : ℂ) (x : Slots) (k : Chan) :
    play F (table j ap t c) x k =
      t k • mask F.h F.H (logicMask ap).1 (feed F c j x) := by
  rw [play, feed_eq, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem 0 (by simp [deg])]
  · rw [table, ite_eq_left rfl, Frame.term, Prod.smul_fst, mask_smul, map_smul,
      smul_smul, smul_smul, mul_comm (c * _), ← mul_assoc]
  · intro p _ hp
    rw [table, ite_eq_right hp, Frame.term, Prod.fst_zero, mask_zero]

end

omit [Device] in
lemma feed_band [Band.Laws] [FrameOK.Laws] {F : Hy Frame}
    (h : FrameOK F) (hj : JoinOK j) (hc : ‖c‖ ≲[sub] 1)
    (hx : ∀ s : Hy (Fin 4), SignalOK 0 (x s)) :
    Band 0 (feed F c j x) := by
  simp only [feed_eq]
  refine (Band.sum ?_ ?_).smul₀ hc
  · exact (std_inputs.map (fun s => (s.card : ℝ))).level_bound.mono level_le_sub
  intro i hi
  refine Band.smul₀ ?_ (hj i hi)
  simpa only [mul_zero] using h.pulse (f := fun s => x s (i s)) (.const 0) (.const 0)
    (fun s => hx s _ (input_valid hi s))

lemma frame_ok (hy : AliveYear y) (hz : AliveYear z) (aps : Hy Aps)
    (ap : Hy Aperture) (hd : d ≲[sub] hh ^ e) (ξ : Hy ℝ) :
    FrameOK (frame y aps z ap d ξ) := by
  have : Fact Scale.Ok := ⟨hz.ok⟩
  exact ⟨hz.wave, hy.wave, hz.wave.ap ap, fun s => hy.wave.lift (aps s),
    hz.wave.rpow_size (by upar), hd⟩

/-- Run a full mask, tracking a possible replacement of its input,
and compare with the compact kernel. -/
lemma tie_mask [Band.Laws] (hy : AliveYear y)
    {l : Hy ℕ} (hl : Std YY l) (hl' : Ev (2 ≤ l))
    {H : Hy ℝ} (hH : ApertureOK H)
    {m : Hy Mask} (hm : Shell l 0 m)
    (hk : RefKernel σ (compactK y H m.1))
    (ha : Ev (a ≤ 0.8*ι)) (hf : Band 0 f) (hg : Pool g)
    (h : ∀ q : Hy ℝ, Tied a (f q) (g q)) :
    Band 0 (mask (cal.h y) H m.1 f) ∧
    ∀ q : Hy ℝ, Tied a (mask (cal.h y) H m.1 f q) (spread (compactK y H m.1) g q) := by
  have hb : Band 0 (mask (cal.h y) H m.1 f) := by
    simpa using hf.mask hm hy.wave hH hl hl' (.const _) (.const _)
  refine ⟨hb, fun q => Tied.trans ?_ (tied_spread hk (pool_of_band hf) hg h q)⟩
  apply Tied.symm
  refine ⟨((pool_of_band hf).spread hk).bound q, (pool_of_band hb).bound q, ?_⟩
  refine ((hf.cut_mask_diff hm hy.wave hH hl hl' (.const _) (.const _)
      (R := cal.h y ^ (-ι)) ?_ ?_ (by upar : Std YY (0.8*ι))).bound q).trans (hy.ok.rpow_le ha)
  · exact .of_forall (Real.rpow_pos_of_pos (cal.h_pos y) _)
  have : Fact Scale.Ok := ⟨hy.ok⟩
  ugrow [hy.wave.rpow_size (a := -ι) (by upar), hy.ok.pos,
    hy.ok.strict_rpow (a := ι) (by upar) (by upar)]

omit [Device] in
lemma dil_tie (hok : Scale.Ok) (hd : d ≲[sub] hh ^ e) (ha : Ev (a ≤ 0.8*ι)) :
    Tied a ((↑(1+d : ℝ) : ℂ)⁻¹) 1 := by
  have den := dil_den hok hd
  refine Tied.mono ?_ hok ha
  constructor
  · simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    ugrow [den]
  · simp only [norm_one]; ugrow []
  · have he : Ev (1+d ≠ 0) := by ugrow [den]
    have h : ((1+d)⁻¹ - 1) ≲[sub] hh ^ e := by
      have hf : Ev ((1+d)⁻¹ - 1 = -d/(1+d)) := he.mono fun h => by field_simp; ring
      ugrow [hf, hd, den]
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    ugrow [h, hok.rpow_le (by upar : Ev (0.8*ι ≤ e))]

lemma Drop.feed_tie [DeviceOK] [KernelsAPI] [SpecTheory]
    (h : Drop a y aps j x f) (hy : AliveYear y) (ha : Ev (a ≤ 0.8*ι))
    (hj : JoinOK j) (hc : ‖c‖ ≲[sub] 1) (hd : d ≲[sub] hh ^ e) (q : Hy ℝ) :
    Tied a (feed (frame y aps z ap d ξ) c j x q) (send z c d ξ f q) := by
  have : Fact Scale.Ok := ⟨hy.ok⟩
  let F : Hy Frame := frame y aps z ap d ξ
  let p : Hy ℝ := q / (1+d)
  have h1 : Tied a (rawDip F j x p) (dip y aps j x p) := by
    simp only [rawDip, Finset.sum_apply, dip, Pi.smul_apply, smul_eq_mul]
    refine Tied.sum std_inputs (fun i hi => (Tied.refl (hj i hi)).mul (.quad ?_))
    intro s
    have hb := h.unit s _ (input_valid hi s)
    exact (tie_mask hy (.const 2) (.of_forall le_rfl) (hy.wave.lift (aps s))
      (Shell.momentMask (.const _) (.const 0)) (liftK_ok hy (aps s))
      ha hb (pool_of_band hb) (fun _ => (pool_of_band hb).tie _)).2 p
  have h2 : Tied a (rawDip F j x p) (f p) :=
    h1.trans ⟨h1.right, h.pool.bound p, h.near p⟩
  have ph := Tied.refl (a := a) (cis_unit (p * ξ / cal.h z))
  simp only [feed, Pi.smul_apply, smul_eq_mul, warp_apply, send, mul_assoc]
  simpa only [one_mul] using! (Tied.refl hc).mul ((dil_tie hy.ok hd ha).mul (ph.mul h2))

omit [Device] [Scale] in
lemma std_logicOrder (ap : Hy Aperture) : Std YY (logicOrder ap) :=
  (std_apM ap).map₂ (by upar : Std YY nLogic) (fun k n => 2*k*n)

omit [Device] [Scale] in
lemma logicOrder_large (ap : Hy Aperture) : Ev (2 ≤ logicOrder ap) := by
  filter_upwards [apM_large ap, show Ev (1 ≤ nLogic) by upar] with _ h hn
  exact (by decide : 2 ≤ 2*2*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hn)

variable [Shapes]

omit [Device] in
lemma logicMask_shell [ShapesOK] [SpecTheory] [Fact Scale.Ok] (ap : Hy Aperture) :
    Shell (logicOrder ap) 0 (logicMask ap) := by
  simpa only [logicOrder, logicMask, zero_mul] using (ShapesOK.shell ap).pow (by upar : Std YY nLogic)

/-! ## Taking delivery -/

variable {v : Hy Signal}

omit [Device] [Shapes] in
lemma Cast.zero : Cast a ap t 0 0 where
  unit := .zero
  pool := .zero
  calm _ := Slow.zero.calm
  near _ _ _ := by
    simp only [Pi.zero_apply, mul_zero]
    exact Tied.zero.near

omit [Device] [Shapes] in
lemma Cast.add [Band.Laws] (h : Cast a ap t u f) (g' : Cast a ap t v g) :
    Cast a ap t (u+v) (f+g) where
  unit := h.unit.add g'.unit
  pool := h.pool.add g'.pool
  calm e := (Slow.add ⟨h.pool, h.calm e⟩ ⟨g'.pool, g'.calm e⟩).calm
  near k hk q := by
    simp only [Pi.add_apply, mul_add, add_sub_add_comm]
    vgrow [h.near k hk q, g'.near k hk q]

omit [Scale] in
lemma finish_zero [UIdx] (z : ℕ) (ap : Aperture) : finish z ap 0 = 0 := by
  unfold finish
  split
  · rfl
  exact spread_zero _

lemma Take.zero : Take a z ap t 0 0 where
  pool := .zero
  cast := by simp only [finish_zero]; exact .zero

omit [Device] [Shapes] in
lemma Cast.add_noise [Band.Laws] (h : Cast a ap t u f)
    (hv0 : SignalOK 0 v) (hv : SignalOK a v) :
    Cast a ap t (u + v) f := by
  have g : Cast a ap t v 0 := by
    refine ⟨hv0, .zero, fun _ => Slow.zero.calm, fun k hk q => ?_⟩
    simpa only [Pi.zero_apply, mul_zero, sub_zero] using (hv k hk).bound q
  simpa only [add_zero] using h.add g

lemma Take.add_noise [Band.Laws] (h : Take a z ap t u f)
    (hv0 : SignalOK 0 v) (hv : SignalOK a v) : Take a z ap t (u+v) f :=
  ⟨h.pool, h.cast.add_noise hv0 hv⟩

variable [DeviceOK] [ShapesOK] [KernelsAPI]

theorem Take.add [SpecTheory] (hz : AliveYear z) (h : Take a z ap t u f) (j : Take a z ap t v g) :
    Take a z ap t (u+v) (f+g) where
  pool := h.pool.add j.pool
  cast := by
    have : Fact Scale.Ok := ⟨hz.ok⟩
    uswap h.cast.add j.cast
    filter_upwards [(logicK_ok hz ap).int, h.pool.mb, j.pool.mb] with _ hk h j
    unfold finish
    split
    · rfl
    exact (spread_add hk h j).symm

theorem Take.sum [SpecTheory] (hz : AliveYear z)
    {ι : Type} {s : Hy (Finset ι)} (hs : Std YY s)
    {u : Hy (ι → Signal)} {f : Hy (ι → Spec1)}
    (hu : ∀ i : Hy ι, Ev (i ∈ s) → Take a z ap t (u i) (f i)) :
    Take a z ap t (∑ i ∈ s, u i) (∑ i ∈ s, f i) :=
  loc_sum (by show_local) .zero (Take.add hz) hs hu

lemma Slow.finish_prop (hz : AliveYear z) (hf : Slow f) (ap : Hy Aperture) :
    Pool (finish z ap f) ∧ (Ev (ap = .I) → Calm (finish z ap f)) ∧
      ∀ q : Hy ℝ, Tied (0.8*ι) (spread (logicK z ap) f q) (finish z ap f q) := by
  have kl := logicK_ok hz ap
  by_cases e : Ev (ap = .I)
  · have eq : Ev (f = finish z ap f) := e.mono fun h => by rw [finish, ite_eq_left h]
    have hlo : Ev (apσ ap + 2*ι ≤ σR/4) := by
      filter_upwards [e, show Ev (apσ .I + 2*ι ≤ σR/4) by upar] with _ he hv
      rw [he]; exact hv
    refine ⟨?_, fun _ => ?_, fun q => ?_⟩
    · uswap hf.pool; exact eq
    · uswap hf.calm; exact eq
    · uswap hf.low hz.ok kl hlo q
      exact eq.mono fun h => congrFun h _
  have eq : Ev (spread (logicK z ap) f = finish z ap f) :=
    (ev_not.mpr e).mono fun h => by rw [finish, ite_eq_right h]
  have p := hf.pool.spread kl
  refine ⟨?_, fun h => (e h).elim, fun q => ?_⟩
  · uswap p; exact eq
  · uswap p.tie (a := 0.8*ι) q
    exact eq.mono fun h => congrFun h _

variable [SpecTheory]

/-! ## Through a wire -/

/-- Validation from the leading table estimate. -/
theorem rule_play (hy : AliveYear y) (hz : AliveYear z) (aps : Hy Aps)
    (hj : JoinOK j) (ht : TagOK t)
    (hc : ‖c‖ ≲[sub] 1) (hd : d ≲[sub] hh ^ e) (hξ : ξ ≲[sub] hh ^ σR)
    {m : Hy Table}
    (hm : TableOK (logicOrder ap) (0.8*ι) (m - table j ap t c)) :
    Rule y aps j z ap t c d ξ (play (frame y aps z ap d ξ) m) where
  pass {a} ha {x f} hx := by
    have : Fact Scale.Ok := ⟨hz.ok⟩
    let F : Hy Frame := frame y aps z ap d ξ
    let L : Hy Table := table j ap t c
    let B : Hy Spec1 := send z c d ξ f
    have hF := frame_ok hy hz aps ap hd ξ
    have hB : Slow B := Slow.send ⟨hx.pool, hx.calm⟩ hz hc hd hξ
    have hs := std_logicOrder ap
    have hl := logicOrder_large ap
    -- Through the final mask.
    obtain ⟨bp, tp⟩ := tie_mask hz hs hl (hz.wave.ap ap)
      (logicMask_shell ap) (logicK_ok hz ap) ha
      (feed_band hF hj hc hx.unit) hB.pool (hx.feed_tie hy ha hj hc hd)
    -- The leading play.
    have leading : Take a z ap t (play F L x) B := by
      obtain ⟨pool, calm, tie⟩ := hB.finish_prop hz ap
      refine ⟨hB.pool, fun k hk => ?_, pool, calm, fun k hk q => ?_⟩
      · simp only [L, play_table]
        exact bp.smul₀ (ht k hk)
      · simp only [L, play_table]
        exact ((Tied.refl (ht k hk)).mul ((tp q).trans ((tie q).mono hz.ok ha))).near
    -- The rest is noise, at each output channel.
    have noise : SignalOK (0.8*ι) (play F m x - play F L x) := by
      simpa only [mul_zero, zero_add, play_sub] using!
        hF.play (.const _) (by upar) hs hl hm hx.unit
    simpa only [add_sub_cancel] using! leading.add_noise (noise.mono (by upar)) (noise.mono ha)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Leading
