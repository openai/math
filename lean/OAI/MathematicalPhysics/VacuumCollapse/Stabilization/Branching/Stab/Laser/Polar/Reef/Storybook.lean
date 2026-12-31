module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.ReefEngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Outer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Game
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.RaysSeed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Extract
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Finite stories at a focus

In the iteration we keep **stories**: actual formulas for a range
of scales, on which we can read the two paths as b tends to zero.

* `Pier.Rune`: admissible incident screen
* `Pier.Run`: the induction invariant for one interior diamond
* `Pier.Built`: nonlinear case, at start of a row
* `Pier.Shift`: control on differences
* `Pier.Seen`: exact agreement for edge communication
* `Pier.Dark`: past condition for retarded constructions

See Loom for the operations. Compare [V] K5 and K7.

All fields are in the local coordinates z, except the linear forcing f,
which is in Eulerian coordinates x.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Cove

variable (c : Cove)

def axisFrame (t : ℝ) : Quart.Frame :=
  (c.base (c.center t), jacmat c.chart (tx t 0))

abbrev domeSlice {E : Type} (A : SkyPt → E) (t : ℝ) := fun x ↦ A (t,x)

lemma Core.axisFrame_valid {c : Cove} (g : c.Core) {t : ℝ} (ht : |t| < c.maxT) :
    Quart.Valid (c.axisFrame t) := by
  have hx : c.center t ∈ c.diamond c.maxT :=
    ⟨_, by simpa [dia] using ht, g.chart_center ht⟩
  exact ⟨g.base_good hx,
    show pull (Reduced.decode (c.base _)) _ = _
      from g.metric hx ▸ g.chart_ortho t ht⟩

def sun (s : Half) : DomeAmp →ₗ[ℝ] Screen where
  toFun := seedScreen s
  map_add' a b := by
    funext w
    simp only [seedScreen, Pi.add_apply, smul_add, carrier_add]
  map_smul' x a := by
    funext w
    simp only [seedScreen, Pi.smul_apply, smul_comm (-s.sign) x,
      carrier_smul, RingHom.id_apply]

def flash (s : Half) := c.stream s ∘ₗ sun s

/-- Both rays of a seed. -/
def dawn := c.flash .back + c.flash .out

end Cove

open Cove hiding diamond

namespace Pier

/-- Incident screen. Includes gain. -/
structure Rune (p : Pier) (β : Budget) (d : ℝ) (A : Hy DomeAmp) : Prop where
  tame : DomeTame β d A
  screen (s) : p.ScreenOK β d 1 (seedScreen s A)
  profile : Ev (∀ t, |t| < d → Quart.Profile (p.c.axisFrame t) (domeSlice A t))
  pure (s) : Ev (∀ z, punct d z →
    let x := p.c.chart z
    let w := fun θ => p.c.flash s A (z, θ)
    Musical 1 1 w ∧ circular (p.c.base x) (grad (p.c.φ s) x) (harmon 1 w))

end Pier

/-- Phase rating. The weaker rating in the pinned linear case allows
a relative order-0 phase in the innermost region. -/
def rating (k : Kind) := if k = .pin then 0 else 2

/-- Story to linearize about **in this stage**. -/
def canvas (k : Kind) (bg H : Story) :=
  if k = .nonlinear then H else bg

def slack (n : ℕ) := n ≠ 2

namespace Cove

def active (c : Cove) (k : Kind) (f : MeanFn) (bg H : Story) :=
  if k = .nonlinear then c.residual H else c.dResidual f bg H

def early (c : Cove) (k : Kind) (A : DomeAmp) :=
  if k = .nonlinear then c.dawn A else 0

def Faint (d : ℝ) (n : ℕ) (H : Story) :=
  ∀ z, punct d z → ∀ θ, Weak n (fun b ↦ (H b).2.2 (z, θ))

abbrev Luster (d : ℝ) (H : Story) (w : WaveFn) :=
  Faint d 3 (H - note 1 (song w))

structure Progress (d : ℝ) (n : ℕ) (s : Stage) (r : ℝ → Res) : Prop where
  order : Order d n r
  mid : s = .b → Hit d .ext (slack n) n r 0
  last : s = .c → At d .ext (n+1) r

end Cove

namespace Pier
open scoped SmoothBranching.Ultra.JGrow

variable (p : Pier)

structure Trial (d : ℝ) (k : Kind) (f : Hy MeanFn) (bg H : Hy Story) : Prop where
  fit : p.Fit d (rating k) H
  force : k ≠ .nonlinear → p.Force d f
  backdrop : k ≠ .nonlinear → p.Fit d 2 bg

/-- Run up to the start of row `n`, stage `s`.

`H` is the active story. In the linear case we use a background story
`bg` and an Eulerian force `f`; in the nonlinear case those arguments are
ignored. For the purpose of **advancing a linear run** we'll also assume
`bg` is successful through the current row.

The main condition is on the errors. Their exterior and interior traces
vanish for degrees < n. At start of stage B, also degree n of the outer mean
and phase errors vanish. At C the outer oscillatory error is gone as well.

Also, wave through degree two in the exterior must be exactly as prescribed.
And there is a special starting condition in the other fields at row two.
-/
structure Run (d : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (f : Hy MeanFn) (bg H : Hy Story) : Prop
    extends p.Trial d k f bg H where
  row : 2 ≤ n
  pin : k = .pin → 4 ≤ n
  rune : p.Rune p.cost d A
  progress : Ev (Progress d n s (p.c.active k f bg H))
  luster : Ev (Luster d H (p.c.early k A))
  armor : n = 2 → s = .a → Ev (Cue d 1 3 H (song (p.c.early k A)))

abbrev Built (d : ℝ) (n : ℕ) (A : Hy DomeAmp) (H : Hy Story) :=
  p.Run d .nonlinear n .a A 0 0 H

def Shift (d : ℝ) (n : ℕ) (H : Hy Story) :=
  p.Reg d (lower n H)

/-- Exact agreement as seen away from the focus. For phase we only
promise this away from the axis. -/
structure Seen (d : ℝ) (H K : Hy Story) : Prop where
  mean (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away z →
    Ev (∀ b, bOK p.a b → (H b).1 z = (K b).1 z)
  wave (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away z →
    Ev (∀ b, bOK p.a b → ∀ θ, (H b).2.2 (z, θ) = (K b).2.2 (z, θ))
  phase (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away (rz z) →
    Ev (∀ b, bOK p.a b → ∀ s, (H b).2.1 s z = (K b).2.1 s z)

/-- Vanishing in a prescribed past. -/
def Dark (d : ℝ) (P : Hy (ℝ → Prop)) (H : Hy Story) :=
  Ev (∀ b, bOK p.a b → ∀ z, Polar.diamond d z → P (z 0) →
    (H b).1 z = 0 ∧ (∀ s, (H b).2.1 s z = 0) ∧ ∀ θ, (H b).2.2 (z, θ) = 0)

structure Blackout (d : ℝ) (k : Kind) (f : Hy MeanFn)
    (P : Hy (ℝ → Prop)) (H : Hy Story) : Prop where
  linear : k ≠ .nonlinear
  past : Ev (Stream.Past P)
  force : Ev (∀ z, Polar.diamond d z → P (z 0) → f (p.c.chart z) = 0)
  dark : p.Dark d P H

/-! A special form of story for an entirely passive focus.
Tweak language in local coordinates. -/

inductive Tweak (w : Scale) (Ω : Hy (Set (V 4))) (n : ℕ) : Hy (ℝ → MeanFn) → Prop
  | zero : Tweak w @Ω n 0
  | term {d m : ℕ} (hm : n ≤ m) (he : Even m)
      {p : ℝ → ℝ} (hp : P1 d p)
      {f : Hy MeanFn} (hf : ∀ x : Hy (V 4), Ev (x ∈ Ω) → SmoothJetAt w.sub 1 f x) :
      Tweak w @Ω n (fun b ↦ (b^m * p (Real.log b)) • f)
  | add {g g' : Hy (ℝ → MeanFn)} (h : Tweak w @Ω n g) (h' : Tweak w @Ω n g') :
      Tweak w @Ω n (g + g')
  | congr {g g' : Hy (ℝ → MeanFn)} (h : Tweak w @Ω n g) (e : Ev (g = g')) :
      Tweak w @Ω n g'

structure Dry (d : ℝ) (n : ℕ) (H : Hy Story) : Prop where
  built : p.Built d n 0 H
  tame : Tweak p.ω (dia d) 2 (fun b ↦ (H b).1)
  quiet : Ev (∀ b, (H b).2.2 = 0)

/-! ## Transfer

Transfer histories to a narrower range of the b parameter, at equal
cost class. This will help to synchronize histories across constructions.
-/

structure Transfer (q : Pier) : Prop where
  same : Ev (p.c = q.c)
  spread : p.spread ≲ q.spread
  cost : p.cost = q.cost
  a : Ev (q.a ≤ p.a)

variable {p} {q : Pier} {β β' : Budget} {d e : ℝ} {n j : ℕ}
  {k : Kind} {s : Stage} {A A' : Hy DomeAmp} {f f' : Hy MeanFn}
  {bg bg' H H' K : Hy Story}

lemma Transfer.refl (p : Pier) : p.Transfer p :=
  ⟨.of_forall rfl, Bound.refl _, rfl, .of_forall le_rfl⟩

lemma Transfer.spotted (t : p.Transfer q) {u u' : Hy SkyPt} (h : p.Spotted @u)
    (e : Ev (u = u')) : q.Spotted @u' :=
  ⟨Bound.trans_strict (Bound.of_abs_le (e.mono fun i ↦ by rw [i])) h.1,
   Bound.trans_strict (Bound.of_abs_le (e.mono fun i ↦ by rw [i])) (h.2.trans_bound t.spread)⟩

lemma Transfer.cold (t : p.Transfer q) {z : Hy (V 4)} (h : q.Cold z) : p.Cold z :=
  fun hz s a ↦ h hz s (t.spotted a (t.same.mono fun e ↦ by rw [e]))

lemma domer {u : SkyPt} (hd : e ≤ d) (hu : Dome e u) : Dome d u :=
  ⟨hu.1.trans_le hd, hu.2⟩

lemma ScreenOK.transfer {B B' : Hy Screen} (h : p.ScreenOK β d n B)
    (t : p.Transfer q) (c : β ≤ β') (hd : e ≤ d) (E : Ev (B = B')) :
    q.ScreenOK β' e n B' where
  musical := h.musical.imp fun _ r ↦ (r.and E).mono fun ⟨r,a⟩ u hu ↦
    a ▸ r u (domer hd hu)
  tame θ u hu := ((h.tame θ u (hu.mono (domer hd))).mono_budget c).congr
    (E.mono fun i ↦ by rw [i])
  support u hu v := by
    filter_upwards [h.support u (hu.mono (domer hd))
      (fun a ↦ v (t.spotted a (.of_forall rfl))), E] with i b e
    exact e ▸ b

lemma Rune.transfer (h : p.Rune β d A) (t : p.Transfer q) (c : β ≤ β')
    (hd : e ≤ d) (E : Ev (A = A')) : q.Rune β' e A' where
  tame u hu := ((h.tame u (hu.mono (domer hd))).mono_budget c).congr (E.mono fun i ↦ by rw [i])
  screen s := (h.screen s).transfer t c hd (E.mono fun i ↦ by rw [i])
  profile := by
    filter_upwards [h.profile, E, t.same] with i g e f t ht
    rw [← e, ← f]
    exact g t (ht.trans_le hd)
  pure s := by
    filter_upwards [h.pure s, E, t.same] with i g e f z hz
    rw [← e, ← f]
    exact g z (hz.mono hd)

lemma Rune.smul (h : p.Rune β d A) {k : Hy ℝ} (hk : k ≲[β] 1) :
    p.Rune β d (k • A) where
  tame u hu := by
    change TameAt β (fun u ↦ k • A u) u
    jgrow [hk, h.tame u hu]
  screen s := by
    change p.ScreenOK β d 1 (sun s (k • A))
    simp only [map_smul]
    exact (h.screen s).smul hk
  profile := h.profile.mono fun f t ht ↦ (f t ht).smul _
  pure s := (h.pure s).mono fun f z hz ↦ by
    simp only [map_smul, Pi.smul_apply, harmon_smul]
    exact ⟨(f z hz).1.const_smul _, (f z hz).2.real_smul _⟩

lemma Rune.mono (h : p.Rune β d A) (hd : e ≤ d) : p.Rune β e A :=
  h.transfer (.refl _) le_rfl hd (.of_forall rfl)

lemma Solid.transfer {v : Hy (ℝ → MeanFn)} (h : p.Solid d @v)
    (t : p.Transfer q) : q.Solid d @v := by
  induction h with
  | halo h =>
    exact .halo fun z hz ha ↦ ((h z hz ha).and t.a).mono fun ⟨r,a⟩ b hb ↦ r b (hb.mono a)
  | cart h => exact .cart (t.cost ▸ h)
  | add _ _ h k => exact .add h k
  | scale k _ h => exact .scale (t.cost ▸ k) h

lemma Reg.transfer (h : p.Reg d H) (t : p.Transfer q) : q.Reg d H where
  mean := by rw [← t.cost]; exact h.mean.mono t.a le_rfl
  phase i := by rw [← t.cost]; exact (h.phase i).mono t.a le_rfl
  wave θ := by rw [← t.cost]; exact (h.wave θ).mono t.a le_rfl
  trig := h.trig.imp fun _ e ↦ (e.and t.a).mono fun ⟨r,a⟩ b hb ↦ r b (hb.mono a)
  hush z hz ha hc := ((h.hush z hz ha (t.cold hc)).and t.a).mono fun ⟨r,a⟩ b hb ↦ r b (hb.mono a)
  silent θ z hz hc := h.silent θ z hz (t.cold hc)
  solid := h.solid.transfer t

lemma Fit.transfer (h : p.Fit d j H) (t : p.Transfer q)
    (hd : e ≤ d) (E : Ev (H = H')) : q.Fit e j H' where
  trimmed := ((h.trimmed.mono hd).transfer t).congr (E.mono fun i ↦ by rw [i]; intros; rfl)
  symmetric := by
    filter_upwards [h.symmetric, E, t.a] with i r e a b hb z hz
    rw [← e]
    exact r b (hb.mono a) z (hz.mono hd)

lemma Fit.congr (h : p.Fit d j H) (E : Ev (H = H')) : p.Fit d j H' :=
  h.transfer (.refl _) le_rfl E

lemma Trial.transfer (r : p.Trial d k f bg H)
    (t : p.Transfer q) (hd : e ≤ d) (ef : k ≠ .nonlinear → Ev (f = f'))
    (eb : k ≠ .nonlinear → Ev (bg = bg')) (eh : Ev (H = H')) :
    q.Trial e k f' bg' H' where
  fit := r.fit.transfer t hd eh
  force hk z hz := by
    rw [← t.cost]
    refine (r.force hk z (hz.mono fun i ↦ i.mono hd)).congr ?_
    filter_upwards [ef hk, t.same] with i e c
    rw [e, c]
  backdrop hk := (r.backdrop hk).transfer t hd (eb hk)

lemma Trial.mono (r : p.Trial d k f bg H) (hd : e ≤ d) : p.Trial e k f bg H :=
  r.transfer (.refl _) hd (fun _ ↦ .of_forall rfl) (fun _ ↦ .of_forall rfl) (.of_forall rfl)

lemma active_transfer (t : p.Transfer q) (ef : k ≠ .nonlinear → Ev (f = f'))
    (eb : k ≠ .nonlinear → Ev (bg = bg')) (eh : Ev (H = H')) :
    Ev (p.c.active k f bg H = q.c.active k f' bg' H') := by
  by_cases hk : k = .nonlinear
  · filter_upwards [eh, t.same] with i h c; simp [active, hk, h, c]
  · filter_upwards [ef hk, eb hk, eh, t.same] with i f b h c; rw [f,b,h,c]

lemma Run.transfer (r : p.Run d k n s A f bg H) (t : p.Transfer q) (hd : e ≤ d)
    (ea : Ev (A = A')) (ef : k ≠ .nonlinear → Ev (f = f'))
    (eb : k ≠ .nonlinear → Ev (bg = bg')) (eh : Ev (H = H')) :
    q.Run e k n s A' f' bg' H' where
  toTrial := r.toTrial.transfer t hd ef eb eh
  row := r.row
  pin := r.pin
  rune := r.rune.transfer t t.cost.le hd ea
  progress := by
    filter_upwards [r.progress, active_transfer t ef eb eh] with i h e
    rw [← e]
    exact ⟨h.order.mono hd, fun b ↦ (h.mid b).mono hd, fun c ↦ (h.last c).mono hd⟩
  luster := by
    filter_upwards [r.luster, ea, eh, t.same] with i r a h c
    rw [← a, ← h, ← c]
    exact fun z hz ↦ r z (hz.mono hd)
  armor hn hs := by
    filter_upwards [r.armor hn hs, ea, eh, t.same] with i r a h c
    rw [← a, ← h, ← c]
    exact r.mono hd

lemma Run.mono (r : p.Run d k n s A f bg H) (hd : e ≤ d) :
    p.Run e k n s A f bg H :=
  r.transfer (.refl _) hd (.of_forall rfl) (fun _ ↦ .of_forall rfl)
    (fun _ ↦ .of_forall rfl) (.of_forall rfl)

lemma Run.congr (r : p.Run d k n s A f bg H) (eh : Ev (H = H')) :
    p.Run d k n s A f bg H' :=
  r.transfer (.refl _) le_rfl (.of_forall rfl) (fun _ ↦ .of_forall rfl)
    (fun _ ↦ .of_forall rfl) eh

lemma Run.built (r : p.Run d .nonlinear n .a A f bg H) : p.Built d n A H :=
  r.transfer (.refl _) le_rfl (.of_forall rfl) (by simp) (by simp) (.of_forall rfl)

lemma Built.down (r : p.Built d n A H) (hj : 3 ≤ j) (hn : j ≤ n) :
    p.Built d j A H :=
  { r with
    row := by omega
    pin := by simp
    armor := by omega
    progress := r.progress.mono fun i ↦ ⟨i.order.down hn, by simp, by simp⟩ }

lemma Built.run (r : p.Built d n A H) : p.Run d .nonlinear n .a A f bg H :=
  Run.transfer r (.refl _) le_rfl (.of_forall rfl) (by simp) (by simp) (.of_forall rfl)

namespace Shift

lemma down (h : p.Shift d n H) (hj : j ≤ n) : p.Shift d j H :=
  Reg.tail h hj

lemma mono (h : p.Shift d n H) (hd : e ≤ d) : p.Shift e n H :=
  Reg.mono h hd

lemma congr (h : p.Shift d n @H) (eh : Ev (H = H')) : p.Shift d n @H' :=
  Reg.congr h (eh.mono fun i ↦ by rw [i]; intros; rfl)

lemma transfer (h : p.Shift d n H) (t : p.Transfer q) : q.Shift d n H :=
  Reg.transfer h t

lemma zero : p.Shift d n 0 :=
  Reg.zero.congr (.of_forall fun b _ ↦ by simp [lower])

lemma add (h : p.Shift d n H) (k : p.Shift d n K) : p.Shift d n (H + K) :=
  (Reg.add h k).congr (.of_forall fun b _ ↦ by simp [lower, smul_add])

lemma scale {c : Hy (ℝ → ℝ)} (h : p.Shift d n H) (hc : p.InkScalar d c) :
    p.Shift d n (fun b ↦ c b • H b) :=
  (Reg.scale hc h).congr (.of_forall fun b _ ↦ by simp [lower, smul_comm (c b)])

lemma smul {c : Hy ℝ} (h : p.Shift d n H) (hc : c ≲[p.cost] 1) : p.Shift d n (c • H) :=
  h.scale (.const hc)

lemma neg (h : p.Shift d n H) : p.Shift d n (-H) :=
  (h.scale (.std (-1))).congr (.of_forall (by intro; funext; simp))

lemma sub (h : p.Shift d n H) (k : p.Shift d n K) : p.Shift d n (H-K) :=
  (h.add k.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

end Shift

/-- Closure properties shared by several conditions on stories. -/
structure ModuleRule (p : Pier) (d : ℝ) (R : (Hy Story) → Prop) : Prop where
  congr {H K : Hy Story} : R @H → Ev (H = K) → R @K
  zero : R 0
  add {H K : Hy Story} : R @H → R @K → R (H + K)
  scale {c : Hy (ℝ → ℝ)} {H : Hy Story} :
    p.InkScalar d c → Ev (Function.Even c) → R @H → R (fun b ↦ c b • H b)

namespace ModuleRule

variable {R : (Hy Story) → Prop} (m : p.ModuleRule d R)
include m

lemma smul {c : Hy ℝ} (hc : c ≲[p.cost] 1) (h : R @H) : R (c • H) :=
  m.scale (.const hc) (.of_forall fun _ ↦ rfl) h

lemma sum {ι : Type*} {x : Hy (ι → Story)} (hx : ∀ i, R (x i)) (s : Finset ι) :
    R (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using m.zero
  | insert a s ha ih => simpa [ha] using m.add (hx a) ih

lemma log {x : Hy (Fin (n+1) → Story)} (hx : ∀ i, R (x i)) : R (logmix x) := by
  have g (i) := m.scale (.log (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)))
    (.of_forall fun b ↦ by simp) (hx i)
  refine m.congr (m.sum (x := fun i b ↦ P1.pw n i.val (Real.log b) • x i b) g .univ) ?_
  exact .of_forall (by intro; funext b; rw [Finset.sum_apply]; rfl)

end ModuleRule

section

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {t : Hy U}

lemma limit_point (ht : Limited t) : ∃ x, Near (𝓝 x) t := by
  obtain ⟨c,_,h⟩ := ht
  exact exists_near_of_norm_le (C := c) (by simpa using h)

lemma price_wt (ht : Limited t) (g : Grid U) (i) : g.wt i t ≲[β] 1 := by
  obtain ⟨x,hx⟩ := limit_point ht
  obtain ⟨c,hc,h⟩ := (hx.map_nhds (g.wt_smooth i).continuous.continuousAt).bounded
  exact β.of_bound ⟨c,hc,h.mono fun i ↦ by simpa using i.le⟩

lemma ModuleRule.mix {R : (Hy Story) → Prop} (m : p.ModuleRule d R)
    (g : Grid U) {x : Hy (g.Idx → Story)} (hx : ∀ i, R (x i)) (ht : Limited t) :
    R (g.mix x t) :=
  m.sum (x := fun i ↦ g.wt i t • x i)
    (fun i ↦ m.smul (price_wt ht g i) (hx i)) .univ

end

lemma shift_rule : p.ModuleRule d (p.Shift d n) :=
  ⟨Shift.congr, .zero, Shift.add, fun h _ k ↦ k.scale h⟩

lemma fit_rule : p.ModuleRule d (p.Fit d j) :=
  ⟨Fit.congr, .zero, Fit.add, fun h e k ↦ k.scale h e⟩

namespace Seen

lemma refl (H : Hy Story) : p.Seen d H H where
  mean _ _ _ := .of_forall fun _ _ ↦ rfl
  wave _ _ _ := .of_forall fun _ _ _ ↦ rfl
  phase _ _ _ := .of_forall fun _ _ _ ↦ rfl

lemma mono (h : p.Seen d H K) (hd : e ≤ d) : p.Seen e H K where
  mean z hz := h.mean z (hz.mono fun i ↦ i.mono hd)
  wave z hz := h.wave z (hz.mono fun i ↦ i.mono hd)
  phase z hz := h.phase z (hz.mono fun i ↦ i.mono hd)

lemma trans (h : p.Seen d H K) (k : p.Seen d K H') : p.Seen d H H' where
  mean z hz ha := by
    filter_upwards [h.mean z hz ha, k.mean z hz ha] with i a s b hb; rw [a b hb, s b hb]
  wave z hz ha := by
    filter_upwards [h.wave z hz ha, k.wave z hz ha] with i a s b hb θ; rw [a b hb, s b hb]
  phase z hz ha := by
    filter_upwards [h.phase z hz ha, k.phase z hz ha] with i a s b hb θ; rw [a b hb, s b hb]

lemma of_eq (h : Ev (∀ b, bOK p.a b → H b = K b)) : p.Seen d H K where
  mean _ _ _ := h.mono fun i b hb ↦ by rw [i b hb]
  wave _ _ _ := h.mono fun i b hb _ ↦ by rw [i b hb]
  phase _ _ _ := h.mono fun i b hb _ ↦ by rw [i b hb]

lemma congr {K' : Hy Story} (h : p.Seen d H K) (x : Ev (H = H')) (y : Ev (K = K')) :
    p.Seen d H' K' :=
  (of_eq (x.mono fun i b _ ↦ congrFun i.symm b)).trans
    (h.trans (of_eq (y.mono fun i b _ ↦ congrFun i b)))

lemma add {K' : Hy Story} (h : p.Seen d H K) (k : p.Seen d H' K') :
    p.Seen d (H + H') (K + K') where
  mean z hz ha := by
    filter_upwards [h.mean z hz ha, k.mean z hz ha] with i a s b hb; simp [a b hb, s b hb]
  wave z hz ha := by
    filter_upwards [h.wave z hz ha, k.wave z hz ha] with i a s b hb θ; simp [a b hb, s b hb]
  phase z hz ha := by
    filter_upwards [h.phase z hz ha, k.phase z hz ha] with i a s b hb θ; simp [a b hb, s b hb]

lemma scale (c : Hy (ℝ → ℝ)) (h : p.Seen d H K) :
    p.Seen d (fun b ↦ c b • H b) (fun b ↦ c b • K b) where
  mean z hz ha := (h.mean z hz ha).mono fun a b hb ↦ by simp [a b hb]
  wave z hz ha := (h.wave z hz ha).mono fun a b hb _ ↦ by simp [a b hb]
  phase z hz ha := (h.phase z hz ha).mono fun a b hb _ ↦ by simp [a b hb]

lemma sum {ι : Type*} {x y : Hy (ι → Story)} (h : ∀ i, p.Seen d (x i) (y i))
    (s : Finset ι) : p.Seen d (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | insert a s ha ih => simpa [ha] using (h a).add ih

lemma log {x y : Hy (Fin (n+1) → Story)} (h : ∀ i, p.Seen d (x i) (y i)) :
    p.Seen d (logmix x) (logmix y) :=
  (sum (x := fun i b ↦ P1.pw n i.val (Real.log b) • x i b)
    (y := fun i b ↦ P1.pw n i.val (Real.log b) • y i b)
    (fun i ↦ (h i).scale _) .univ).congr
    (.of_forall (by intro; funext b; rw [Finset.sum_apply]; rfl))
    (.of_forall (by intro; funext b; rw [Finset.sum_apply]; rfl))

end Seen

variable {P : Hy (ℝ → Prop)}

namespace Dark

lemma mono (h : p.Dark d P H) (hd : e ≤ d) : p.Dark e P H :=
  Ev.mono h fun i b hb z hz ↦ i b hb z (hz.mono hd)

lemma congr (h : p.Dark d P H) (u : Ev (H = K)) : p.Dark d P K := by
  filter_upwards [h, u] with i h u
  rw [← u]
  exact h

lemma zero : p.Dark d P 0 :=
  .of_forall fun _ _ _ _ _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma add (h : p.Dark d P H) (k : p.Dark d P K) : p.Dark d P (H+K) := by
  filter_upwards [h,k] with i h k b hb z hz ht
  simp [h b hb z hz ht, k b hb z hz ht]

lemma scale (h : p.Dark d P H) (c : Hy (ℝ → ℝ)) :
    p.Dark d P (fun b ↦ c b • H b) := by
  filter_upwards [h] with i h b hb z hz ht
  simp [h b hb z hz ht]

end Dark

lemma dark_rule : p.ModuleRule d (p.Dark d P) :=
  ⟨Dark.congr, .zero, Dark.add, fun _ _ k ↦ k.scale _⟩

lemma Blackout.mono (h : p.Blackout d k f P H) (hd : e ≤ d) : p.Blackout e k f P H :=
  { h with
    force := h.force.mono fun i z hz ↦ i z (hz.mono hd)
    dark := h.dark.mono hd }

lemma Blackout.add (h : p.Blackout d k f P H) (a : p.Dark d P K) :
    p.Blackout d k f P (H+K) :=
  { h with dark := h.dark.add a }

lemma Tweak.mono {w : Scale} {Ω Ω' : Hy (Set (V 4))} {g : Hy (ℝ → MeanFn)}
    (h : Tweak w @Ω n @g) (hs : Ev (Ω' ⊆ Ω)) (hn : j ≤ n) : Tweak w Ω' j g := by
  induction h with
  | zero => exact .zero
  | term h e a f =>
    exact .term (hn.trans h) e a fun x hx ↦ f x ((hs.and hx).mono fun i ↦ i.1 i.2)
  | add _ _ a b => exact .add a b
  | congr _ e a => exact .congr a e

lemma Dry.mono (h : p.Dry d n H) (hd : e ≤ d) : p.Dry e n H :=
  ⟨h.built.mono hd, h.tame.mono (.of_forall fun hz ↦ diamond.mono hz hd) le_rfl, h.quiet⟩

lemma Dry.congr (h : p.Dry d n H) (eh : Ev (H = H')) : p.Dry d n H' where
  built := h.built.congr eh
  tame := h.tame.congr (eh.mono fun i ↦ by rw [i])
  quiet := by
    filter_upwards [h.quiet, eh] with i a h
    rw [← h]
    exact a

end Pier

/-! ## Initialization -/

lemma punct_of_frac {z : V 4} {b d : ℝ} (hb : b ≠ 0) (hz : Polar.diamond d z)
    (hp : frac b z < 7/10) : punct d z := by
  refine ⟨hz, ?_⟩
  suffices rz z ≠ 0 from lt_of_le_of_ne (rad_nonneg _) (Ne.symm this)
  intro e
  have h : 0 < b^4 := by positivity
  rw [frac, rho, kap, e, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq h.le, div_self h.ne'] at hp
  norm_num at hp

lemma Face.Rim.sail {s : Face} {z : V 4} {d : ℝ} (hz : s.Rim d z) (h : d < 1/8) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), sail (s.path z b) b := by
  cases s with
  | ext => exact sail_on hz
  | int =>
    filter_upwards [self_mem_nhdsWithin] with b hb
    refine ⟨hb, ?_⟩
    rw [Face.path, frac_inner hb]
    exact hz.2.trans (by unfold Shop.guard; linarith)

namespace Cove

variable {c : Cove} {d : ℝ}

lemma media_zero : c.media 0 = c.base := by funext; exact add_zero _

lemma Shell.origin (g : c.Shell d) (n) : Order d n (c.residual 0) := by
  intro s
  constructor
  · intro h z hz
    refine Weak.zero.congr ?_
    filter_upwards [hz.site.dia, hz.sail g.small] with b hd a
    have hp := punct_of_frac a.1 hd a.2
    symm
    change c.eik b 0 h (s.path z b) = 0
    have eq : c.branch b 0 h =ᶠ[𝓝 (c.chart (s.path z b))] c.φ h := by
      simpa using g.core.branch_germ (g.dia hd) a.1 a.2 0 h
    simp only [eik, media_zero, grad_congr eq]
    exact g.fork_null hp h
  · intro z θ hz
    refine Weak.zero.congr ?_
    filter_upwards [hz.dia] with b hd
    have e : (c.residual 0 b).2 (s.path z b, θ) = 0 := by
      change c.defect b 0 (s.path z b, θ) = 0
      rw [defect_sleep (c := c) (z := s.path z b) b 0 θ (Eventually.of_forall fun _ _ ↦ rfl), media_zero]
      exact g.core.wave (g.zone hd)
    cases s with
    | ext => exact e.symm
    | int => exact (smul_eq_zero_of_right (b^8) e).symm

lemma dResidual_eik_zero (f : MeanFn) (bg : Story) (b h z) :
    (c.dResidual f bg 0 b).1 h z = 0 := by
  simp [dResidual, dError]

lemma dResidual_wave_zero (f : MeanFn) (bg : Story) (b z θ) :
    (c.dResidual f bg 0 b).2 (z, θ) = -(b^4 • f (c.chart z)) := by
  simp [dResidual, dError]

lemma initial {f : MeanFn} (hf : ∀ z, Polar.diamond d z → ContinuousAt (f ∘ c.chart) z)
    (bg : Story) : Order d 4 (c.dResidual f bg 0) := by
  intro s
  constructor
  · intro h z _
    simp only [dResidual_eik_zero]
    exact .zero
  · intro z θ hz
    cases s with
    | ext =>
      change Weak 4 (fun b ↦ (c.dResidual f bg 0 b).2 (z, θ))
      simp only [dResidual_wave_zero]
      exact ((Weak.mon 4).smul (.const _)).neg
    | int =>
      have h : Weak 0 (fun b ↦ f (c.chart (sh (b^4) z))) :=
        .of_tendsto ((hf _ (slab.eventually_inner hz).self_of_nhds).tendsto.comp
          ((contDiff_sh (n := ∞)).continuous.continuousAt.tendsto.comp
            ((tendsto_nhdsWithin_of_tendsto_nhds
              ((continuous_id.pow 4).prodMk (continuous_const (y := z))).continuousAt))))
      change Weak 4 (fun b ↦ b^8 • (c.dResidual f bg 0 b).2 (sh (b^4) z, θ))
      simp only [dResidual_wave_zero]
      exact weak_smul ((Weak.mon 8).mono (by decide)) ((Weak.mon 4).smul h).neg

lemma song_zero : song 0 = 0 := rfl
lemma note_zero (n : ℕ) : note n 0 = 0 := funext fun _ ↦ smul_zero _

lemma cue_zero : Cue d 1 3 0 (song 0) := by
  rw [Cue, song_zero, note_zero, sub_zero]
  exact .zero

lemma luster_zero : Luster d 0 0 := fun z hz θ ↦ cue_zero.wave z θ hz

end Cove

namespace Pier

variable {p : Pier} {d : ℝ} {n : ℕ}

lemma Rune.zero (β : Budget) : p.Rune β d 0 where
  tame _ _ := .zero
  screen s := by
    change p.ScreenOK β d 1 (sun s 0)
    simp only [map_zero]
    exact .zero
  profile := .of_forall fun _ _ ↦
    ⟨fun _ _ ↦ contDiffAt_const, fun _ _ _ ↦ rfl, fun _ _ ↦ .zero⟩
  pure s := .of_forall fun z _ ↦ by
    rw [map_zero]
    exact ⟨.zero, by simp only [Pi.zero_apply, harmon_zero]; exact .zero⟩

lemma Built.zero (g : p.Hall d) (hn : 2 ≤ n) : p.Built d n 0 0 where
  fit := .zero
  force := by simp
  backdrop := by simp
  row := hn
  pin := by simp
  rune := .zero _
  progress := g.shell.mono fun i ↦ ⟨i.origin _, by simp, by simp⟩
  luster := .of_forall (by intro; simpa [early] using (luster_zero (d := d)))
  armor _ _ := .of_forall (by intro; simpa [early] using (cue_zero (d := d)))

lemma Dry.zero (g : p.Hall d) (hn : 2 ≤ n) : p.Dry d n 0 :=
  ⟨.zero g hn, .zero, .of_forall fun _ ↦ rfl⟩

variable {k : Kind} {s : Stage} {A : Hy DomeAmp} {f : Hy MeanFn} {bg H : Hy Story}

lemma Built.linear {m} (r : p.Built d m A bg) (hf : p.Force d f)
    (hn : 2 ≤ n) (hn' : n ≤ 4) (hk : k ≠ .nonlinear) (hp : k = .pin → 4 ≤ n) :
    p.Run d k n .a A f bg 0 where
  fit := .zero
  force _ := hf
  backdrop _ := r.fit
  row := hn
  pin := hp
  rune := r.rune
  progress := by
    have h : Ev (∀ z, Polar.diamond d z → ContinuousAt (f ∘ p.c.chart) z) := by
      refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
      exact (hf z hz).sm.mono fun i ↦ i.continuousAt
    simp only [active, ite_eq_right hk]
    exact h.mono fun i ↦ ⟨(initial i _).down hn', by simp, by simp⟩
  luster := .of_forall (by intro; rw [early, ite_eq_right hk]; exact luster_zero)
  armor _ _ := .of_forall (by intro; rw [early, ite_eq_right hk]; exact cue_zero)

lemma Trial.valid (t : p.Trial d k f bg H) : p.Valid d (p.c.active k f bg H) := by
  by_cases hk : k = .nonlinear
  · subst k
    exact .main t.fit
  · simp only [active, ite_eq_right hk]
    exact .variation (t.backdrop hk) (t.fit.weaken (Nat.zero_le _)) (t.force hk)

lemma Trial.canvas_fit (t : p.Trial d k f bg H) : p.Fit d 2 (canvas k bg H) := by
  by_cases hk : k = .nonlinear
  · subst k; exact t.fit
  · simpa only [canvas, ite_eq_right hk] using t.backdrop hk

lemma Run.focus [Reduced.ReducedAPI] (r : p.Run d k n s A f bg H) (g : p.Hall d) :
    p.Focus d n (p.c.active k f bg H p.a) :=
  r.toTrial.valid.focus g (r.progress.mono fun i ↦ i.order)

end Pier

/-! ## Mixing -/

variable {d : ℝ} {n : ℕ} {U : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

namespace Cove

lemma Drop.faint {H} (h : Drop d n H) : Faint d n H :=
  fun z hz θ ↦ h.wave z θ hz

namespace Faint

variable {H K : Story}

lemma mono (h : Faint d n H) {e} (he : e ≤ d) : Faint e n H :=
  fun z hz ↦ h z (hz.mono he)

lemma add (h : Faint d n H) (k : Faint d n K) : Faint d n (H + K) :=
  fun z hz θ ↦ (h z hz θ).add (k z hz θ)

lemma zero : Faint d n 0 := Drop.zero.faint

lemma smul (h : Faint d n H) {f : ℝ → ℝ} (hf : Weak 0 f) :
    Faint d n (fun b ↦ f b • H b) :=
  fun z hz θ ↦ weak_smul hf (h z hz θ)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Story} (h : ∀ i, Faint d n (f i)) :
    Faint d n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Faint

def dawnNote (c : Cove) : DomeAmp →ₗ[ℝ] Story where
  toFun A := note 1 (song (c.dawn A))
  map_add' a b := by funext; simp [note, song, smul_add]
  map_smul' r a := by funext b; simp [note, song, smul_comm b r]

lemma dawn_mix (c : Cove) (G : Grid U) (A : G.Idx → DomeAmp)
    (y : G.Idx → Story) (t : U) :
    G.mix y t - note 1 (song (c.dawn (G.mix A t))) =
      G.mix (fun i ↦ y i - note 1 (song (c.dawn (A i)))) t := by
  change _ - c.dawnNote _ = _
  rw [Grid.map_mix]
  exact (G.mix_sub y _ t).symm

end Cove

namespace Pier

variable {p : Pier}

/-- Mixing along a finer parameter grid to advance a whole family of histories.
We only need an order-1 shift estimate on old stories; at row 1 take zero. -/
lemma Built.mix [Reduced.ReducedAPI] (r : p.Hall d)
    (hn : 1 ≤ n) {g G : Grid U} (nx : g.Next n G)
    {x y : HistFam U State} {A : Hy (G.Idx → DomeAmp)}
    (rx : Ev (g.Reps x)) (hx : ∀ i, p.Shift d 1 (x (g.node i)))
    (ry : Ev (G.Reps y))
    (hy : ∀ i, p.Built d (n+1) (A i) (y (G.node i)))
    (hs : ∀ i, p.Shift d n (y (G.node i) - x (G.node i)))
    {t : Hy U} (ht : Limited t)
    {a : Hy DomeAmp} (e : Ev (G.mix A t = a)) (ha : p.Rune p.cost d a) :
    p.Built d (n+1) a (y t) ∧ p.Shift d n (y t - x t) := by
  let Y : Hy (G.Idx → Story) := fun i ↦ y (G.node i)
  have xf : Ev (∀ i, p.c.Runs d 1 (x (g.node i))) :=
    eventually_all.mpr fun i ↦ Reg.runs r (hx i)
  have yf : Ev (∀ i, p.c.Soft d (Y i)) :=
    eventually_all.mpr fun i ↦ Reg.soft r (hy i).fit.reg
  have ys : Ev (∀ i, p.c.Runs d n (Y i - x (G.node i))) :=
    eventually_all.mpr fun i ↦ Reg.runs r (hs i)
  have yr : Ev (∀ i, Order d (n+1) (p.c.residual (Y i))) :=
    eventually_all.mpr fun i ↦ (hy i).progress.mono fun h ↦ h.order
  have rep : Ev (G.mix Y t = y t) := ry.mono fun i ↦ i _
  refine ⟨{
    fit := (fit_rule.mix G (x := @Y) (fun i ↦ (hy i).fit) ht).congr rep
    force := by simp
    backdrop := by simp
    row := by omega
    pin := by simp
    rune := ha
    progress := ?_
    luster := ?_
    armor := ?_
  }, ?_⟩
  · filter_upwards [r.shell, rx, rep, xf, yf, ys, yr] with i r rx rep xf yf ys yr
    rw [← rep]
    exact ⟨mix_residual r hn nx xf yf yr (fun i ↦ by rw [rx]; exact ys i) _, by simp, by simp⟩
  · have h : Ev (∀ i, Luster d (Y i) (p.c.dawn (A i))) :=
      eventually_all.mpr fun i ↦ (hy i).luster
    filter_upwards [rep, e, h] with i ry e h
    rw [← ry, ← e, early, ite_eq_left rfl, Luster, dawn_mix]
    exact Faint.sum fun i ↦ (h i).smul (.const _)
  · intro hn _
    have h : Ev (∀ i, Cue d 1 3 (Y i) (song (p.c.dawn (A i)))) :=
      eventually_all.mpr fun i ↦ (hy i).armor hn rfl
    filter_upwards [rep, e, h] with i ry e h
    rw [← ry, ← e, early, ite_eq_left rfl, Cue, dawn_mix]
    exact Drop.sum fun i ↦ (h i).smul (.const _)
  · refine (shift_rule.mix G (x := fun i ↦ Y i - x (G.node i)) hs ht).congr ?_
    filter_upwards [rx, rep] with i rx rep
    rw [Grid.mix_sub, rep, rx.mono nx.deg_le]

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
