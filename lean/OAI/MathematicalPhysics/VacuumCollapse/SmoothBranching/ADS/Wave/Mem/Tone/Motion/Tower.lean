module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Vertical chart

Reflecting proof, ADS hcell. The second chart for traversal of the
stress balance is substantially simpler: stay at the high rotation speed
and away from the horizontal, so the asymmetric Hartree stress dominates.
We can include the vertical pole itself by analytic division.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra WGeo Hart Tine Twin

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [RimTheory]
variable [Limit] [Selection] [Hart.Theory] [Stages]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

-- Uniform parameters on this internal namespace

set_option linter.unusedSectionVars false

/-- Vertical chart parameters. -/
structure Tower where
  b : Width
  σ : K
  s : K
  u : K × K

namespace Tower

abbrev height : Set K := Set.Icc (-0.005) 0.91

def box : Rect :=
  let I : Twin.Interval := ⟨-1,1,by norm_num⟩
  ⟨I,I⟩

def Wide (z : K × K) := z.1 ≲ₖ 1 ∧ z.2 ≲ₖ 1

theorem wide {z} (h : z ∈ box.region) : Wide z :=
  ⟨kBox (x := -1) (y := 1) h.1, kBox (x := -1) (y := 1) h.2⟩

theorem bounded {z} (h : z ∈ box.region) : Price 0 z :=
  (wide h).1.priceu.pair (wide h).2.priceu

/-- Probe scale in ruling imbalance. -/
def J : K := mon (a₀/4)

theorem Jpos : 0 < J := mon_pos _

theorem priceJ : ExactPrice (a₀/4) J := .mon _

variable (p : Tower)

structure Good : Prop where
  width : p.b.Good
  σ : p.σ ∈ masses
  s : p.s ∈ height
  u : Price 100 p.u

def c := K.sqrt (1-p.s^2)
def size := |p.s| + plume

/-- Stress normalizer before removing polar degeneracy. -/
def N := p.b.ell*V*p.b.g

def cell (z : K × K) : Reel :=
  ⟨p.b.ell,p.b.ts,z.1*J,V,p.s,p.c,p.σ,p.b.tune z.2⟩

def bend (t : K) : Tower := {p with s := t}

theorem flip (z t) :
    (p.bend (-t)).cell z = {(p.bend t).cell z with s := -t} := by
  simp [cell,c,bend]

theorem tiny_height {t : K} (ht : t ≺ₖ 1) : t ∈ height :=
  ⟨(abs_le.mp (ht.less 0.005).le).1,(abs_le.mp (ht.less 0.91).le).2⟩

theorem plume_le : plume ≲ₖ p.size :=
  .of_le plume_pos.le (le_add_of_nonneg_left (abs_nonneg _))

theorem low_size : Low (1-a₀) p.size :=
  low_iff_kbound.mpr p.plume_le.up

theorem s_le : p.s ≲ₖ p.size :=
  .of_abs_le ((le_add_of_nonneg_right plume_pos.le).trans (le_abs_self _))

namespace Good
variable {p} (g : p.Good)
include g

theorem mass {x} (h : x ∈ masses) : Good {p with σ := x} :=
  { g with σ := h }

theorem bend {t} (h : t ∈ height) : (p.bend t).Good :=
  { g with s := h }

theorem size : p.size ≲ₖ 1 :=
  (kBox g.s).abs.add (plume_price.price.tinyu (by price [])).bound

theorem σsame : p.σ ≐ₖ 1 := kSqueeze g.σ

theorem σpos : 0 < p.σ := lt_of_lt_of_le (by norm_num) g.σ.1

theorem lower : 0.4^2 ≤ 1-p.s^2 := by
  have h : p.s^2 ≤ 0.91^2 :=
    sq_le_sq' (le_trans (by norm_num) g.s.1) g.s.2
  exact le_trans (by norm_num) (sub_le_sub_left h 1)

theorem pos : 0 < 1-p.s^2 :=
  lt_of_lt_of_le (by norm_num) g.lower

theorem circle : p.s^2 + p.c^2 = 1 := by
  rw [c, K.sq_sqrt g.pos.le,add_sub_cancel]

theorem cosine : 0.4 ≤ p.c :=
  (sq_le_sq₀ (by norm_num) (K.sqrt_nonneg _)).mp
    (by rw [K.sq_sqrt g.pos.le]; exact g.lower)

theorem c : p.c ≐ₖ 1 :=
  kSqueeze (y := 1) ⟨g.cosine,
    (sq_le_sq₀ (K.sqrt_nonneg _) zero_le_one).mp (by
      rw [one_pow, K.sq_sqrt g.pos.le]; exact sub_le_self _ (sq_nonneg _))⟩

theorem Npos : 0 < p.N :=
  mul_pos (mul_pos g.width.ellpos (mon_pos _)) g.width.gpos

theorem lowN : Low 1 p.N :=
  ((g.width.reach.ell_price.low.mul (ExactPrice.mon vmax).low).mul
    g.width.price_g.low).mono (by
      rw [add_zero]; exact le_trans (add_le_add g.width.reach.r_hi le_rfl)
        (by unfold vmax; price []))

variable {z : K × K} (w : Wide z)
include w

theorem imbal : Price (a₀/5) (p.cell z).j :=
  (w.1.priceu.mul priceJ.price).mono (by price [])

theorem k : (p.cell z).k ≐ₖ V := by
  have m : (p.cell z).w * (p.cell z).c ≐ₖ V := by
    simpa only [cell,mul_one] using (KSame.refl V).mul g.c
  have j := ((g.imbal w).mul (Price.log p.b.ell).neg).div (kUnit 2).priceu.low
  have s : (p.cell z).j * (p.cell z).Λ/2 ≺ₖ V :=
    (high_iff_kstrict.mp (j.high (by unfold vmax; price []))).down
  rw [Reel.k,add_comm]
  exact (s.trans_bound m.2).add_same.trans m

theorem reach : (p.cell z).Reach where
  widths := g.width
  circle := g.circle
  sine := le_trans (by norm_num) g.s.1
  cosine := le_trans (by norm_num) g.cosine
  mass := g.σ
  imbal := (((g.imbal w).mul g.width.exactS.price).tinyu (by price [])).bound.up
  left := (Width.Good.versusV.bound.trans (g.k w).2).up
  right := .mon _
  tube := (g.k w).2.up
  tune := g.width.tune w.2

end Good

section
variable {A R : Type} [Reps A R]

structure Joint (x : A → Tower) (U : Set A) : Prop where
  good : ∀ t ∈ U, (x t).Good
  b : Width.Joint (fun t => (x t).b) U
  σ : LiftsOn (fun t => (x t).σ) U
  s : LiftsOn (fun t => (x t).s) U
  u : LiftsOn (fun t => (x t).u) U

namespace Joint
variable {p : A → Tower} {U : Set A}

theorem const {p} (g : Good p) : Joint (fun _ => p) U :=
  ⟨fun _ _ => g,.const g.width,.const _,.const _,.const _⟩

theorem mass {p} (g : Good p) : Joint (fun x => {p with σ := x}) lake.seg :=
  { const g with
    good := fun _ hx => g.mass (lake_masses hx)
    σ := .id }

variable (l : Joint p U)
include l

theorem comp {X Y : Type} [Reps X Y] {f : X → A} {s : Set X}
    (a : LiftsOn f s) (h : Set.MapsTo f s U) :
    Joint (fun x => p (f x)) s :=
  ⟨fun _ hx => l.good _ (h hx), l.b.comp a h,l.σ.comp a h,l.s.comp a h,l.u.comp a h⟩

theorem c : LiftsOn (fun t => (p t).c) U :=
  ((LiftsOn.const _).sub (l.s.pow 2)).sqrt

theorem N : LiftsOn (fun t => (p t).N) U :=
  (l.b.ell.mul (.const _)).mul l.b.g

theorem cell {z : A → K × K} (a : LiftsOn z U) :
    LiftsOn (fun t => (p t).cell (z t)) U :=
  Reel.lifts_iff.mpr
    ((l.b.ell.pair (l.b.ts.pair ((a.fst.mul (.const _)).pair (.const _)))).pair
      (l.s.pair (l.c.pair (l.σ.pair (l.b.tune a.snd)))))

theorem bend {s : A → K} (a : LiftsOn s U) (h : ∀ t ∈ U, s t ∈ height) :
    Joint (fun t => (p t).bend (s t)) U :=
  { l with good := fun t ht => (l.good t ht).bend (h t ht), s := a }

end Joint
end

structure Line (z : K → K × K) : Prop where
  fst : Fair (fun t => (z t).1)
  snd : Fair (fun t => (z t).2)

namespace Line

theorem const {z} (w : Wide z) : Line (fun _ => z) :=
  ⟨.constK w.1,.constK w.2⟩

theorem x {z} (w : z ∈ box.region) : Line (fun t => (z.1+t,z.2)) :=
  ⟨.add_id (wide w).1,.constK (wide w).2⟩

theorem y {z} (w : z ∈ box.region) : Line (fun t => (z.1,z.2+t)) :=
  ⟨.constK (wide w).1,.add_id (wide w).2⟩

theorem wide {z} (v : Line z) {t} (ht : t ∈ delta) : Wide (z t) :=
  ⟨v.fst.val ht,v.snd.val ht⟩

theorem enter {z} (a : Arc z) (d : ∀ t ∈ delta, Wide (z t)) : Line (fun t => z (mon 20*t)) :=
  ⟨enter_base a.fst (fun t ht => (d t ht).1),enter_base a.snd (fun t ht => (d t ht).2)⟩

end Line

structure Path (x : K → Tower) : Prop where
  good : ∀ t ∈ delta, (x t).Good
  b : Width.Fixed (fun t => (x t).b)
  σ : Fair (fun t => (x t).σ)
  s : Gauged (x 0).size (fun t => (x t).s)
  u : Arc (fun t => (x t).u)

namespace Path

theorem const {p} (g : Good p) : Path (fun _ => p) :=
  ⟨fun _ _ => g, fun _ _ => rfl,.constK g.σsame.1,.constK p.s_le,.const _⟩

theorem mass {p} (g : Good p) {x} (hx : x ∈ lake.seg) :
    Path (fun t => {p with σ := x+t}) :=
  { const g with
    good := fun _ ht => g.mass (lake_shift hx ht)
    σ := .add_id (kBox (lake_masses hx)) }

variable {p : K → Tower} (l : Path p)
include l

theorem bend {s} (hs : s ∈ height) : Path (fun t => (p t).bend s) :=
  { l with
    good := fun t ht => (l.good t ht).bend hs
    s := .constK ((p 0).bend s).s_le }

theorem center : (p 0).Good := l.good _ zero_mem_delta

theorem c : Fair (fun t => (p t).c) := by
  have b : 0.16 ≤ 1-(p 0).s^2 := le_trans (by norm_num) l.center.lower
  exact ((Fog.num 1).sub ((l.s.mono l.center.size).powu 2)).sqrtu (kFloor b) l.center.pos

theorem N : Gauged (p 0).N (fun t => (p t).N) :=
  l.b.gauged (fun b => b.ell*V*b.g)

theorem sweep {z} (v : Line z) :
    Reel.Sweep 3 (fun t => (p t).cell (z t)) where
  reach t ht := (l.good t ht).reach (v.wide ht)
  ell t ht := congrArg Width.ell (l.b t ht)
  ts t ht := congrArg Width.ts (l.b t ht)
  j := by
    have j : J ≲ₖ ((p 0).b.S)⁻¹ := by
      have v := ((priceJ.price.mul l.center.width.exactS.price).tinyu (by price [])).bound
      simpa only [mul_inv_cancel_right₀ l.center.width.pos.ne',one_mul] using
        v.mul (KBound.rfl (x := ((p 0).b.S)⁻¹))
    exact (v.fst.mul_left (.constK j)).up (Budget.base_le _)
  w := .constK (l.center.k (v.wide zero_mem_delta)).2.up
  s := l.s.up (Budget.base_le _)
  c := l.c.up (Budget.base_le _)
  σ := l.σ.up (Budget.base_le _)
  z := (l.b.tune l.center.width v.snd).up (Budget.base_le _)

theorem beta (z : K → K × K) :
    Gauged ((p 0).cell (z 0)).beta (fun t => ((p t).cell (z t)).beta) :=
  (l.σ.mono l.center.σsame.2).mul (.constK .rfl)

end Path

structure Film (p : K → Tower) : Prop where
  good : ∀ t ∈ delta, (p t).Good
  b : Width.Fixed (fun t => (p t).b)
  σ : Arc (fun t => (p t).σ)
  s : Arc (fun t => (p t).s)
  u : Arc (fun t => (p t).u)

namespace Film
variable {p : K → Tower}

theorem shrink (a : Film p) {r} (hr : 0 ≤ r) : Film (fun t => p (mon r*t)) where
  good _ ht := a.good _ (Delay.mem hr ht)
  b := a.b.shrink hr
  σ := (Delay.of_arc a.σ hr).arc
  s := (Delay.of_arc a.s hr).arc
  u := (Delay.of_arc a.u hr).arc

theorem path (a : Film p) : Path (fun t => p (mon 20*t)) := by
  have s := a.shrink (by norm_num : (0:ℝ) ≤ 20)
  refine ⟨s.good,s.b,enter_base a.σ (fun t ht => (a.good t ht).σsame.1),?_,s.u⟩
  simpa only [mul_zero] using enter a.s (p 0).s_le ((p 0).low_size.mono (by price []))
    (fun t ht => (kBox (a.good t ht).s).priceu.mono (by norm_num))

end Film

/-! ## Removing the polar degeneracy

Both equations have a known power of the sine as a factor. Here is
a criterion for dividing by this factor with control, including
inside the smoothing scale `plume` and all the way down to zero.
-/

abbrev aperture : ℝ := 1-a₀ + 50*flare
abbrev threshold : ℝ := 1-a₀ + 60*flare
abbrev saving : ℝ := 200*flare

abbrev Equation := Tower → K × K → K

/-- Analytic division in the inclination variable. -/
def remove (n : ℕ) (f : Equation) : Equation := fun x z =>
  (extract aperture)^[n] (fun t => f (x.bend t) z) x.s

/-- A controlled degenerating equation. The `top` term (at the divided
level) needs to capture everything down to power-small errors. -/
structure Lens (n : ℕ) (f top model : Equation) : Prop where
  joint {A R : Type} [Reps A R] {U : Set A} {x : A → Tower} {z} :
    Joint x U → LiftsOn z U → (∀ t ∈ U, Wide (z t)) →
    LiftsOn (fun t => f (x t) (z t)) U
  zero {x z} : Good x → Wide z → x.s = 0 → f x z = 0
  order : n = 1 ∨ n = 2 ∧
    ∀ x z, Good x → Wide z → -x.s ∈ height → f (x.bend (-x.s)) z = f x z
  arc {x z} : Path x → Line z → After (fun t => f (x t) (z t))
  lead {x z} : Path x → Line z →
    Lead (fun t => top (x t) (z t)) (fun t => model (x t) (z t))
  far {x z} : Good x → Wide z → Low threshold x.s →
    Price saving (f x z / x.s^n - top x z)

theorem aperture_pos : 0 < aperture := by unfold aperture flare; price []
theorem aperture_lt : aperture < threshold := by unfold aperture threshold flare; price []
theorem saving_large : 50*flare < saving := by unfold saving flare; price []

theorem scan {p} (g : Good p) : Path (fun t => p.bend (plume*t)) :=
  { Path.const g with
    good := fun _ ht => g.bend (tiny_height
      (tiny (Delay.mem (by price [] : 0 ≤ 1-a₀) ht)))
    s := (Fog.constK (p.bend _).plume_le).mul_right Fog.id }

theorem disc_height {t} (ht : t ∈ disc aperture 0) : t ∈ height := by
  rw [mem_disc,sub_zero] at ht
  exact tiny_height (tiny (ht.mono aperture_pos.le))

namespace Lens

variable {n : ℕ} {f top model : Equation} (h : Lens n f top model)
include h

theorem factor {p z} (g : Good p) (w : Wide z) :
    Factor aperture n (fun t => f (p.bend t) z)
      (fun t => remove n f (p.bend t) z) := by
  have a : Delay aperture (fun t => f (p.bend t) z) :=
    Delay.accumulate _ _ (h.arc (scan g) (.const w))
  have e := h.zero (g.bend (disc_height mem_disc_self)) w rfl
  rcases h.order with rfl|⟨rfl,sym⟩
  · exact Factor.once a.arc e
  refine Factor.even a.arc e (fun t ht => ?_)
  have sm := tiny (Delay.mem aperture_pos.le ht)
  exact sym _ _ (g.bend (tiny_height sm)) w (tiny_height sm.neg)

theorem eqn {p z} (g : Good p) (w : Wide z) :
    remove n f p z * p.s^n = f p z := (h.factor g w).eqn p.s

private theorem far' {p z} (g : Good p) (w : Wide z) (s : Low threshold p.s) :
    Price saving (remove n f p z - top p z) := by
  have u := h.far g w s
  rwa [← h.eqn g w, mul_div_cancel_right₀ _ (pow_ne_zero _ s.ne_zero)] at u

theorem estimate {p z} (g : Good p) (w : Wide z) :
    Price saving (remove n f p z - top p z) := by
  by_cases s : High threshold p.s
  · have a : Delay aperture (fun t => top (p.bend t) z) :=
      Delay.accumulate _ _ (h.lead (scan g) (.const w)).after
    refine price_inside (f := fun t => remove n f (p.bend t) z - top (p.bend t) z)
      ((h.factor g w).arc.sub a.arc) aperture_lt ?_ s.price
    intro t ht
    exact h.far' (g.bend (disc_height
      (mem_disc.mpr (by rw [sub_zero]; exact ht.price.high aperture_lt)))) w ht.low
  exact h.far' g w s

/-- Arcs of the divided quantity. Far outside the smoothing scale we
can just invert the sine directly. Inside it, separate arc tests
in parameters and in the sine suffice, as the motions in sine
are small enough for the division disc. -/
theorem after {p z} (l : Path p) (v : Line z) :
    After (fun t => remove n f (p t) (z t)) := by
  let j (t : K) := mon (50*flare)*t
  have d t (ht : t ∈ delta) : j t ∈ delta := patch_subset (mul_mem_patch ht)
  have F t (ht : t ∈ delta) := h.factor (l.good _ (d t ht)) (v.wide (d t ht))
  have a : Arc (fun t => (p (j t)).s) := (After.of_arc l.s.arc).arc
  by_cases b : High (1-a₀) (p 0).s
  · refine Factor.diagonal F
      (fun u hu => (h.arc (l.bend (disc_height hu)) v).arc)
      (h.arc l v).arc a ?_
    intro t ht
    have w : Price (1-a₀) (p 0).size := b.price.abs.add plume_price.price
    simpa only [j, mul_zero, zero_add] using
      (Delay.zero_iff.mpr l.s.arc).price le_rfl (fun _ hu => l.s.price w hu)
        (show 0 ≤ 50*flare by unfold flare; price []) ht
  · have b : Low (1-a₀) (p 0).s := b
    obtain ⟨r,e⟩ := exists_exact b.ne_zero
    have w : Price r (p 0).size :=
      e.price.abs.add (plume_price.price.mono (e.price.le b))
    have lip t (ht : t ∈ delta) : Price r ((p (j t)).s - (p (j 0)).s) := by
      rw [show j 0 = 0 by simp [j]]
      exact (l.s.price w (d t ht)).sub e.price
    have lo : Low r (p (j 0)).s := by simpa only [j,mul_zero] using e.low
    refine ((h.arc l v).arc.mul ((a.inv_of_price_sub lip lo).pow n)).congr (fun t ht => ?_)
    have ok := lo.add (a.high_sub_zero lip ht)
    rw [add_sub_cancel] at ok
    exact (F t ht).off ok.ne_zero

theorem test {p z} (l : Path p) (v : Line z) :
    Lead (fun t => remove n f (p t) (z t)) (fun t => model (p t) (z t)) := by
  have m := h.lead l v
  have e := Speck.of_price ((h.after l v).sub m.after) saving_large
    (fun _ ht => h.estimate (l.good _ (patch_subset ht)) (v.wide (patch_subset ht)))
  exact ⟨m.fair,(e.add m.error).congr (fun _ _ => sub_add_sub_cancel ..)⟩

theorem near {p z} (g : Good p) (w : Wide z) :
    remove n f p z - model p z ≺ₖ 1 :=
  (h.test (.const g) (.const w)).val

theorem bound {p z} (g : Good p) (w : Wide z) :
    remove n f p z ≲ₖ 1 := by
  rw [← sub_add_cancel (remove n f p z) (model p z)]
  exact (h.near g w).bound.add (h.lead (.const g) (.const w)).fair.zero_val

theorem lifts {A R : Type} [Reps A R] {U : Set A} {x : A → Tower} {z}
    (l : Joint x U) (a : LiftsOn z U) (w : ∀ t ∈ U, Wide (z t)) :
    LiftsOn (fun t => remove n f (x t) (z t)) U :=
  Factor.liftsOn
    (fun t ht => h.factor (l.good t ht) (w t ht))
    (fun t ht _ hu => (h.bound ((l.good t ht).bend (disc_height hu)) (w t ht)).priceu)
    (fun u hu => h.joint (l.bend (.const u) (fun _ _ => disc_height hu)) a w)
    (h.joint l a w) l.s

end Lens

theorem edge : Twin.Bracket box.Y (fun y => y) :=
  ⟨by norm_num [box], (kUnit (-1)).2, by norm_num [box], .rfl⟩

theorem center : Twin.Bracket box.X (fun x => x-0) := by
  simp only [sub_zero]; exact edge

theorem rise (y : K) :
    substantial (difZ (fun t => y+t) 0 1) := by
  rw [((HasDifZ.const y).add .id).difZ, zero_add]

end Tower

/-! ## Solver common to the two charts

We spell out the protocol with enough motion control for later.
-/

/-- Sweep with ordinary-scale control of two quantities. -/
structure Trace (x : K → Reel) : Prop where
  sweep : Reel.Sweep 3 x
  beta_pos : ∀ t ∈ delta, 0 < (x t).beta
  s : Fair (fun t => (x t).s)
  beta : Gauged (x 0).beta (fun t => (x t).beta)

theorem trace_arc {x} (l : Trace x) : Arc x :=
  Reel.arc_iff.mpr
    ((((Arc.const _).congr (fun t ht => (l.sweep.ell t ht).symm)).pair
      (((Arc.const _).congr (fun t ht => (l.sweep.ts t ht).symm)).pair
      (l.sweep.j.arc.pair l.sweep.w.arc))).pair
    (l.s.arc.pair (l.sweep.c.arc.pair (l.sweep.σ.arc.pair l.sweep.z.arc))))

structure Marker (b : Budget) (g : Reel → K) : Prop where
  joint {A R : Type} [Reps A R] {U : Set A} {x : A → Reel} :
    LiftsOn x U → (∀ t ∈ U, (x t).Reach ∧ 0 < (x t).beta) → LiftsOn (g ∘ x) U
  rate {x} : Trace x → Twin.Rate b (g ∘ x)

/-- Sensitivity between two chosen solutions tested with all markers. -/
def Step (x y : Reel) (d : K) : Prop :=
  ∀ ⦃b g⦄, Marker b g → g x - g y ≲ₖ[b] d

namespace Step
variable {x y z : Reel} {d e : K}

theorem trans (h : Step x y d) (k : Step y z d) : Step x z d :=
  fun _ _ m => by simpa only [sub_add_sub_cancel] using (h m).add (k m)

theorem mono (h : Step x y d) (v : d ≲ₖ e) : Step x y e :=
  fun _ _ m => (h m).trans v.up

theorem s (h : Step x y d) : x.s-y.s ≲ₖ d :=
  h (g := Reel.s)
    ⟨fun l _ => (Reel.lifts_iff.mp l).snd.fst, fun k => fog_rate k.s⟩

theorem log_beta (h : Step x y d) : K.log x.beta - K.log y.beta ≲ₖ d := by
  apply h (g := fun x => K.log x.beta)
  refine ⟨?_, fun k => log_rate k.beta (fun t ht => (k.beta_pos t ht).ne')⟩
  intro A R _ U x l w
  have m := Reel.lifts_iff.mp l
  exact (m.snd.snd.snd.fst.mul m.fst.snd.snd.snd).log
    (fun t ht => (w t ht).2.ne')

end Step

structure Rig (S : Type) where
  box : Rect
  cell : S → Twin.Point → Reel
  Good : S → Prop
  Joint {A R : Type} [Reps A R] : (A → S) → Set A → Prop
  Film : (K → S) → Prop
  Path : (K → S) → Prop
  Line : (K → Twin.Point) → Prop

namespace Rig
variable {S : Type} (r : Rig S)
local notation "Pair" => Twin.Point

structure Sound : Prop where
  bounded {z} : z ∈ r.box.region → Price 0 z
  joint_good {A R : Type} [Reps A R] {U : Set A} {p} :
    r.Joint p U → ∀ t ∈ U, r.Good (p t)
  joint_const {A R : Type} [Reps A R] {U : Set A} {p} :
    r.Good p → r.Joint (fun _ => p) U
  joint_more {A R : Type} [Reps A R] {U : Set A} {p} :
    r.Joint p U → r.Joint (fun t => p t.1) (U ×ˢ r.box.region)
  cell {A R : Type} [Reps A R] {U : Set A} {p z} :
    r.Joint p U → LiftsOn z U → Set.MapsTo z U r.box.region →
    LiftsOn (fun t => r.cell (p t) (z t)) U
  trace {p z} : r.Path p → r.Line z → Trace (fun t => r.cell (p t) (z t))
  fixed {p} : r.Good p → r.Path (fun _ => p)
  constant {z} : z ∈ r.box.region → r.Line (fun _ => z)
  x {z} : z ∈ r.box.region → r.Line (fun t => (z.1+t,z.2))
  y {z} : z ∈ r.box.region → r.Line (fun t => (z.1,z.2+t))
  film_good {p} : r.Film p → ∀ t ∈ delta, r.Good (p t)
  shrink {p d} : r.Film p → 0 ≤ d → r.Film (fun t => p (mon d*t))
  enter {p} : r.Film p → r.Path (fun t => p (mon 20*t))
  enter_line {z : K → Pair} :
    Arc z → (∀ t ∈ delta, z t ∈ r.box.region) → r.Line (fun t => z (mon 20*t))

variable (F : S → Pair → Pair)

def root (p : S) := r.box.solve (F p)
def result (p : S) := r.cell p (r.root F p)

structure Stable (a : K) (G : S → Pair → K) : Prop where
  sound : r.Sound
  center : Twin.Bracket r.box.X (fun x => x-a)
  edge {p} : r.Good p → ∀ x ∈ r.box.X.seg, Twin.Bracket r.box.Y (fun y => G p (x,y))
  rise {p} : r.Good p → ∀ z ∈ r.box.region,
    substantial (difZ (fun t => G p (z.1,z.2+t)) 0 1)
  joint {A R : Type} [Reps A R] {U : Set A} {p z} :
    r.Joint p U → LiftsOn z U → Set.MapsTo z U r.box.region →
    LiftsOn (fun t => F (p t) (z t)) U
  test {p z} : r.Path p → r.Line z →
    Twin.Test (fun t => F (p t) (z t)) (fun t => model a (G (p t)) (z t))

namespace Stable
variable {r F} {a : K} {G : S → Pair → K} (h : r.Stable F a G)
include h

theorem analytic {p} (g : r.Good p) : Twin.Analytic r.box (F p) :=
  .build (b := a) (G := G p)
    (h.joint (h.sound.joint_const g) .id (Set.mapsTo_id _))
    (fun _ => h.sound.bounded)
    (fun _ hz => h.test (h.sound.fixed g) (h.sound.x hz))
    (fun _ hz => h.test (h.sound.fixed g) (h.sound.y hz))
    h.center (h.edge g) (h.rise g)

theorem mem {p} (g : r.Good p) : r.root F p ∈ r.box.region :=
  (h.analytic g).solved.1

theorem solved {p} (g : r.Good p) : F p (r.root F p) = 0 :=
  (h.analytic g).solved.2

theorem unique {p z} (g : r.Good p) (hz : z ∈ r.box.region) :
    F p z = 0 ↔ z = r.root F p := (h.analytic g).unique hz

section
variable {A R : Type} [Reps A R] {U : Set A} {p : A → S}

theorem liftRoot (l : r.Joint p U) : LiftsOn (fun t => r.root F (p t)) U :=
  liftsOn_solve
    (F := fun t => F (p t))
    (fun t ht => (h.analytic (h.sound.joint_good l t ht)).toRegular)
    (.ne (h.joint (h.sound.joint_more l) LiftsOn.id.snd (fun _ ht => ht.2)) (.const _))

theorem lift (l : r.Joint p U) : LiftsOn (fun t => r.result F (p t)) U :=
  h.sound.cell l (h.liftRoot l) (fun _ ht => h.mem (h.sound.joint_good l _ ht))

theorem marked {z} {b g} (m : Marker b g) (l : r.Joint p U) (v : LiftsOn z U)
    (d : Set.MapsTo z U r.box.region) :
    LiftsOn (fun t => g (r.cell (p t) (z t))) U :=
  m.joint (h.sound.cell l v d) (fun t ht =>
    let k := h.sound.trace (h.sound.fixed (h.sound.joint_good l t ht)) (h.sound.constant (d ht))
    ⟨k.sweep.reach _ zero_mem_delta, k.beta_pos _ zero_mem_delta⟩)

end

variable {p : K → S}

theorem delayRoot (l : r.Film p) : Delay 22 (fun t => r.root F (p t)) := by
  rw [show (22:ℝ) = (20+1)+1 by norm_num]
  exact delay_solve (F := fun t => F (p t))
    (fun t ht => h.analytic (h.sound.film_good l t ht)) (by norm_num)
    (fun _ hz => .accumulate _ _
      (h.test (h.sound.enter l) (h.sound.constant hz)).delay)

theorem delay (l : r.Film p) : Delay 42 (fun t => r.result F (p t)) := by
  rw [show (42:ℝ) = 22+20 by norm_num]
  apply Delay.accumulate
  have s := h.sound.shrink l (by norm_num : (0:ℝ) ≤ 22)
  exact trace_arc (h.sound.trace (h.sound.enter s)
    (h.sound.enter_line (h.delayRoot l).arc (fun t ht => h.mem (h.sound.film_good s t ht))))

theorem step {I : Twin.Interval} (l : r.Joint p I.seg)
    (d : ∀ t ∈ I.seg, r.Path (fun u => p (t+u)))
    {x y} (hx : x ∈ I.seg) (hy : y ∈ I.seg) :
    Step (r.result F (p x)) (r.result F (p y)) (x-y) := by
  intro b g m
  have a t ht := (h.analytic (h.sound.joint_good l t ht)).toRegular
  refine lip_solve (F := fun t => F (p t)) (g := fun t z => g (r.cell (p t) z))
    hx hy (a x hx) (a y hy) ?_ ?_ ?_
  · intro z hz
    refine ⟨h.joint l (.const z) (fun _ _ => hz),fun t ht => ?_⟩
    have v := h.test (d t ht) (h.sound.constant hz)
    exact ⟨v.fst.rate,v.snd.rate⟩
  · have ok := h.sound.joint_good l x hx
    exact ⟨h.marked m (h.sound.joint_const ok) .id (Set.mapsTo_id _),
      fun _ hz => m.rate (h.sound.trace (h.sound.fixed ok) (h.sound.x hz)),
      fun _ hz => m.rate (h.sound.trace (h.sound.fixed ok) (h.sound.y hz))⟩
  · exact fun z hz => ⟨h.marked m l (.const z) (fun _ _ => hz),
      fun t ht => m.rate (h.sound.trace (d t ht) (h.sound.constant hz))⟩

end Stable
end Rig

namespace Bridge

abbrev rig : Rig Bridge where
  box := box
  cell p z := (p.spot z).cell
  Good := Good
  Joint := Joint
  Film := Film
  Path := Path
  Line := Line

theorem sound : rig.Sound where
  bounded := bounded
  joint_good := Joint.good
  joint_const := Joint.const
  joint_more l := Joint.comp l LiftsOn.id.fst (fun _ ht => ht.1)
  cell l v d := (Joint.spot l v (fun _ ht => wide (d ht))).cell
  fixed := Path.const
  constant := Line.fixed
  x := Line.x
  y := Line.y
  trace l v :=
    { sweep := (Path.spot l v).sweep
      beta_pos := fun t ht =>
        let g := Path.good l t ht
        mul_pos g.σpos (g.wpos (Line.wide v t ht))
      s := (Path.spot l v).s
      beta := Path.beta l v }
  film_good := Film.good
  shrink l d := Film.shrink l d
  enter := Film.path
  enter_line a d := Line.enter a (fun t ht => wide (d t ht))

end Bridge

namespace Tower

abbrev rig : Rig Tower where
  box := box
  cell := cell
  Good := Good
  Joint := Joint
  Film := Film
  Path := Path
  Line := Line

theorem sound : rig.Sound where
  bounded := bounded
  joint_good := Joint.good
  joint_const := Joint.const
  joint_more l := Joint.comp l LiftsOn.id.fst (fun _ ht => ht.1)
  cell l v _ := Joint.cell l v
  fixed := Path.const
  constant h := Line.const (wide h)
  x := Line.x
  y := Line.y
  trace l v :=
    { sweep := Path.sweep l v
      beta_pos := fun t ht => mul_pos (Path.good l t ht).σpos (mon_pos _)
      s := (Path.s l).mono (Path.center l).size
      beta := Path.beta l _ }
  film_good := Film.good
  shrink l d := Film.shrink l d
  enter := Film.path
  enter_line a d := Line.enter a (fun t ht => wide (d t ht))

theorem stable {f g f' g'}
    (torque : Lens 1 f f' (fun _ z => z.1))
    (stress : Lens 2 g g' (fun _ z => z.2)) :
    rig.Stable (fun p z => (remove 1 f p z,remove 2 g p z)) 0 (fun _ z => z.2) where
  sound := sound
  center := center
  edge _ _ _ := edge
  rise _ z _ := rise z.2
  joint l v d :=
    (torque.lifts l v (fun _ ht => wide (d ht))).pair
      (stress.lifts l v (fun _ ht => wide (d ht)))
  test l v := by
    simp only [model,sub_zero]
    exact ⟨torque.test l v,stress.test l v⟩

end Tower

/-! ## Criterion on one degenerating constraint

`Law` describes the input needed for both charts. We will apply it once
for each of two constraints; here we state the criterion and implement
the two normalizations.
-/

inductive Side
  | torque
  | stress

namespace Side

def pick : Side → K × K → K
  | torque => Prod.fst
  | stress => Prod.snd

def n : Side → ℕ
  | torque => 1
  | stress => 2

end Side

open Side

/-- Scale on the bridge, before removing Q and inclination factors. -/
def Spot.den (x : Spot) : Side → K
  | torque => x.σ^2
  | stress => x.σ^2*x.N*x.L

def Tower.den (x : Tower) : Side → K
  | torque => x.σ^2*V*Tower.J
  | stress => x.σ^2*x.N

/-- Partially normalized equation on the bridge. -/
def first (i : Side) (f : Reel → K) (x : Spot) :=
  f x.cell / x.den i / x.s^i.n

structure Law (i : Side) (f : Reel → K)
    (main top : Spot → K) (cap : Tower.Equation) : Prop where
  joint {A R : Type} [Reps A R] {U : Set A} {p} :
    LiftsOn p U → (∀ t ∈ U, Reel.Reach (p t)) → LiftsOn (f ∘ p) U
  arc {p} : Reel.Sweep 3 p → After (f ∘ p)
  half {p : Reel} : p.Reach → p.w = 0 → p.c = 0 → f p = 0
  pole {p : Reel} : p.Reach → p.s = 0 → f p = 0
  even : i = stress → ∀ p : Reel, p.Reach → {p with s := -p.s}.Reach →
    f {p with s := -p.s} = f p
  bridge {x : Spot} : x.Good → Price (400*flare) (first i f x - x.Q*top x)
  lead {x} : Spot.Path x → Lead (top ∘ x) (main ∘ x)
  tower {x : Tower} {z} : x.Good → Tower.Wide z → Low Tower.threshold x.s →
    Price Tower.saving (f (x.cell z) / x.den i / x.s^i.n - cap x z)
  cap {x z} : Tower.Path x → Tower.Line z →
    Lead (fun t => cap (x t) (z t)) (fun t => i.pick (z t))

namespace Side
variable (i : Side)

theorem price {z} (h : Price 100 z) : Price 100 (i.pick z) := by
  cases i
  · exact h.fst
  · exact h.snd

theorem lifts {A R : Type} [Reps A R] {U : Set A} {z} (l : LiftsOn z U) :
    LiftsOn (i.pick ∘ z) U := by
  cases i
  · exact l.fst
  · exact l.snd

theorem arc {z} (a : Arc z) : After (i.pick ∘ z) := by
  cases i
  · exact .of_arc a.fst
  · exact .of_arc a.snd

end Side

namespace Spot
variable (i : Side)

theorem Good.low_den {x} (g : Good x) : Low 3 (x.den i) := by
  have s := (g.σsame.powu 2).priceu.low
  cases i
  · exact s.mono (by norm_num)
  · exact ((s.mul g.lowN).mul g.L.priceu.low).mono (by norm_num)

theorem Path.den {x} (l : Path x) : Gauged ((x 0).den i) (fun t => (x t).den i) := by
  have s := (l.σ.mono l.center.σsame.2).pow 2
  cases i
  · exact s
  · exact (s.mul l.N).mul (l.L.mono l.center.L.2)

theorem Joint.den {A R : Type} [Reps A R] {U : Set A} {x} (l : Joint x U) :
    LiftsOn (fun t => (x t).den i) U := by
  cases i
  · exact l.σ.pow 2
  · exact ((l.σ.pow 2).mul l.N).mul l.L

end Spot

namespace Tower
variable (i : Side)

theorem Good.low_den {x} (g : Good x) : Low 3 (x.den i) := by
  have s := (g.σsame.powu 2).priceu.low
  cases i
  · exact ((s.mul (ExactPrice.mon vmax).low).mul priceJ.low).mono (by unfold vmax; price [])
  · exact (s.mul g.lowN).mono (by norm_num)

theorem Path.den {x} (l : Path x) : Gauged ((x 0).den i) (fun t => (x t).den i) := by
  have s := (l.σ.mono l.center.σsame.2).pow 2
  cases i
  · exact (s.mul (.constK .rfl)).mul (.constK .rfl)
  · exact s.mul l.N

theorem Joint.den {A R : Type} [Reps A R] {U : Set A} {x} (l : Joint x U) :
    LiftsOn (fun t => (x t).den i) U := by
  cases i
  · exact ((l.σ.pow 2).mul (.const _)).mul (.const _)
  · exact (l.σ.pow 2).mul l.N

def raw (f : Reel → K) (x : Tower) (z : K × K) :=
  (f (x.cell z) - i.pick x.u * x.s^i.n) / x.den i

end Tower

def Bridge.test (i : Side) (f : Reel → K) (p : Bridge) (z : K × K) :=
  let x := p.spot z
  (first i f x - i.pick p.u / x.den i) / x.Q

/-- Divide by a relatively controlled factor. -/
theorem after_div {f g : K → K} (a : After f) (b : Gauged (g 0) g) :
    After (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using a.mul (.of_arc (b.inv .rfl).arc)

namespace Law

variable {i f main top cap} (k : Law i f main top cap)
include k

open Tower in
theorem lens : Lens i.n (Tower.raw i f) cap (fun _ z => i.pick z) where
  joint l v w :=
    ((k.joint (l.cell v) (fun t ht => (l.good t ht).reach (w t ht))).sub
      ((i.lifts l.u).mul (l.s.pow _))).div (l.den i)
        (fun t ht => ((l.good t ht).low_den i).ne_zero)
  zero g w z := by
    have n : i.n ≠ 0 := by cases i <;> decide
    rw [raw,k.pole (g.reach w) z,z,zero_pow n,mul_zero,sub_self,zero_div]
  arc l v :=
    after_div ((k.arc (l.sweep v)).sub ((i.arc l.u).mul (.of_arc (l.s.arc.pow _)))) (l.den i)
  lead := k.cap
  order := by
    cases i
    · exact .inl rfl
    right
    refine ⟨rfl, fun x z g w d => ?_⟩
    have e : (x.bend (-x.s)).cell z = {(x.cell z) with s := -(x.cell z).s} := x.flip z x.s
    have r := (g.bend d).reach w
    rw [e] at r
    rw [raw,e,k.even rfl _ (g.reach w) r,raw,
      show (x.bend (-x.s)).s^stress.n=x.s^stress.n from neg_sq _]
    rfl
  far {x z} g w lo := by
    rw [raw,sub_div,sub_div,div_right_comm (i.pick x.u * _),
      mul_div_cancel_right₀ _ (pow_ne_zero _ lo.ne_zero), sub_right_comm]
    exact (k.tower g w lo).sub
      (((i.price g.u).div (g.low_den i)).mono (by unfold saving flare; price []))

theorem first_after {x} (l : Spot.Path x) : After (fun t => first i f (x t)) :=
  after_div (after_div (k.arc l.sweep) (l.den i))
    ((l.s.mono l.center.s.2).pow i.n)

/-- Gain relative to Q, which can be much smaller than
the available error budget before using symmetry. -/
theorem sharpen {x : Spot} (g : x.Good) (q : x.Q ≠ 0) :
    Price (350*flare) (first i f x / x.Q - top x) := by
  rw [← mul_div_cancel_left₀ (top x) q,← sub_div]
  by_cases b : High (50*flare) x.Q
  · let y t := {x with Q := t}
    have m := mem_patch.mpr b
    have l : Spot.Path y := g.scan (tiny (patch_subset m))
    let e t := first i f (y t) - (y t).Q*top (y t)
    have a : After e :=
      (k.first_after l).sub ((After.of_arc l.Q.arc).mul (k.lead l).after)
    have zero : e 0 = 0 := by
      have v := k.half l.center.reach (by simp [Spot.cell,Spot.w,y])
        (by simp [Spot.cell,Spot.c,Spot.C,y])
      simp only [e,first,v,zero_div]
      simp [y]
    obtain ⟨r,h⟩ := exists_exact q
    have s := ArcTheory.price_sub_disc a.hol
      (fun t ht => k.bridge (l.good _ (patch_subset ht))) m zero_mem_patch
      (show Price r (x.Q-0) by rw [sub_zero]; exact h.price)
    rw [zero,sub_zero] at s
    exact (s.div h.low).mono (by apply le_of_eq; ring)
  · exact ((k.bridge g).div (show Low (50*flare) x.Q from b)).mono (by apply le_of_eq; ring)

theorem test_near {p : Bridge} {z} (g : p.Good) (w : Bridge.Wide z) :
    Price (350*flare) (Bridge.test i f p z - top (p.spot z)) := by
  have d := (i.price g.u).div ((g.spot w).low_den i)
  rw [Bridge.test]
  rw [sub_div,sub_right_comm]
  exact (k.sharpen (g.spot w) (g.Qpos w).ne').sub
    ((d.div (g.Qlow w)).mono (by unfold flare; price []))

theorem test {p z} (l : Bridge.Path p) (v : Bridge.Line z) :
    Lead (fun t => Bridge.test i f (p t) (z t)) (fun t => main ((p t).spot (z t))) := by
  have x := l.spot v
  have a : After (fun t => Bridge.test i f (p t) (z t)) :=
    after_div ((k.first_after x).sub (after_div (i.arc l.u) (x.den i))) (l.Q v)
  have m := k.lead x
  have e := Speck.of_price (a.sub m.after)
    (by unfold flare; price [] : 50*flare < 350*flare)
    (fun t ht => k.test_near (l.good t (patch_subset ht)) (v.wide t (patch_subset ht)))
  exact ⟨m.fair,(e.add m.error).congr (fun _ _ => sub_add_sub_cancel ..)⟩

theorem liftsTest {A R : Type} [Reps A R] {U : Set A} {p z}
    (l : Bridge.Joint p U) (v : LiftsOn z U) (d : Set.MapsTo z U Bridge.box.region) :
    LiftsOn (fun t => Bridge.test i f (p t) (z t)) U := by
  have x := l.spot v (fun _ ht => Bridge.wide (d ht))
  have nz t ht := ((x.good t ht).low_den i).ne_zero
  exact ((((k.joint x.cell (fun t ht => (x.good t ht).reach)).div (x.den i) nz).div
    (x.s.pow i.n) (fun _ _ => pow_ne_zero _ (Spot.spos _).ne')).sub
      ((i.lifts l.u).div (x.den i) nz)).div x.Q
        (fun t ht => ((l.good t ht).Qpos (Bridge.wide (d ht))).ne')

end Law

/-- Un-normalizing. -/
theorem bridge_iff (i : Side) (f) {p z} (g : Bridge.Good p) (w : Bridge.Wide z) :
    Bridge.test i f p z = 0 ↔ f (p.spot z).cell = i.pick p.u * (p.spot z).s^i.n := by
  rw [Bridge.test, div_eq_zero_iff, or_iff_left (g.Qpos w).ne', sub_eq_zero,
    first,div_right_comm, div_left_inj' ((g.spot w).low_den i).ne_zero,
    div_eq_iff (pow_ne_zero _ (Spot.spos _).ne')]

/-! ## Balancing the pair

`f` gives the actual pair of equations; all other data in `Play`
are only for the proof. We are ready to solve the two constraints,
allowing small controls, after normalization in each chart.
-/

structure Play where
  f : Side → Reel → K
  top : Side → Spot → K
  cap : Side → Tower.Equation
  D : Width → K
  d : Width → K
  H : Width → K

namespace Play
variable (k : Play)

def main : Side → Spot → K
  | torque, x => x.d-1
  | stress, x => x.profile (k.D x.b) (k.d x.b) (k.H x.b)

/-- Conditions on the leading terms, errors, etc. -/
structure Valid : Prop where
  law (i) : Law i (k.f i) (k.main i) (k.top i) (k.cap i)
  coeff (b) : b.Good → Bridge.Coeff (k.D b) (k.d b) (k.H b)

/-- Balance with given controls. -/
def Balances (u : K × K) (p : Reel) := ∀ i, k.f i p = i.pick u * p.s^i.n

def bridge (p : Bridge) (z) :=
  (Bridge.test torque (k.f torque) p z,Bridge.test stress (k.f stress) p z)

def part (i : Side) := Tower.remove i.n (Tower.raw i (k.f i))

def tower (p : Tower) (z) :=
  (k.part torque p z, k.part stress p z)

abbrev br (p : Bridge) := Bridge.rig.root k.bridge p
abbrev B (p : Bridge) := Bridge.rig.result k.bridge p
abbrev tw (p : Tower) := Tower.rig.root k.tower p
abbrev T (p : Tower) := Tower.rig.result k.tower p

namespace Valid
variable {k} (h : k.Valid)
include h

theorem bridge :
    Bridge.rig.Stable k.bridge 1
      (fun p z => (p.spot z).profile (k.D p.b) (k.d p.b) (k.H p.b)) where
  sound := Bridge.sound
  center := Bridge.center
  edge g _ hx := Bridge.Good.bracket g (h.coeff _ (Bridge.Good.width g)) hx
  rise g _ hz := Bridge.Tangent.rise g hz (h.coeff _ (Bridge.Good.width g))
  joint l v d := ((h.law torque).liftsTest l v d).pair ((h.law stress).liftsTest l v d)
  test l v := ⟨(h.law torque).test l v,(h.law stress).test l v⟩

theorem tower :
    Tower.rig.Stable k.tower 0 (fun _ z => z.2) :=
  Tower.stable (h.law torque).lens (h.law stress).lens

theorem boxB {p} (g : Bridge.Good p) : k.br p ∈ Bridge.box.region := h.bridge.mem g

theorem boxT {p} (g : Tower.Good p) : k.tw p ∈ Tower.box.region := h.tower.mem g

theorem uniqueB {p z} (g : Bridge.Good p) (hz : z ∈ Bridge.box.region) :
    k.Balances p.u (p.spot z).cell ↔ z = k.br p := by
  have m (i) : Bridge.test i (k.f i) p z = 0 ↔ _ :=
    bridge_iff _ _ g (Bridge.wide hz)
  refine Iff.trans ?_ (h.bridge.unique g hz)
  constructor
  · exact fun e => Prod.ext ((m torque).mpr (e torque)) ((m stress).mpr (e stress))
  · intro e i
    apply (m i).mp
    cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e

theorem balancesB {p} (g : Bridge.Good p) : k.Balances p.u (k.B p) :=
  (h.uniqueB g (h.boxB g)).mpr rfl

private theorem term (i) {p z} (g : Tower.Good p) (w : Tower.Wide z) :
    k.part i p z * p.s^i.n = 0 ↔
    k.f i (p.cell z) = i.pick p.u * p.s^i.n := by
  rw [Play.part,(h.law i).lens.eqn g w,Tower.raw,div_eq_zero_iff,
    or_iff_left (g.low_den i).ne_zero,sub_eq_zero]

theorem balancesT {p} (g : Tower.Good p) : k.Balances p.u (k.T p) := by
  intro i
  have e : k.part i p (k.tw p) = 0 := by
    cases i
    · exact congrArg Prod.fst (h.tower.solved g)
    · exact congrArg Prod.snd (h.tower.solved g)
  exact (h.term i g (Tower.wide (h.boxT g))).mp (by rw [e,zero_mul])

/-- In particular, we can join the two solutions at a point of the
bridge which also lies on the tower (even in its wider region). -/
theorem uniqueT {p z} (g : Tower.Good p) (w : Tower.Wide z)
    (s : p.s ≠ 0) (e : k.Balances p.u (p.cell z)) : z = k.tw p := by
  have v (i) : k.part i p z = 0 :=
    (mul_eq_zero.mp ((h.term i g w).mpr (e i))).resolve_right (pow_ne_zero _ s)
  have a (i : Side) : i.pick z ∈ Set.Icc (-1) 1 := by
    have d : k.part i p z - i.pick z ≺ₖ 1 := (h.law i).lens.near g w
    rw [v i,zero_sub] at d
    exact abs_le.mp (by simpa only [abs_neg] using (d.less 1).le)
  exact (h.tower.unique g ⟨a torque,a stress⟩).mp (Prod.ext (v torque) (v stress))

end Valid
end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion
