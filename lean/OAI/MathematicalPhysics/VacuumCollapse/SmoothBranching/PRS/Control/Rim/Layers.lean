module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Frames
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersClean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersSeries
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# The gauge expansion

Uniform estimates for histories. We use a `Booth` to collect hypotheses on
the site and actuator; and `Spool` for two regular histories (background
and active). No pinning; unit twist.

* `Spool.rolls`: the constraint profile has an all-orders expansion
  with controlled weights. Use the smooth substitution calculus of
  `Optic.Layers` on the map of finite-dimensional jet space. Also
  control differences across angles by fading.
* Exact identities: covariance under echo, parity, angle-independence
  on quiet regions.
* `Spool.rem`, `evenRem`: remainder estimates. These already give
  `Rate` under the seam laws. And the weak sensor condition can now
  be traded for estimates on the prediction (`paid_iff`), to allow
  algebraic manipulations.
* Apply the estimates also to an amplitude correction: right-invert
  the constraint symbol, and construct an ordinary choice for the
  wave datum (`casting`) meeting a ticket.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Cyl EAlg _root_.Filter Optic Stab.Laser Stab.Laser.GlobalK Ultra WJ
open Render (rj1)
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Fiber.Quick

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ

open Fiber Function
open scoped Real

abbrev Here (w : Theater) (x : Hy X4) : Prop :=
  Ev (x ∈ w.site.exterior)

abbrev UnitTwist (r : Ask) : Prop :=
  Ev (‖r.z‖ = 1)

structure Booth (w : Theater) : Prop where
  access : Ev (Access w.settle)
  ticks : Std 1 w.site.ticks
  std : Std 1 w.box
  echo : Ev (∀ x ∈ w.site.exterior,
    dy w.site.ticks x ∈ w.site.exterior ∧
    base w.site (dy w.site.ticks x) = base w.site x)
  gentle {x : Hy X4} : Here w x → Gentle w.scale.sub (base w.site x)
  cj {x : Hy X4} : Here w x → CJ w.scale.sub 1 (base w.site) x

/-- Two histories in a booth. -/
structure Spool (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) : Prop
    extends Booth w where
  unit : UnitTwist r
  back : Shift w .run 1 (twice bg)
  active : Shift w r 1 u

variable {w : Theater} {r : Ask} {x : Hy X4}
  {bg : Hist Film} {u : Hist (Duo Film)}
  {p : Hy (Duo Film)} {n : ℕ}

namespace Booth

variable (hw : Booth w)
include hw

lemma open_ext : Ev (IsOpen w.site.exterior) :=
  hw.access.mono fun a => a.open_ext

lemma nz (hx : Here w x) : Ev (x ≠ 0) :=
  (hw.access.and hx).mono fun ⟨a, h⟩ => a.nz h

lemma nbhd (hx : Here w x) : Ev (∀ᶠ y in 𝓝 x, y ∈ w.site.exterior) :=
  (hw.open_ext.and hx).mono fun ⟨a, h⟩ => a.eventually_mem h

end Booth

lemma unit_run : UnitTwist .run :=
  .of_forall (norm_one (α := ℂ))

lemma UnitTwist.one (h : UnitTwist r) (w : Theater) (x : Hy X4) :
    Ev (w.site.weight r.z x = 1) :=
  h.mono fun hz => w.site.weight_unit hz _

lemma UnitTwist.one_le (h : UnitTwist r) {B : Budget} :
    1 ≲[B] w.site.weight r.z x :=
  .of_ev_eq ((h.one ..).mono Eq.symm)

lemma UnitTwist.le_one (h : UnitTwist r) {B : Budget} :
    w.site.weight r.z x ≲[B] 1 :=
  .of_ev_eq (h.one ..)

/-! ## Regularity and weak orders -/

lemma Booth.subset (hw : Booth w) : Ev (w.site.exterior ⊆ X) :=
  hw.access.mono fun a _ hy => a.nz hy

lemma sharp_clean {z : X4 × ℝ} {f : Film} (h : f.Clean z.1 z.2) : Sharp f z :=
  ⟨h.g.differentiableAt (by decide), h.p.differentiableAt (by decide),
    h.v.differentiableAt (by decide)⟩

lemma Booth.row_sample (hw : Booth w) (hp : Row w r n p) (i : Bool) :
    Ev (Sample w.site (p i)) := by
  obtain ⟨m, hm⟩ := hp.v.music
  filter_upwards [hp.clean hw.subset, hm] with _ h m
  exact {
    sharp := fun hz => sharp_clean (h i _ hz _)
    v := fun hx => (m _ hx i).trig.contDiff
    periodic := fun hx => (m _ hx i).trig.periodic }

lemma sharp_add {z : X4 × ℝ} {f g : Film} (hf : Sharp f z) (hg : Sharp g z) :
    Sharp (f + g) z :=
  ⟨hf.g.add hg.g, hf.p.add hg.p, hf.v.add hg.v⟩

lemma sharp_smul {z : X4 × ℝ} {f : Film} (hf : Sharp f z) (c : ℝ) :
    Sharp (c • f) z :=
  ⟨hf.g.const_smul _, hf.p.const_smul _, hf.v.const_smul _⟩

lemma Booth.sharp (hw : Booth w) (hu : Shift w r n (@u)) (i : Bool) :
    Ev (∀ z, z.1 ∈ w.site.exterior → ∀ b, Sharp (u b i) z) :=
  (hu.clean hw.subset).mono fun h _ hz b => sharp_clean (h b i _ hz _)

def ch (v : ℝ → Duo Film) (i : Bool) : ℝ → Film :=
  fun b => v b i

lemma Booth.loaded (hw : Booth w) (hu : Shift w r 1 u) (i : Bool) :
    Ev (Loaded w.site (ch u i)) :=
  ((hw.sharp hu i).and (offset hu i)).mono fun ⟨s, o⟩ => ⟨s _, o⟩

lemma Spool.loaded_back (h : Spool w r bg u) :
    Ev (Loaded w.site bg) :=
  h.loaded h.back false

lemma Spool.loaded_ch (h : Spool w r bg u) (i : Bool) :
    Ev (Loaded w.site (ch u i)) :=
  h.loaded h.active i

/-! ## Layers of linear observables -/

lemma trig_feed {v : Film} {d : ℕ} {y : X4}
    (ht : ∀ᶠ x in 𝓝 y, Trig d (fun t => v.v (x, t)))
    (hs : ∀ t, Sharp v (y, t)) :
    Trig d (fun t => feed (y, t) v) := by
  have ht' := trig_fderiv ht fun t => (hs t).v
  have h : Trig d (fun t => rj1 (fun x => v.v (x, t)) y) := by
    refine (ht.self_of_nhds.prodMk (Trig.const_smul (rad y) (Trig.pi ?_))).congr
      (fun t => (rj1_slice (hs t).v).symm)
    exact fun i => ht'.clm (ContinuousLinearMap.apply ℝ _ _)
  have g : Trig d (fun t => dTheta v.v (y, t)) := ht'.clm (ContinuousLinearMap.apply ℝ _ _)
  have ht : Trig d (fun t => front 0 v (y, t)) :=
    (Trig.const (front 0 v (y, 0)).1).prodMk (h.prodMk (g.prodMk (.const (v.β y))))
  exact ht.congr fun t => (hs t).feed_eq.symm

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Rolls (σ : Scale) (x : Hy X4) (v : Hy ℝ) (n : ℕ)
    (f : Hy (ℝ → X4 × ℝ → E)) : Prop :=
  Layers σ (dir x) v n (fun b z => f b (rad x • z.1, z.2))

abbrev Sprout (σ : Scale) (x : Hy X4) (z : Hy (X4 → E)) (f : Hy (ℝ → X4 × ℝ → E)) : Prop :=
  Stem σ (dir x) (fun y => z (rad x • y)) (fun b z => f b (rad x • z.1, z.2))

variable {σ : Scale} {v : Hy ℝ} {f g : Hy (ℝ → X4 × ℝ → E)}

lemma Rolls.change (h : Rolls σ x v n f)
    (e : Ev (∀ᶠ y in 𝓝 x, ∀ t b, f b (y, t) = g b (y, t))) :
    Rolls σ x v n g :=
  h.congr (e.mono fun h => (blow x).eventually h)

/-- Trigonometric locally, with standard cutoff. -/
def Sings (f : Hy (X4 × ℝ → E)) (x : Hy X4) : Prop :=
  ∃ d : ℕ, Ev (∀ᶠ y in 𝓝 x, Trig d (fun t => f (y, t)))

lemma rolls_shift (L : Hy (X4 × ℝ → Film →ₗ[ℝ] E)) (i : Bool)
    (h : Shift w r n (@u))
    (row : ∀ {m : ℕ} {p : Hy (Duo Film)}, Row w r m p →
      Sings (fun z => L z (p i)) x ∧
        ∀ θ : Hy ℝ, CJfast σ.sub v (fun z => L z (p i)) x θ) :
    Rolls σ x v n (fun b z => L z (u b i)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Layers.zero
  | mono hm hp hh =>
    obtain ⟨⟨d, hd⟩, hj⟩ := row hh
    simp only [Pi.smul_apply, map_smul]
    exact (Layers.monomial hp ⟨d, hd.mono fun h => (blow x).eventually h⟩ hj).mono hm
  | add _ _ ih1 ih2 =>
    simp only [Pi.add_apply, map_add]
    exact ih1.add ih2
  | congr _ e ih =>
    exact ih.change (e.mono fun e => .of_forall fun _ _ _ => by simp only [e])

end

variable {σ : Scale}

namespace Booth
variable (hw : Booth w)
include hw

lemma sings (hx : Here w x) (hp : Row w r n p) (i : Bool) :
    Sings (fun z => feed z (p i)) x := by
  obtain ⟨d, hd⟩ := hp.v.music
  refine ⟨d, ?_⟩
  filter_upwards [hw.nbhd hx, hw.row_sample hp i, hd] with _ hx hp hd
  filter_upwards [hx, eventually_eventually_nhds.mpr hx] with y hy hg
  exact trig_feed (hg.mono fun _ h => (hd _ h i).trig) fun _ => hp.sharp hy

lemma rolls_feed (hs : σ.sub = w.scale.sub) (hr : UnitTwist r)
    (hu : Shift w r n u) (hx : Here w x) (i : Bool) :
    Rolls σ x 1 n (fun b z => Fiber.feed z (u b i)) := by
  apply rolls_shift _ _ hu
  intro m p hp
  refine ⟨hw.sings hx hp i, fun θ => ?_⟩
  rw [hs]
  refine (cj_feed (hw.nz hx) (hp.g.jets i _ hx) (hp.p.jets i _ hx) (hp.v.jets i _ θ hx)
    (hp.β.jets i _ (hw.nz hx)) ?_).mono hr.le_one
  exact ((hw.nbhd hx).and (hw.row_sample hp i)).mono fun ⟨hx, s⟩ =>
    (continuousAt_fst.eventually hx).mono fun _ h => s.sharp h

end Booth

structure Fade (w : Theater) (x : Hy X4) (v : Hy ℝ) : Prop where
  here : Here w x
  cj {r : Ask} {p : Hy (Duo WaveFn)} (hr : UnitTwist r) (hp : Roll w r p)
    (i : Bool) (θ : Hy ℝ) : CJfast w.scale.sub v (p i) x θ

lemma fade (c : Bool) (I : Hy UnitID) (y : Hy X4)
    (h : Ev (putAt c y ∈ w.site.exterior ∧ ∃ l, w.site.way.On c I l y)) :
    Fade w (putAt c y) (fading (I.age (y 0))) where
  here := h.mono And.left
  cj hr hp i θ :=
    (hp.decay i c I y θ h).mono (.of_ev_eq ((hr.one ..).mono fun h => by rw [h, one_mul]))

variable {v : Hy ℝ}

private def motion (z : X4 × ℝ) : Film →ₗ[ℝ] Front :=
  feed z - feed (z.1, 0)

private lemma motion_wave (z : X4 × ℝ) (f : Film) :
    motion z f = motion z (Film.wave f.v) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  have e : (f - Film.wave f.v).v = 0 := by simp [Film.wave]
  rw [motion, LinearMap.sub_apply, feed_slow, feed_slow, sub_self]
    <;> exact .of_forall (congrFun e)

lemma Booth.rolls_fade (hw : Booth w) (hr : UnitTwist r)
    (hu : Shift w r n u) (hx : Fade w x v) (i : Bool) :
    Rolls w.scale x v n (fun b z => feed z (u b i) - feed (z.1, 0) (u b i)) := by
  refine rolls_shift motion i hu ?_
  intro m p hp
  obtain ⟨d, hd⟩ := hw.sings hx.here hp i
  refine ⟨⟨d, hd.mono fun h => h.mono fun y t => t.sub (.const (feed (y, 0) (p i)))⟩, ?_⟩
  have j (θ : Hy ℝ) : CJfast w.scale.sub v (fun z => feed z (Film.wave (p i).v)) x θ := by
    refine cj_feed (hw.nz hx.here) .zero .zero ?_ .zero ?_
    · exact hx.cj hr hp.v.toRoll i θ
    exact ((hw.nbhd hx.here).and (hw.row_sample hp i)).mono fun ⟨hx, s⟩ =>
      (continuousAt_fst.eventually hx).mono fun _ h =>
        ⟨differentiableAt_const _, differentiableAt_const _, (s.sharp h).v⟩
  intro θ
  exact CJfast.change ((j θ).sub ((j 0).slice.fast _))
    (.of_forall (.of_forall fun _ => motion_wave ..))

/-! ## Constraint profiles -/

lemma rolls_load (l : Bool) :
    Rolls σ x 1 1 (fun b _ => load (if l then 0 else b^4)) := by
  cases l
  · have s : Flake σ (dir x) 1 (fun _ _ => load 1) :=
      .basic ⟨0, .of_forall (.of_forall fun _ => .const _)⟩ fun _ => .const (.const _)
    exact ((Layers.single (m := 4) s).mono (by decide)).congr
      (.of_forall (.of_forall fun _ _ _ => (load_one _).symm))
  · exact Layers.zero

namespace Spool

variable (h : Spool w r bg u)
include h

lemma stem (hs : σ.sub = w.scale.sub) (hx : Here w x) (i : Bool) :
    Sprout σ x (fun y => (base w.site y, 0))
      (fun b => mount w.site r.linear (b^4) (bg b) (u b i)) :=
  (Stem.of_static (by rw [hs]; exact h.cj hx)).prodMk
    ((Stem.of_layers ((rolls_load false).add (h.rolls_feed hs unit_run h.back hx false))).prodMk
      (Stem.of_layers ((rolls_load r.linear).add (h.rolls_feed hs h.unit h.active hx i))))

lemma formula (i : Bool) :
    Ev (∀ z, z.1 ∈ w.site.exterior → ∀ b,
      play w.site r.cue (b^4) (bg b) (u b i) z =
        effect r.linear (mount w.site r.linear (b^4) (bg b) (u b i) z)) :=
  (h.loaded_back.and (h.loaded_ch i)).mono fun ⟨hb, hu⟩ _ hz b =>
    play_mount _ _ _ (hb.sharp hz b) (hu.sharp hz b)

variable [Bank.API]

omit h in
lemma halo {d : Hy Fiber.Base} (hd : Gentle σ.sub d) (l : Bool) :
    LayerHalo σ (d, 0) 1 (effect l) :=
  fun _ hp => hd.effect_sj l (hp.trans_strict σ.a_sub)

lemma rolls (hx : Here w x) (i : Bool) :
    Rolls w.scale x 1 0 (fun b => play w.site r.cue (b^4) (bg b) (u b i)) := by
  refine ((h.stem rfl hx i).post (u := effect r.linear) ?_).congr ?_
  · apply halo
    simpa only [rad_smul_dir] using h.gentle hx
  · exact ((h.nbhd hx).and (h.formula i)).mono fun ⟨hx, e⟩ =>
      (blow x).eventually (hx.mono fun y hy θ b => (e (y, θ) hy b).symm)

lemma ripple (hx : Fade w x v) (i : Bool) :
    Rolls w.scale x v 1 (fun b z =>
      play w.site r.cue (b^4) (bg b) (u b i) z -
      play w.site r.cue (b^4) (bg b) (u b i) (z.1, 0)) := by
  have t := h.stem rfl hx.here i
  refine (t.comp_sub (t.freeze 0) prox_refl (u := effect r.linear) ?_ ?_).congr ?_
  · apply halo
    simpa only [rad_smul_dir] using h.gentle hx.here
  · simp only [mount, Prod.mk_sub_mk, sub_self, add_sub_add_left_eq_sub]
    exact Layers.zero.prodMk ((h.rolls_fade unit_run h.back hx false).prodMk
      (h.rolls_fade h.unit h.active hx i))
  · exact ((h.nbhd hx.here).and (h.formula i)).mono fun ⟨hx, e⟩ =>
      (blow x).eventually (hx.mono fun y hy θ b =>
        congrArg₂ (· - ·) (e (y, θ) hy b).symm (e (y, 0) hy b).symm)

lemma flake (hx : Here w x) (i : Bool) (n : ℕ) :
    Flake w.scale (dir x) 1 (fun ℓ z => coeff w.site r.cue n bg (ch u i) ℓ (rad x • z.1, z.2)) :=
  (h.rolls hx i).flake n

variable {ℓ : Hy ℝ}

lemma cj_coeff (hx : Here w x) (i : Bool) (n : ℕ) (hℓ : ℓ ≲[w.scale.sub] 1) (θ : Hy ℝ) :
    CJfast w.scale.sub 1 (coeff w.site r.cue n bg (ch u i) ℓ) x θ :=
  (h.flake hx i n).sj hℓ θ

lemma cj_osc (hx : Fade w x v) (i : Bool) (n : ℕ) (hℓ : ℓ ≲[w.scale.sub] 1) (θ : Hy ℝ) :
    CJfast w.scale.sub v (fun z => coeff w.site r.cue n bg (ch u i) ℓ z -
      coeff w.site r.cue n bg (ch u i) ℓ (z.1, 0)) x θ := by
  have j := ((h.ripple hx i).flake n).sj hℓ θ
  simp only [cf_sub] at j
  exact j

omit h [Bank.API] in
private lemma bound (P : Hy (ℕ → Bool → X4 → Prop))
    (m : Ev (∀ i x, Monotone (fun n => P n i x)))
    (h : ∀ (i : Bool) (x : Hy X4), Here w x → ∃ d : ℕ, Ev (P d i x)) :
    ∃ d : ℕ, Ev (∀ i, ∀ x ∈ w.site.exterior, P d i x) := by
  refine (uniformize
    (fun d x => x ∈ w.site.exterior → ∀ i, P d i x)
    (m.mono fun m x _ _ l h hx i => m i x l (h hx i)) ?_).imp
      fun _ hd => hd.mono fun g i x hx => g x hx i
  intro x
  by_cases hx : Here w x
  · obtain ⟨d, hd⟩ := h false x hx
    obtain ⟨e, he⟩ := h true x hx
    refine ⟨max d e, ?_⟩
    filter_upwards [m, hd, he] with _ m hd he
    rintro _ (_|_)
    · exact m _ _ (le_max_left ..) hd
    · exact m _ _ (le_max_right ..) he
  · exact ⟨0, ev_imp.mpr fun g => (hx g).elim⟩

lemma fits (n : ℕ) :
    ∃ d : ℕ, Ev (Fits w.site r.cue n bg u d) := by
  refine bound (fun d i x =>
    ∀ θ, P1 d (fun ℓ => coeff w.site r.cue n bg (ch u i) ℓ (x, θ)))
    (.of_forall fun _ _ _ _ l h θ => (h θ).mono l) ?_
  intro i x hx
  obtain ⟨d, hd⟩ := (h.flake hx i n).poly
  exact ⟨d, hd.mono fun h => by simpa only [rad_smul_dir] using h.self_of_nhds⟩

lemma degree_std (n : ℕ) :
    ∃ d : ℕ, Ev (degree w.site r.cue n bg u = d) := by
  obtain ⟨d, hd⟩ := h.fits n
  exact std_zero_iff.mp ((Std.const d).of_le (hd.mono fun h => Nat.sInf_le h))

lemma degree_fits {d : ℕ} (hd : Ev (degree w.site r.cue n bg u ≤ d)) :
    Ev (Fits w.site r.cue n bg u d) := by
  obtain ⟨k, hk⟩ := h.fits n
  filter_upwards [hk, hd] with _ hk hd
  have t : Fits w.site r.cue n bg u (degree w.site r.cue n bg u) :=
    Nat.sInf_mem (s := {d | Fits w.site r.cue n bg u d}) ⟨k, hk⟩
  exact fun i x hx θ => (t i x hx θ).mono hd

lemma sings (n : ℕ) :
    ∃ d : ℕ, Ev (∀ i, ∀ x ∈ w.site.exterior, ∀ ℓ,
      Trig d (fun θ => coeff w.site r.cue n bg (ch u i) ℓ (x, θ))) := by
  refine bound _ (.of_forall fun _ _ _ _ l h ℓ => (h ℓ).mono l) ?_
  intro i x hx
  obtain ⟨d, hd⟩ := (h.flake hx i n).trig
  exact ⟨d, hd.mono fun h => by simpa only [rad_smul_dir] using h.self_of_nhds⟩

lemma smooth (i : Bool) (n : ℕ) :
    Ev (∀ ℓ, Smooth w.site (coeff w.site r.cue n bg (ch u i) ℓ)) := by
  obtain ⟨d, hd⟩ := h.fits n
  let f : Hy (ℝ → RollCmd) := coeff w.site r.cue n bg (ch u i)
  have b : Ev (∀ j : Fin (d+1), Smooth w.site (f j.val)) :=
    eventually_all.mpr fun j => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun θ => (h.cj_coeff hx i n (.const _) θ).cd (h.nz hx)
  filter_upwards [b, hd, h.open_ext] with _ b hd o
  intro ℓ y hy θ
  have s : ContDiffAt ℝ ∞ (fun z => pmix (fun j : Fin (d+1) => f j.val z) ℓ) (y, θ) :=
    ContDiffAt.sum fun j _ => (b j y hy θ).const_smul _
  exact s.congr_of_eventuallyEq ((continuousAt_fst.eventually (o.eventually_mem hy)).mono
    fun z hz => (pmix_eq (hd i _ hz z.2) ℓ).symm)

end Spool

/-! ## Covariance of the histories -/

section

variable {s : Site} {c : Cue} {f g f' g' : Film} {p : ℝ} {z z' : X4 × ℝ}

lemma play_congr (hb : base s z.1 = base s z'.1)
    (hf : ∀ t, front t f z = front t f' z')
    (hg : ∀ t, front t g z = front t g' z') :
    play s c p f g z = play s c p f' g' z' := by
  unfold play
  split
  · simp only [hf, hb, hg]
  · rw [reel, reel, hb, hg]

lemma quiet_angle {x : X4}
    (hf : ∀ᶠ y in 𝓝 x, ∀ t, f.v (y, t) = 0) (θ t : ℝ) :
    front p f (x, θ) = front p f (x, t) := by
  simpa using front_match p 1 (θ-t) one_pos (u := f) (v := f) (x := x)
    (hf.mono fun _ h => by simp [h]) t

lemma front_rotate {g : Duo Film} (hg : ∀ i, Sharp (g i) z) (a : ℂ) (i : Bool) :
    front 0 (rotate a g i) z = rotate a (fun j => front 0 (g j) z) i := by
  simp only [rotate, sub_eq_add_neg, ← neg_smul]
  rw [← (sharp_add (sharp_smul (hg _) _) (sharp_smul (hg _) _)).feed_eq,
    map_add, map_smul, map_smul, (hg _).feed_eq, (hg _).feed_eq]

lemma play_linear (hc : c.linear) {g : Duo Film} (hg : ∀ i, Sharp (g i) z) (a : ℂ) (i : Bool) :
    play s c p f (rotate a g i) z = rotate a (fun j => play s c p f (g j) z) i := by
  simp only [play, ite_eq_left hc, front_rotate hg]
  rw [rotate, map_sub, map_smul, map_smul]
  rfl

end

section

def Rhythm (s : Site) (a : ℂ) (f : Duo RollCmd) : Prop :=
  ∀ θ, Twist s a s.exterior (fun i x => f i (x, θ))

variable {s : Site} {a : ℂ}

lemma Rhythm.mean {f : Duo RollCmd} (hf : Rhythm s a f) :
    Twist s a s.exterior (fun i => xMean (f i)) := by
  intro x hx i
  have e : ∀ t, f i (dy s.ticks x, t) = rotate a f i (x, t) := fun t => hf t _ hx i
  dsimp only
  rw [xMean_congr e, rotate, map_sub, map_smul, map_smul]
  rfl

lemma Rhythm.coeff {c : Cue} {bg : ℝ → Film} {u : ℝ → Duo Film}
    (h : ∀ b, Rhythm s a (fun i => play s c (b^4) (bg b) (u b i))) (n : ℕ) (ℓ : ℝ) :
    Rhythm s a (fun i => coeff s c n bg (ch u i) ℓ) := by
  intro θ x hx i
  simp only [Rim.coeff, ch, h _ θ _ hx, rotate, cf_sub, cf_const_smul]

lemma Access.twist {D : Settle} (h : Access D) {f : Duo Cmd}
    (hf : Twist D.site a D.site.exterior f) :
    Twist D.site a X (fun i => D.box.act (f i)) := by
  intro x _ i
  have e : Set.EqOn (recenter D.site.ticks (f i)) (rotate a f i) D.site.exterior :=
    fun _ hx => hf _ hx i
  change recenter D.site.ticks (D.box.act (f i)) x = _
  rw [h.playing.recent, h.act_eq e, rotate, map_sub, map_smul, map_smul]
  rfl

end

def Quiet (f : RollCmd) (y : X4) : Prop :=
  ∀ᶠ x in 𝓝 y, ∀ θ t, f (x, θ) = f (x, t)

/-! ## Symmetries of the constraint -/

set_option backward.isDefEq.respectTransparency.types false in
lemma pixel_front {f g : Film} {y : X4} {a δ : ℝ}
    (ha : 0 < a)
    (e : ∀ᶠ x in 𝓝 y, ∀ t, pixel (a • x) (t + δ) f = pixel x t g)
    (θ p : ℝ) :
    front p f (a • y, θ + δ) = front p g (y, θ) := by
  refine front_match p a δ ha (e.mono fun x h => ?_) θ
  simp only [pixel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
  exact ⟨(h θ).1.1, (h θ).1.2.1, (h θ).2.1, fun t => (h t).1.2.2⟩

namespace Booth

variable (hw : Booth w)
include hw

lemma half (hu : Shift w r n u) (i : Bool) :
    Ev (∀ b, ∀ y ∈ w.site.exterior, ∀ θ p,
      front p (u b i) (y, θ+π) = front p (u (-b) i) (y, θ)) := by
  filter_upwards [hw.open_ext, hu.pixel_half] with _ hw h
  intro b y hy θ p
  simpa only [one_smul] using pixel_front one_pos
    ((hw.eventually_mem hy).mono fun x hx t => by rw [one_smul]; exact h b x hx i t) θ p

lemma dy_front (hu : Shift w r n u) :
    Ev (∀ b i, ∀ y ∈ w.site.exterior, ∀ θ p,
      front p (u b i) (dy w.site.ticks y, θ) = front p (rotate r.z (u b) i) (y, θ)) := by
  filter_upwards [hw.open_ext, hu.pattern hw.subset] with _ hw h
  intro b i y hy θ p
  suffices e : ∀ᶠ x in 𝓝 y, ∀ t, pixel (dy w.site.ticks x) (t + 0) (u b i) =
      pixel x t (rotate r.z (u b) i) by
    simpa only [add_zero, dy] using pixel_front (by positivity) e θ p
  filter_upwards [hw.eventually_mem hy] with x hx t
  rw [add_zero, rotate, map_sub, map_smul, map_smul]
  exact (h b t).twist x hx i

end Booth

namespace Spool

variable (h : Spool w r bg u)
include h

lemma steady [Bank.API] (i : Bool) (n : ℕ) :
    Ev (Steady w.site r.cue n bg (ch u i)) := by
  filter_upwards [h.smooth i n, h.half h.back false, h.half h.active i] with _ hs hb hu
  refine ⟨hs, fun ℓ y hy θ => ?_⟩
  let f (b : ℝ) := play w.site r.cue (b^4) (bg b) (u b i)
  have e : (fun b => f b (y, θ+π)) = (fun b => f (-b) (y, θ)) := by
    funext b
    unfold f
    rw [(by decide : Even 4).neg_pow]
    exact play_congr rfl (hb b y hy θ) (hu b y hy θ)
  exact congrFun ((congrArg (cf n) e).trans (cf_comp_neg n (fun b => f b (y, θ)))) ℓ

omit h in
private lemma nonlinear (r : Ask) : Ev (¬r.cue.linear → r.z = 1) := by
  cases r
  · exact .of_forall fun _ => rfl
  · exact .of_forall fun h => (h rfl).elim

lemma rhythm :
    Ev (∀ b p, Rhythm w.site r.z (fun i => play w.site r.cue p (bg b) (u b i))) := by
  filter_upwards [h.dy_front h.back, h.dy_front h.active, nonlinear r, h.echo,
    eventually_all.mpr (h.sharp h.active)] with _ hb hu hr he hs
  intro b p θ x hx i
  have a (t : ℝ) : front t (bg b) (dy w.site.ticks x, θ) = front t (bg b) (x, θ) := by
    have e := hb b false x hx θ t
    rwa [show Ask.run.z = 1 from rfl, Spin.unit] at e
  dsimp only
  rw [play_congr (z := (dy w.site.ticks x, θ)) (z' := (x, θ)) (he x hx).2 a (hu b i x hx θ)]
  by_cases hc : r.cue.linear
  · exact play_linear hc (fun j => hs j _ hx b) _ _
  · rw [hr hc, Spin.unit, Spin.unit]

lemma rhythm_coeff (n : ℕ) :
    Ev (∀ ℓ, Rhythm w.site r.z (fun i => coeff w.site r.cue n bg (ch u i) ℓ)) :=
  h.rhythm.mono fun g => Rhythm.coeff (fun b => g b _) _

lemma quiet_coeff {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Ev (∀ i y, y ∈ w.site.exterior → y ∉ w.site.beam d →
      ∀ ℓ, Quiet (coeff w.site r.cue n bg (ch u i) ℓ) y) := by
  filter_upwards [h.back.off_beam hd, h.active.off_beam hd] with _ hb hu
  intro i y hy hn ℓ
  filter_upwards [eventually_eventually_nhds.mpr ((hb y hy hn).and (hu y hy hn))]
    with x hx θ t
  have e (b p : ℝ) :
      play w.site r.cue p (bg b) (u b i) (x, θ) =
      play w.site r.cue p (bg b) (u b i) (x, t) := by
    refine play_congr rfl (fun _ => quiet_angle ?_ θ t) (fun _ => quiet_angle ?_ θ t)
    · exact hx.mono fun _ h => h.1 b false
    · exact hx.mono fun _ h => h.2 b i
  simp only [coeff, ch, e]

end Spool

/-! ## Costs on the exterior -/

def Cost (w : Theater) (v : Hy ℝ) (f : Hy Cmd) : Prop :=
  ∀ x : Hy X4, Here w x → CJ w.scale.sub v f x

def FastCost (w : Theater) (v : Hy ℝ) (f : Hy RollCmd) : Prop :=
  ∀ x : Hy X4, Here w x → ∀ θ : Hy ℝ, CJfast w.scale.sub v f x θ

namespace Cost

variable {f g : Hy Cmd}

lemma congr (h : Cost w v f) (hw : Booth w) (e : Ev (Set.EqOn f g w.site.exterior)) :
    Cost w v g :=
  fun _ hx => (h _ hx).change (((hw.nbhd hx).and e).mono fun ⟨hx, e⟩ =>
    hx.mono fun _ h => (e h).symm)

lemma sub (hf : Cost w v f) (hg : Cost w v g) : Cost w v (f-g) :=
  fun _ hx => (hf _ hx).sub (hg _ hx)

lemma cd (h : Cost w v f) (hw : Booth w) :
    Ev (∀ x ∈ w.site.exterior, ContDiffAt ℝ ∞ f x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h _ hx).cd (hw.nz hx)

lemma xJet_bound (h : Cost w v f) (hw : Booth w) (hx : Here w x) :
    ‖xJet x f‖ ≲[w.scale.sub] v :=
  .trans (.of_ev_eq (((h.cd hw).and hx).mono fun ⟨hd, hx⟩ =>
    congrArg norm (xJet_eq ((hd _ hx).differentiableAt (by decide)))))
      ((h _ hx).rj1 (hw.nz hx)).value

end Cost

namespace FastCost

variable {f : Hy RollCmd}

lemma smooth (h : FastCost w v f) (hw : Booth w) : Ev (Smooth w.site f) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_forall.mpr fun θ => (h _ hx θ).cd (hw.nz hx)

lemma still (h : FastCost w v f) : Cost w v (still f) :=
  fun _ hx => cj_mean (h _ hx)

lemma xMean (h : FastCost w v f) (hw : Booth w) : Cost w v (xMean f) :=
  h.still.congr hw ((h.smooth hw).mono fun h => h.mean.symm)

end FastCost

/-! ## Evaluated constraint and previews -/

def movie (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) (i : Bool) :
    Hy RollCmd :=
  play w.site r.cue w.site.K⁻¹ (bg w.scale.a) (u w.scale.a i)

namespace Spool

variable (h : Spool w r bg u) [Bank.API]
include h

lemma movie_cost (i : Bool) : FastCost w 1 (movie w r bg u i) := by
  intro x hx θ
  have j := (h.rolls hx i).eval θ
  simp only [pow_zero, one_mul] at j
  exact j.congr (w.scale.a_pow.mono fun e => .of_forall fun _ => by rw [e]; rfl)

lemma rem (i : Bool) (n : ℕ) :
    FastCost w (w.scale.a ^ n)
      (movie w r bg u i - preview w.site r.cue n bg (ch u i) w.scale.a) := by
  intro x hx θ
  have j := ((h.rolls hx i).rem n).eval θ
  simp only [one_mul] at j
  refine j.congr (w.scale.a_pow.mono fun e => .of_forall fun _ => ?_)
  simp only [e, Pi.sub_apply, preview_apply]
  rfl

lemma meanRem (i : Bool) (n : ℕ) :
    Cost w (w.scale.a ^ n)
      (still (movie w r bg u i) - meanPreview w.site r.cue n bg (ch u i) w.scale.a) := by
  refine ((h.rem i n).xMean h.toBooth).congr h.toBooth ?_
  refine ((h.movie_cost i).smooth h.toBooth).mono fun s _ hx => ?_
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, s.mean hx]
  rfl

end Spool

lemma ev_lt {n : ℕ} {P : Hy (ℕ → Prop)}
    (h : ∀ k, k < n → Ev (P k)) :
    Ev (∀ k, k < n → P k) := by
  have e : Ev (∀ k : Fin n, P k) := eventually_all.mpr fun k => h k k.isLt
  exact e.mono fun g k hk => g ⟨k, hk⟩

variable {m k : ℕ}

lemma full (h : OK w r n m bg u) (i : Bool) (hk : k < m) :
    Ev (FullSeam w.site r.cue k bg (ch u i)) :=
  h.full i k hk

namespace Spool

variable (h : Spool w r bg u) [Bank.API]
include h

lemma trace (i : Bool) (k : ℕ) :
    Ev (∀ ℓ, ∀ x ∈ r.cue.brim,
      xJet x (meanFrame w.site r.cue k bg (ch u i) ℓ) =
        rj1 (still (coeff w.site r.cue k bg (ch u i) ℓ)) x) :=
  (h.access.and (h.smooth i k)).mono fun ⟨a, s⟩ ℓ _ hx =>
    (s ℓ).trace a.toClear (a.brim _ hx)

lemma mean (ok : OK w r n m bg u) (i : Bool) (hk : k < n) :
    Ev (MeanSeam w.site r.cue k bg (ch u i)) :=
  ((h.trace i k).and (ok.slow i k hk)).mono fun ⟨e, g⟩ ℓ x hx =>
    (e ℓ x hx).trans (g ℓ x hx)

lemma ok
    (a : ∀ i k, k < n → Ev (MeanSeam w.site r.cue k bg (ch u i)))
    (b : ∀ i k, k < m → Ev (FullSeam w.site r.cue k bg (ch u i)))
    (c : Sensor w r n (bg w.scale.a) (u w.scale.a)) : OK w r n m bg u where
  slow i k hk := ((h.trace i k).and (a i k hk)).mono fun ⟨e, g⟩ ℓ x hx =>
    (e ℓ x hx).symm.trans (g ℓ x hx)
  full := b
  sensor := c

lemma rate (ok : OK w r n n bg u) :
    Rate w r n (bg w.scale.a) (u w.scale.a) where
  sensor := ok.sensor
  full i x θ hx := by
    have he : Here w x := (h.access.and hx).mono fun ⟨a, hx⟩ => a.brim _ hx
    have e : Ev (∀ k, k < n → FullSeam w.site r.cue k bg (ch u i)) :=
      ev_lt fun _ => full ok i
    refine .trans (.of_ev_eq ?_) (h.rem i n x he θ).value
    filter_upwards [e, hx] with _ e hx
    rw [Pi.sub_apply, preview_zero e hx, sub_zero]
    rfl
  slow i x hx := by
    have he : Here w x := (h.access.and hx).mono fun ⟨a, hx⟩ => a.brim _ hx
    have e : Ev (∀ k, k < n → MeanSeam w.site r.cue k bg (ch u i)) :=
      ev_lt fun _ => h.mean ok i
    refine .trans (.of_ev_eq ?_) ((h.meanRem i n).xJet_bound h.toBooth he)
    filter_upwards [e, hx, he, (h.movie_cost i).still.cd h.toBooth] with _ e hx he s
    rw [map_sub, preview_trace e hx, sub_zero, xJet_eq ((s x he).differentiableAt (by decide))]
    rfl

end Spool

/-! ## Global prices -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (X4 → E)} {A : Hy ℝ}

/-- Charge a field globally, in the cylindrical gauges. -/
def Charge (w : Theater) (A : Hy ℝ) (f : Hy (X4 → E)) : Prop :=
  ∀ k : ℕ, f ≲g[w.scale.sub, cdGauge k] A

namespace Charge

lemma zero : Charge w v (0 : Hy (X4 → E)) :=
  fun _ => (Tiny.cdn _).zero

lemma congr (h : Charge w v f) (e : Ev (f = g)) : Charge w v g :=
  fun k => (h k).congr e

lemma add (h : Charge w v f) (t : Charge w v g) : Charge w v (f + g) :=
  fun k => (Tiny.cdn _).add (h k) (t k)

lemma sub (h : Charge w v f) (t : Charge w v g) : Charge w v (f - g) :=
  fun k => (Tiny.cdn _).sub (h k) (t k)

lemma mono (h : Charge w v f) (e : v ≲[w.scale.sub] A) : Charge w A f :=
  fun k => (h k).trans e

lemma smul {p : Hy ℝ} (h : Charge w v f) (hp : p ≲[w.scale.sub] A) :
    Charge w (A*v) (p • f) :=
  fun k => (Tiny.cdn _).smul hp (h k)

lemma smul_one {p : Hy ℝ} (h : Charge w v f) (hp : p ≲[w.scale.sub] 1) :
    Charge w v (p • f) := by
  simpa only [one_mul] using h.smul hp

lemma sum {ι : Type*} {s : Finset ι} {z : Hy (ι → X4 → E)}
    (h : ∀ i ∈ s, Charge w v (z i)) : Charge w v (∑ i ∈ s, z i) :=
  fun k => (Tiny.cdn _).sum (fun i hi => h i hi k)

lemma pmix {d : ℕ} {z : Hy (Fin (d+1) → X4 → E)}
    (h : ∀ i, Charge w v (z i)) : Charge w v (pmix z (Real.log w.scale.a)) := by
  unfold GlobalK.pmix
  refine sum fun i _ => (h i).smul_one ?_
  refine .trans (Budget.of_bound _ (abs_same _).2) ?_
  exact ((Flake.of_poly (y := (0 : Hy ℝ)) (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt))).sj
    (costLog w.scale) 0).val

lemma negl (h : CdNegl w.site.K f) (n : ℕ) : Charge w (w.scale.a ^ n) f := by
  have e : 1 ≲[w.scale.poly] w.scale.a ^ n := by
    simpa only [one_pow] using w.scale.a_poly.2.pow n
  exact fun k => (((h k).trans e).little_mono w.scale.sub_le).bound

lemma cj (h : Charge w v f) (s : Ev (IsCd ∞ f)) (hx : Ev (x ≠ 0)) :
    CJ w.scale.sub v f x :=
  (cj_iff hx).mpr ⟨(s.and hx).mono fun ⟨s, hx⟩ => s.contDiffAt hx,
    fun k => (h k).tiny_cnorm hx⟩

lemma of_cj (s : Ev (IsCd ∞ f)) (h : ∀ x : Hy X4, Ev (x ≠ 0) → CJ w.scale.sub v f x) :
    Charge w v f :=
  fun k => .tiny_of_cnorm (s.mono fun s => s.of_le (by exact_mod_cast le_top))
    fun x hx => ((cj_iff hx).mp (h x hx)).2 k

end Charge

end

/-! ## Actuator -/

open House.Brick

lemma Booth.playing (hw : Booth w) :
    Ev (w.box.Playing w.site.ticks) :=
  hw.access.mono fun a => a.playing

lemma Booth.act_cd (hw : Booth w) (f : Hy Cmd) :
    Ev (IsCd ∞ (w.box.act f)) :=
  hw.playing.mono fun p => p.smooth _

lemma Cost.foot {f : Hy Cmd} (h : Cost w v f) (hw : Booth w) :
    Ev (∀ b, ContinuousOn f (w.box.footprint b)) :=
  ((h.cd hw).and hw.access).mono fun ⟨s, a⟩ b _ hx =>
    (s _ (a.footprint b hx)).continuousAt.continuousWithinAt

lemma Cost.act [Sense] {f : Hy Cmd} (h : Cost w v f) (hw : Booth w) :
    Charge w v (w.box.act f) :=
  Sense.priceFoot hw.ticks hw.std hw.playing w.level_le_sub (h.foot hw)
    fun b _ hx => (h _ ((hw.access.and hx).mono fun ⟨a, hx⟩ => a.footprint b hx)).value

def noise (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) (i : Bool) :
    Hy Fabric :=
  ghost w.settle r.cue (bg w.scale.a) (u w.scale.a i)

def proxy (w : Theater) (r : Ask) (n : ℕ) (bg : Hist Film) (u : Hist (Duo Film)) (i : Bool) :
    Hy Fabric :=
  predict w.settle r.cue n bg (ch u i) w.scale.a

def Paid (w : Theater) (r : Ask) (n : ℕ) (bg : Hist Film) (u : Hist (Duo Film)) :
    Prop :=
  ∀ i, Charge w (w.scale.a ^ evenUp n) (proxy w r n bg u i)

/-! ## Sensor accounting -/

namespace Spool

variable (h : Spool w r bg u)
include h

variable [Bank.API]

lemma evenRem (i : Bool) (n : ℕ) :
    Cost w (w.scale.a ^ evenUp n)
      (still (movie w r bg u i) - meanPreview w.site r.cue n bg (ch u i) w.scale.a) :=
  (h.meanRem i (evenUp n)).congr h.toBooth ((h.steady i n).mono fun s _ hx =>
    congrArg (_ - ·) (meanPreview_even s _ hx))

variable [Sense]

lemma gap (i : Bool) (n : ℕ) :
    Charge w (w.scale.a ^ evenUp n) (proxy w r n bg u i - noise w r bg u i) := by
  refine ((h.evenRem i n).act h.toBooth).congr (.of_forall ?_)
  intro _
  rw [map_sub, proxy, predict, noise, ghost]
  exact (sub_sub_sub_cancel_left ..).symm

lemma paid_iff :
    Paid w r n bg u ↔ Sensor w r n (bg w.scale.a) (u w.scale.a) :=
  ⟨fun p i => ((p i).sub (h.gap i n)).congr (.of_forall (sub_sub_cancel ..)),
   fun s i => ((h.gap i n).add (s i)).congr (.of_forall (sub_add_cancel ..))⟩

lemma paid (ok : OK w r n m bg u) : Paid w r n bg u :=
  h.paid_iff.mpr ok.sensor

end Spool

/-! ## A right inverse for amplitude constraints -/

def correct (g : G) (ξ : X4) : Mat 10 4 :=
  (Reduced.leftInv (lorenz g ξ)ᵀ)ᵀ

lemma correct_mul {g : G} {ξ : X4} (hg : (mat g).det ≠ 0) (hξ : ξ ≠ 0) :
    lorenz g ξ * correct g ξ = 1 := by
  unfold correct
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
    congrArg Matrix.transpose (Reduced.leftInv_mul (lorenz_transpose_inj hg hξ))

lemma correct_hom (g : G) (t : ℝ) (ξ : X4) :
    correct g (t • ξ) = t⁻¹ • correct g ξ := by
  rw [correct, lorenz_smul, Matrix.transpose_smul, Reduced.leftInv_smul, Matrix.transpose_smul]
  rfl

lemma correct_cd {g : G} {ξ : X4} (hg : (mat g).det ≠ 0) (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry correct) (g, ξ) :=
  (Reduced.leftInv_cd ((lorenz_cd (x := (g, ξ)) contDiffAt_fst contDiffAt_snd hg).matrix_transpose)
    (lorenz_transpose_inj hg hξ)).matrix_transpose

def jig (s : Site) (y : X4) : Mat 10 4 :=
  correct (s.mint.g y) (base s y).2.2

lemma Booth.jig (hw : Booth w) (hx : Here w x)
    (hξ : 1 ≲[w.scale.sub] ‖(base w.site x).2.2‖) :
    CJ w.scale.sub 1 (jig w.site) x := by
  obtain ⟨d, n, hd⟩ := (hw.gentle hx).ref
  let ξ : Hy X4 := (base w.site x).2.2
  let t : Hy ℝ := ‖ξ‖⁻¹
  have nz : Ev (‖ξ‖ ≠ 0) := by ugrow [hξ]
  have ht : t ≲[w.scale.sub] 1 := by dsimp only [t]; ugrow [hξ]
  obtain ⟨v, hv, nv⟩ := NearStd.of_compact (x := t • ξ)
    (.const (Metric.sphere 0 1)) (by filter_upwards; intro; exact isCompact_sphere ..)
    (nz.mono fun hz => by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg ξ)), inv_mul_cancel₀ hz])
  have m : NearStd 1 d.1.1.1 (w.site.mint.g x) :=
    n.map (.const (fun d : Fiber.Base => d.1.1.1)) (by filter_upwards; intro; exact continuousAt_fst.fst.fst)
  have sj := sj_near (f := uncurry correct) (m.prod nv) (by
    filter_upwards [hd, hv] with _ hg hv
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    filter_upwards [((mat.continuous.comp continuous_fst).matrix_det.continuousAt.eventually_ne hg),
      continuousAt_snd.eventually_ne hn] with y hy h using correct_cd hy h)
  have tj : CJ w.scale.sub 1 (fun _ => t) x := .const ((Budget.of_bound _ (abs_same _).1).trans ht)
  have j : CJ w.scale.sub 1 (fun y => (w.site.mint.g y, t • (base w.site y).2.2)) x :=
    (hw.cj hx).fst.fst.fst.prodMk ((tj.smul (hw.cj hx).snd.snd).mono (by ugrow []))
  have k : CJ w.scale.sub 1 (fun y => correct (w.site.mint.g y) (t • (base w.site y).2.2)) x := by
    refine j.comp_left (g := uncurry correct) ?_
    simpa only [rad_smul_dir] using sj.mono_budget w.level_le_sub
  refine ((tj.smul k).mono (by ugrow [])).congr (nz.mono fun hn => .of_forall fun y => ?_)
  simp only [correct_hom, smul_inv_smul₀ (show t ≠ 0 from inv_ne_zero hn)]
  rfl

/-- Datum for amplitude correction: cancel the oscillatory part. -/
def dub (s : Site) (f : RollCmd) : WaveFn :=
  fun z => -(jig s z.1 *ᵥ circlePrim (fun t => f (z.1, t)) z.2)

section

variable {s : Site} {f : RollCmd} {y : X4} {d : ℕ}

lemma Quiet.dub (h : Quiet f y) (s : Site) :
    ∀ᶠ x in 𝓝 y, ∀ θ, dub s f (x, θ) = 0 :=
  h.mono fun x h θ => by
    have e : (fun t => f (x, t)) = (fun _ => f (x, 0)) := funext fun _ => h _ _
    simp only [Rim.dub, e, circlePrim_const, Matrix.mulVec_zero, neg_zero]

lemma dub_music (s : Site)
    (hf : Trig d (fun t => f (y, t)))
    (hp : ∀ t, f (y, t+π) = (-1:ℝ)^n • f (y, t)) :
    Musical d n (fun t => dub s f (y, t)) := by
  suffices h : Musical d n (circlePrim (fun t => f (y, t))) from
    (h.clm (jig s y).mulVecLin.toContinuousLinearMap).neg
  refine ⟨(hf.sub (.const _)).antideriv (periodic_circlePrim hf.periodic)
    (hasDerivAt_circlePrim hf.periodic hf.continuous),
    circleMean_circlePrim hf.periodic hf.continuous, fun t => ?_⟩
  rw [← circlePrim_smul]
  simp only [circlePrim, add_right_comm t π, hp]

lemma dub_accent
    (hf : Continuous (fun t => f (y, t)))
    (hp : Periodic (fun t => f (y, t)) (2*π))
    (hm : xMean f y = 0)
    (hd : (mat (s.mint.g y)).det ≠ 0)
    (hq : (base s y).2.2 ≠ 0 ∨ Quiet f y)
    {u : WaveFn} (hu : ∀ θ, u (y, θ) = dub s f (y, θ)) (θ : ℝ) :
    f (y, θ) + accent s u y θ = 0 := by
  have deriv : HasDerivAt (fun t => u (y, t)) (-(jig s y *ᵥ f (y, θ))) θ := by
    rw [xMean_eq hf, still] at hm
    have h := hasDerivAt_circlePrim hp hf θ
    rw [hm, sub_zero] at h
    rw [funext hu]
    exact ((jig s y).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h).neg
  rw [accent, deriv.deriv, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  rcases hq with h|h
  · change _ + -((lorenz _ (base s y).2.2 * correct _ _) *ᵥ _) = _
    rw [correct_mul hd h, Matrix.one_mulVec, add_neg_cancel]
  · rw [xMean_const (fun t => h.self_of_nhds t θ)] at hm
    rw [hm, Matrix.mulVec_zero, neg_zero, add_zero]

lemma Rhythm.dub {a : ℂ} {f : Duo RollCmd}
    (hr : Rhythm s a f)
    (hs : ∀ i, Smooth s (f i))
    (he : ∀ x ∈ s.exterior, base s (dy s.ticks x) = base s x) (θ : ℝ) :
    Twist s a s.exterior (fun i x => dub s (f i) (x, θ)) := by
  intro x hx i
  have j : jig s (dy s.ticks x) = jig s x := by
    unfold jig
    have e : s.mint.g (dy s.ticks x) = s.mint.g x := congrArg (fun d => d.1.1.1) (he x hx)
    rw [e, he x hx]
  simp only [Rim.dub, j, hr _ x hx, rotate]
  have hc (j : Bool) (r : ℝ) : Continuous (fun t => r • f j (x,t)) :=
    ((hs j).slice hx).continuous.const_smul r
  rw [circlePrim_sub (hc _ _) (hc _ _),
    circlePrim_smul, circlePrim_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    smul_neg, smul_neg, neg_sub']

end

/-! ## Amplitude solver -/

def casting (s : Site) (c : Cue) (n : ℕ) (bg : ℝ → Film) (u : ℝ → Duo Film) (ℓ : ℝ) :
    Duo WaveFn :=
  fun i => dub s (coeff s c n bg (ch u i) ℓ)

/-- Reciprocal gradient control where waves may live. -/
def Lit (w : Theater) : Prop :=
  ∀ x : Hy X4, Here w x → Ev (x ∈ w.site.beam 1) →
    1 ≲[w.scale.sub] ‖(base w.site x).2.2‖

lemma Lit.ne (h : Lit w) :
    Ev (∀ x ∈ w.site.exterior, x ∈ w.site.beam 1 → (base w.site x).2.2 ≠ 0) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun he => ?_
  have hn : Ev (‖(base w.site x).2.2‖ ≠ 0) := by ugrow [h x hx he]
  exact hn.mono norm_ne_zero_iff.mp

private lemma cj_dub {f : Hy RollCmd} (hw : Booth w) (hl : Lit w)
    (hx : Here w x) (θ : Hy ℝ)
    (hq : Ev (x ∉ w.site.beam 1 → Quiet f x))
    (hj : CJfast w.scale.sub v (fun z => circlePrim (fun t => f (z.1,t)) z.2) x θ) :
    CJfast w.scale.sub v (dub w.site f) x θ := by
  by_cases e : Ev (x ∈ w.site.beam 1)
  · exact (((hw.jig hx (hl _ hx e)).fast θ).bilinear mulVecB hj).neg.mono
      (.of_ev_eq (.of_forall (one_mul _)))
  · exact CJfast.change .zero ((hq.and (ev_not.mpr e)).mono fun ⟨h, e⟩ =>
      (continuousAt_fst.eventually ((h e).dub w.site)).mono fun _ h => h _)

namespace Spool
variable (h : Spool w r bg u) (hl : Lit w) [Bank.API]
include h hl

lemma cast_cj (hx : Here w x) (i : Bool) (n : ℕ) (ℓ : ℝ) (θ : Hy ℝ) :
    CJfast w.scale.sub 1 (casting w.site r.cue n bg u ℓ i) x θ :=
  cj_dub h.toBooth hl hx θ
    (((h.quiet_coeff one_pos n).and hx).mono fun ⟨q, hx⟩ e => q i _ hx e ℓ)
      (cj_prim (h.cj_coeff hx i n (.const ℓ)) θ)

lemma cast_decay (hx : Fade w x v) (i : Bool) (n : ℕ) (ℓ : ℝ) (θ : Hy ℝ) :
    CJfast w.scale.sub v (casting w.site r.cue n bg u ℓ i) x θ := by
  refine cj_dub h.toBooth hl hx.here θ
    (((h.quiet_coeff one_pos n).and hx.here).mono fun ⟨q, hx⟩ e => q i _ hx e ℓ) ?_
  refine CJfast.change (cj_prim (h.cj_osc hx i n (.const ℓ)) θ) ?_
  filter_upwards [h.nbhd hx.here, h.smooth i n] with _ e hs
  filter_upwards [continuousAt_fst.eventually e] with z hz
  rw [circlePrim_sub (((hs ℓ).slice hz).continuous) continuous_const, circlePrim_const,
      sub_zero]

lemma wave (hr : ¬r.pin) (n : ℕ) (ℓ : ℝ) :
    Wave w r n (casting w.site r.cue n bg u ℓ) where
  twist := by
    filter_upwards [h.rhythm_coeff n, eventually_all.mpr (fun i => h.smooth i n), h.echo]
      with _ r s e
    exact (r ℓ).dub (fun i => s i ℓ) (fun x hx => (e x hx).2)
  support := .of_forall fun _ _ hn => (hn (by rw [Cue.shape, ite_eq_right hr]; trivial)).elim
  jets i x θ hx := (h.cast_cj hl hx i n ℓ θ).mono h.unit.one_le
  lane d hd := by
    filter_upwards [h.quiet_coeff hd n] with _ q
    intro x hx e
    exact eventually_all.mpr fun i => (q i x hx e ℓ).dub _
  decay i c j y θ hy := by
    refine (h.cast_decay hl (fade c j y hy) i n ℓ θ).mono (.of_ev_eq ?_)
    exact (h.unit.one w (putAt c y)).mono fun e => by rw [e, one_mul]
  music := by
    obtain ⟨d, hd⟩ := h.sings n
    refine ⟨d, ?_⟩
    filter_upwards [hd, eventually_all.mpr (fun i => h.steady i n)] with _ t s
    exact fun x hx i => dub_music _ (t i x hx ℓ) ((s i).parity ℓ hx)

lemma ticketB (ok : OK w r (n+1) n bg u) (ℓ : ℝ)
    (f : Hy (Duo WaveFn))
    (e : Ev (∀ i y, y ∈ r.cue.brim → ∀ θ,
      f i (y, θ) = casting w.site r.cue n bg u ℓ i (y, θ))) :
    TicketB w r n bg u ℓ f := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [e, h.access, h.steady i n, h.mean ok i (Nat.lt_succ_self n),
      hl.ne, h.quiet_coeff one_pos n] with _ e a s m hn q
  intro y hy
  have hx := a.brim _ hy
  refine dub_accent (((s.smooth ℓ).slice hx).continuous) (s.periodic ℓ hx)
    (m.val hy ℓ) (a.det hx) ?_ (e i y hy)
  exact (em (y ∈ w.site.beam 1)).imp (hn y hx) fun e => q i y hx e ℓ

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim
