module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersPull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain.Plain

/-!
# Plain mismatch correction

For laser rebasing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK WJ EAlg
open Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped ContDiff Topology

sb_fix_matrix

local notation "X4" => V 4
local notation "Cd" => ContDiffAt ℝ ∞

local notation "Tensor" => Ten ℝ

/-!
## Comparing plain histories

Both histories (original, rebased) start at order two in their slow fields.
We work entirely on the original exterior, at the original scale, with
the new echo period. The raw stations and added terms differ negligibly,
so layers of the **difference** of residuals have negligible jets.
-/

section Compare

structure Context (a : Theater) (s : Hy Site) (ticks : Hy ℕ) : Prop where
  set : Ev (Backdrop a.site ∧ Echo ticks (fun x => x ∈ a.site.exterior))
  safe : Bank.Safe s.mint s.ticks
  echo : Ev (s.mint.Echo ticks)

structure Twin (w a : Theater) : Prop where
  geom : Ev (Backdrop a.site ∧ Echo a.site.ticks (fun x => x ∈ a.site.exterior))
  old : Bank.Safe a.site.mint a.site.ticks
  new : Bank.Safe w.site.mint w.site.ticks
  inherits : ∃ side, w.Inherits a side
  fade (c : Hy Bool) (y : Hy X4) (hy : Ev (rad (sp y) ≤ 0.139)) (n : ℕ) :
    SmoothJetAt a.scale.sub (a.scale.a ^ n) (w.site.mint.par c - a.site.mint.par c) y

variable {w a : Theater}

lemma Twin.ticks (t : Twin w a) : Ev (a.site.ticks ∣ w.site.ticks) :=
  t.inherits.choose_spec.ticks

lemma Twin.left (t : Twin w a) : Context a a.site w.site.ticks where
  set := (t.geom.and t.ticks).mono fun ⟨g, d⟩ => ⟨g.1, g.2.of_dvd d⟩
  safe := t.old
  echo := (t.old.echo.and t.ticks).mono fun ⟨e, d⟩ =>
    ⟨e.g_echo.of_dvd d, e.d_echo.of_dvd d⟩

lemma Twin.right (t : Twin w a) : Context a w.site w.site.ticks :=
  ⟨t.left.set, t.new, t.new.echo⟩

def mask : Film →ₗ[ℝ] Film where
  toFun f := Film.mk f.g 0 0 f.β f.j 0
  map_add' _ _ := by apply Film.ext <;> simp
  map_smul' _ _ := by apply Film.ext <;> simp

/-- Plain jet increment, as a deleted-equation argument. -/
def inc (c : Bool) (f : Film) (y : X4) : DelArgs :=
  ((0, Bank.dp c f.β (-f.j) y, j2 (f.g ∘ putAt c) y), 0, 0)

lemma inc_dargs (c : Bool) (f : Film) (y : X4) (θ : ℝ) :
    inc c f y = (mask f).dargs c (y, θ) := by
  simp only [Film.dargs, Bank.dargs, mask, LinearMap.coe_mk, AddHom.coe_mk, Film.p_mk, Film.v_mk]
  change _ = (_, jCov 0 _, jFast 0 _)
  rw [jCov_zero, jFast_zero]
  rfl

structure Stencil (S : Site) (ticks : ℕ) (u : ℝ → Film) : Prop where
  clean (x) (hx : x ∈ S.exterior) (b : ℝ) : (mask (u b)).Clean x 0
  echo (x) (hx : x ∈ S.exterior) (b : ℝ) :
    pixel (dy ticks x) 0 (mask (u b)) = pixel x 0 (mask (u b))
  even (x) (hx : x ∈ S.exterior) (b : ℝ) :
    pixel x 0 (mask (u (-b))) = pixel x 0 (mask (u b))

structure Prepared (a : Theater) (ticks : Hy ℕ) (wt : Hy ℝ) (n : ℕ) (u : Hist Film) : Prop where
  stencil : Ev (Stencil a.site ticks u)
  layers {c : Hy Bool} {y : Hy X4} (h : FramePt a c y) :
    Layers a.scale y wt n (fun b z => inc c (u b) z.1)

lemma Prepared.replace {ticks : Hy ℕ} {wt : Hy ℝ} {n : ℕ} {u v : Hist Film}
    (hu : Prepared a ticks wt n u) (he : Ev (∀ b, mask (u b) = mask (v b))) :
    Prepared a ticks wt n v where
  stencil := by
    filter_upwards [hu.stencil, he] with _ h e
    exact ⟨fun x hx b => e b ▸ h.clean x hx b,
      fun x hx b => e b ▸ h.echo x hx b, fun x hx b => by rw [← e, ← e]; exact h.even x hx b⟩
  layers h := by
    refine (hu.layers h).congr ?_
    exact he.mono fun e => .of_forall fun y θ b => by rw [inc_dargs _ _ _ θ, inc_dargs _ _ _ θ, e]

variable {s : Hy Site} {ticks : Hy ℕ} {wt : Hy ℝ} {m n : ℕ}
  {u v : Hist Film} {c : Hy Bool} {y : Hy X4}

lemma Prepared.mono (hu : Prepared a ticks wt m u) (hn : n ≤ m) :
    Prepared a ticks wt n u :=
  ⟨hu.stencil, fun h => (hu.layers h).mono hn⟩

section
variable [Bank.API]

lemma inc_zero (c : Bool) (y : X4) : inc c 0 y = 0 := by
  rw [inc_dargs _ _ _ 0, map_zero, Film.dargs_zero]

lemma inc_add {c : Bool} {y : X4} {f g : Film}
    (hf : (mask f).Clean (putAt c y) 0) (hg : (mask g).Clean (putAt c y) 0) :
    inc c (f+g) y = inc c f y + inc c g y := by
  simp only [fun f => inc_dargs c f y 0, map_add, Film.dargs_add (z := (y, 0)) hf hg]

lemma inc_smul {c : Bool} {y : X4} {f : Film}
    (hf : (mask f).Clean (putAt c y) 0) (b : ℝ) :
    inc c (b • f) y = b • inc c f y := by
  simp only [fun f => inc_dargs c f y 0, map_smul, Film.dargs_smul (z := (y, 0)) hf]

lemma Prepared.zero : Prepared a ticks wt n 0 where
  stencil := .of_forall ⟨fun x _ _ => by rw [Pi.zero_apply, map_zero]; exact .zero ..,
    fun _ _ _ => by simp, fun _ _ _ => rfl⟩
  layers _ := by simp only [Pi.zero_apply, inc_zero]; exact .zero

lemma Prepared.add (hu : Prepared a ticks wt n u) (hv : Prepared a ticks wt n v) :
    Prepared a ticks wt n (u+v) where
  stencil := by
    filter_upwards [hu.stencil, hv.stencil] with _ h g
    constructor <;> intro x hx b <;> simp only [Pi.add_apply, map_add]
    · exact (h.clean x hx b).add (g.clean x hx b)
    · rw [h.echo x hx, g.echo x hx]
    · rw [h.even x hx, g.even x hx]
  layers h := by
    refine ((hu.layers h).add (hv.layers h)).congr ?_
    filter_upwards [h.near, hu.stencil, hv.stencil] with _ nh f g
    exact nh.mono fun _ hx _ b => (inc_add (f.clean _ hx b) (g.clean _ hx b)).symm

end

private lemma echo_on_dvd {E : Type} {S : Set X4} {p q : ℕ}
    (hp : Echo p (fun x => x ∈ S)) {f : X4 → E}
    (hf : ∀ x ∈ S, f (dy p x) = f x)
    (d : p ∣ q) (x) (hx : x ∈ S) :
    f (dy q x) = f x := by
  classical
  have g : Echo p (fun x => if x ∈ S then some (f x) else none) := by
    intro x
    simp only [hp x]
    split
    · next h => rw [hf x h]
    · rfl
  simpa [hp.of_dvd d x, hx] using g.of_dvd d x

lemma pixel_mask {f g : Film} {x y : X4} {s t : ℝ}
    (e : pixel x s f = pixel y t g) (θ θ' : ℝ) :
    pixel x θ (mask f) = pixel y θ' (mask g) :=
  congrArg (fun p => ((p.1.1, 0, 0), p.2)) e

section
variable [Bank.API] [Bank.SafeAPI] [FieldAPI]

lemma Twin.of_shift (t : Twin w a) {v : Hist (Duo Film)}
    (hv : Shift a .run n v) (i : Bool) :
    Prepared a w.site.ticks 1 n (fun b => v b i) where
  stencil := by
    have hX := t.geom.mono fun h => h.1.ext
    filter_upwards [t.geom, t.ticks, hv.clean hX, hv.pattern hX, hv.pixel_half]
      with _ g d c p h
    constructor <;> intro x hx b
    · have s := c b i x hx 0
      exact ⟨s.g, contDiffAt_const, contDiffAt_const, s.β, s.j⟩
    · exact pixel_mask (echo_on_dvd g.2 (f := fun z => pixel z 0 (v b i)) (fun z hz =>
        ((p b 0).twist z hz i).trans (Spin.unit _ _)) d x hx) _ _
    · exact pixel_mask (h b x hx i 0).symm _ _
  layers h := by
    have f := (hv.chart_pulse h (.unit h.mem) i).layers
    rw [weight_run_unit] at f
    exact (f.clm (ContinuousLinearMap.fst ℝ _ _)).prodMk Layers.zero

lemma Twin.of_form (t : Twin w a) {Γ : Hy WaveFn}
    (hu : Form a .run Γ 0 (fun b _ => u b)) :
    Prepared a w.site.ticks 1 2 u := by
  refine (t.of_shift (hu.start Bool.false_ne_true) false).replace ?_
  filter_upwards with _ b
  simp only [kick, Pi.sub_apply, map_sub, map_smul]
  rw [show mask (Film.wave Γ) = 0 from rfl, smul_zero, sub_zero]

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (X4 → E)}

lemma fleck_sm (hf : Fleck w f) : Ev (∀ x ∈ Cyl.X, Cd f x) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => (hf.2 x hx 0).cd hx

lemma Twin.sj [FieldAPI] (t : Twin w a) (hf : Fleck w f)
    (h : FramePt a c y) (k : ℕ) :
    SmoothJetAt a.scale.sub (a.scale.a ^ k) (f ∘ putAt c) y := by
  have g := (cj_put h.radius').mp (hf.2 (putAt c y) (.of_forall (putAt_ne _ _)) k)
  rw [t.inherits.choose_spec.sub] at g
  exact g.mono ((a.scale.sub.of_bound t.inherits.choose_spec.a_comparable.1).pow k)

structure Speck (w : Theater) (v : Hy Film) : Prop where
  g : Fleck w v.g
  β : Fleck w v.β
  j : Fleck w v.j

lemma Speck.clean {v : Hy Film} (h : Speck w v) :
    Ev (∀ x ∈ Cyl.X, (mask v).Clean x 0) := by
  filter_upwards [fleck_sm h.g, fleck_sm h.β, fleck_sm h.j] with _ g β j x hx
  exact ⟨g x hx, contDiffAt_const, contDiffAt_const, β x hx, j x hx⟩

variable [Bank.API] [Bank.SafeAPI] [FieldAPI]

lemma Twin.monomial (t : Twin w a) {v : Hy Film} {d : ℕ} {p : ℝ → ℝ}
    (h : Speck w v) (he : Even n) (hp : P1 d p) (k : ℕ) :
    Prepared a w.site.ticks (a.scale.a ^ k) n
      (fun b => b^n • p (Real.log b) • v) where
  stencil := by
    filter_upwards [t.geom, h.clean, h.g.1, h.β.1, h.j.1] with _ a s g β j
    constructor
    · intro x hx b
      rw [map_smul, map_smul]
      exact ((s x (a.1.ext hx)).smul _).smul _
    · intro x _ b
      have e : pixel (dy w.site.ticks x) 0 (mask v) = pixel x 0 (mask v) :=
        Prod.ext (Prod.ext (g.1 x) rfl) (Prod.ext (β.1 x) (j.1 x))
      simp only [map_smul, e]
    · intro x _ b
      rw [he.neg_pow, Real.log_neg_eq_log]
  layers {c y} z := by
    have si : SmoothJetAt a.scale.sub (a.scale.a ^ k) (inc c v) y :=
      .prodMk (.prodMk .zero (.prodMk (Bank.dp_jets a.level_le_sub z.radius
        (t.sj h.β z k) (τ := -v.j) (t.sj h.j z k).neg) (sj_j2 (t.sj h.g z k)))) .zero
    refine (Layers.monomial_static hp si).congr ?_
    filter_upwards [h.clean] with _ s
    filter_upwards with y θ b
    rw [← mul_smul, ← mul_smul]
    exact (inc_smul (s _ (putAt_ne _ _)) _).symm

lemma Twin.tail (t : Twin w a) (k : ℕ)
    (L : (X4 → E) →ₗ[ℝ] Film) (hL : ∀ f : Hy (X4 → E), Fleck w f → Speck w (L f))
    {p : Hist (X4 → E)} (h : Tail w n (@p)) :
    Prepared a w.site.ticks (a.scale.a ^ k) n (fun b => L (p b)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact .zero
  | mon hm he hp hf =>
    simp only [map_smul]
    exact (t.monomial (hL _ hf) he hp k).mono hm
  | add _ _ x y =>
    simp only [Pi.add_apply, map_add]
    exact x.add y
  | congr _ e h =>
    exact h.replace (e.mono fun e b => by rw [e])

end

def slowFilm : Fabric × Cmd × Fabric →ₗ[ℝ] Film where
  toFun p := Film.mk p.1 0 0 p.2.1 p.2.2 0
  map_add' _ _ := by apply Film.ext <;> simp
  map_smul' _ _ := by apply Film.ext <;> simp

lemma Twin.of_tail [Bank.API] [Bank.SafeAPI] [FieldAPI] (t : Twin w a)
    (hg : Tail w n (fun b => (u b).g)) (hβ : Tail w n (fun b => (u b).β))
    (hj : Tail w n (fun b => (u b).j)) (k : ℕ) :
    Prepared a w.site.ticks (a.scale.a ^ k) n u := by
  have p := t.tail k (slowFilm.comp (LinearMap.id.prod 0))
    (fun _ hf => ⟨hf, .zero, .zero⟩) hg
  have q := t.tail k (slowFilm.comp (LinearMap.prod 0 (LinearMap.id.prod 0)))
    (fun _ hf => ⟨.zero, hf, .zero⟩) hβ
  have r := t.tail k (slowFilm.comp (LinearMap.prod 0 (LinearMap.prod 0 LinearMap.id)))
    (fun _ hf => ⟨.zero, .zero, hf⟩) hj
  refine ((p.add q).add r).replace ?_
  filter_upwards with _ b
  change mask (slowFilm ((u b).g, 0, 0) + slowFilm (0, (u b).β, 0) +
    slowFilm (0, 0, (u b).j)) = _
  simp only [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- Working pair: u original, v new. -/
structure Pair (w a : Theater) (u v : Hist Film) : Prop extends Twin w a where
  orig : Prepared a w.site.ticks 1 2 u
  delta (k : ℕ) : Prepared a w.site.ticks (a.scale.a ^ k) 2 (v-u)

lemma Twin.pair [Bank.API] [Bank.SafeAPI] [FieldAPI] (t : Twin w a) {Γ : Hy WaveFn}
    (hu : Form a .run Γ 0 (fun b _ => u b)) (hd : Diff w v u) :
    Pair w a u v := by
  refine ⟨t, t.of_form hu, t.of_tail ?_ ?_ ?_⟩
  · simpa only [Pi.sub_apply, map_sub] using hd.g
  · simpa only [Pi.sub_apply, map_sub] using hd.β
  · simpa only [Pi.sub_apply, map_sub] using hd.j

lemma Pair.curr [Bank.API] (p : Pair w a u v) : Prepared a w.site.ticks 1 2 v := by
  have d := p.delta 0
  simp only [pow_zero] at d
  simpa only [sub_add_cancel] using d.add p.orig

/-! ### Layers of residuals -/

def origin (s : Site) (c : Bool) (y : X4) : DelArgs :=
  ((0, s.mint.par c y, 0), 0, 0)

def RF (s : Site) (c : Bool) (f : Film) (y : X4) : Tensor :=
  Bank.qform.Del (origin s c y + inc c f y)

lemma rf_eq (s : Site) (f : Film) (c y) :
    RF s c f y = Bank.form.resid (s.mint.param c f.β (-f.j) y, j2 (f.g ∘ putAt c) y) := by
  simp only [RF, origin, inc, Prod.mk_add_mk, zero_add, QForm.Del_no_amp]
  rfl

lemma R_eq (s : Site) (f : Film) (x : X4) :
    R s f x = RF s (chart x) f (getAt (chart x) x) := by
  exact (rf_eq ..).symm

namespace Context

variable (e : Context a s ticks) (h : FramePt a c y)
include e h

lemma origin_cost : SmoothJetAt a.scale.sub 1 (origin s c) y :=
  .prodMk (.prodMk .zero (.prodMk ((e.safe.chamber c h.radius).par.mono_budget
    a.level_le_sub) .zero)) .zero

lemma stem (hu : Prepared a ticks 1 2 u) :
    Stem a.scale y (origin s c) (fun b z => origin s c z.1 + inc c (u b) z.1) where
  static := e.origin_cost h
  residual := by
    simp only [add_sub_cancel_left]
    exact (hu.layers h).mono (by decide)

lemma halo : LayerHalo a.scale (origin s c y) 1 Bank.qform.Del :=
  fun _ hz => ((e.safe.chamber c h.radius).halo a.level_le_sub
    (ξ := 0) (by simp only [norm_zero]; exact .zero)
    (fun b => a.scale.a_sub (b.trans hz))).1

lemma rf (hu : Prepared a ticks 1 2 u) :
    Layers a.scale y 1 0 (fun b z => RF s c (u b) z.1) :=
  (e.stem h hu).post (e.halo h)

end Context

lemma Twin.origin_gap (t : Twin w a) (h : FramePt a c y) (k : ℕ) :
    SmoothJetAt a.scale.sub (a.scale.a ^ k)
      (fun y => origin w.site c y - origin a.site c y) y := by
  simp only [origin, Prod.mk_sub_mk, sub_self]
  exact .prodMk (.prodMk .zero (.prodMk (t.fade c y h.radius k) .zero)) .zero

variable [Bank.API]

lemma Pair.rf_gap (p : Pair w a u v) (h : FramePt a c y) (k : ℕ) :
    Layers a.scale y (a.scale.a ^ k) 0
      (fun b z => RF w.site c (v b) z.1 - RF a.site c (u b) z.1) := by
  refine (p.right.stem h p.curr).comp_sub (p.left.stem h p.orig) ?_ (p.right.halo h) ?_
  · refine (Budget.Bound.of_ev_eq (.of_forall (norm_sub_rev ..))).trans ?_
    simpa only [pow_one] using (p.origin_gap h 1).val
  · have d := p.delta k
    refine ((Layers.static (p.origin_gap h k)).add ((d.layers h).mono (Nat.zero_le _))).congr ?_
    filter_upwards [h.near, d.stencil, p.orig.stencil] with _ nh d f
    filter_upwards [nh] with y hy θ b
    have e := inc_add (d.clean _ hy b) (f.clean _ hy b)
    simp only [Pi.sub_apply, sub_add_cancel] at e ⊢
    rw [e, ← add_assoc, add_sub_add_right_eq_sub, add_sub_right_comm]

/-! ### Ordinary match and trace comparison -/

structure Ink (S s : Site) (ticks : ℕ) (n : ℕ) (u : ℝ → Film) : Prop
    extends Backdrop S, Stencil S ticks u where
  domain : s.mint.Domain
  dy_set : Echo ticks (fun x => x ∈ S.exterior)
  dy_mint : s.mint.Echo ticks
  low {c : Bool} {y : X4} (hy : Look S c y) : Weak n (fun b => inc c (u b) y)

omit [Bank.API] in
lemma Context.frame (e : Context a s ticks) (hy : Ev (Look a.site c y)) :
    FramePt a c y :=
  ⟨e.set.mono (·.1.op), e.set.mono (·.1.ext), hy.mono (·.radius.le), hy.mono (·.mem)⟩

omit [Bank.API] in
lemma Context.ink (e : Context a s ticks) (hu : Prepared a ticks wt n u) :
    Ev (Ink a.site s ticks n u) := by
  have h : Ev (∀ c y, Look a.site c y → Weak n (fun b => inc c (u b) y)) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
      (hu.layers (e.frame hy)).weak.mono fun h => h.self_of_nhds 0
  filter_upwards [e.set, hu.stencil, e.safe.domain, e.echo, h] with _ g u d e l
  exact ⟨g.1, u, d, g.2, e, l _ _⟩

def input (s : Site) (c : Bool) (y : X4) (f : Film) : DelArgs :=
  origin s c y + inc c f y

namespace Ink

variable {S s : Site} {ticks : ℕ} {u v : ℝ → Film}
  {c : Bool} {y : X4}

variable (hu : Ink S s ticks 2 u) (hy : Look S c y)
include hu hy

omit [Bank.API] in
lemma here : s.mint.Here c y := ⟨hu.domain, hy.radius.le⟩

omit [Bank.API] in
lemma weak : Weak 1 (fun b => input s c y (u b) - origin s c y) := by
  simp only [input, add_sub_cancel_left]
  exact (hu.low hy).mono (by decide)

lemma smooth : Cd Bank.qform.Del (origin s c y) :=
  Bank.qform.cd_Del_no_amp _ _ _ (hu.here hy).laws.sound.smooth

lemma rf_low : Weak 2 (fun b => RF s c (u b) y) := by
  have h : Weak 2 (fun b => input s c y (u b) - origin s c y) := by
    simp only [input, add_sub_cancel_left]; exact hu.low hy
  have z : Bank.qform.Del (origin s c y) = 0 :=
    (Bank.qform.Del_no_amp ..).trans (hu.here hy).laws.raw_resid
  simpa only [z, sub_zero] using!
    h.comp_sub (hu.smooth hy) (hu.weak hy) (by simp only [sub_self]; exact Weak.zero)

lemma sound : ∀ᶠ b in 𝓝[≠] (0:ℝ), Bank.Sound (s.mint.par c y) ((u b).g (putAt c y)) :=
  have t : Tendsto (fun b => (u b).g (putAt c y)) (𝓝[≠] 0) (𝓝 0) :=
    ((hu.low hy).mono (by decide : 1 ≤ 2)).tendsto.fst_nhds.snd_nhds.snd_nhds.fst_nhds.fst_nhds
  (tendsto_const_nhds.prodMk_nhds t).eventually
    (Bank.isOpen_sound.eventually_mem (hu.here hy).laws.sound)

open Matrix in
lemma merge : ∀ᶠ b in 𝓝[≠] (0:ℝ), R s (u b) (putAt c y) = RF s c (u b) y := by
  have ⟨hy', e⟩ := hu.center hy.mem
  filter_upwards [hu.sound hy, hu.sound hy'] with b h h'
  rw [R_eq, rf_eq, rf_eq]
  have i := hu.clean _ hy.mem b
  have j := hu.clean _ hy'.mem b
  have a := (hu.here hy).laws.resid (u := (u b).g) (β := (u b).β) i.g i.β (-(u b).j) h
  have d := (hu.here hy').laws.resid (u := (u b).g) (β := (u b).β) j.g j.β (-(u b).j) h'
  rw [e] at d
  exact mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr ((hu.here hy).laws.back_det (u := (u b).g) h).isUnit)
    (d.trans a.symm)

lemma echoes (b : ℝ) :
    RF s c (u b) (y + tx (shift ticks) 0) = RF s c (u b) y := by
  unfold RF origin
  rw [hu.dy_mint.echoes.par, inc_dargs _ _ _ (0+0), inc_dargs _ _ _ 0]
  rw [Film.dargs_translate ((hu.op.eventually_mem hy.mem).mono fun x hx θ =>
    show pixel (dy ticks x) (θ+0) (mask (u b)) = pixel x θ (mask (u b)) from
      hu.echo x hx b)]

lemma parity (b : ℝ) : RF s c (u (-b)) y = RF s c (u b) y := by
  rw [RF, RF, inc_dargs _ _ _ (0+0), inc_dargs _ _ _ 0]
  rw [Film.dargs_angle ((hu.op.eventually_mem hy.mem).mono fun x hx θ =>
    show pixel x (θ+0) (mask (u (-b))) = pixel x θ (mask (u b)) from hu.even x hx b)]

omit hy
variable {x : X4} (hx : x ∈ S.exterior)
include hx

lemma r_low : Weak 2 (fun b => R s (u b) x) := by
  simp only [R_eq]
  exact hu.rf_low (hu.center hx).1

lemma r_sound : ∀ᶠ b in 𝓝[≠] (0:ℝ), Bank.Sound (project s.mint.par x) ((u b).g x) := by
  have ⟨hy, e⟩ := hu.center hx
  simpa only [e] using! hu.sound hy

lemma r_echo : ∀ᶠ b in 𝓝[≠] (0:ℝ), R s (u b) (dy ticks x) = R s (u b) x := by
  obtain ⟨c, y, h, rfl⟩ : ∃ c y, Look S c y ∧ putAt c y = x := ⟨_, _, hu.center hx⟩
  have h' : Look S c (y + tx (shift ticks) 0) :=
    ⟨by simpa only [sp_add, sp_tx, add_zero] using h.radius, by rw [putAt_dy]; exact (hu.dy_set _).mpr hx⟩
  filter_upwards [hu.merge h, hu.merge h'] with b g g'
  rw [← putAt_dy, g, g', hu.echoes h]

lemma r_even (b : ℝ) : R s (u (-b)) x = R s (u b) x := by
  rw [R_eq, R_eq, hu.parity (hu.center hx).1]

omit hx
include hy

lemma deriv {f : Film} (hf : (mask f).Clean (putAt c y) 0) :
    fderiv ℝ Bank.qform.Del (origin s c y) (inc c f y) =
      s.mint.baseLin f.g f.β (-f.j) (putAt c y) :=
  (Bank.qform.dDel_no_amp _ _ _ _ _ _ (hu.here hy).laws.sound.smooth).trans
    ((hu.here hy).laws.baseLin hf.g hf.β _)

omit hy
include hx

lemma perturb (hn : 2 ≤ n) (hv : Ink S s ticks n v) :
    Weak n (fun b => R s (u b + v b) x - R s (u b) x) ∧
    Weak (n+1) (fun b => R s (u b + v b) x - R s (u b) x -
      s.mint.baseLin (v b).g (v b).β (-(v b).j) x) := by
  have ⟨hy, e⟩ := hu.center hx
  let c := chart x
  let y := getAt c x
  have a b : input s c y (u b + v b) - input s c y (u b) = inc c (v b) y := by
    rw [input, input, inc_add (hu.clean _ hy.mem b) (hv.clean _ hy.mem b)]
    abel
  have h : Weak n (fun b => input s c y (u b + v b) - input s c y (u b)) := by
    simp only [a]; exact hv.low hy
  have hu' : Weak 1 (fun b => input s c y (u b + v b) - origin s c y) := by
    simpa only [sub_add_sub_cancel, y, c] using (h.mono (by omega)).add (hu.weak hy)
  simp only [R_eq]
  refine ⟨h.comp_sub (hu.smooth hy) hu' (hu.weak hy),
    (h.comp_sub_remainder (hu.smooth hy) hu' (hu.weak hy)).congr' fun b => ?_⟩
  rw [a, hu.deriv hy (hv.clean _ hy.mem b), e]
  rfl

end Ink

namespace Pair

variable (p : Pair w a u v)
include p

omit [Bank.API] in
lemma orig_ink : Ev (Ink a.site a.site w.site.ticks 2 u) := p.left.ink p.orig

lemma curr_ink : Ev (Ink a.site w.site w.site.ticks 2 v) := p.right.ink p.curr

lemma lift (n : ℕ) :
    Ev (∀ z ∈ a.site.exterior,
      ((∀ k < n, cf k (fun b => R w.site (v b) z) = 0) →
        Weak n (fun b => R w.site (v b) z)) ∧
      (∀ b, Cd (v b).g z) ∧
      ∀ᶠ b in 𝓝[≠] (0:ℝ), Bank.Sound (project w.site.mint.par z) ((v b).g z)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have h := p.right.frame ((p.curr_ink.and hz).mono fun ⟨g, hz⟩ => (g.center hz).1)
  filter_upwards [hz, p.curr_ink, (p.right.rf h p.curr).trace_at n] with _ hz g l
  refine ⟨?_, fun b => (g.clean _ hz b).g, g.r_sound hz⟩
  simp only [R_eq]
  exact fun he => (l.self_of_nhds 0 he).weak

lemma start : Sync w a 2 v u :=
  (p.curr_ink.and p.orig_ink).mono fun ⟨g, h⟩ _ hx => (g.r_low hx).sub (h.r_low hx)

lemma changeBoth [Bank.SafeAPI] [FieldAPI] (hn : 2 ≤ n) (hs : Sync w a n v u) {δ : Hist Film}
    (hd : Shift a .run n (fun b _ => δ b)) :
    Sync w a n (v+δ) (u+δ) := by
  have d := p.of_shift hd false
  filter_upwards [hs, p.curr_ink, p.orig_ink, p.right.ink d, p.left.ink d]
    with _ s g h gd hd x hx
  simpa only [Pi.add_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] using
    ((g.perturb hx hn gd).1.add (s x hx)).sub (h.perturb hx hn hd).1

end Pair
end Compare

/-!
## Canceling the plain mismatch

At increment order n (the required accuracy to start), make in sequence:

* the given command correction;
* a slow metric correction killing mismatch on U;
* a tape correction killing mismatch on the original exterior.

At each step use `Pair` anew. The mismatch is always quiet in a guard,
so extends by zero on the entire cylinder, with negligible jets.
-/

section Cancel

structure Pass (w a : Theater) (G U B : Hy (Set X4)) (u v : Hist Film) (n : ℕ)
    : Prop extends Pair w a u v, Map w a G U B where
  same : Same G v u
  order : 2 ≤ n
  sync : Sync w a n v u

structure Step (w : Theater) (G : Hy (Set X4)) (n : ℕ)
    (g : Hy (ℝ → Fabric)) (β : Hy (ℝ → Cmd)) (j : Hy (ℝ → Fabric)) : Prop where
  dataG : Dot w n g
  dataB : Dot w n β
  dataJ : Dot w n j
  quietG : Quiet G g
  quietB : Quiet G β
  quietJ : Quiet G j

/-! ### Clipped mismatch coefficient (with sign reversed for corrections) -/

def miss (S s : Site) (u v : ℝ → Film) (x : X4) (b : ℝ) : Tensor :=
  R S (u b) x - R s (v b) x

open Classical in
def stamp (S s : Site) (u v : ℝ → Film) (n : ℕ) (ℓ : ℝ) (x : X4) : Tensor :=
  if x ∈ S.exterior then cf n (miss S s u v x) ℓ else 0

variable {n : ℕ}

section
variable [Bank.API] {S s : Site} {u v : ℝ → Film} {x : X4}

variable {ticks : ℕ}
  (hu : Ink S S ticks 2 u) (hv : Ink S s ticks 2 v)
include hu hv

lemma stamp_echo (ℓ : ℝ) : Echo ticks (stamp S s u v n ℓ) := by
  intro x
  unfold stamp
  have e : dy ticks x ∈ S.exterior ↔ x ∈ S.exterior := eq_iff_iff.mp (hu.dy_set x)
  by_cases hx : x ∈ S.exterior
  · rw [ite_eq_left (e.mpr hx), ite_eq_left hx]
    refine congrFun (cf_congr n ?_) ℓ
    filter_upwards [hu.r_echo hx, hv.r_echo hx] with b h g
    exact congrArg₂ (· - ·) h g
  · rw [ite_eq_right (mt e.mp hx), ite_eq_right hx]

omit hu hv [Bank.API] in
lemma stamp_zero (hd : Backdrop S) (ℓ : ℝ) :
    stamp S s u v n ℓ 0 = 0 :=
  ite_eq_right (fun hx => hd.ext hx rfl)

lemma stamp_odd (ho : Odd n) : stamp S s u v n = 0 := by
  funext ℓ x
  rw [stamp]
  split
  · next hx =>
      have h : (fun b => miss S s u v x (-b)) = miss S s u v x :=
        funext (fun b => congrArg₂ (· - ·) (hu.r_even hx b) (hv.r_even hx b))
      have e := congrFun (cf_comp_neg n (miss S s u v x)) ℓ
      rw [h] at e
      exact Shot.odd_zero ho e
  · rfl

lemma stamp_merge {c : Bool} {y} (hy : Look S c y) (ℓ : ℝ) :
    stamp S s u v n ℓ (putAt c y) =
      cf n (fun b => RF S c (u b) y - RF s c (v b) y) ℓ := by
  rw [stamp, ite_eq_left hy.mem]
  refine congrFun (cf_congr n ?_) ℓ
  filter_upwards [hu.merge hy, hv.merge hy] with b h g
  exact congrArg₂ (· - ·) h g

omit hu hv in
lemma stamp_same (hd : Backdrop S)
    (hg : s.mint.g =ᶠ[𝓝 x] S.mint.g)
    (ht : s.mint.d =ᶠ[𝓝 x] S.mint.d)
    (he : ∀ᶠ z in 𝓝 x, ∀ b,
      (v b).g z = (u b).g z ∧ (v b).β z = (u b).β z ∧ (v b).j z = (u b).j z)
    (ℓ : ℝ) :
    stamp S s u v n ℓ x = 0 := by
  by_cases hx : x ∈ S.exterior; swap
  · exact ite_eq_right hx
  have e := (hd.center hx).2
  rw [stamp, ite_eq_left hx]
  have h : miss S s u v x = fun _ => 0 := by
    funext b
    rw [miss, R_eq, R_eq, RF, RF, origin, origin,
      Bank.par_local (m := s.mint) (n := S.mint) (e.symm ▸ hg) (e.symm ▸ ht)]
    rw [inc_dargs _ _ _ 0, inc_dargs _ _ _ (0+0)]
    rw [Film.dargs_angle (A := mask (v b)) (B := mask (u b)), sub_self]
    rw [e]
    exact he.mono fun _ h _ =>
      Prod.ext (Prod.ext (h b).1 rfl) (Prod.ext (h b).2.1 (h b).2.2)
  rw [h, cf_zero]

end

variable {w a : Theater} {G U B : Hy (Set X4)} {u v : Hist Film}
  {c : Hy Bool} {y x : Hy X4}

namespace Pass
variable [Bank.API] (p : Pass w a G U B u v n)
include p
local notation "err" => stamp a.site w.site u v n

lemma quiet : Quiet G err := by
  filter_upwards [p.geom, p.cover, p.same] with _ d cv h x hx
  have g := cv.1.eventually_mem hx
  exact stamp_same d.1 (g.mono fun _ hz => cv.2.2.1 hz) (g.mono fun _ hz => cv.2.2.2 hz)
    (g.mono fun x => h x)

lemma gap (h : FramePt a c y) (k : ℕ) :
    Layers a.scale y (a.scale.a ^ k) 0
      (fun b z => RF a.site c (u b) z.1 - RF w.site c (v b) z.1) := by
  simpa only [neg_sub] using (p.rf_gap h k).neg

lemma flake (hy : Ev (Look a.site c y)) (k : ℕ) :
    Flake a.scale y (a.scale.a ^ k) (fun ℓ z => err ℓ (putAt c z.1)) := by
  refine ((p.gap (p.left.frame hy) k).flake n).congr ?_
  filter_upwards [p.orig_ink, p.curr_ink, hy] with _ f g hy
  filter_upwards [hy.near f.op] with y hy θ ℓ
  exact (stamp_merge f g hy ℓ).symm

lemma poly : ∃ k, Ev (P1 k err) := by
  have h : ∃ k, Ev (∀ x, P1 k (fun ℓ => err ℓ x)) := by
    refine uniformize (fun k x => P1 k (fun ℓ => err ℓ x))
      (.of_forall fun _ _ _ h g => g.mono h) fun x => ?_
    by_cases hx : Ev (x ∈ a.site.exterior)
    · have f := (p.geom.and hx).mono fun ⟨h, hx⟩ => h.1.center hx
      obtain ⟨k, h⟩ := (p.flake (f.mono (·.1)) 0).poly
      use k
      filter_upwards [f, h] with _ f h
      simpa only [f.2] using h.self_of_nhds 0
    · exact ⟨0, (ev_not.mpr hx).mono fun hx => P1.zero.congr fun ℓ => (ite_eq_right hx).symm⟩
  exact h.imp fun _ h => h.mono fun h => P1.pi h

lemma cost [FieldAPI] (ℓ : ℝ) (hx : Ev (x ∈ Cyl.X)) (k : ℕ) :
    CJ w.scale.sub (w.scale.a ^ k) (err ℓ) x := by
  by_cases he : Ev (x ∈ a.site.exterior)
  · have f := (p.geom.and he).mono fun ⟨h, he⟩ => h.1.center he
    have h := f.mono (·.1)
    have g := slice_sj ((p.flake h k).sj (.const ℓ) 0)
    have r := (cj_put (f := err ℓ) (c := chart x) (p.left.frame h).radius').mpr g
    have i := p.inherits.choose_spec
    rw [← i.sub] at r
    exact (cj_relabel (f.mono (·.2)) (.of_forall rfl) r).mono
      ((w.scale.sub.of_bound i.a_comparable.2).pow k)
  · refine CJ.change (f := fun _ => 0) (.zero) ?_
    filter_upwards [hx, ev_not.mpr he, p.cover, p.quiet] with _ hx he cv q
    have hx := (cv.2.1 hx).resolve_left he
    exact (cv.1.eventually_mem hx).mono fun _ hy => q _ hy ℓ

lemma dot [FieldAPI] : Dot w n err where
  poly := p.poly
  fleck ℓ := ⟨(p.orig_ink.and p.curr_ink).mono fun ⟨f, g⟩ =>
    ⟨stamp_echo f g ℓ, stamp_zero f.toBackdrop ℓ⟩, fun _ => p.cost ℓ⟩
  odd ho := (p.orig_ink.and p.curr_ink).mono fun ⟨f, g⟩ => stamp_odd f g ho

lemma trace : Ev (∀ x ∈ a.site.exterior,
    Trace n (miss a.site w.site u v x) (fun ℓ => err ℓ x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have f := (p.geom.and hx).mono fun ⟨h, hx⟩ => h.1.center hx
  filter_upwards [hx, p.sync, (p.gap (p.left.frame (f.mono (·.1))) 0).trace_at n]
    with _ hx s t
  have h : Weak n (miss a.site w.site u v x) := (s _ hx).neg.congr' fun _ => neg_sub ..
  simp only [stamp, ite_eq_left hx]
  unfold miss at h ⊢
  simp only [R_eq] at h ⊢
  exact t.self_of_nhds 0 (fun i hi => cf_weak (h.mono hi))

end Pass

variable {g : Hy (ℝ → Fabric)} {β : Hy (ℝ → Cmd)} {j : Hy (ℝ → Fabric)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Dot.zero : Dot w n (fun _ _ => (0:E)) where
  poly := ⟨0, .of_forall P1.zero⟩
  fleck _ := .zero
  odd _ := .of_forall rfl

omit [NormedSpace ℝ E] in
lemma Quiet.zero : Quiet G (fun _ _ => (0:E)) := .of_forall fun _ _ _ => rfl

end

namespace Pass

variable [Bank.API] [Bank.SafeAPI] [FieldAPI]
variable (p : Pass w a G U B u v n) (st : Step w G n g β j)
include p st

lemma step_delta (k : ℕ) :
    Prepared a w.site.ticks (a.scale.a ^ k) n (row n g β j) := by
  apply p.of_tail
  · simpa only [row, map_smul, Film.g_mk] using st.dataG.tail
  · simpa only [row, map_smul, Film.β_mk] using st.dataB.tail
  · simpa only [row, map_smul, Film.j_mk] using st.dataJ.tail

lemma step : Pass w a G U B u (v + row n g β j) n where
  toTwin := p.toTwin
  orig := p.orig
  delta k := by
    refine ((p.delta k).add ((p.step_delta st k).mono p.order)).replace ?_
    filter_upwards with _ b
    rw [add_sub_right_comm]
  toMap := p.toMap
  same := by
    filter_upwards [p.same, st.quietG, st.quietB, st.quietJ] with _ s g b j x hx k
    simpa only [row, Pi.add_apply, map_add, map_smul, Film.g_mk, Film.β_mk, Film.j_mk,
      Pi.smul_apply, g x hx, b x hx, j x hx, smul_zero, add_zero] using s x hx k
  order := p.order
  sync := by
    filter_upwards [p.sync, p.curr_ink, p.right.ink (p.step_delta st 0)]
      with _ s f d x hx
    simpa only [Pi.add_apply, sub_add_sub_cancel] using (f.perturb hx p.order d).1.add (s x hx)

/-- If the linearization kills the flagged mismatch on a set, this step
synchronizes one order further there. Assume the identity right on power-log
samples (no need to prove polynomial structure through the linearization). -/
lemma erase (D : Hy (Set X4))
    (h : Ev (∀ x ∈ a.site.exterior, x ∈ D → ∀ b,
      w.site.mint.baseLin (b^n • g (Real.log b)) (b^n • β (Real.log b))
        (-(b^n • j (Real.log b))) x =
        b^n • stamp a.site w.site u v n (Real.log b) x)) :
    Ev (∀ x ∈ a.site.exterior, x ∈ D →
      Weak (n+1) (miss a.site w.site u (v + row n g β j) x)) := by
  filter_upwards [p.trace, p.curr_ink, p.right.ink (p.step_delta st 0), h]
    with _ t f d h x hx he
  refine ((t x hx).err.sub (f.perturb hx p.order d).2).congr' fun b => ?_
  simp only [Pi.add_apply, miss, row, map_smul, Film.g_mk, Film.β_mk, Film.j_mk,
    h x hx he, sub_sub_sub_cancel_right]

end Pass

private lemma fleck_sum {f : Hy (ℕ → Fabric)} (h : ∀ i : ℕ, Fleck w (f i))
    (r : ℕ → ℝ) (s : Finset ℕ) :
    Fleck w (∑ i ∈ s, r i • f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Fleck.zero
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).smul (.const (r i))).add ih

variable [Bank.API]

lemma Ink.linear {S s : Site} {ticks : ℕ} {v : ℝ → Film} {x : X4}
    (h : Ink S s ticks 2 v) (hx : x ∈ S.exterior) :
    ∃ L : Fabric →ₗ[ℝ] Tensor, ∀ g, Cd g x → L g = s.mint.baseLin g 0 0 x := by
  obtain ⟨c, y, hy, rfl⟩ : ∃ c y, Look S c y ∧ putAt c y = x := ⟨_, _, h.center hx⟩
  let f : Fabric →ₗ[ℝ] Film := slowFilm.comp (LinearMap.id.prod 0)
  refine ⟨(fderiv ℝ Bank.qform.Del (origin s c y)).toLinearMap.comp
    ((Film.scan c (y, 0)).comp (mask.comp f)), fun g hg => ?_⟩
  have d : (mask (f g)).Clean (putAt c y) 0 :=
    ⟨hg, contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Film.scan_apply (z := (y, 0)) d, ← inc_dargs, h.deriv hy d]
  rw [show (f g).j = 0 from rfl, neg_zero]
  rfl

namespace Pass
variable [FieldAPI]
variable (p : Pass w a G U B u v n)
include p
local notation "err" => stamp a.site w.site u v n

lemma on_tile :
    ∃ g : Hy (ℝ → Fabric), Dot w n g ∧ Quiet G g ∧ Quiet B g ∧
      Ev (∀ x ∈ a.site.exterior, x ∈ U → ∀ t ℓ : ℝ,
        w.site.mint.baseLin (t • g ℓ) 0 0 x = t • err ℓ x) := by
  by_cases ho : Odd n
  · refine ⟨0, .zero, .zero, .zero, ?_⟩
    filter_upwards [p.curr_ink, p.dot.odd ho] with _ h e x hx _ t ℓ
    obtain ⟨L, hL⟩ := h.linear hx
    rw [e, Pi.zero_apply, smul_zero, ← hL 0 contDiffAt_const, map_zero]
    simp
  obtain ⟨k, hp⟩ := p.dot.poly
  have f (i : ℕ) :
      ∃ g : Hy Fabric, Fleck w g ∧
        Ev (Set.EqOn g 0 G ∧ Set.EqOn g 0 B ∧
          Set.EqOn (w.site.mint.baseLin g 0 0) (err i) U ∧
          ∀ x ∈ Cyl.X, Cd g x) := by
    obtain ⟨g, hg, e⟩ := p.tile _ (p.dot.fleck i) (p.quiet.mono fun q _ hx => q _ hx _)
    exact ⟨g, hg, (e.and (fleck_sm hg)).mono fun ⟨e, h⟩ => ⟨e.1, e.2.1, e.2.2, h⟩⟩
  choose g hg e using f
  let s := Finset.range (k+1)
  have e' := (eventually_all_finset s).mpr (fun i _ => e i)
  refine ⟨fun ℓ => ∑ i ∈ s, P1.pw k i ℓ • g i, ⟨⟨k, ?_⟩,
    fun ℓ => fleck_sum (f := fun i => g i) hg (fun i => P1.pw k i ℓ) s,
    fun h => (ho h).elim⟩, ?_, ?_, ?_⟩
  · exact .of_forall (P1.sum (f := fun i ℓ => P1.pw k i ℓ • g i) fun i hi =>
      (P1.pw_poly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).smul_const _)
  · filter_upwards [e'] with _ e x hx ℓ
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [(e i hi).1 hx, Pi.zero_apply, smul_zero]
  · filter_upwards [e'] with _ e x hx ℓ
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [(e i hi).2.1 hx, Pi.zero_apply, smul_zero]
  · filter_upwards [e', hp, p.curr_ink] with _ e hp h x hx hu t ℓ
    obtain ⟨L, hL⟩ := h.linear hx
    have d (i) (hi : i ∈ s) := (e i hi).2.2.2 x (h.ext hx)
    rw [← hL, map_smul, map_sum, hp.interp ℓ, Finset.sum_apply]
    · exact congrArg _ (Finset.sum_congr rfl fun i hi => by
        rw [map_smul, hL _ (d i hi), (e i hi).2.2.1 hu, Pi.smul_apply])
    · exact ((ContDiffAt.sum (f := fun i x => P1.pw k i ℓ • g i x)
        (fun i hi => (d i hi).const_smul _)).const_smul t).congr_of_eventuallyEq
          (.of_forall fun y => by simp)

lemma after_tile [Bank.SafeAPI] :
    ∃ g : Hy (ℝ → Fabric), Dot w n g ∧ Quiet G g ∧ Quiet B g ∧
      Pass w a G U B u (v + row n g 0 0) n ∧
      Quiet U (stamp a.site w.site u (v + row n g 0 0) n) := by
  obtain ⟨g, d, q, q', e⟩ := p.on_tile
  have s : Step w G n g 0 0 := ⟨d, .zero, .zero, q, .zero, .zero⟩
  refine ⟨g, d, q, q', p.step s, ?_⟩
  have a := p.erase s U (e.mono fun e x hx hu b => by
    simpa only [Pi.zero_apply, smul_zero, neg_zero] using e x hx hu (b^n) (Real.log b))
  filter_upwards [a] with _ a x hx ℓ
  rw [stamp]
  split
  · next h => exact congrFun (cf_weak (a x h hx)) ℓ
  · rfl

end Pass

/-! ### Tape -/

open Matrix

def TapePrice (w : Theater) : Prop :=
  ∀ x : Hy X4, Ev (x ∈ Cyl.X) → CJ w.scale.sub 1 (w.site.mint.back 0) x

def fixTape (s : Site) : Fabric →ₗ[ℝ] Fabric where
  toFun f x := s.mint.back 0 x *ᵥ f x
  map_add' _ _ := funext fun _ => mulVec_add ..
  map_smul' r f := funext fun x => mulVec_smul (s.mint.back 0 x) r (f x)

lemma Ink.tape {S s : Site} {ticks : ℕ} {v : ℝ → Film} {x : X4}
    (h : Ink S s ticks 2 v) (hx : x ∈ S.exterior)
    (t : ℝ) (f : Fabric) :
    s.mint.baseLin 0 0 (-(t • fixTape s f)) x = t • f x := by
  have det : (s.mint.back 0 x).det ≠ 0 := by
    have ⟨y, e⟩ := h.center hx
    rw [← e]
    exact (h.here y).laws.back_det (h.here y).laws.sound
  obtain ⟨L, hL⟩ := h.linear hx
  have hz : x ∈ ({0} : Set X4)ᶜ := h.ext hx
  have z := hL 0 contDiffAt_const
  rw [map_zero, Bank.Mint.baseLin, puncture, Set.indicator_of_mem hz, Pi.zero_apply, sub_zero] at z
  rw [Bank.Mint.baseLin, puncture, Set.indicator_of_mem hz, Pi.neg_apply, sub_neg_eq_add,
    mulVec_add, ← z, zero_add, Pi.smul_apply, mulVec_smul]
  change t • ((s.mint.back 0 x)⁻¹ *ᵥ (s.mint.back 0 x *ᵥ f x)) = _
  rw [mulVec_mulVec, nonsing_inv_mul _ det.isUnit, one_mulVec]

lemma fix_echo {s : Site} {ticks : ℕ} (e : s.mint.Echo ticks)
    {f : Fabric} (hf : Echo ticks f) : Echo ticks (fixTape s f) := by
  intro x
  by_cases hx : x = 0
  · rw [hx, dy_of_zero]
  have h : x ∈ ({0} : Set X4)ᶜ := hx
  have d : dy ticks x ∈ ({0} : Set X4)ᶜ := (dy_eq_zero _).not.mpr hx
  simp only [fixTape, LinearMap.coe_mk, AddHom.coe_mk, Bank.Mint.back, puncture,
    Set.indicator_of_mem h, Set.indicator_of_mem d, hf x, e.echoes.cell x,
    Bank.charge_echo ticks x, Pi.zero_apply]

lemma Dot.fix (h : Dot w n g) (t : TapePrice w) (e : Ev (w.site.mint.Echo w.site.ticks)) :
    Dot w n (fun ℓ => fixTape w.site (g ℓ)) where
  poly := h.poly.imp fun _ hp => hp.mono fun p => p.map _
  odd ho := by
    filter_upwards [h.odd ho] with _ e
    funext ℓ
    rw [e, Pi.zero_apply, map_zero]
  fleck ℓ := by
    have f := h.fleck ℓ
    constructor
    · filter_upwards [e, f.1] with _ e f
      exact ⟨fix_echo e f.1, by simp [fixTape, f.2]⟩
    · intro x hx k
      have a := f.2 x hx k
      have b := t x hx
      simp only [CJ, fixTape, LinearMap.coe_mk, AddHom.coe_mk]
      unfold CJ at a b
      simpa only [one_mul] using! b.bilinear (LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))) a

omit [Bank.API] in
lemma Quiet.fix (h : Quiet G g) (w : Theater) :
    Quiet G (fun ℓ => fixTape w.site (g ℓ)) :=
  h.mono fun h x hx ℓ => by simp [fixTape, h x hx]

variable [FieldAPI] [Bank.SafeAPI]

lemma Pass.finish (p : Pass w a G U B u v n)
    (q : Quiet U (stamp a.site w.site u v n)) (t : TapePrice w) :
    ∃ j : Hy (ℝ → Fabric), Dot w n j ∧ Quiet G j ∧ Quiet U j ∧
      Sync w a (n+1) (v + row n 0 0 j) u := by
  have d := p.dot.fix t p.new.echo
  have qg := p.quiet.fix w
  refine ⟨_, d, qg, q.fix w, ?_⟩
  have h := p.erase (show Step w G n 0 0 _ from ⟨.zero, .zero, d, .zero, .zero, qg⟩)
    a.site.exterior (p.curr_ink.mono fun i x hx _ b => by
      simp only [Pi.zero_apply, smul_zero]
      exact i.tape hx _ _)
  exact h.mono fun h x hx => (h x hx hx).neg.congr' fun _ => neg_sub ..

lemma Pass.correct (p : Pass w a G U B u v n) (t : TapePrice w)
    (d : Dot w n β) (q : Quiet G β) :
    ∃ g j : Hy (ℝ → Fabric), Dot w n g ∧ Dot w n j ∧
      Quiet G g ∧ Quiet G j ∧ Quiet U j ∧ Quiet B g ∧
      Sync w a (n+1) (v + row n g β j) u := by
  have p' := p.step (show Step w G n 0 β 0 from ⟨.zero, d, .zero, .zero, q, .zero⟩)
  obtain ⟨g, dg, qg, bg, p'', e⟩ := p'.after_tile
  obtain ⟨j, dj, qj, bj, h⟩ := p''.finish e t
  refine ⟨g, j, dg, dj, qg, qj, bj, bg, ?_⟩
  unfold Sync at h ⊢
  filter_upwards [h] with _ h
  have f : row n g β j = row n 0 β 0 + row n g 0 0 + row n 0 0 j := by
    funext b
    simp only [row, Pi.add_apply, Pi.zero_apply, ← smul_add]
    exact congrArg _ (by apply Film.ext <;> simp)
  simpa only [f, ←add_assoc] using h

end Cancel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain
