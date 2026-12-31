module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Geometry within one bin

The shot: a tile on either leg (`Shot`, under “Legs and shots”). We study
its ray — especially around the spot (marker) on the window section,
where we will transition between leg and axial waves.

* First: notation and basic geometry, in particular `Stage` lemmas for
  working in a core patch of the deck.
* Then: set up phase, screen representative and lamp, on the host.
* Finally: analysis of an arbitrary shot. Highlights:
  * `track_ray`, `capture`: near the optical section, the wave tube
    tracks the ray and is captured near its spot.
  * `separate`: near either seam, tube is clear of the window sections
    (so no transition affects seam matching).
  * `grad_spot`: tangential gradient at the spot is marker covector;
    `isScreen`: our adjusted screen works near the spot.
  * `reading`: the lamp approximation on the section (even nearby),
    using this adjusted screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price
open Run
open Ep (K)
open Filter Topology
open scoped Accelerate

/-! ## Distance estimates

Convenient operations on distances of size `b` (i.e., `Bd b` on a
difference). In particular `via` for chaining and `apart` to
restrict to a coordinate. -/

section Distance
variable {G : Scale} {b : ℝ} {E : Type} [SeminormedAddCommGroup E] {x y z : ℋ E}

lemma via (h : G.Bd b (x-y)) (h' : G.Bd b (y-z)) : G.Bd b (x-z) :=
  (h.add h').congr (by evt []; exact sub_add_sub_cancel ..)

lemma reverse (h : G.Bd b (x-y)) : G.Bd b (y-x) :=
  h.neg.congr (by evt []; exact neg_sub ..)

lemma follow (h : G.Bd b (x-y)) (h' : G.Bd b y) : G.Bd b x :=
  (h.add h').congr (by evt []; exact sub_add_cancel ..)

lemma same (h : Ev (x = y)) : G.Bd b (x-y) :=
  Scale.Bd.zero.congr (by evt [h]; rw [h, sub_self])

lemma here : G.Bd b (x-x) :=
  same (by evt []; rfl)

lemma apart {n : ℕ} {x y : ℋ (X n)} (h : G.Bd b (x-y)) (j : Fin n) :
    G.Bd b (x j - y j) :=
  h.coord j

/-- Bound on a larger scale, from domination on a smaller scale. -/
private lemma promote {H : Scale} {r : ℋ ℝ}
    (s : H.Lift G) (h : H.g.Dom x r) (hr : G.Bd b r) : G.Bd b x :=
  Scale.of_dom_bd (s.dom h) hr

end Distance

/-! ## Isotropic caps -/

section Caps
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} [Axes E ι]

/-- Isotropic K-symbol bound (argument order as in Tame):
at `x`, slope `s`, size `a`. -/
abbrev Cap (x : ℋ E) (s a : ℝ) (f : ℋ (E → F)) :=
  K.g.Sym ⊤ f x (fun _ => K.val ^ s) (K.val ^ a)

/-- As `Cap`, but no bound needed on the value. -/
abbrev Swing (x : ℋ E) (s a : ℝ) (f : ℋ (E → F)) :=
  K.g.Drift ⊤ f x (fun _ => K.val ^ s) (K.val ^ a)

end Caps

private lemma dot_cap {x : ℋ (X 4)} {f g : ℋ (X 4 → X 4)} {s : ℝ}
    (hf : Cap x s 0 f) (hg : Cap x s 0 g) :
    Cap x s 0 (fun y => f y ⬝ᵥ g y) :=
  Gauge.Sym.sum _ fun j _ => ((hf.apply j).kmul (hg.apply j)).kmono (by simp)

private lemma inv_cap {x : ℋ (X 4)} {f : ℋ (X 4 → ℝ)} {s : ℝ}
    (h : Cap x s 0 f) (lo : K.Lo 0 (f x)) : Cap x s 0 (fun y => (f y)⁻¹) :=
  (h.inv (by dominance only [lo]) lo.ne_zero).mono (by dominance only)

variable [Epoch] {R : Region} {k : Shape}
/-- The intermediate halo, between vacuum test radii. -/
abbrev Halo (R : Region) {E : Type} [SeminormedAddCommGroup E] (p p' : ℋ E) :=
  K.Bd (-1.5 * R.soft) (p'-p)

namespace Stage
variable (s : Stage R k)

section Places

/-! ## Comparing scales, core patches

We use `S` subpower of `D`, itself subpower of `K`.
Near the deck center we have a core patch:
`s.Local x` in optics (not the global API `Run.Local`),
`s.Close p` in cylinder. Both host and act charts work there;
can move within these cores with almost no loss
in distance (even at D scale). -/

theorem S_mag : s.c.D.Mag 0 s.c.S.val := subpower_mag s.valid.clock.domS

/-- K-power small is D-arbitrarily small. -/
lemma drop {E : Type} [SeminormedAddCommGroup E] {x : ℋ E} {a b : ℝ}
    (hx : K.Bd a x) (ha : a < 0) : s.c.D.Bd b x :=
  .of_le (by dominance only [hx, ha, subpower_mag s.valid.clock.sub])

abbrev Local (x : ℋ (X 4)) := s.c.D.Bd (-0.8) x

abbrev Close (p : ℋ (X 4)) := s.c.D.Bd (-0.8) (p - s.bin.home)

variable {x y p q : ℋ (X 4)}

abbrev host [Cur] := s.bin.deck.host
abbrev act [Cur] := s.bin.deck.act
abbrev slab [Cur] := s.bin.slab s.c.d

lemma host_chart : Seam.Section s.c.S s.slab s.host := s.valid.section_ok

lemma inside (hx : s.Local x) : Ev (‖x‖ < s.win.radius) := by
  have pos : Ev (0 < s.win.radius) := by evt [s.ready.small] with h; exact h.1
  dominance only [hx, s.radius_mag_of_sub s.valid.clock.domS, pos]

lemma dom (hx : s.Local x) : Ev (x ∈ s.act.dom) := by
  evt [s.inside hx, s.ready.room] with h g
  apply g
  rw [Metric.mem_ball, dist_zero_right]
  price only [h]

lemma hostDom (hx : s.Local x) : Ev (x ∈ s.host.dom) := by
  evt [s.dom hx, s.valid.stage.valid] with h g
  rw [g.same]
  exact h

lemma home_ball (hp : s.Close p) : Ev (p ∈ Metric.closedBall s.bin.home s.c.S.val⁻¹) := by
  simp only [Metric.mem_closedBall, dist_eq_norm]
  dominance only [hp, s.S_mag]

lemma patch (hp : s.Close p) : Ev (p ∈ s.act.patch) := by
  evt [s.home_ball hp, s.valid.stage.cover] with h g; exact (g h).2

lemma hostPatch (hp : s.Close p) : Ev (p ∈ s.host.patch) := by
  evt [s.home_ball hp, s.valid.stage.cover] with h g; exact (g h).1

lemma host_lip (hx : s.Local x) (hy : s.Local y) :
    s.c.S.g.Dom (s.host.y x - s.host.y y) ‖x - y‖ :=
  s.host_chart.y_lip (s.hostDom hx) (s.hostDom hy)

lemma act_lip (hx : s.Local x) (hy : s.Local y) :
    s.c.S.g.Dom (s.act.y x - s.act.y y) ‖x - y‖ :=
  s.valid.stage.y_lip (s.dom hx) (s.dom hy)

lemma host_close (hx : s.Local x) : s.Close (s.host.y x) :=
  promote s.valid.clock.sd (s.host_lip hx Scale.Bd.zero) (hx.sub .zero).norm

lemma diff (hx : s.Local x) :
    K.Bd (-0.7 * Ep.a) (s.act.y x - s.host.y x) :=
  s.valid.stage.diff (s.dom hx) s.valid.clock.scope.sub

lemma act_close (hx : s.Local x) : s.Close (s.act.y x) :=
  via (s.drop (s.diff hx) (by fees s)) (s.host_close hx)

lemma act_germ_left (hx : s.Local x) :
    Ev (s.act.inv ∘ s.act.y =ᶠ[𝓝 x] id) := by
  evt [s.valid.stage.valid, s.dom hx] with g d
  filter_upwards [g.act.open_dom.mem_nhds d] with y hy
  exact g.act.inv_y hy

lemma act_germ_right (hp : s.Close p) :
    Ev (s.act.y ∘ s.act.inv =ᶠ[𝓝 p] id) := by
  evt [s.valid.stage.valid, s.patch hp] with g d
  filter_upwards [g.act.open_patch.mem_nhds d] with z hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact congrArg _ (g.act.inv_y hy)

lemma act_left (hx : s.Local x) : Ev (s.act.inv (s.act.y x) = x) :=
  (s.act_germ_left hx).mono fun h => h.self_of_nhds

lemma act_right (hp : s.Close p) : Ev (s.act.y (s.act.inv p) = p) :=
  (s.act_germ_right hp).mono fun h => h.self_of_nhds

lemma inv_lip (hp : s.Close p) (hq : s.Close q) :
    s.c.S.g.Dom (s.act.inv p - s.act.inv q) ‖p - q‖ :=
  s.valid.stage.inv_lip (s.home_ball hp) (s.home_ball hq)

lemma inv_local (hp : s.Close p) : s.Local (s.act.inv p) :=
  have ho : s.Local 0 := Scale.Bd.zero
  have h := s.act_close ho
  follow (promote s.valid.clock.sd (s.inv_lip hp h) (via hp (reverse h)).norm)
    (ho.congr (by evt [s.act_left ho] with e; exact e.symm))

lemma host_left (hx : s.Local x) : Ev (s.host.inv (s.host.y x) = x) := by
  evt [s.valid.stage.valid, s.hostDom hx] with h g
  exact h.host.inv_y g

lemma host_y_bd (hx : s.Local x) (hy : s.Local y) {a : ℝ} (hd : K.Bd a (x-y)) :
    K.Bd a (s.host.y x - s.host.y y) :=
  promote s.valid.clock.sk (s.host_lip hx hy) hd.norm

lemma act_y_bd (hx : s.Local x) (hy : s.Local y) {a : ℝ} (hd : K.Bd a (x-y)) :
    K.Bd a (s.act.y x - s.act.y y) :=
  promote s.valid.clock.sk (s.act_lip hx hy) hd.norm

lemma act_inv_bd (hp : s.Close p) (hq : s.Close q) {a : ℝ} (hd : K.Bd a (p-q)) :
    K.Bd a (s.act.inv p - s.act.inv q) :=
  promote s.valid.clock.sk (s.inv_lip hp hq) hd.norm

/-- Power close to representative in optical chart. -/
abbrev Inner (x : ℋ (X 4)) := Bin.Inner s.bin x

lemma inner_local (hx : s.Inner x) : s.Local x := s.valid.tight hx

lemma inner_near (hx : s.Inner x) {a : ℝ} (hd : K.Bd a (y - x)) (ha : a < 0) :
    s.Inner y := by
  unfold Inner Bin.Inner at hx ⊢
  have e : Ev (y - (s.bin.spot s.bin.rep).x = y - x + (x - (s.bin.spot s.bin.rep).x)) := by
    evt []; exact (sub_add_sub_cancel ..).symm
  dominance only [e, hx, hd, ha]

/-! ### Caps for chart transitions -/

section Chart
variable {t : ℝ}

lemma host_smooth (hx : s.Local x) : Ev (CAt ⊤ s.host.y x) := by
  evt [s.valid.stage.valid, s.hostDom hx] with h e
  exact h.host.smooth_y _ e

lemma act_smooth (hx : s.Local x) : Ev (CAt ⊤ s.act.y x) := by
  evt [s.valid.stage.valid, s.dom hx] with h e
  exact h.act.smooth_y _ e

lemma inv_smooth (hx : s.Close x) : Ev (CAt ⊤ s.act.inv x) := by
  evt [s.valid.stage.valid, s.patch hx] with h e
  exact h.act.smooth_inv _ e

omit [Epoch] in
private lemma swing {f : ℋ (X 4 → X 4)} {a : ℝ}
    (hc : Ev (CAt ⊤ f x)) (h : Cap x a 0 (jac f)) (ht : a ≤ t) : Swing x t (-t) f :=
  .kof_pd (.of_ev hc) fun i => by
    rw [neg_add_cancel]
    exact .pi fun j => ((h.kcost ht).apply j).apply i

lemma host_J (hx : s.Local x) : Cap x R.soft 0 s.host.J :=
  (s.valid.stage.jac_host (s.dom hx)).sym

lemma host_fr (hx : s.Local x) (j : Fin 4) : Cap x R.soft 0 (s.host.fr j) :=
  ((s.valid.stage.frame j).slow x (s.dom hx)).mono (by dominance only)

lemma swing_host (hx : s.Local x) (ht : R.soft ≤ t) : Swing x t (-t) s.host.y :=
  swing (s.host_smooth hx) (s.host_J hx) ht

lemma swing_act (hx : s.Local x) (ht : coarse ≤ t) : Swing x t (-t) s.act.y :=
  swing (s.act_smooth hx) (s.valid.stage.jac_act (s.dom hx)).sym ht

lemma swing_inv (hx : s.Close x) (ht : coarse ≤ t) : Swing x t (-t) s.act.inv :=
  swing (s.inv_smooth hx) (s.valid.stage.inv_act (s.patch hx)).sym ht

lemma swing_host_inv (hx : s.Close x) (ht : R.soft ≤ t) : Swing x t (-t) s.host.inv := by
  refine swing ?_ (s.valid.stage.inv_host (s.hostPatch hx)).sym ht
  evt [s.valid.stage.valid, s.hostPatch hx] with h e
  exact h.host.smooth_inv _ e

lemma off_nhds (hx : s.Local x) (hu : Ev (s.bin.deck.w < |x 0|)) :
    Ev (∀ᶠ y in 𝓝 x, y ∈ s.act.dom ∧ s.bin.deck.w < |y 0|) := by
  evt [s.valid.stage.valid, s.dom hx, hu] with h e g
  exact Filter.Eventually.and (h.act.open_dom.mem_nhds e)
    ((continuous_apply 0).abs.continuousAt.eventually (lt_mem_nhds g))

lemma off_y (hx : s.Local x) (hu : Ev (s.bin.deck.w < |x 0|)) :
    Ev (s.act.y =ᶠ[𝓝 x] s.host.y) := by
  evt [s.valid.stage.valid, s.off_nhds hx hu] with h g
  filter_upwards [g] with y hy
  exact (h.off y hy.1 hy.2).1

end Chart

/-! ### Time intervals

`Belt` includes both seam collars; `Time` even wider, the whole
bin slab. The `Inner` region is in the middle. -/

abbrev Time (t : ℋ ℝ) := Ev (t ∈ s.slab.I)

lemma time_diff {t t' : ℋ ℝ} (h : s.Time t) (h' : s.Time t') :
    s.c.D.Bd (-1) (t - t') := by
  have : Ev (|t - t'| ≤ 20*s.c.d) := by
    evt [h, h']
    change t ∈ Set.Ioo _ _ at h
    change t' ∈ Set.Ioo _ _ at h'
    price only [h.1, h.2, h'.1, h'.2]
  unfold Clock.d at this
  dominance only [this]

lemma times (hx : s.Local x) : Ev (s.act.y x 0 = s.host.y x 0) := by
  evt [s.dom hx, s.valid.stage.bounds.normal] with hd h
  exact (h x hd).2.2.2.trans (h x hd).2.2.1.symm

lemma h_pos [Cur] : 0 < R.h := Real.rpow_pos_of_pos K.pos _

lemma short : Ev (100 * R.h < s.c.d) := by
  unfold Region.h
  dominance only [s.valid.clock.d_mag, R.mesh_pos, s.c.eventual]

/-- Between seam collars. -/
def middle [Cur] : Set ℝ :=
  Set.Ioo (s.bin.s + R.h) s.bin.t

lemma gap (hx : s.Inner x) : Ev (s.host.y x 0 ∈ s.middle) := by
  have ab : Ev (R.h < s.c.d^10/2) := by
    unfold Region.h
    dominance only [R.mesh_pos, s.valid.clock.d_mag, s.c.eventual]
  evt [ab, s.valid.gap hx] with ha g
  dsimp only [middle, host]
  constructor <;> price only [ha, g.1, g.2, s.c.pos]

lemma act_gap (hx : s.Inner x) : Ev (s.act.y x 0 ∈ s.middle) := by
  evt [s.times (s.inner_local hx), s.gap hx] with e h
  rwa [e]

lemma middle_sub [Cur] : s.middle ⊆ Set.Icc s.bin.s s.bin.t := by
  intro _ h
  exact ⟨(le_add_of_nonneg_right h_pos.le).trans h.1.le, h.2.le⟩

/-- Halo thickening of the main time interval. -/
def Belt (t : ℋ ℝ) : Prop :=
  ∃ v : ℋ ℝ, Ev (v ∈ Set.Icc s.bin.s s.bin.t) ∧ Halo R v t

lemma middle_belt {t : ℋ ℝ} (h : Ev (t ∈ s.middle)) : s.Belt t :=
  ⟨_, by evt [h]; exact s.middle_sub h, here⟩

variable {t t' : ℋ ℝ}

lemma belt_near (h : s.Belt t) (hd : Halo R t t') : s.Belt t' :=
  let ⟨_, e, hd'⟩ := h; ⟨_, e, via hd hd'⟩

lemma belt_interval (h : s.Belt t) :
    Ev (t ∈ Set.Icc (s.bin.s - s.c.d) (s.bin.t + s.c.d)) := by
  obtain ⟨v, e, hd⟩ := h
  have a : Ev (|t-v| < s.c.d) := by
    dominance only [hd, s.valid.clock.d_mag, show 0 < R.soft by fees s, s.c.eventual]
  evt [a, e]
  constructor <;> price only [a, e.1, e.2]

lemma belt_time (h : s.Belt t) : s.Time t := by
  evt [s.valid.times, s.belt_interval h] with g f; exact g f

lemma w_pos : Ev (0 < s.bin.deck.w) := by
  evt [s.valid.stage.scales] with h; exact h.2.2.1

end Places

/-! ## Phase, screen and model reading

All on the **host**. Hence in particular useful when host and
act agree, as around the optical section. -/

open ER

/-- Canonical atom here. Use for all geometric quantities shared by
the fibers on this tile (phase, frequency, tube etc.). -/
def token (_s : Stage R k) [Cur] (L : Leg R) (i : R.Tile) : Atom R k :=
  L.atom i (.inr ⟨k.pair false 0, 0⟩)

abbrev Lit (B : ℋ (LitBook R k)) := LitBook.Lit s.c s.C s.x B

lemma range_book : s.m ∈ Set.Icc (R.base/4) (2*s.x) := by
  constructor <;> fees s

section Phase
variable [Cur] (L : Leg R) (i : R.Tile)

/-- Phase in cylinder coordinates, at actual frequency scale. -/
def Φ (p : X 4) : ℝ := (s.token L i).M * (s.token L i).φ p

/-- Phase in optical coordinates. -/
def phase : X 4 → ℝ := s.Φ L i ∘ s.host.y

def grad (x : X 4) : X 4 := WKB.cov (s.phase L i) x

/-- Cylinder normalized phase covector, sampled in optics. -/
def cov (x : X 4) : X 4 := WKB.cov (s.token L i).φ (s.host.y x)

/-- Frame in physical components. -/
def vec (a : Fin 4) (x : X 4) : X 4 := (s.host.J x).mv (s.host.fr a x)

def readCov (a : Fin 4) (x : X 4) : ℝ := s.cov L i x ⬝ᵥ s.vec a x

def adjust (j : Fin 2) (x : X 4) : ℝ :=
  s.readCov L i (screen j) x * (s.readCov L i 0 x)⁻¹

/-- Adjust screens by multiples of the generator to annihilate
the phase covector (equivalently its normalization `cov`). -/
def screenRep (x : X 4) : Basis2 ℝ :=
  fun j => s.vec (screen j) x - s.adjust L i j x • s.vec 0 x

/-- Common across both legs: place to freeze the palette. -/
def refPoint : X 4 := s.host.y (s.bin.spot s.bin.rep).x

def sight : Sight :=
  ⟨L.center s.bin i, s.screenRep L i (L.spot i).x, s.refPoint⟩

end Phase

def color [Cur] (B : LitBook R k) : ColorMap k :=
  fun b => B.palette b s.refPoint

def lamp [Cur] (B : LitBook R k) (L : Leg R) (i : R.Tile) (b : k.Pair) :
    Color k b ≃L[ℂ] Color k b :=
  (B.leaf L.seam i b).ink.lamp (s.sight L i)

section Model
variable [Cur]

def sqrtMass (L : Leg R) (i : R.Tile) (x : X 4) : ℝ :=
  √(Seam.mass R.geo L.seam (R.grid.phase i).2 (s.host.y x))

def carr (L : Leg R) (i : R.Tile) (x : X 4) : ℂ :=
  WKB.carrier (s.token L i).φ (s.token L i).M (s.host.y x)

variable (B : LitBook R k) (L : Leg R) (i : R.Tile)

/-- Target leading entry: activity only if the fiber is in
the target block; unit vector through lamp, times transported
bump and carrier. See `Port.Lit.error`. -/
def model (f : Fiber k) (b : k.Pair) (x : X 4) : Color k b :=
  s.carr L i x •
    R.grid.bump i.1 (Seam.foot R.geo L.seam (s.host.y x, (R.grid.phase i).2)) •
    s.lamp B L i b (unit f b)

/-- Physical reading, with adjusted screen (for the shear block). -/
def read (b : k.Pair) (j : Slot k b) (x : X 4) : Slot k b → ℂ :=
  (B.leaf L.seam i b).read j (s.screenRep L i x) (s.host.y x)

lemma model_zero (f : Fiber k) (b : k.Pair) (hf : ∀ j, f ≠ .inr ⟨b, j⟩) (x : X 4) :
    s.model B L i f b x = 0 := by
  have : unit f b = 0 := by
    ext j
    change (if f = .inr ⟨b, j⟩ then (1 : ℂ) else 0) = 0
    rw [ite_eq_right (hf j)]
  simp only [model, this, map_zero, smul_zero]

end Model

omit [Epoch] in
private lemma unit_single (b : k.Pair) (j : Slot k b) :
    unit (.inr ⟨b, j⟩) b = EuclideanSpace.single j 1 := by
  ext l
  simp only [unit, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, PiLp.single_apply,
    eq_comm (a := l) (b := j)]

lemma rep_inner : s.Inner (s.bin.spot s.bin.rep).x := by
  unfold Inner Bin.Inner
  simp only [sub_self]
  dominance only

lemma safe_ref : Ev (R.safeAt (0.25*s.c.δ) s.refPoint) := by
  evt [s.valid.stage.safe, s.hostDom (s.inner_local s.rep_inner)] with g h
  exact g _ (Or.inl ⟨_, h, rfl⟩)

lemma balanced {B : ℋ (LitBook R k)} (hb : s.Lit B) : Balanced (s.color B) :=
  fun b => hb.palette b _ s.safe_ref

end Stage

/-! ## Legs and shots -/

/-- A tile on one of the legs, with a good ray landing (`link`). -/
structure Shot (s : Stage R k) (L : ℋ (Leg R)) (i : ℋ R.Tile) : Prop where
  good : Leg.Good s L
  mem : Ev (i ∈ L.tiles)

variable {s : Stage R k} {L : ℋ (Leg R)} {i : ℋ R.Tile}
variable {x p : ℋ (X 4)} {t : ℋ ℝ}

namespace Leg.Good
variable (g : Leg.Good s L)
include g

lemma span (ht : s.Belt t) : Ev (|t-L.seam| < 8*s.c.d) := by
  evt [s.belt_interval ht, g.ends, s.valid.setup] with e h hyp
  price only [e.1, e.2, h, hyp.sep.2, s.c.pos]

lemma level : Ev (|L.u| = 3*s.bin.deck.w) := by
  evt [g.ends, s.w_pos] with h hw
  simp only [Bin.exit, Bin.entry] at h
  split at h <;> price only [h, hw]

lemma u_mag : K.Mag (-δ) L.u := by
  dominance only [g.level, s.ready.shutter]

lemma buffer {a : ℝ} (ha : a < -δ) (ht : K.Bd a (t-L.u)) :
    Ev (2*s.bin.deck.w < |t| ∧ |t| < 4*s.bin.deck.w) := by
  have : Ev (|t-L.u| < s.bin.deck.w) := by
    dominance only [ha, ht, s.ready.shutter, s.w_pos]
  evt [this, g.level] with h e
  price only [h, e]

end Leg.Good

/-- Half-mesh frame (neighborhood) around the spot, in optical coordinates. -/
abbrev Frame (L : ℋ (Leg R)) (i : ℋ R.Tile) (x : ℋ (X 4)) :=
  K.Bd (-(R.mesh/2)) (x - (L.spot i).x)

lemma broaden (hx : K.Bd (-R.mesh) (x-(L.spot i).x)) : Frame L i x :=
  hx.mono (by price only [R.mesh_pos])

/-- Tracks the ray to mesh accuracy. -/
abbrev Track (L : ℋ (Leg R)) (i : ℋ R.Tile) (p : ℋ (X 4)) :=
  K.Bd (-R.mesh) (p - Seam.endpt R.geo L.seam (R.grid.phase i) (p 0))

namespace Shot
variable (h : Shot s L i)
include h

local notation "o" => (Spot.x (L.spot i))

/-! ### Spot `o` and its half-mesh frame -/

lemma section_eq : Ev (o 0 = L.u) := by
  evt [h.good.mark, h.mem] with e g; exact (e i g).section_eq

lemma link : Bin.Link s.c s.bin L.seam i o (s.bin.M⁻¹ • (L.spot i).ξ) :=
  h.good.link h.mem

lemma inner : s.Inner o := h.link.inner

lemma small : s.Local o := s.inner_local h.inner

lemma landing :
    Seam.Landing K s.slab s.host L.seam (s.bin.normZ i) o
      (s.bin.M⁻¹ • (L.spot i).ξ) :=
  h.link.landing

lemma τ_mag : K.Mag s.m (L.spot i).τ := by
  dominance only [h.good.nearτ h.mem, s.valid.freq, s.ready.pos]

lemma ξ_bd : K.Bd s.m (L.spot i).ξ :=
  promote s.valid.clock.dk (h.good.trans h.mem) s.valid.freq.1

lemma u_bd {a : ℝ} (hx : K.Bd a (x-o)) : K.Bd a (x 0 - L.u) :=
  via (apart hx 0) (same h.section_eq)

lemma section_bd {y : ℋ (X 3)} (hy : Leg.Near L i y) :
    K.Bd (-R.mesh) (X.cons L.u y - o) :=
  ((reverse (same h.section_eq)).cons hy).congr (by evt []; rw [X.cons_sub, X.cons_tail])

lemma frame_inner (hx : Frame L i x) : s.Inner x :=
  s.inner_near h.inner hx (by fees s)

lemma frame_local (hx : Frame L i x) : s.Local x := s.inner_local (h.frame_inner hx)

lemma frame_buffer (hx : Frame L i x) :
    Ev (2*s.bin.deck.w < |x 0| ∧ |x 0| < 4*s.bin.deck.w) :=
  h.good.buffer (by fees s) (h.u_bd hx)

lemma frame_off (hx : Frame L i x) : Ev (s.bin.deck.w < |x 0|) := by
  evt [h.frame_buffer hx, s.w_pos] with e w; price only [e.1, w]

lemma frame_optical (hx : Frame L i x) : Seam.Optical s.slab s.host x :=
  s.valid.optical (h.frame_inner hx)

/-! ### Frequency and safety of the seam atom -/

local notation "A" => (s.token L i)
local notation "z" => (R.grid.phase i)

lemma safe_atom : Ev (R.safeAt (0.75*s.c.δ) (A).pt) := by
  evt [(s.valid.atom h.link (A).fiber).1, s.valid.clock.scope.margin.pos] with e d
  exact e.mono (by price only [d])

lemma safe_half : Ev (R.safeAt (0.5*s.c.δ) (A).pt) := by
  evt [h.safe_atom, s.valid.clock.scope.margin.pos] with e d
  exact e.mono (by price only [d])

lemma token_mag : K.Mag s.m (A).M := (s.valid.atom h.link (A).fiber).2

lemma z_mag : K.Mag s.m (z).2 := .of_len h.token_mag

lemma token_p : K.Mag 0 (A).p := by
  change K.Mag 0 ((A).M⁻¹ • (z).2)
  dominance only [h.z_mag, h.token_mag]

lemma M_pos : Ev (0 < (A).M) := by
  evt [h.token_mag.2.ne_zero] with e
  exact lt_of_le_of_ne (len_nonneg _) (Ne.symm e)

lemma works {B : ℋ (LitBook R k)} (hb : s.Lit B) (f : ℋ (Fiber k)) :
    Book.WorksAt s.c s.C B.toBook (L.atom i f) s.m :=
  hb.works (L.atom i f) h.safe_atom s.m s.range_book h.token_mag

lemma leaf {B : ℋ (LitBook R k)} (hb : s.Lit B) (b : k.Pair) :
    Leaf.Lit s.c.d s.m B.palette (B.leaf L.seam i b) :=
  hb.lit L.seam i b h.safe_atom s.m s.range_book h.token_mag

/-! ### Following the ray

`outP`: host ray in cylinder from this tile's center `z`.
`ray`: same in optical coordinates (using the normalized spatial
frequency, for transversality). Both parameterized by cylinder
time, `t₀` at the spot `o`. Throughout the slab, both on the
core patch. -/

local notation "outP" => (Seam.endpt R.geo L.seam z)
local notation "t₀" => (s.host.y o 0)
local notation "ray" => (s.host.ray R.geo L.seam (s.bin.normZ i))

lemma seam_time : s.Time L.seam := h.landing.time

lemma spot_time : s.Time t₀ := h.landing.output.core.1

lemma z_ne : Ev ((z).2 ≠ 0) := h.z_mag.2.ne_zero

lemma z_near : Seam.Near s.slab (z).1 := h.landing.input.near

lemma flows (ht : s.Time t) : Ev (Ray.Flows R.geo 0 L.seam t z) := by
  evt [s.valid.rich.segment h.seam_time ht h.z_near h.z_ne] with g
  exact g.flows

lemma lands : Ev (s.host.Lands R.geo L.seam z o (L.spot i).ξ) := by
  have := s.host_chart.lands_smul h.seam_time h.landing.input.near
    h.landing.input.mag.2.ne_zero h.landing.output.toOptical h.landing.lands s.valid.M_pos
  evt [this, s.valid.M_pos] with g a
  have e : Ray.dil s.bin.M (s.bin.normZ i) = z :=
    Prod.ext rfl (smul_inv_smul₀ a.ne' _)
  rw [e, smul_inv_smul₀ a.ne'] at g
  exact g

lemma ray_at : Ev (ray t₀ = o) := by
  evt [h.landing.lands, s.host_left h.small] with g hy
  unfold Box.ray
  exact (congrArg _ g.1).trans hy

lemma ray_y (ht : s.Time t) : Ev (s.host.y (ray t) = outP t) := by
  have h₁ : Ev (s.host.y (ray t) = Seam.endpt R.geo L.seam (s.bin.normZ i) t) :=
    (s.host_chart.ray_optical h.seam_time h.landing.input.near
      h.landing.input.mag.2.ne_zero ht).2
  evt [h₁, h.flows ht, s.valid.M_pos] with g hs a
  refine g.trans ?_
  unfold Seam.endpt Bin.normZ
  rw [hs.flow_dil (inv_pos_of_pos a)]
  rfl

lemma ray_move (ht : s.Time t) {v : ℋ ℝ} (hv : s.Time v) :
    s.c.S.g.Dom (ray t - ray v) (t-v) :=
  s.host_chart.ray_move h.seam_time h.landing.input.near
    h.landing.input.mag.2.ne_zero ht hv

lemma ray_local (ht : s.Time t) : s.Local (ray t) :=
  have hd := promote s.valid.clock.sd (h.ray_move ht h.spot_time)
    (s.time_diff ht h.spot_time)
  follow (via (hd.mono (by norm_num)) (same h.ray_at)) h.small

lemma ray_close (ht : s.Time t) : s.Close (outP t) :=
  s.valid.ray h.link ht

lemma atom_close : s.Close (A).pt := by
  refine via (same ?_) (h.ray_close h.seam_time)
  evt []
  unfold Seam.endpt
  rw [Ray.flow_self]
  rfl

lemma ray_diff {a : ℝ} (ht : s.Time t) {v : ℋ ℝ} (hv : s.Time v)
    (hd : K.Bd a (t-v)) : K.Bd a (outP t - outP v) :=
  (s.host_y_bd (h.ray_local ht) (h.ray_local hv)
    (promote s.valid.clock.sk (h.ray_move ht hv) hd)).congr (by
      evt [h.ray_y ht, h.ray_y hv] with e e'
      rw [e, e'])

/-! ### Capture and separation -/

lemma track_tube (hp : Ev (p ∈ ((A).lot s.c.d).tube)) : Track L i p :=
  s.valid.clock.tube_ray h.safe_half h.M_pos hp

lemma track_close (ht : s.Time (p 0)) (hp : Track L i p) : s.Close p :=
  via (s.drop hp (by fees s)) (h.ray_close ht)

/-- Tube tracks the ray, even when we measure in `act` optics.
Uses agreement of `act` and host coordinate maps to within
much less than a tube width. -/
lemma track_ray (ht : s.Time (p 0)) (hp : Track L i p) :
    K.Bd (-R.mesh) (s.act.inv p - ray (p 0)) := by
  have hr := h.ray_local ht
  have hd : K.Bd (-R.mesh) (p - s.act.y (ray (p 0))) :=
    via (via hp (reverse (same (h.ray_y ht))))
      (reverse ((s.diff hr).mono (by fees s)))
  exact via (s.act_inv_bd (h.track_close ht hp) (s.act_close hr) hd) (same (s.act_left hr))

/-- Near optical section (in coordinate 0), entire tube is near
the marker. Uses transversality (`span`) of host ray. -/
lemma capture (ht : s.Time (p 0)) (hp : Track L i p) {a : ℝ}
    (hu : K.Bd a (s.act.inv p 0 - L.u)) (ha : -R.mesh ≤ a) :
    K.Bd a (s.act.inv p - o) := by
  have hr := (h.track_ray ht hp).mono ha
  have hu' : K.Bd a (ray (p 0) 0 - o 0) :=
    via (apart (reverse hr) 0) (via hu (reverse (same h.section_eq)))
  have hd : K.Bd a (p 0 - t₀) := Scale.of_dom_bd
    (s.host_chart.span s.valid.rich.r_le_k h.landing ht) hu'
  exact via hr (via (promote s.valid.clock.sk (h.ray_move ht h.spot_time) hd)
    (same h.ray_at))

/-- Separation of both interfaces from seam bands, on each leg.
First case (`hu`): captured near spot, so good time margins.
Other case: monotonicity along the ray. -/
lemma separate (ht : s.Time (p 0)) (hp : Track L i p) :
    Ev ((p 0 ≤ s.bin.s + R.h → s.act.inv p 0 < -8*s.bin.deck.w) ∧
        (s.bin.t ≤ p 0 → 8*s.bin.deck.w < s.act.inv p 0)) := by
  by_cases hu : K.Bd (-δ) (s.act.inv p 0)
  · have hc := h.capture ht hp (hu.sub h.good.u_mag.1) (by fees s)
    have hi := s.inner_near h.inner hc (by fees s)
    evt [s.act_gap hi, s.act_right (h.track_close ht hp)] with g e
    rw [e] at g
    exact ⟨fun h' => absurd h' g.1.not_ge, fun h' => absurd h' g.2.not_ge⟩
  · have lo : Ev (8*s.bin.deck.w < |s.act.inv p 0|) := by dominance only [hu, s.ready.shutter]
    have err : Ev (|s.act.inv p 0 - ray (p 0) 0| < s.bin.deck.w) := by
      dominance only [apart (h.track_ray ht hp) 0, s.ready.shutter, s.w_pos,
        show δ < R.mesh by fees s]
    have mono : Ev (MonotoneOn (fun v => ray v 0) s.slab.I) :=
      s.host_chart.ray_mono h.seam_time h.landing.input.near h.landing.input.mag.2.ne_zero
    evt [lo, err, mono, ht, h.spot_time, s.gap h.inner,
      h.ray_at, h.section_eq, h.good.level] with lo err mono ht hs g e e' f
    have f' : |ray t₀ 0| = 3*s.bin.deck.w := by rw [e, e', f]
    constructor
    · intro hm
      have : ray (p 0) 0 ≤ ray t₀ 0 := mono ht hs (hm.trans g.1.le)
      price only [this, err, lo, f']
    · intro hm
      have : ray t₀ 0 ≤ ray (p 0) 0 := mono hs ht (g.2.le.trans hm)
      price only [this, err, lo, f']

lemma capture_y (hx : s.Local x) (ht : s.Time (s.act.y x 0))
    (hp : Track L i (s.act.y x)) (hu : K.Bd (-R.mesh) (x 0 - L.u)) :
    K.Bd (-R.mesh) (x-o) := by
  have e := s.act_left hx
  have hc := h.capture ht hp (via (apart (same e) 0) hu) le_rfl
  exact via (reverse (same e)) hc

/-! ### Phase and screen estimates -/

open ER

lemma φ_smooth (hp : Seam.Core s.slab p) : Ev (CAt ⊤ (A).φ p) := by
  evt [s.valid.rich.valid h.seam_time hp h.token_p.2.ne_zero] with g
  exact g.smooth

lemma cov_cap (hp : Seam.Core s.slab p) : Cap p R.soft 0 (WKB.cov (A).φ) :=
  View.Band.bare_sym (d := Seam.region K s.slab)
    (s.valid.rich.cov_band h.seam_time h.token_p) (by fees s) p hp

lemma φ_swing (hp : Seam.Core s.slab p) : Swing p R.soft (-R.soft) (A).φ :=
  .kof_pd (.of_ev (h.φ_smooth hp)) fun j => by
    rw [neg_add_cancel]
    exact (h.cov_cap hp).apply j

lemma Φ_swing (hp : Seam.Core s.slab p) : Swing p R.soft (s.m-R.soft) (s.Φ L i) := by
  rw [sub_eq_add_neg]
  exact (h.φ_swing hp).ksmul h.token_mag.1

lemma cov (hx : Frame L i x) : Cap x R.soft 0 (s.cov L i) :=
  (s.swing_host (h.frame_local hx) le_rfl).kthen (h.cov_cap (h.frame_optical hx).core)

lemma phase (hx : Frame L i x) : Swing x R.soft (s.m-R.soft) (s.phase L i) :=
  (s.swing_host (h.frame_local hx) le_rfl).kthenD (h.Φ_swing (h.frame_optical hx).core)

lemma grad (hx : Frame L i x) : Cap x R.soft s.m (s.grad L i) := by
  apply Gauge.Sym.pi
  intro j
  exact ((h.phase hx).kpd j).kmono (by rw [sub_add_cancel])

lemma Φ_pd (hp : Seam.Core s.slab p) :
    Ev (∀ j, pd j (s.Φ L i) p = (A).M * pd j (A).φ p) := by
  evt [h.φ_smooth hp] with g
  intro j
  unfold Stage.Φ
  rw [pd_mul (hf := differentiableAt_const _) (hg := g.diff le_top), pd_const]
  rw [zero_mul, zero_add]

lemma grad_eq (hx : Frame L i x) :
    Ev (s.grad L i x = (s.host.J x).tp.mv ((A).M • s.cov L i x)) := by
  have hp := (h.frame_optical hx).core
  evt [(h.Φ_swing hp).uc.diff le_top, s.host_smooth (h.frame_local hx), h.Φ_pd hp] with g hy e
  funext j
  change pd j (fun y => s.Φ L i (s.host.y y)) x = _
  rw [pd_comp (hf := hy.diff le_top) (hg := g)]
  simp only [e]
  rfl

private lemma scale (hp : Seam.Core s.slab p) :
    Ev (Seam.cov R.geo L.seam (z).2 p = (A).M • WKB.cov (A).φ p ∧
      Seam.mass R.geo L.seam (z).2 p = (A).M * Seam.mass R.geo L.seam (A).p p) := by
  have hM := h.M_pos
  evt [s.valid.rich.smul h.seam_time hp h.token_p.2.ne_zero hM, hM] with g gM
  have e : (A).M • (A).p = (z).2 := smul_inv_smul₀ gM.ne' _
  rw [← e]
  exact g.2.2

lemma mass_mag (hp : Seam.Core s.slab p) :
    K.Mag s.m (Seam.mass R.geo L.seam (z).2 p) := by
  have hm : K.Mag 0 (Seam.mass R.geo L.seam (A).p p) :=
    s.valid.rich.mass_mag h.seam_time s.valid.rich.r_le_k hp h.token_p
  have hm' := h.token_mag.mul hm
  rw [add_zero] at hm'
  exact hm'.congr (by evt [h.scale hp] with g; exact g.2.symm)

lemma sqrtMass_bd (hx : Frame L i x) : K.Bd (s.m/2) (s.sqrtMass L i x) := by
  unfold Stage.sqrtMass
  have hp := (h.frame_optical hx).core
  have hn : Ev (0 ≤ Seam.mass R.geo L.seam (R.grid.phase i).2 (s.host.y x)) := by
    evt [s.valid.rich.valid h.seam_time hp h.z_ne] with g; exact g.mass_pos.le
  dominance only [hn, h.mass_mag hp]

lemma grad_spot : Ev (X.tail (s.grad L i o) = (L.spot i).ξ) := by
  have hr : Ev (Seam.cov R.geo L.seam (z).2 (outP t₀) =
      Ray.cov (R.geo (outP t₀)) 0 (Ray.flow R.geo 0 L.seam t₀ z).2) :=
    s.valid.rich.cov_endpt h.seam_time h.spot_time h.z_near h.z_ne
  evt [h.grad_eq here, h.scale (h.frame_optical here).core, hr, h.lands,
    s.valid.stage.host] with g e hr hs ht
  rw [hs.1] at hr
  rw [g]
  unfold Stage.cov
  rw [← e.1, hr]
  refine Eq.trans ?_ hs.2
  unfold Box.tangent
  rw [ht.1]
  rfl

lemma grad_τ : Ev (s.grad L i o 1 = (L.spot i).τ) := by
  evt [h.grad_spot] with e
  exact congrFun e 0

lemma grad_move (hx : Frame L i x) :
    K.Bd (s.m-R.mesh*0.4) (s.grad L i x - s.grad L i o) :=
  (hx.wander_lip (fun _ hy => (h.grad hy).drift)).mono (by fees s)

lemma longitudinal (hx : Frame L i x) : K.Mag s.m (s.grad L i x 1) := by
  have h₁ : K.Mag s.m (s.grad L i o 1) :=
    h.τ_mag.congr (by evt [h.grad_τ] with e; exact e.symm)
  dominance only [h₁, apart (h.grad_move hx) 1, show 0 < R.mesh by fees s]

lemma denominator (hx : Frame L i x) : K.Mag 0 (s.readCov L i 0 x) := by
  have he : Ev ((A).M * s.readCov L i 0 x = s.grad L i x 1) := by
    evt [s.host_chart.generator, (h.frame_optical hx).dom, h.grad_eq hx] with hg g he
    rw [he, Mat.mv_smul]
    apply congrArg ((A).M * ·)
    unfold Stage.readCov Stage.vec
    have hD : s.host.fr 0 x = Pi.single 1 1 := hg _ g
    rw [hD, ← Mat.dot_tp_mv]
    simp
  dominance only [he, h.token_mag, h.longitudinal hx]

lemma vec (hx : Frame L i x) (j : Fin 4) : Cap x R.soft 0 (s.vec j) := by
  have hl := h.frame_local hx
  exact Gauge.Sym.pi fun l => dot_cap ((s.host_J hl).apply l) (s.host_fr hl j)

lemma readCov (hx : Frame L i x) (j : Fin 4) : Cap x R.soft 0 (s.readCov L i j) :=
  dot_cap (h.cov hx) (h.vec hx j)

lemma adjust (hx : Frame L i x) (j : Fin 2) : Cap x R.soft 0 (s.adjust L i j) :=
  ((h.readCov hx _).kmul (inv_cap (h.readCov hx 0) (h.denominator hx).2)).kmono (by simp)

lemma screenRep (hx : Frame L i x) : Cap x R.soft 0 (s.screenRep L i) :=
  .pi fun j => (h.vec hx _).sub (((h.adjust hx j).ksmul (h.vec hx 0)).kmono (by simp))

lemma gram (hx : Frame L i x) :
    Ev (∀ j l, (R.geo (s.host.y x)).bil (s.vec j x) (s.vec l x) = Box.η j l) := by
  evt [(h.frame_optical hx).dom, s.host_chart.valid, s.host_chart.depth,
    s.valid.stage.host] with dom g d ht
  intro j l
  have hn := g.norm_fr j l x dom
  rw [Box.metric, d _ dom, inv_one, one_smul, Mat.pull_bil, ht.1] at hn
  exact hn

lemma isScreen (hx : Frame L i x) :
    Ev (Raw.Screen (R.host (s.host.y x)) (s.cov L i x) (s.screenRep L i x)) := by
  evt [(h.denominator hx).2.ne_zero, h.gram hx] with ne g
  constructor
  · intro j
    unfold Stage.screenRep
    rw [dotProduct_sub, dotProduct_smul]
    change s.readCov L i (screen j) x -
      s.readCov L i (screen j) x * (s.readCov L i 0 x)⁻¹ * s.readCov L i 0 x = 0
    rw [mul_assoc, inv_mul_cancel₀ ne, mul_one, sub_self]
  · intro j l
    change (R.geo (s.host.y x)).bil _ _ = _
    simp only [Stage.screenRep, Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left,
      Mat.bil_smul_right, g]
    have h₀ : Box.η 0 0 = 0 := rfl
    have h₁ : Box.η 0 (screen l) = 0 := by fin_cases l <;> rfl
    have h₂ : Box.η (screen j) 0 = 0 := by fin_cases j <;> rfl
    simp only [h₀, h₁, h₂, smul_zero, sub_zero]
    fin_cases j <;> fin_cases l <;> rfl

/-! ### Lamp test

Freeze screen at the spot to apply book's lamp specification.
Slow variation then allows reading with the moving adjusted screen. -/

lemma spot_span : Ev (|s.host.y o 0 - L.seam| < 8*s.c.d) :=
  h.good.span (s.middle_belt (s.gap h.inner))

lemma test (B : ℋ (LitBook R k)) (b : k.Pair) :
    Ev ((B.leaf L.seam i b).Test s.c.d (s.sight L i)) := by
  have hr : K.Bd (-0.06*δ) (s.refPoint - s.host.y o) :=
    s.host_y_bd (s.inner_local s.rep_inner) h.small (reverse (h.good.near h.mem))
  have hn : Ev (dist s.refPoint (s.host.y o) ≤ K.val ^ (-blur)) := by
    simp only [dist_eq_norm]
    dominance only [hr, s.ready.pos]
  have he : Ev (‖s.screenRep L i o‖ ≤ K.val ^ blur) := by
    dominance only [(h.screenRep here).kval, s.ready.pos]
  evt [h.spot_span, h.lands, h.isScreen here, he, hn] with ht hl hs he hn
  exact ⟨ht.le, hl.1, hs, he, hn⟩

variable {B : ℋ (LitBook R k)} (hb : s.Lit B) (b : k.Pair)
include hb

lemma display : Ev ((B.leaf L.seam i b).Display B.palette (s.sight L i)) := by
  evt [(h.leaf hb b).display, h.test B b] with g t
  exact g _ t

lemma bound : K.Bd 0 (s.lamp B L i b).toContinuousLinearMap :=
  (h.leaf hb b).bound _ (h.test B b)

/-- Lamp approximation of the physical reading of a column in
block `b` (after mass and palette normalization), near marker. -/
lemma reading (hx : K.Bd (-R.mesh) (x-o)) (j : Slot k b) :
    K.Bd (-R.mesh/2)
      (s.sqrtMass L i x • s.color B b (s.read B L i b j x) -
        s.model B L i (.inr ⟨b, j⟩) b x) := by
  have hy : Ev (dist (s.host.y x) (s.host.y o) ≤ K.val ^ (-0.9*R.mesh)) := by
    simp only [dist_eq_norm]
    dominance only [s.host_y_bd (h.frame_local (broaden hx)) h.small hx,
      show 0 < R.mesh by fees s]
  have he : Ev (dist (s.screenRep L i x) (s.screenRep L i o) ≤ K.val ^ (-0.9*R.mesh)) := by
    simp only [dist_eq_norm]
    dominance only [hx.wander_lip (fun _ hy => (h.screenRep (broaden hy)).drift), s.rates]
  apply Scale.Bd.of_le
  evt [hy, he, h.display hb b] with hy he g
  rw [Stage.model, Stage.unit_single]
  exact g.reading j _ _ _ hy hy he

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
