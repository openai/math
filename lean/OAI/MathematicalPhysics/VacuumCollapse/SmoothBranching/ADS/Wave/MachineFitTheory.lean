module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WaveBud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Packet subspaces and wave actions

Reflecting proof, especially ADS imech and iprice.
This file is the interface. The class `FitTheory` will be proved separately.

* `Solid` subspaces, including an analytic calculus.
* Geometry: at a fixed width and on the varying-width scale, where
  the satellite-charged packets need not appear until a wider tier.
* `Plain` subspace of packets: a container common to all our tube subspaces.
* Algebra of subspaces, closure properties, actions, their infinitesimal
  versions, and behavior in families.

Usage hints:
* Use `[FitTheory]` (not the intermediate contracts in `FitKit`).
* `Tight` or `Fits`, under the corresponding geometry (`Ready` or
  `Buffered`), gives `.plain`. Likewise `MatchGrid` on a grid. Plain
  suffices for many of the action rules.
* Closure properties in e.g. `Sheaf.solid_fits`. For analytic curves
  `Solid.dif` and `.coeff` recover membership. Eye identities evaluate
  these, e.g. packet-by-packet via `Eye.eval`.
* `Sheaf.tightAlgebra`, etc., include multiplication by label-dependent
  scalar masks. For the basic vector space operations one can simply dot
  into membership: `.add`, `.smul` (`K`), `.smulC` (`KC`), etc.
* Actions: dot into membership with `.act` (rotates canopy);
  `.retain` for actions retaining the same canopy and subspace.
  Also `.rotation` and `.actions` on Plain for covariance,
  derivatives of the rotation action, and prices of infinitesimal actions.
  Joint lifts and arc rules: e.g. `Sheaf.Joint.actions`, `Sheaf.arc_actions`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Filter Ultra

/-! ## Solid subspaces -/

section

variable [Zoom]
variable {E : Type} [AddCommGroup E] [Module K E] [Prices E]

/-- A closed subspace of finite-priced vectors. -/
structure Solid (P : E → Prop) : Prop where
  zero : P 0
  add {x y} : P x → P y → P (x + y)
  smul {x} : P x → ∀ a : K, P (a • x)
  priced {x} : P x → ∃ a, Price a x
  closed : Pack.ClosedPack P

namespace Solid

variable {P : E → Prop} {x y : E} (h : Solid P)
include h

theorem neg (hx : P x) : P (-x) := by
  rw [← neg_one_smul K]
  exact h.smul hx _

theorem sub (hx : P x) (hy : P y) : P (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

variable [PriceGroup E]

theorem limit {s} (hs : Convs s x) (hp : ∀ᶠ n in atTop, P (s n)) : P x := by
  apply h.closed
  intro a
  obtain ⟨n, hn, ha⟩ := (hp.and (hs a)).exists
  exact ⟨_, hn, ha.sub_symm⟩

variable [PriceSMul K E]

def wallet : Wallet E where
  val p x := P x ∧ Price p x
  law := {
    zero := ⟨h.zero, .zero⟩
    add hx hy := ⟨h.add hx.1 hy.1, hx.2.add hy.2⟩
    smul ha hx := ⟨h.smul hx.1 _, ha.smul hx.2⟩
    mono hx hq := ⟨hx.1, hx.2.mono hq⟩
    close hs := ⟨(hs _ (sub_one_lt _)).1, Price.close fun q hq => (hs q hq).2⟩
    bound := And.right
    limit hs hw := ⟨h.limit hs (hw.mono fun _ => And.left), hs.price (hw.mono fun _ => And.right)⟩
  }

theorem wallet_has : h.wallet.Has x ↔ P x :=
  ⟨fun ⟨_, hp⟩ => hp.1, fun hx => let ⟨_, hp⟩ := h.priced hx; ⟨_, hx, hp⟩⟩

end Solid

/-! Analytic calculus on the subspace. No uniform price or joint lift
hypothesis on the curve: prices are locally bounded by the arc theorem
on scalar observations. -/

variable [Arcs E] [Gauze E] [ArcTheory]

namespace Solid

variable {P : E → Prop} (h : Solid P) {f : K → E} (ha : Arc f)
variable (hp : ∀ s ∈ delta, P (f s)) {t : K}
include h ha hp

theorem bounded {r : ℝ} (hr : 0 < r) :
    ∃ p, ∀ s, Price r s → Price p (f s) := by
  obtain ⟨p, hb⟩ := arc_uniform_price (fun e : Eye E K => e.arc ha)
    (fun s hs => let ⟨_, hx⟩ := h.priced (hp s hs); ⟨_, fun e => e.price hx⟩) hr
  exact ⟨p, fun _ hs => Gauze.price (hb _ hs)⟩

private theorem point (ht : t ∈ delta) :
    HasDifZ f t 1 (difZ f t 1) ∧ P (difZ f t 1) := by
  obtain ⟨r, hr, hrt⟩ := mem_delta.mp ht
  obtain ⟨p, hb⟩ := h.bounded ha hp hr
  have key {s : K} (hs : s ∈ delta) : Price r (t + s • mon r) := by
    apply hrt.add
    simpa only [zero_add, smul_eq_mul] using (mem_delta.mp hs).price.mul (.mon r)
  have hg : Engine.ArcBall h.wallet p (fun s => f (t + s • mon r)) :=
    ⟨ha.gcomp (.gline ..) (fun _ hs => (key hs).high hr),
      fun _ hs => ⟨hp _ ((key hs).high hr), hb _ (key hs)⟩⟩
  have hd := (hasDifZ_line_iff.mp (hg.hasDifZ zero_mem_delta)).dir_smul (mon r)⁻¹
  rw [smul_eq_mul, inv_mul_cancel₀ (mon_pos _).ne'] at hd
  rw [hd.difZ]
  exact ⟨hd, h.smul (hg.deriv.bound _ zero_mem_delta).1 _⟩

theorem hasDifZ (ht : t ∈ delta) : HasDifZ f t 1 (difZ f t 1) :=
  (h.point ha hp ht).1

theorem dif (ht : t ∈ delta) : P (difZ f t 1) :=
  (h.point ha hp ht).2

variable {F : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Gauze F]

theorem eye_dif (ht : t ∈ delta) (e : Eye E F) :
    e (difZ f t 1) = difZ (fun s => e (f s)) t 1 :=
  (e.hasDifZ (h.hasDifZ ha hp ht)).difZ.symm

theorem arc_dif : Arc (fun s => difZ f s 1) :=
  Gauze.arc fun e =>
    ((e.arc ha).hol.arc_difZ .delta .id (.const 1) (fun _ => id)).congr
      fun _ ht => (h.eye_dif ha hp ht e).symm

theorem iter (n : ℕ) :
    Arc (fun s => iterZ n f s (fun _ => 1)) ∧
    ∀ s ∈ delta, P (iterZ n f s (fun _ => 1)) := by
  induction n with
  | zero => simp only [iterZ_zero]; exact ⟨ha, hp⟩
  | succ n ih =>
    simp only [iterZ_succ]
    exact ⟨h.arc_dif ih.1 ih.2, fun _ => h.dif ih.1 ih.2⟩

theorem coeff (n : ℕ) : P (coeffZ f n) :=
  h.smul ((h.iter ha hp n).2 _ zero_mem_delta) _

theorem eye_iter (ht : t ∈ delta) (n : ℕ) (e : Eye E F) :
    e (iterZ n f t (fun _ => 1)) = iterZ n (fun s => e (f s)) t (fun _ => 1) := by
  induction n generalizing t with
  | zero => rw [iterZ_zero, iterZ_zero]
  | succ n ih =>
    obtain ⟨ha', hp'⟩ := h.iter ha hp n
    rw [iterZ_succ, iterZ_succ, h.eye_dif ha' hp' ht]
    exact difZ_congr ((mem_nhdsZ.mpr (WideZ.delta.near ht)).mono fun _ => ih) _

theorem eye_coeff (n : ℕ) (e : Eye E F) :
    e (coeffZ f n) = coeffZ (fun s => e (f s)) n := by
  rw [coeffZ, e.smul, h.eye_iter ha hp zero_mem_delta]
  rfl

end Solid

end

variable [Request] [Design] [Block] [Loom]

/-! ## Crop on word sums -/

/-- A finite measure that agrees with `gridZ` on short support. -/
abbrev readZ : MeasureZ Word := gridBoxZ (fun _ => -Loom.L) (fun _ => Loom.L)

section
variable {w : Word}

theorem gridZ_word {w : Word} : w ∈ gridZ.set ↔ IntWord w :=
  ⟨fun h j => h ⟨j, ()⟩, fun h i => h i.1⟩

theorem int_readZ (hw : w ∈ readZ.set) : IntWord w := gridZ_word.mp hw.1

theorem Short.mem_readZ (h : Short w) : w ∈ readZ.set :=
  ⟨gridZ_word.mpr h.int, fun i => (abs_le.mp (h.lt i.1).le).1,
    fun i => (abs_le.mp (h.lt i.1).le).2⟩

variable [IntegrationTheory]

theorem mass_readZ : Price 0 readZ.mass := by
  have h : 0 ≤ Loom.L.floor := IntK.zero.le_floor_iff.mpr Loom.L_pos.le
  have p : Price 0 Loom.L.floor := Loom.L_price.of_abs_le (by
    rw [abs_of_nonneg h, abs_of_pos Loom.L_pos]; exact K.floor_le _)
  let : Fintype (Cart.Index Word) := Fintype.ofFinite _
  rw [readZ, gridBoxZ_mass, ← Finset.sum_const_zero (s := Finset.univ (α := Cart.Index Word))]
  apply Price.prod
  intro i _
  change Price 0 (max 0 (Loom.L.floor + (- -Loom.L).floor + 1))
  rw [neg_neg, max_eq_right (add_nonneg (add_nonneg h h) zero_le_one)]
  exact (p.add p).add .one

theorem gridZ_eq_readZ {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] {f : Word → B}
    (hf : LiftsOn f {w | IntWord w}) (hs : ∀ w, IntWord w → f w ≠ 0 → Short w) :
    integralZ gridZ f = integralZ readZ f :=
  gridZ_eq_gridBoxZ (hf.mono fun _ => gridZ_word.mp)
    (fun w hw hn => (hs w (gridZ_word.mp hw) hn).mem_readZ)

end

/-! ## Geometry and subspaces -/

namespace Canopy

/-- Geometry for tight subspaces. -/
structure Ready (C : Canopy) (ext : Bool) (p : ℝ) : Prop where
  tier : Tier p
  base : ∃ b, C.Basic b ∧ ext ≤ b
  fits : C.Fits p

/-- Geometry for divided data: satellite only needs to fit
at full width. -/
structure Buffered (C : Canopy) (ext : Bool) (p : ℝ) : Prop where
  tier : Tier p
  base : ∃ b, C.Basic b ∧ ext ≤ b
  full : C.Fits 1.1
  low : C.drop.Fits p

/-- Very close canopy parameters. -/
structure Matched (C D : Canopy) : Prop where
  flag : C.flag = D.flag
  frame : Price 10 (C.frm.1 - D.frm.1)
  time (i : Clr) : C.flag i ≠ 0 → Price 10 (C.τ i - D.τ i)
  radius (i : Clr) : C.flag i ≠ 0 → Price 10 (C.b i - D.b i)
  freq (i : Clr) : C.flag i ≠ 0 → Price 10 (C.f i - D.f i)

def rotate (C : Canopy) (r : KS3) : Canopy := { C with frm := r * C.frm }

/-- Action about the center axis with constant frequency data. -/
structure Axle (C : Canopy) (r : KS3) : Prop where
  coax : ∃ t, r * C.frm = C.frm * KS3.az t
  const (i : Clr) : C.flag i ≠ 0 → ∀ z, C.f i z = C.f i 0

variable {C D : Canopy} {prim ext : Bool} {p : ℝ} {w : Word}

theorem Valid.ready (h : C.Valid prim p) (ht : Tier p) (he : ext ≤ prim) :
    C.Ready ext p :=
  ⟨ht, ⟨prim, h.basic, he⟩, h.fits⟩

theorem Ready.rowPair (h : C.Ready ext p) (hw : C.Positive w) :
    Pack.RowPair p (C.row false w) (C.row ext w) := by
  obtain ⟨b, hb, he⟩ := h.base
  have hg := hb.rowGood h.tier h.fits hw
  cases ext
  · exact (hg false).refl
  · have : b = true := by exact le_antisymm le_top he
    subst b
    exact ⟨hg false, hg true, rfl, hb.row_gap hw.1⟩

theorem Matched.symm (h : C.Matched D) : D.Matched C :=
  ⟨h.flag.symm, h.frame.sub_symm, fun i hi => (h.time i (h.flag.symm ▸ hi)).sub_symm,
    fun i hi => (h.radius i (h.flag.symm ▸ hi)).sub_symm,
    fun i hi => (h.freq i (h.flag.symm ▸ hi)).sub_symm⟩

/-! ### Dropping the satellite -/

@[simp] theorem drop_flag_zero (C : Canopy) : C.drop.flag 0 = 0 :=
  Function.update_self 0 0 C.flag

theorem drop_flag {i} (hi : i ≠ 0) : C.drop.flag i = C.flag i :=
  Function.update_of_ne hi ..

private theorem flag_eq {i} (hi : C.drop.flag i ≠ 0) : C.drop.flag i = C.flag i :=
  drop_flag (fun e => hi (e ▸ drop_flag_zero C))

theorem active_drop {i} (hi : C.drop.flag i ≠ 0) : C.flag i ≠ 0 :=
  (flag_eq hi) ▸ hi

theorem shot_drop : C.drop.Shot w ↔ C.Shot w ∧ w 0 = 0 := by
  constructor
  · intro h
    have hs : w 0 = 0 := by
      by_contra hn
      exact (h.uses hn).2.1 (drop_flag_zero C)
    obtain ⟨i, hwi, hi, he⟩ := h.2
    refine ⟨⟨h.1, i, hwi, active_drop hi, fun j hwj => ?_⟩, hs⟩
    rw [← flag_eq hi, ← flag_eq (h.uses hwj).2.1]
    exact he j hwj
  · rintro ⟨⟨hw, i, hwi, hi, he⟩, hs⟩
    have hf {j} (hj : w j ≠ 0) : C.drop.flag j = C.flag j :=
      drop_flag (fun e => hj (e ▸ hs))
    exact ⟨hw, i, hwi, (hf hwi).symm ▸ hi, fun j hj => by rw [hf hj, hf hwi, he j hj]⟩

theorem positive_drop : C.drop.Positive w ↔ C.Positive w ∧ w 0 = 0 := by
  rw [Positive, shot_drop, and_right_comm]
  rfl

theorem drop_G (hs : w 0 = 0) : C.drop.G w = C.G w := by
  funext z
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp only [hi, hs, zero_mul]
  · rw [impact, drop_flag hi]; rfl

theorem drop_row (hs : w 0 = 0) (e : Bool) : C.drop.row e w = C.row e w := by
  rw [row, extRatio, drop_G hs]
  rfl

theorem Basic.drop (h : C.Basic prim) : C.drop.Basic prim where
  flag_int i := by
    by_cases hi : i = 0
    · rw [hi, drop_flag_zero]; exact .zero
    · rw [drop_flag hi]; exact h.flag_int i
  b_pos hi := h.b_pos (active_drop hi)
  b_price hi := h.b_price (active_drop hi)
  τ_price hi := h.τ_price (active_drop hi)
  chamber hi e := by
    have hj := abs_ne_zero.mp (e ▸ abs_ne_zero.mpr hi)
    rw [flag_eq hi, flag_eq hj] at e
    exact h.chamber (active_drop hi) e
  f_pos hi := h.f_pos (active_drop hi)
  f_period hi := h.f_period (active_drop hi)
  f_ratio hi := h.f_ratio (active_drop hi)
  f_lip hi := h.f_lip (active_drop hi)
  F_ratio hw := h.F_ratio (shot_drop.mp hw).1
  F_span hw := h.F_span (shot_drop.mp hw).1
  G_span hw z := by
    obtain ⟨hw', hs⟩ := shot_drop.mp hw
    rw [drop_G hs]
    exact h.G_span hw' z
  one_chamber hp i j hi hj := by
    rw [flag_eq hi, flag_eq hj]
    exact h.one_chamber hp i j (active_drop hi) (active_drop hj)
  f_const hp i hi := h.f_const hp i (active_drop hi)
  same_scale hp i j hi hj := h.same_scale hp i j (active_drop hi) (active_drop hj)
  single hp i j hi e := by
    have hj : C.drop.flag j ≠ 0 := e ▸ hi
    rw [flag_eq hi, flag_eq hj] at e
    exact h.single hp i j (active_drop hi) e
  τ_exact hp i hi := h.τ_exact hp i (active_drop hi)
  τ_apart hp i j hi hj ne := by
    rw [flag_eq hi, flag_eq hj] at ne
    exact h.τ_apart hp i j (active_drop hi) (active_drop hj) ne

theorem Fits.drop (h : C.Fits p) : C.drop.Fits p :=
  ⟨fun hi => h.upper (active_drop hi), fun hi => h.lower (active_drop hi)⟩

theorem Matched.drop (h : C.Matched D) : C.drop.Matched D.drop :=
  ⟨congrArg (fun f => Function.update f 0 0) h.flag, h.frame,
    fun i hi => h.time i (active_drop hi), fun i hi => h.radius i (active_drop hi),
    fun i hi => h.freq i (active_drop hi)⟩

theorem Ready.buffered (h : C.Ready ext p) : C.Buffered ext p :=
  ⟨h.tier, h.base, h.fits.mono h.tier.2, h.fits.drop⟩

theorem Buffered.wide {q} (h : C.Buffered ext p) (ht : Tier q) (hf : C.Fits q) :
    C.Ready ext q :=
  ⟨ht, h.base, hf⟩

theorem Buffered.top (h : C.Buffered ext p) : C.Ready ext 1.1 :=
  h.wide ⟨by norm_num, le_rfl⟩ h.full

theorem Buffered.drop (h : C.Buffered ext p) : C.drop.Ready ext p :=
  let ⟨_, hb, he⟩ := h.base
  ⟨h.tier, ⟨_, hb.drop, he⟩, h.low⟩

/-! ### Left rotations -/

variable (r : KS3)

theorem Basic.rotate (h : C.Basic prim) : (C.rotate r).Basic prim :=
  { h with }

theorem Fits.rotate (h : C.Fits p) : (C.rotate r).Fits p :=
  { h with }

theorem rotate_fits : (C.rotate r).Fits p ↔ C.Fits p :=
  ⟨fun h => { h with }, fun h => h.rotate r⟩

theorem Ready.rotate (h : C.Ready ext p) : (C.rotate r).Ready ext p :=
  let ⟨_, hb, he⟩ := h.base
  ⟨h.tier, ⟨_, hb.rotate r, he⟩, h.fits.rotate r⟩

theorem Buffered.rotate (h : C.Buffered ext p) : (C.rotate r).Buffered ext p :=
  let ⟨_, hb, he⟩ := h.base
  ⟨h.tier, ⟨_, hb.rotate r, he⟩, h.full.rotate r, h.low.rotate r⟩

/-! ### Validity -/

theorem Generic.drop (h : C.Generic) : C.drop.Generic :=
  let ⟨e, he⟩ := h
  ⟨e, he.restrict (fun _ hi => congrArg _ (flag_eq hi)) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem Valid.drop (h : C.Valid prim p) : C.drop.Valid prim p :=
  ⟨h.basic.drop, h.fits.drop, fun hp => (h.generic hp).drop⟩

theorem Generic.rotate (h : C.Generic) : (C.rotate r).Generic :=
  let ⟨e, he⟩ := h
  ⟨e, he.restrict (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem Valid.rotate (h : C.Valid prim p) : (C.rotate r).Valid prim p :=
  ⟨h.basic.rotate r, h.fits.rotate r, fun hp => (h.generic hp).rotate r⟩

end Canopy

namespace Tray

def rotate (plate : Tray) (r : KS3) : Tray := fun i => (plate i).rotate r

abbrev Ready (plate : Tray) (ext : Bool) (p : ℝ) : Prop :=
  ∀ i, (plate i).Ready (ext && decide (i = 0)) p

abbrev Buffered (plate : Tray) (ext : Bool) (p : ℝ) : Prop :=
  ∀ i, (plate i).Buffered (ext && decide (i = 0)) p

end Tray

/-! ## A coarse common subspace -/

structure Sheaf.Plain (x : Sheaf) : Prop where
  lifts : Sheaf.Lifts x
  short {w} : x w ≠ 0 → Short w
  band (w) : Pack.RadBand 10 (x w)

structure Bank.Plain (x : Bank) : Prop where
  lifts : Bank.Lifts x
  site (i : Site) : Sheaf.Plain (x i)

/-- Tight, supported at the active cells of the grid. -/
structure Bank.MatchGrid (g : Grid) (plate : Tray) (ext : Bool) (p : ℝ) (x : Bank) : Prop where
  tier : Tier p
  valid : g.Valid plate p
  absent (i : Site) : g.u i = 0 → x i = 0
  tight : Bank.Tight plate ext p x

theorem Bank.MatchGrid.ready {g : Grid} {plate : Tray} {ext : Bool} {p : ℝ} {x : Bank}
    (h : Bank.MatchGrid g plate ext p x) (i : Site) (hi : g.u i ≠ 0) :
    (plate i).Ready (ext && decide (i = 0)) p :=
  (h.valid i hi).ready h.tier (by cases ext <;> cases decide (i = 0) <;> decide)

/-- Discard satellite-charged packets. -/
def Sheaf.unsat (x : Sheaf) : Sheaf := fun w => if w 0 = 0 then x w else 0

/-! ## Helpers on joint lifting

Separate names like `addJ` because `Joint` abbreviates `LiftsOn`. -/

section
variable {X R Y S : Type} [Reps X R] [Reps Y S] {U : Set X} {V : Set Y}

namespace Sheaf

variable {x y : X → Sheaf}

theorem Joint.addJ (hx : Joint x U) (hy : Joint y U) :
    Joint (fun t => x t + y t) U := hx.add hy

theorem Joint.negJ (hx : Joint x U) : Joint (fun t => -x t) U := hx.neg

theorem Joint.subJ (hx : Joint x U) (hy : Joint y U) :
    Joint (fun t => x t - y t) U := hx.sub hy

theorem Joint.smulJ (hx : Joint x U) {a : X → K} (ha : LiftsOn a U) :
    Joint (fun t => a t • x t) U :=
  LiftsOn.smul (ha.comp LiftsOn.id.fst (fun _ h => h.1)) hx

theorem Joint.compJ (hx : Joint x U) {f : Y → X} (hf : LiftsOn f V)
    (hm : Set.MapsTo f V U) : Joint (fun t => x (f t)) V :=
  hx.comp ((hf.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd) (fun _ h => ⟨hm h.1, h.2⟩)

theorem Joint.liftsVal (hx : Joint x U) {t} (ht : t ∈ U) : Sheaf.Lifts (x t) :=
  hx.comp (.pair (.const t) .id) (fun _ h => ⟨ht, h⟩)

theorem Lifts.joint {y : Sheaf} (hy : Sheaf.Lifts y) : Joint (fun _ => y) U :=
  hy.comp LiftsOn.id.snd (fun _ h => h.2)

end Sheaf

namespace Bank

variable {x y : X → Bank}

theorem Joint.addJ (hx : Joint x U) (hy : Joint y U) :
    Joint (fun t => x t + y t) U := hx.add hy

theorem Joint.negJ (hx : Joint x U) : Joint (fun t => -x t) U := hx.neg

theorem Joint.subJ (hx : Joint x U) (hy : Joint y U) :
    Joint (fun t => x t - y t) U := hx.sub hy

theorem Joint.smulJ (hx : Joint x U) {a : X → K} (ha : LiftsOn a U) :
    Joint (fun t => a t • x t) U :=
  LiftsOn.smul (ha.comp LiftsOn.id.fst (fun _ h => h.1)) hx

theorem Joint.compJ (hx : Joint x U) {f : Y → X} (hf : LiftsOn f V)
    (hm : Set.MapsTo f V U) : Joint (fun t => x (f t)) V :=
  hx.comp ((hf.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd) (fun _ h => ⟨hm h.1, h.2⟩)

theorem Joint.liftsVal (hx : Joint x U) {t} (ht : t ∈ U) : Bank.Lifts (x t) :=
  hx.comp (.pair (.const t) .id) (fun _ h => ⟨ht, h⟩)

theorem Lifts.joint {y : Bank} (hy : Bank.Lifts y) : Joint (fun _ => y) U :=
  hy.comp LiftsOn.id.snd (fun _ h => h.2)

end Bank

theorem Bank.Joint.atSite {x : X → Bank} (hx : Bank.Joint x U)
    {i : X → Site} (hi : LiftsOn i U) :
    Sheaf.Joint (fun t => x t (i t)) U :=
  hx.comp (.pair (.fst .id) (.pair (hi.comp (.fst .id) (fun _ h => h.1)) (.snd .id)))
    (fun _ h => h)

theorem Bank.Lifts.bySite {x : Bank} (hx : Bank.Lifts x) :
    Sheaf.Joint x Set.univ :=
  hx.mono (fun _ h => h.2)

theorem Bank.Joint.uncurryJ {x : X → Bank} (hx : Bank.Joint x U) :
    Sheaf.Joint (Function.uncurry x) (Prod.fst ⁻¹' U) :=
  hx.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) (fun _ h => h)

theorem Sheaf.Joint.atWord {x : X → Sheaf} (hx : Sheaf.Joint x U)
    {w : X → Word} (hw : LiftsOn w U) (hi : ∀ t ∈ U, IntWord (w t)) :
    Pack.LiftPacket (fun t => x t (w t)) U :=
  hx.comp (.pair (.fst .id) (.pair (hw.comp (.fst .id) (fun _ h => h)) (.snd .id)))
    (fun _ h => ⟨h, hi _ h⟩)

theorem Sheaf.Joint.uncurryJ {x : X → Sheaf} (hx : Sheaf.Joint x U) :
    Pack.LiftPacket (Function.uncurry x) {p | p.1 ∈ U ∧ IntWord p.2} :=
  hx.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) (fun _ h => h)

end

/-! ## Bundles for algebra -/

namespace Sheaf

/-- Subspace laws with multiplication by label-dependent scalars. -/
structure AlgebraLaws (P : Sheaf → Prop) : Prop where
  zero : P 0
  add {x y} : P x → P y → P (x + y)
  scaleC {x} : P x → ∀ {a : Word → KC}, LiftsOn a {w | IntWord w} →
    P (fun w => a w • x w)

namespace AlgebraLaws

variable {P : Sheaf → Prop} (h : AlgebraLaws P) {x y : Sheaf}
include h

theorem scale (hx : P x) {a : Word → K} (ha : LiftsOn a {w | IntWord w}) :
    P (fun w => a w • x w) :=
  (show (fun w => (a w : KC) • x w) = _ from
    by funext w; exact algebraMap_smul KC _ _) ▸ h.scaleC hx ha.ofK

theorem smul (hx : P x) (a : K) : P (a • x) := h.scale hx (.const a)

theorem smulC (hx : P x) (a : KC) : P (a • x) := h.scaleC hx (.const a)

theorem neg (hx : P x) : P (-x) := by
  rw [← neg_one_smul K]
  exact h.smul hx _

theorem sub (hx : P x) (hy : P y) : P (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

end AlgebraLaws
end Sheaf

namespace Bank

/-- Subspace laws with multiplication by label-dependent scalars. -/
structure AlgebraLaws (P : Bank → Prop) : Prop where
  zero : P 0
  add {x y} : P x → P y → P (x + y)
  scaleC {x} : P x → ∀ {a : Site × Word → KC}, LiftsOn a {w | IntWord w.2} →
    P (fun i w => a (i,w) • x i w)

namespace AlgebraLaws

variable {P : Bank → Prop} (h : AlgebraLaws P) {x y : Bank}
include h

theorem scale (hx : P x) {a : Site × Word → K} (ha : LiftsOn a {w | IntWord w.2}) :
    P (fun i w => a (i,w) • x i w) :=
  (show (fun i w => (a (i,w) : KC) • x i w) = _ from
    by funext i w; exact algebraMap_smul KC _ _) ▸ h.scaleC hx ha.ofK

theorem smul (hx : P x) (a : K) : P (a • x) := h.scale hx (.const a)

theorem smulC (hx : P x) (a : KC) : P (a • x) := h.scaleC hx (.const a)

theorem neg (hx : P x) : P (-x) := by
  rw [← neg_one_smul K]
  exact h.smul hx _

theorem sub (hx : P x) (hy : P y) : P (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

end AlgebraLaws
end Bank

/-! ## Bundles for actions -/

section
variable {X : Type} [AddCommGroup X] [Module KC X]

structure LinearPackets (P : X → Prop) (T : X → X) : Prop where
  zero : T 0 = 0
  add {x y} : P x → P y → T (x + y) = T x + T y
  smulC {x} : P x → ∀ a : KC, T (a • x) = a • T x

variable {P : X → Prop} {T : X → X} {x y : X}
variable [Module K X] [IsScalarTower K KC X]

omit [Loom] in
theorem LinearPackets.smul (h : LinearPackets P T) (hx : P x) (a : K) : T (a • x) = a • T x := by
  rw [← algebraMap_smul KC, h.smulC hx, algebraMap_smul]

end

open scoped Matrix

namespace Sheaf

/-- Preservation of the subspace by the infinitesimal actions,
and also by the group action for rotations near enough the identity. -/
structure Retention (P : Sheaf → Prop) (x : Sheaf) : Prop where
  time (u) : P (rTime u x)
  spin (a) : P (rTurn a x)
  freq (φ) : P (rPhase φ x)
  near {r : KS3} : Price 10 (r.1 - (1 : KS3).1) → ∀ φ, P (act r φ x)

/-- Price estimates with input price p. -/
structure ActionPrice (p : ℝ) (x : Sheaf) : Prop where
  time {u} : Price 0 u → Price (p - 100) (rTime u x)
  timeDiff {q u} : Price q u → Price (p + 2*q - 100) (rTime u x - rTime 0 x)
  spin {q a} : Price q a → Price (p + q - 100) (rTurn a x)
  freq {q φ} : Price q φ → Price (p + q) (rPhase φ x)
  az {q θ} : 100 ≤ q → Price q θ → Price (p + q - 100) (act (KS3.az θ) 0 x - x)

/-- Rotation identities on a plain input. -/
structure RotationLaws (x : Sheaf) : Prop where
  time (r φ u) : act r φ (rTime u x) = rTime u (act r φ x)
  spin (r φ a) :
    act r φ (rTurn a x) = rTurn (KS3.rotate r *ᵥ a) (act r φ x)
  freq (r φ ψ) : act r φ (rPhase ψ x) = rPhase ψ (act r φ x)
  hasDifZ_exp (a : Fin 3 → K) (φ : Word) :
    HasDifZ (fun t : K => act (KS3.exp ((t/2) • a)) (t • φ) x) 0 1
      (rTurn a x + rPhase φ x)
  hasDifZ_az (φ : Word) :
    HasDifZ (fun t : K => act (KS3.az t) (t • φ) x) 0 1
      (rTurn (arr3 0 0 1) x + rPhase φ x)

structure ActionJoint {X R : Type} [Reps X R] (x : X → Sheaf) (U : Set X) : Prop where
  time {u} : LiftsOn u U → Joint (fun t => rTime (u t) (x t)) U
  spin {a} : LiftsOn a U → Joint (fun t => rTurn (a t) (x t)) U
  freq {φ} : LiftsOn φ U → Joint (fun t => rPhase (φ t) (x t)) U

structure ActionArc (x : K → Sheaf) : Prop where
  time {u} : Arc u → Arc (fun t => rTime (u t) (x t))
  spin {a} : Arc a → Arc (fun t => rTurn (a t) (x t))
  freq {φ} : Arc φ → Arc (fun t => rPhase (φ t) (x t))
  motion {r : K → KS3} {φ} : Arc (fun t => (r t).1) → Arc φ →
    (∀ t ∈ delta, High 100 ((r t).1 - (r 0).1)) →
    (∀ t ∈ delta, High 0 (φ t - φ 0)) →
    Arc (fun t => act (r t) (φ t) (x t))

end Sheaf

namespace Bank

/-- Preservation of the subspace by the infinitesimal actions,
and also by the group action for rotations near enough the identity. -/
structure Retention (P : Bank → Prop) (x : Bank) : Prop where
  time {g : Grid} {k} : g.Reg k → P (rTime g x)
  divU {g : Grid} {k} : g.Reg k → P (g.divU x)
  phase (φ) : P (Bank.phase φ x)
  spin (a) : P (rTurn a x)
  freq (φ) : P (rPhase φ x)
  near {r : KS3} : Price 10 (r.1 - (1 : KS3).1) → ∀ φ, P (act r φ x)

/-- Price estimates with input price p. -/
structure ActionPrice (p : ℝ) (x : Bank) : Prop where
  time {g : Grid} {k} : g.Reg k → Price (p - 100 - k) (rTime g x)
  divU {g : Grid} {k} : g.Reg k → Price (p - k) (g.divU x)
  spin {q a} : Price q a → Price (p + q - 100) (rTurn a x)
  freq {q φ} : Price q φ → Price (p + q) (rPhase φ x)
  az {q θ} : 100 ≤ q → Price q θ → Price (p + q - 100) (act (KS3.az θ) 0 x - x)

/-- Rotation identities on a plain input. -/
structure RotationLaws (x : Bank) : Prop where
  time (r φ u) : act r φ (rTime u x) = rTime u (act r φ x)
  spin (r φ a) :
    act r φ (rTurn a x) = rTurn (KS3.rotate r *ᵥ a) (act r φ x)
  freq (r φ ψ) : act r φ (rPhase ψ x) = rPhase ψ (act r φ x)
  hasDifZ_exp (a : Fin 3 → K) (φ : Phase) :
    HasDifZ (fun t : K => act (KS3.exp ((t/2) • a)) (t • φ) x) 0 1
      (rTurn a x + rPhase φ x)
  hasDifZ_az (φ : Phase) :
    HasDifZ (fun t : K => act (KS3.az t) (t • φ) x) 0 1
      (rTurn (arr3 0 0 1) x + rPhase φ x)

structure ActionJoint {X R : Type} [Reps X R] (x : X → Bank) (U : Set X) : Prop where
  time {g : X → Grid} : Grid.Joint g U → ∀ {k}, (∀ t ∈ U, (g t).Reg k) →
    Joint (fun t => rTime (g t) (x t)) U
  divU {g : X → Grid} : Grid.Joint g U → ∀ {k}, (∀ t ∈ U, (g t).Reg k) →
    Joint (fun t => (g t).divU (x t)) U
  spin {a} : LiftsOn a U → Joint (fun t => rTurn (a t) (x t)) U
  freq {φ} : LiftsOn φ U → Joint (fun t => rPhase (φ t) (x t)) U

structure ActionArc (x : K → Bank) : Prop where
  time {g} : Grid.GapArc g → Arc (fun t => rTime (g t) (x t))
  divU {g} : Grid.GapArc g → Arc (fun t => (g t).divU (x t))
  spin {a} : Arc a → Arc (fun t => rTurn (a t) (x t))
  freq {φ} : Arc φ → Arc (fun t => rPhase (φ t) (x t))
  motion {r : K → KS3} {φ} : Arc (fun t => (r t).1) → Arc φ →
    (∀ t ∈ delta, High 100 ((r t).1 - (r 0).1)) →
    (∀ t ∈ delta, High 0 (φ t - φ 0)) →
    Arc (fun t => act (r t) (φ t) (x t))

end Bank

/-! ## Elementary laws -/

/-- Internal: assembly users ask for the *single* class `FitTheory`. -/
class FitKit.Core : Prop where
  -- Tubes
  Canopy_Tube_zero {C : Canopy} {e p w} : C.Tube e p w 0
  Canopy_Tube_add {C : Canopy} {e p w x y} :
    C.Tube e p w x → C.Tube e p w y → C.Tube e p w (x + y)
  Canopy_Tube_smulC {C : Canopy} {e p w x} :
    C.Tube e p w x → ∀ a : KC, C.Tube e p w (a • x)
  Canopy_Tube_mono {C : Canopy} {e p w x} :
    C.Tube e p w x → ∀ {q}, p ≤ q → C.Tube e q w x
  Canopy_Tube_extend {C : Canopy} {e p w x} :
    C.Tube e p w x → ∀ {e'}, e ≤ e' → C.Tube e' p w x
  Canopy_tube_single {C : Canopy} {p w x} :
    C.Tube false p w x ↔ Pack.Tube p (C.row false w) x

  -- Nearby canopy transport
  Canopy_Matched_fits {C D : Canopy} {prim p} :
    C.Matched D → C.Basic prim → Tier p → C.Fits p → D.Fits p
  Canopy_Matched_positive {C D : Canopy} {e p w} :
    C.Matched D → C.Ready e p → C.Positive w → D.Positive w
  Canopy_Matched_rows {C D : Canopy} {e p w} :
    C.Matched D → C.Ready e p → D.Ready e p → C.Positive w →
    ∀ b, Pack.RowNear p (C.row b w) (D.row b w)

  Canopy_Tube_transport {C D : Canopy} {e p w x} :
    C.Tube e p w x → C.Ready e p → D.Ready e p → C.Positive w → C.Matched D →
    D.Tube e p w x
  Canopy_Tube_band {C : Canopy} {e p w x} :
    C.Tube e p w x → C.Ready e p → C.Positive w → Pack.RadBand p x
  band_zero {p : ℝ} : Pack.RadBand p 0
  Sheaf_plainAlgebra : Sheaf.AlgebraLaws Sheaf.Plain
  Sheaf_solid_plain : Solid Sheaf.Plain
  Bank_solid_plain : Solid Bank.Plain
  Canopy_Ready_solid {C : Canopy} {e p w} :
    C.Ready e p → C.Positive w → Solid (C.Tube e p w)

alias Canopy.Ready.solid := FitKit.Core.Canopy_Ready_solid
alias Sheaf.solid_plain := FitKit.Core.Sheaf_solid_plain
alias Bank.solid_plain := FitKit.Core.Bank_solid_plain
alias Canopy.Tube.zero := FitKit.Core.Canopy_Tube_zero
alias Canopy.Tube.add := FitKit.Core.Canopy_Tube_add
alias Canopy.Tube.smulC := FitKit.Core.Canopy_Tube_smulC
alias Canopy.Tube.mono := FitKit.Core.Canopy_Tube_mono
alias Canopy.Tube.extend := FitKit.Core.Canopy_Tube_extend
alias Canopy.tube_single := FitKit.Core.Canopy_tube_single
alias Canopy.Matched.fits := FitKit.Core.Canopy_Matched_fits
alias Canopy.Matched.positive := FitKit.Core.Canopy_Matched_positive
alias Canopy.Matched.rows := FitKit.Core.Canopy_Matched_rows
alias Canopy.Tube.transport := FitKit.Core.Canopy_Tube_transport
alias Canopy.Tube.band := FitKit.Core.Canopy_Tube_band
alias Sheaf.plainAlgebra := FitKit.Core.Sheaf_plainAlgebra

namespace Bank

private theorem assemble {P : Site → Sheaf → Prop}
    (h : ∀ i, Sheaf.AlgebraLaws (P i)) {Q : Bank → Prop}
    (iffQ : ∀ x, Q x ↔ (∀ i, P i (x i)) ∧ Bank.Lifts x) :
    AlgebraLaws Q where
  zero := (iffQ _).mpr ⟨fun i => (h i).zero, LiftsOn.const 0⟩
  add hx hy := by
    obtain ⟨hx, hxl⟩ := (iffQ _).mp hx
    obtain ⟨hy, hyl⟩ := (iffQ _).mp hy
    exact (iffQ _).mpr ⟨fun i => (h i).add (hx i) (hy i), hxl.add hyl⟩
  scaleC := by
    intro x hx a ha
    obtain ⟨hx, hxl⟩ := (iffQ _).mp hx
    refine (iffQ _).mpr ⟨fun i => ?_, ?_⟩
    · exact (h i).scaleC (hx i) (ha.comp (.pair (.const i) .id) (fun _ h => h))
    · exact LiftsOn.smul (ha.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ h => h)) hxl

end Bank

omit [Loom] in
private theorem suppAdd {x y : Rad} {P : Prop}
    (hx : x ≠ 0 → P) (hy : y ≠ 0 → P) (h : x+y ≠ 0) : P := by
  by_cases hz : x = 0
  · exact hy (by simpa only [hz, zero_add] using h)
  · exact hx hz

omit [Loom] in
private theorem suppSmul {x : Rad} {a : KC} {P : Prop}
    (hx : x ≠ 0 → P) (h : a • x ≠ 0) : P :=
  hx (fun e => h (by rw [e, smul_zero]))

section
variable [FitKit.Core]

theorem Sheaf.tightAlgebra {C : Canopy} {ext : Bool} {p : ℝ} :
    Sheaf.AlgebraLaws (Sheaf.Tight C ext p) where
  zero := ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => rfl,
    fun _ => .zero, LiftsOn.const 0⟩
  add hx hy :=
    ⟨fun h => suppAdd hx.shot hy.shot h, fun h => suppAdd hx.odd hy.odd h,
      fun w => congrArg₂ (· + ·) (hx.flip w) (hy.flip w),
      fun w => (hx.tube w).add (hy.tube w), hx.lifts.add hy.lifts⟩
  scaleC {_} hx {a} ha :=
    ⟨fun h => suppSmul hx.shot h, fun h => suppSmul hx.odd h,
      fun w => congrArg (a w • ·) (hx.flip w), fun w => (hx.tube w).smulC _,
      LiftsOn.smul (ha.comp (.fst .id) (fun _ h => h)) hx.lifts⟩

theorem Bank.tightAlgebra {plate : Tray} {ext : Bool} {p : ℝ} :
    Bank.AlgebraLaws (Bank.Tight plate ext p) :=
  Bank.assemble (fun _ => Sheaf.tightAlgebra)
    (fun _ => ⟨fun h => ⟨h.site, h.lifts⟩, fun h => ⟨h.1, h.2⟩⟩)

theorem Sheaf.fitsAlgebra {C : Canopy} {ext : Bool} {p : ℝ} :
    Sheaf.AlgebraLaws (Sheaf.Fits C ext p) where
  zero := ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => rfl,
    fun _ _ _ _ => .zero, LiftsOn.const 0⟩
  add hx hy :=
    ⟨fun h => suppAdd hx.shot hy.shot h, fun h => suppAdd hx.odd hy.odd h,
      fun w => congrArg₂ (· + ·) (hx.flip w) (hy.flip w),
      fun w q hq hr => (hx.tube w q hq hr).add (hy.tube w q hq hr), hx.lifts.add hy.lifts⟩
  scaleC {_} hx {a} ha :=
    ⟨fun h => suppSmul hx.shot h, fun h => suppSmul hx.odd h,
      fun w => congrArg (a w • ·) (hx.flip w), fun w q hq hr => (hx.tube w q hq hr).smulC _,
      LiftsOn.smul (ha.comp (.fst .id) (fun _ h => h)) hx.lifts⟩

theorem Bank.fitsAlgebra {plate : Tray} {ext : Bool} {p : ℝ} :
    Bank.AlgebraLaws (Bank.Fits plate ext p) :=
  Bank.assemble (fun _ => Sheaf.fitsAlgebra)
    (fun _ => ⟨fun h => ⟨h.site, h.lifts⟩, fun h => ⟨h.1, h.2⟩⟩)

theorem Bank.plainAlgebra : Bank.AlgebraLaws Bank.Plain :=
  Bank.assemble (fun _ => Sheaf.plainAlgebra)
    (fun _ => ⟨fun h => ⟨h.site, h.lifts⟩, fun h => ⟨h.2, h.1⟩⟩)

namespace Bank

variable {g : Grid} {plate : Tray} {ext : Bool} {p : ℝ}

theorem matchGridAlgebra (ext : Bool) (ht : Tier p) (hv : g.Valid plate p) :
    AlgebraLaws (MatchGrid g plate ext p) where
  zero := ⟨ht, hv, fun _ _ => rfl, tightAlgebra.zero⟩
  add hx hy :=
    ⟨ht, hv, fun i hi => by rw [Pi.add_apply, hx.absent i hi, hy.absent i hi, add_zero],
      tightAlgebra.add hx.tight hy.tight⟩
  scaleC {_} hx {_} ha :=
    ⟨ht, hv, fun i hi => by funext w; rw [hx.absent i hi]; exact smul_zero _,
      tightAlgebra.scaleC hx.tight ha⟩

theorem MatchGrid.algebra {x} (hx : MatchGrid g plate ext p x) :
    AlgebraLaws (MatchGrid g plate ext p) :=
  matchGridAlgebra ext hx.tier hx.valid

theorem MatchGrid.zero (ht : Tier p) (hv : g.Valid plate p) :
    MatchGrid g plate ext p 0 :=
  (matchGridAlgebra ext ht hv).zero

end Bank

/-! Dot-notation infrastructure -/

namespace Sheaf.Plain
variable {x y : Sheaf}

theorem zero : Plain 0 := plainAlgebra.zero

variable (hx : Plain x)
include hx

theorem add (hy : Plain y) : Plain (x + y) :=
  plainAlgebra.add hx hy

theorem smulC (a : KC) : Plain (a • x) :=
  plainAlgebra.smulC hx a

theorem smul (a : K) : Plain (a • x) :=
  plainAlgebra.smul hx a

theorem neg : Plain (-x) := plainAlgebra.neg hx

theorem sub (hy : Plain y) : Plain (x - y) :=
  plainAlgebra.sub hx hy

end Sheaf.Plain

namespace Sheaf.Tight
variable {C : Canopy} {e : Bool} {p : ℝ} {x y : Sheaf}

theorem zero : Tight C e p 0 := tightAlgebra.zero

variable (hx : Tight C e p x)
include hx

theorem add (hy : Tight C e p y) : Tight C e p (x + y) :=
  tightAlgebra.add hx hy

theorem smulC (a : KC) : Tight C e p (a • x) :=
  tightAlgebra.smulC hx a

theorem smul (a : K) : Tight C e p (a • x) :=
  tightAlgebra.smul hx a

theorem neg : Tight C e p (-x) := tightAlgebra.neg hx

theorem sub (hy : Tight C e p y) : Tight C e p (x - y) :=
  tightAlgebra.sub hx hy

end Sheaf.Tight

namespace Sheaf.Fits
variable {C : Canopy} {e : Bool} {p : ℝ} {x y : Sheaf}

theorem zero : Fits C e p 0 := fitsAlgebra.zero

variable (hx : Fits C e p x)
include hx

theorem add (hy : Fits C e p y) : Fits C e p (x + y) :=
  fitsAlgebra.add hx hy

theorem smulC (a : KC) : Fits C e p (a • x) :=
  fitsAlgebra.smulC hx a

theorem smul (a : K) : Fits C e p (a • x) :=
  fitsAlgebra.smul hx a

theorem neg : Fits C e p (-x) := fitsAlgebra.neg hx

theorem sub (hy : Fits C e p y) : Fits C e p (x - y) :=
  fitsAlgebra.sub hx hy

end Sheaf.Fits

namespace Bank.Plain
variable {x y : Bank}

theorem zero : Plain 0 := plainAlgebra.zero

variable (hx : Plain x)
include hx

theorem add (hy : Plain y) : Plain (x + y) :=
  plainAlgebra.add hx hy

theorem smulC (a : KC) : Plain (a • x) :=
  plainAlgebra.smulC hx a

theorem smul (a : K) : Plain (a • x) :=
  plainAlgebra.smul hx a

theorem neg : Plain (-x) := plainAlgebra.neg hx

theorem sub (hy : Plain y) : Plain (x - y) :=
  plainAlgebra.sub hx hy

end Bank.Plain

namespace Bank.Tight
variable {plate : Tray} {e : Bool} {p : ℝ} {x y : Bank}

theorem zero : Tight plate e p 0 := tightAlgebra.zero

variable (hx : Tight plate e p x)
include hx

theorem add (hy : Tight plate e p y) : Tight plate e p (x + y) :=
  tightAlgebra.add hx hy

theorem smulC (a : KC) : Tight plate e p (a • x) :=
  tightAlgebra.smulC hx a

theorem smul (a : K) : Tight plate e p (a • x) :=
  tightAlgebra.smul hx a

theorem neg : Tight plate e p (-x) := tightAlgebra.neg hx

theorem sub (hy : Tight plate e p y) : Tight plate e p (x - y) :=
  tightAlgebra.sub hx hy

end Bank.Tight

namespace Bank.Fits
variable {plate : Tray} {e : Bool} {p : ℝ} {x y : Bank}

theorem zero : Fits plate e p 0 := fitsAlgebra.zero

variable (hx : Fits plate e p x)
include hx

theorem add (hy : Fits plate e p y) : Fits plate e p (x + y) :=
  fitsAlgebra.add hx hy

theorem smulC (a : KC) : Fits plate e p (a • x) :=
  fitsAlgebra.smulC hx a

theorem smul (a : K) : Fits plate e p (a • x) :=
  fitsAlgebra.smul hx a

theorem neg : Fits plate e p (-x) := fitsAlgebra.neg hx

theorem sub (hy : Fits plate e p y) : Fits plate e p (x - y) :=
  fitsAlgebra.sub hx hy

end Bank.Fits

namespace Bank.MatchGrid
variable {g : Grid} {plate : Tray} {e : Bool} {p : ℝ} {x y : Bank}

variable (hx : MatchGrid g plate e p x)
include hx

theorem add (hy : MatchGrid g plate e p y) : MatchGrid g plate e p (x + y) :=
  hx.algebra.add hx hy

theorem smulC (a : KC) : MatchGrid g plate e p (a • x) :=
  hx.algebra.smulC hx a

theorem smul (a : K) : MatchGrid g plate e p (a • x) :=
  hx.algebra.smul hx a

theorem neg : MatchGrid g plate e p (-x) := hx.algebra.neg hx

theorem sub (hy : MatchGrid g plate e p y) : MatchGrid g plate e p (x - y) :=
  hx.algebra.sub hx hy

end Bank.MatchGrid

/-! ## Width rules -/

namespace Canopy.Tube

variable {C : Canopy} {e : Bool} {p : ℝ} {w : Word} {x y : Rad}

theorem smul (h : C.Tube e p w x) (a : K) : C.Tube e p w (a • x) := by
  rw [← algebraMap_smul KC]
  exact h.smulC _

theorem neg (h : C.Tube e p w x) : C.Tube e p w (-x) := by
  rw [← neg_one_smul K]
  exact h.smul _

theorem sub (hx : C.Tube e p w x) (hy : C.Tube e p w y) : C.Tube e p w (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end Canopy.Tube

theorem Canopy.Matched.mobile {C D : Canopy} {prim : Bool} {p : ℝ} {lam : K}
    (h : C.Matched D) (hc : C.Basic prim) (ht : Tier p) (hm : C.Mobile p lam) :
    D.Mobile p lam :=
  fun hn => ⟨by rw [← h.flag]; exact (hm hn).1, h.fits hc ht (hm hn).2⟩

namespace Sheaf

variable {C D : Canopy} {e e' : Bool} {p q : ℝ} {x : Sheaf}

theorem Tight.fits (h : Tight C e p x) : Fits C e p x :=
  ⟨h.shot, h.odd, h.flip, fun w _ hq _ => (h.tube w).mono hq, h.lifts⟩

theorem Tight.mono (h : Tight C e p x) (hq : p ≤ q) : Tight C e q x :=
  { h with tube := fun w => (h.tube w).mono hq }

theorem Tight.extend (h : Tight C e p x) (he : e ≤ e') : Tight C e' p x :=
  { h with tube := fun w => (h.tube w).extend he }

omit [FitKit.Core] in
theorem Fits.tight (h : Fits C e p x) (hf : C.Fits p) : Tight C e p x :=
  ⟨h.shot, h.odd, h.flip, fun w => h.tube w p le_rfl (.inr hf), h.lifts⟩

omit [FitKit.Core] in
theorem Fits.mono (h : Fits C e p x) (hq : p ≤ q) : Fits C e q x :=
  { h with tube := fun w r hr => h.tube w r (hq.trans hr) }

theorem Fits.extend (h : Fits C e p x) (he : e ≤ e') : Fits C e' p x :=
  { h with tube := fun w q hq hr => (h.tube w q hq hr).extend he }

theorem Tight.rad (h : Tight C e p x) (hc : C.Ready e p) (w : Word) :
    Pack.RadBand p (x w) := by
  by_cases hw : x w = 0
  · rw [hw]; exact FitKit.Core.band_zero
  · exact (h.tube w).band hc (h.shot hw)

theorem Tight.plain (h : Tight C e p x) (hc : C.Ready e p) : Plain x :=
  ⟨h.lifts, fun hn => (h.shot hn).1.1,
    fun w => (h.rad hc w).mono (hc.tier.2.trans (by norm_num))⟩

theorem Fits.plain (h : Fits C e p x) (hc : C.Buffered e p) : Plain x :=
  ((h.mono hc.tier.2).tight hc.full).plain hc.top

theorem Tight.transport (h : Tight C e p x) (hc : C.Ready e p) (hd : D.Ready e p)
    (hm : C.Matched D) : Tight D e p x :=
  ⟨fun hw => hm.positive hc (h.shot hw), h.odd, h.flip, fun w => by
    by_cases hw : x w = 0
    · rw [hw]; exact .zero
    · exact (h.tube w).transport hc hd (h.shot hw) hm, h.lifts⟩

theorem Tight.undrop (h : Tight C.drop e p x) : Tight C e p x where
  shot hw := (Canopy.positive_drop.mp (h.shot hw)).1
  odd := h.odd
  flip := h.flip
  tube w := by
    by_cases hw : x w = 0
    · rw [hw]; exact .zero
    · have hs := (Canopy.positive_drop.mp (h.shot hw)).2
      simpa only [Canopy.Tube, Canopy.drop_row hs] using h.tube w
  lifts := h.lifts

theorem Fits.drop (h : Fits C e p x) (hs : ∀ w, x w ≠ 0 → w 0 = 0) :
    Tight C.drop e p x where
  shot hw := Canopy.positive_drop.mpr ⟨h.shot hw, hs _ hw⟩
  odd := h.odd
  flip := h.flip
  tube w := by
    by_cases hw : x w = 0
    · rw [hw]; exact .zero
    · simpa only [Canopy.Tube, Canopy.drop_row (hs _ hw)] using
        h.tube w p le_rfl (.inl (hs _ hw))
  lifts := h.lifts

omit [FitKit.Core] in
theorem unsat_eq : x.unsat = fun w => (0^satDeg w : K) • x w := by
  funext w
  by_cases hs : w 0 = 0
  · rw [satDeg_eq_zero.mpr hs, pow_zero, one_smul, unsat, ite_eq_left hs]
  · rw [zero_pow (satDeg_eq_zero.not.mpr hs), zero_smul, unsat, ite_eq_right hs]

theorem Fits.unsat (h : Fits C e p x) : Tight C.drop e p x.unsat := by
  apply Fits.drop
  · rw [unsat_eq]
    exact fitsAlgebra.scale h (liftsOn_pow_satDeg.comp (.pair (.const 0) .id) (fun _ h => h))
  · intro w hw
    by_contra hs
    exact hw (ite_eq_right hs)

theorem fits_iff (hc : C.Buffered e p) :
    Fits C e p x ↔
      Tight C.drop e p x.unsat ∧
      ∀ q, p ≤ q → Tier q → C.Fits q → Tight C e q x := by
  refine ⟨fun h => ⟨h.unsat, fun _ hq _ => (h.mono hq).tight⟩, ?_⟩
  rintro ⟨hs, hw⟩
  have ht := hw _ hc.tier.2 hc.top.tier hc.full
  refine ⟨ht.shot, ht.odd, ht.flip, ?_, ht.lifts⟩
  intro w q hq hf
  rcases le_total 1.1 q with hq' | hq'
  · exact (ht.mono hq').tube w
  rcases hf with hz | hf
  · simpa only [unsat, ite_eq_left hz] using (hs.undrop.mono hq).tube w
  · exact (hw q hq ⟨hc.tier.1.trans hq, hq'⟩ hf).tube w

theorem Fits.transport (h : Fits C e p x) (hc : C.Buffered e p) (hd : D.Buffered e p)
    (hm : C.Matched D) : Fits D e p x := by
  apply (fits_iff hd).mpr
  refine ⟨h.unsat.transport hc.drop hd.drop hm.drop, ?_⟩
  intro q hq ht hf
  obtain ⟨_, hb, _⟩ := hd.base
  have hf' := hm.symm.fits hb ht hf
  exact ((h.mono hq).tight hf').transport (hc.wide ht hf') (hd.wide ht hf) hm

end Sheaf

namespace Bank

variable {g : Grid} {plate : Tray} {e e' : Bool} {p q : ℝ} {x : Bank}

omit [Request] [Design] [Block] [Loom] [FitKit.Core] in
private theorem ext_le (he : e ≤ e') (b : Bool) : (e && b) ≤ (e' && b) := by
  cases b <;> simp [he]

theorem Tight.fits (h : Tight plate e p x) : Fits plate e p x :=
  ⟨fun i => (h.site i).fits, h.lifts⟩

omit [FitKit.Core] in
theorem Fits.tight (h : Fits plate e p x) (hf : ∀ i, (plate i).Fits p) :
    Tight plate e p x :=
  ⟨fun i => (h.site i).tight (hf i), h.lifts⟩

theorem Tight.mono (h : Tight plate e p x) (hq : p ≤ q) : Tight plate e q x :=
  ⟨fun i => (h.site i).mono hq, h.lifts⟩

theorem Tight.extend (h : Tight plate e p x) (he : e ≤ e') : Tight plate e' p x :=
  ⟨fun i => (h.site i).extend (ext_le he _), h.lifts⟩

theorem Tight.plain (h : Tight plate e p x) (hc : plate.Ready e p) : Plain x :=
  ⟨h.lifts, fun i => (h.site i).plain (hc i)⟩

omit [FitKit.Core] in
theorem Fits.mono (h : Fits plate e p x) (hq : p ≤ q) : Fits plate e q x :=
  ⟨fun i => (h.site i).mono hq, h.lifts⟩

theorem Fits.extend (h : Fits plate e p x) (he : e ≤ e') : Fits plate e' p x :=
  ⟨fun i => (h.site i).extend (ext_le he _), h.lifts⟩

theorem Fits.plain (h : Fits plate e p x) (hc : plate.Buffered e p) : Plain x :=
  ⟨h.lifts, fun i => (h.site i).plain (hc i)⟩

theorem MatchGrid.plain (h : MatchGrid g plate e p x) : Plain x where
  lifts := h.tight.lifts
  site i := by
    by_cases hi : g.u i = 0
    · rw [h.absent i hi]
      exact .zero
    · exact (h.tight.site i).plain (h.ready i hi)

theorem MatchGrid.extend (h : MatchGrid g plate e p x) (he : e ≤ e') :
    MatchGrid g plate e' p x :=
  { h with tight := h.tight.extend he }

theorem MatchGrid.mono (h : MatchGrid g plate e p x) (hq : p ≤ q) (ht : Tier q) :
    MatchGrid g plate e q x :=
  ⟨ht, h.valid.mono hq, h.absent, h.tight.mono hq⟩

end Bank
end

/-! ## Solidity -/

section
omit [Request] [Design] [Block] [Loom]
variable {X Y : Type} [Sub X] [Prices X] [Sub Y] [Prices Y]

private def Reaches (P : X → Prop) (x : X) : Prop :=
  ∀ a, ∃ y, P y ∧ Price a (x-y)

private theorem Reaches.test {P : X → Prop} {x : X} (h : Reaches P x)
    {Q : Y → Prop} (hq : Pack.ClosedPack Q)
    {f : X → Y} (hf : ∀ y, P y → Q (f y))
    (hp : ∀ {a y}, Price a (x-y) → Price a (f x - f y)) : Q (f x) :=
  hq fun a => let ⟨_, hy, hxy⟩ := h a; ⟨_, hf _ hy, hp hxy⟩

private theorem Reaches.testSelf {P : X → Prop} {x : X} (h : Reaches P x)
    {Q : X → Prop} (hq : Pack.ClosedPack Q)
    (hf : ∀ y, P y → Q y) : Q x :=
  h.test (f := id) hq hf (fun g => g)

end

omit [Request] [Design] [Block] [Loom] in
private theorem closedZero {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] :
    Pack.ClosedPack (fun x : X => x = 0) :=
  fun _ h => eq_of_price fun a => let ⟨_, hz, hp⟩ := h a; hz ▸ hp

section
variable [FitKit.Core]

namespace Sheaf
variable {C : Canopy} {e : Bool} {p : ℝ}

theorem solid_tight (hc : C.Ready e p) : Solid (Tight C e p) where
  zero := .zero
  add := Tight.add
  smul := Tight.smul
  priced h := solid_plain.priced (h.plain hc)
  closed := by
    intro x h
    change Reaches (Tight C e p) x at h
    have mem {w} (hw : x w ≠ 0) : C.Positive w ∧ UnevenWord w := by
      by_contra hn
      exact hw (h.test (f := (· w)) closedZero
        (fun y hy => by_contra fun g => hn ⟨hy.shot g, hy.odd g⟩) (fun g => g w))
    refine ⟨fun hw => (mem hw).1, fun hw => (mem hw).2, fun w => ?_, fun w => ?_,
      (h.testSelf solid_plain.closed (fun _ hy => hy.plain hc)).lifts⟩
    · apply eq_of_price
      intro a
      obtain ⟨y, hy, hp⟩ := h a
      have hflip : Price a (Pack.rflip (x w) - Pack.rflip (y w)) :=
        fun z j => hp w (Pack.antip z) j.rev
      rw [hy.flip w] at hflip
      exact hflip.sub_trans (hp w).sub_symm
    · by_cases hw : x w = 0
      · rw [hw]; exact .zero
      · exact h.test (f := (· w)) (hc.solid (mem hw).1).closed
          (fun _ hy => hy.tube w) (fun hp => hp w)

omit [FitKit.Core] in
theorem price_unsat_sub {x y : Sheaf} (hp : Price p (x-y)) : Price p (x.unsat - y.unsat) := by
  intro w
  rw [Pi.sub_apply, unsat, unsat]
  split
  · exact hp w
  · rw [sub_self]; exact .zero

theorem solid_fits (hc : C.Buffered e p) : Solid (Fits C e p) where
  zero := .zero
  add := Fits.add
  smul := Fits.smul
  priced h := solid_plain.priced (h.plain hc)
  closed := by
    intro x h
    change Reaches (Fits C e p) x at h
    exact (fits_iff hc).mpr
      ⟨h.test (solid_tight hc.drop).closed (fun _ hy => hy.unsat) (fun g => price_unsat_sub g),
        fun _ hq ht hf => h.testSelf (solid_tight (hc.wide ht hf)).closed
          (fun _ hy => (hy.mono hq).tight hf)⟩

end Sheaf

namespace Bank

variable {plate : Tray} {e : Bool} {p : ℝ}

theorem solid_tight (hc : plate.Ready e p) : Solid (Tight plate e p) where
  zero := .zero
  add := Tight.add
  smul := Tight.smul
  priced h := solid_plain.priced (h.plain hc)
  closed := by
    intro x h
    change Reaches (Tight plate e p) x at h
    exact ⟨fun i => h.test (f := (· i)) (Sheaf.solid_tight (hc i)).closed
             (fun _ hy => hy.site i) (fun hp => hp i),
      (h.testSelf solid_plain.closed (fun _ hy => hy.plain hc)).lifts⟩

theorem solid_fits (hc : plate.Buffered e p) : Solid (Fits plate e p) where
  zero := .zero
  add := Fits.add
  smul := Fits.smul
  priced h := solid_plain.priced (h.plain hc)
  closed := by
    intro x h
    change Reaches (Fits plate e p) x at h
    exact ⟨fun i => h.test (f := (· i)) (Sheaf.solid_fits (hc i)).closed
             (fun _ hy => hy.site i) (fun hp => hp i),
      (h.testSelf solid_plain.closed (fun _ hy => hy.plain hc)).lifts⟩

theorem solid_matchGrid {g : Grid} (e : Bool) (ht : Tier p) (hv : g.Valid plate p) :
    Solid (MatchGrid g plate e p) where
  zero := .zero ht hv
  add := MatchGrid.add
  smul := MatchGrid.smul
  priced h := solid_plain.priced h.plain
  closed := by
    intro x h
    change Reaches (MatchGrid g plate e p) x at h
    have hs (i : Site) (hi : g.u i = 0) : x i = 0 :=
      h.test (f := (· i)) closedZero (fun _ hy => hy.absent i hi) (fun hp => hp i)
    refine ⟨ht, hv, hs, fun i => ?_,
      (h.testSelf solid_plain.closed (fun _ hy => hy.plain)).lifts⟩
    by_cases hi : g.u i = 0
    · rw [hs i hi]; exact .zero
    · have hz : MatchGrid g plate e p 0 := .zero ht hv
      exact h.test (f := (· i)) (Sheaf.solid_tight (hz.ready i hi)).closed
        (fun _ hy => hy.tight.site i) (fun hp => hp i)

end Bank

end

/-! ## Action contracts -/

/-- Internal: assembly users ask for the *single* class `FitTheory`. -/
class FitKit.Sheaves : Prop extends FitKit.Core where
  -- Group, unconditionally
  Sheaf_act_id (x) : Sheaf.act 1 0 x = x
  Sheaf_act_act (r φ s ψ x) :
    Sheaf.act r φ (Sheaf.act s ψ x) = Sheaf.act (r*s) (φ + ψ) x
  Sheaf_price_act {x : Sheaf} {p} :
    Price p x → ∀ r φ, Price p (Sheaf.act r φ x)
  Sheaf_arc_act {x : K → Sheaf} :
    Arc x → ∀ r φ, Arc (fun t => Sheaf.act r φ (x t))
  Sheaf_Joint_act {X R : Type} [Reps X R] {x : X → Sheaf} {U} :
    Sheaf.Joint x U → ∀ {r φ}, LiftsOn r U → LiftsOn φ U →
    Sheaf.Joint (fun t => Sheaf.act (r t) (φ t) (x t)) U

  -- Linearity on plain inputs
  Sheaf_linear_rTurn (a) : LinearPackets Sheaf.Plain (Sheaf.rTurn a)
  Sheaf_linear_rTime (u) : LinearPackets Sheaf.Plain (Sheaf.rTime u)

  -- Infinitesimal actions, and motions
  Sheaf_Plain_rotation {x} : Sheaf.Plain x → Sheaf.RotationLaws x
  Sheaf_Plain_actions {x} : Sheaf.Plain x → ∀ {p}, Price p x → Sheaf.ActionPrice p x
  Sheaf_arc_actions {x} :
    Arc x → (∀ t ∈ delta, Sheaf.Plain (x t)) → Sheaf.ActionArc x
  Sheaf_Joint_actions {X R : Type} [Reps X R] {x : X → Sheaf} {U} :
    Sheaf.Joint x U → (∀ t ∈ U, Sheaf.Plain (x t)) → Sheaf.ActionJoint x U

  -- Subspace preservation
  Sheaf_Plain_retain {x} :
    Sheaf.Plain x →
    Sheaf.Retention Sheaf.Plain x
  Sheaf_Plain_act {x} :
    Sheaf.Plain x → ∀ r φ,
    Sheaf.Plain (Sheaf.act r φ x)
  Sheaf_Tight_retain {C : Canopy} {e : Bool} {p : ℝ} {x} :
    Sheaf.Tight C e p x → C.Ready e p →
    Sheaf.Retention (Sheaf.Tight C e p) x
  Sheaf_Tight_act {C : Canopy} {e : Bool} {p : ℝ} {x} :
    Sheaf.Tight C e p x → C.Ready e p → ∀ r φ,
    Sheaf.Tight (C.rotate r) e p (Sheaf.act r φ x)
  Sheaf_Fits_retain {C : Canopy} {e : Bool} {p : ℝ} {x} :
    Sheaf.Fits C e p x → C.Buffered e p →
    Sheaf.Retention (Sheaf.Fits C e p) x
  Sheaf_Fits_act {C : Canopy} {e : Bool} {p : ℝ} {x} :
    Sheaf.Fits C e p x → C.Buffered e p → ∀ r φ,
    Sheaf.Fits (C.rotate r) e p (Sheaf.act r φ x)
  Sheaf_Tight_act_axle {C : Canopy} {e p x} :
    Sheaf.Tight C e p x → C.Ready e p → ∀ {r}, C.Axle r →
    ∀ φ, Sheaf.Tight C e p (Sheaf.act r φ x)
  Sheaf_Fits_act_axle {C : Canopy} {e p x} :
    Sheaf.Fits C e p x → C.Buffered e p → ∀ {r}, C.Axle r →
    ∀ φ, Sheaf.Fits C e p (Sheaf.act r φ x)
  Sheaf_act_one (φ x) : Sheaf.act 1 φ x = fun w => KC.phase (φ ⬝ᵥ w) • x w

alias Sheaf.act_id := FitKit.Sheaves.Sheaf_act_id
alias Sheaf.act_act := FitKit.Sheaves.Sheaf_act_act
alias Sheaf.price_act := FitKit.Sheaves.Sheaf_price_act
alias Sheaf.arc_act := FitKit.Sheaves.Sheaf_arc_act
alias Sheaf.Joint.act := FitKit.Sheaves.Sheaf_Joint_act
alias Sheaf.linear_rTurn := FitKit.Sheaves.Sheaf_linear_rTurn
alias Sheaf.linear_rTime := FitKit.Sheaves.Sheaf_linear_rTime
alias Sheaf.Plain.rotation := FitKit.Sheaves.Sheaf_Plain_rotation
alias Sheaf.Plain.actions := FitKit.Sheaves.Sheaf_Plain_actions
alias Sheaf.arc_actions := FitKit.Sheaves.Sheaf_arc_actions
alias Sheaf.Joint.actions := FitKit.Sheaves.Sheaf_Joint_actions
alias Sheaf.Plain.retain := FitKit.Sheaves.Sheaf_Plain_retain
alias Sheaf.Plain.act := FitKit.Sheaves.Sheaf_Plain_act
alias Sheaf.Tight.retain := FitKit.Sheaves.Sheaf_Tight_retain
alias Sheaf.Tight.act := FitKit.Sheaves.Sheaf_Tight_act
alias Sheaf.Fits.retain := FitKit.Sheaves.Sheaf_Fits_retain
alias Sheaf.Fits.act := FitKit.Sheaves.Sheaf_Fits_act
alias Sheaf.Tight.act_axle := FitKit.Sheaves.Sheaf_Tight_act_axle
alias Sheaf.Fits.act_axle := FitKit.Sheaves.Sheaf_Fits_act_axle
alias Sheaf.act_one := FitKit.Sheaves.Sheaf_act_one

/-- The fit and action theorem package. -/
class FitTheory : Prop extends FitKit.Sheaves where
  -- Group, unconditionally
  Bank_act_id (x) : Bank.act 1 0 x = x
  Bank_act_act (r φ s ψ x) :
    Bank.act r φ (Bank.act s ψ x) = Bank.act (r*s) (φ + ψ) x
  Bank_price_act {x : Bank} {p} :
    Price p x → ∀ r φ, Price p (Bank.act r φ x)
  Bank_arc_act {x : K → Bank} :
    Arc x → ∀ r φ, Arc (fun t => Bank.act r φ (x t))
  Bank_Joint_act {X R : Type} [Reps X R] {x : X → Bank} {U} :
    Bank.Joint x U → ∀ {r φ}, LiftsOn r U → LiftsOn φ U →
    Bank.Joint (fun t => Bank.act (r t) (φ t) (x t)) U

  -- Linearity on plain inputs
  Bank_linear_rTurn (a) : LinearPackets Bank.Plain (Bank.rTurn a)
  Bank_linear_rTime (u) : LinearPackets Bank.Plain (Bank.rTime u)

  -- Infinitesimal actions, and motions
  Bank_Plain_rotation {x} : Bank.Plain x → Bank.RotationLaws x
  Bank_Plain_actions {x} : Bank.Plain x → ∀ {p}, Price p x → Bank.ActionPrice p x
  Bank_arc_actions {x} :
    Arc x → (∀ t ∈ delta, Bank.Plain (x t)) → Bank.ActionArc x
  Bank_Joint_actions {X R : Type} [Reps X R] {x : X → Bank} {U} :
    Bank.Joint x U → (∀ t ∈ U, Bank.Plain (x t)) → Bank.ActionJoint x U

  -- Subspace preservation
  Bank_Plain_retain {x} :
    Bank.Plain x →
    Bank.Retention Bank.Plain x
  Bank_Plain_act {x} :
    Bank.Plain x → ∀ r φ,
    Bank.Plain (Bank.act r φ x)
  Bank_Tight_retain {plate : Tray} {e : Bool} {p : ℝ} {x} :
    Bank.Tight plate e p x → plate.Ready e p →
    Bank.Retention (Bank.Tight plate e p) x
  Bank_Tight_act {plate : Tray} {e : Bool} {p : ℝ} {x} :
    Bank.Tight plate e p x → plate.Ready e p → ∀ r φ,
    Bank.Tight (plate.rotate r) e p (Bank.act r φ x)
  Bank_Fits_retain {plate : Tray} {e : Bool} {p : ℝ} {x} :
    Bank.Fits plate e p x → plate.Buffered e p →
    Bank.Retention (Bank.Fits plate e p) x
  Bank_Fits_act {plate : Tray} {e : Bool} {p : ℝ} {x} :
    Bank.Fits plate e p x → plate.Buffered e p → ∀ r φ,
    Bank.Fits (plate.rotate r) e p (Bank.act r φ x)
  Bank_MatchGrid_retain {g : Grid} {plate : Tray} {e : Bool} {p : ℝ} {x} :
    Bank.MatchGrid g plate e p x →
    Bank.Retention (Bank.MatchGrid g plate e p) x
  Bank_MatchGrid_act {g : Grid} {plate : Tray} {e : Bool} {p : ℝ} {x} :
    Bank.MatchGrid g plate e p x → ∀ r φ,
    Bank.MatchGrid g (plate.rotate r) e p (Bank.act r φ x)

alias Bank.act_id := FitTheory.Bank_act_id
alias Bank.act_act := FitTheory.Bank_act_act
alias Bank.price_act := FitTheory.Bank_price_act
alias Bank.arc_act := FitTheory.Bank_arc_act
alias Bank.Joint.act := FitTheory.Bank_Joint_act
alias Bank.linear_rTurn := FitTheory.Bank_linear_rTurn
alias Bank.linear_rTime := FitTheory.Bank_linear_rTime
alias Bank.Plain.rotation := FitTheory.Bank_Plain_rotation
alias Bank.Plain.actions := FitTheory.Bank_Plain_actions
alias Bank.arc_actions := FitTheory.Bank_arc_actions
alias Bank.Joint.actions := FitTheory.Bank_Joint_actions
alias Bank.Plain.retain := FitTheory.Bank_Plain_retain
alias Bank.Plain.act := FitTheory.Bank_Plain_act
alias Bank.Tight.retain := FitTheory.Bank_Tight_retain
alias Bank.Tight.act := FitTheory.Bank_Tight_act
alias Bank.Fits.retain := FitTheory.Bank_Fits_retain
alias Bank.Fits.act := FitTheory.Bank_Fits_act
alias Bank.MatchGrid.retain := FitTheory.Bank_MatchGrid_retain
alias Bank.MatchGrid.act := FitTheory.Bank_MatchGrid_act

/-! ## Unrestricted linearity -/

namespace Sheaf
variable (r : KS3) (φ : Word) (x y : Sheaf)

theorem act_add : act r φ (x + y) = act r φ x + act r φ y := by
  funext w
  exact smul_add _ (Pack.rspin r (x w)) _

theorem act_zero : act r φ 0 = 0 := by
  funext w
  exact smul_zero _

theorem act_smul (a : K) : act r φ (a • x) = a • act r φ x := by
  funext w
  exact smul_comm _ a (Pack.rspin r (x w))

theorem act_smulC (a : KC) : act r φ (a • x) = a • act r φ x := by
  funext w
  exact smul_comm _ a (Pack.rspin r (x w))

theorem rPhase_add : rPhase φ (x + y) = rPhase φ x + rPhase φ y := by
  funext w
  exact smul_add _ (x w) (y w)

theorem rPhase_zero : rPhase φ 0 = 0 := by
  funext w; exact smul_zero _

theorem rPhase_smul (a : K) : rPhase φ (a • x) = a • rPhase φ x := by
  funext w
  exact smul_comm _ a (x w)

theorem rPhase_smulC (a : KC) : rPhase φ (a • x) = a • rPhase φ x := by
  funext w
  exact smul_comm _ a (x w)

end Sheaf

namespace Bank
variable (r : KS3) (φ : Phase) (x y : Bank)

theorem act_one [FitKit.Sheaves] : act 1 φ x = phase φ x :=
  funext fun i => Sheaf.act_one (φ i) (x i)

theorem act_add : act r φ (x + y) = act r φ x + act r φ y :=
  funext fun i => Sheaf.act_add r (φ i) (x i) (y i)

theorem act_zero : act r φ 0 = 0 := funext fun i => Sheaf.act_zero r (φ i)

theorem act_smul (a : K) : act r φ (a • x) = a • act r φ x :=
  funext fun i => Sheaf.act_smul r (φ i) (x i) a

theorem act_smulC (a : KC) : act r φ (a • x) = a • act r φ x :=
  funext fun i => Sheaf.act_smulC r (φ i) (x i) a

theorem rPhase_add : rPhase φ (x + y) = rPhase φ x + rPhase φ y :=
  funext fun i => Sheaf.rPhase_add (φ i) (x i) (y i)

theorem rPhase_zero : rPhase φ 0 = 0 := funext fun i => Sheaf.rPhase_zero (φ i)

theorem rPhase_smul (a : K) : rPhase φ (a • x) = a • rPhase φ x :=
  funext fun i => Sheaf.rPhase_smul (φ i) (x i) a

theorem rPhase_smulC (a : KC) : rPhase φ (a • x) = a • rPhase φ x :=
  funext fun i => Sheaf.rPhase_smulC (φ i) (x i) a

end Bank

/-! ## The kinetic operator -/

namespace Boat

theorem kg_site (v : Boat) (i : Site) :
    v.kg i = KC.I •
      (v.speed.d0 • Sheaf.rTime (v.grid.u i) (v.x i) -
        v.grid.u i • Sheaf.rTurn v.speed.Ω (v.x i) +
        v.grid.u i • Sheaf.rPhase (v.speed.ν i) (v.x i)) := by
  funext w
  simp only [kg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Sheaf.rTime, Sheaf.rTurn, Sheaf.rPhase,
    smul_add, smul_sub]
  have e : ((v.speed.ν i ⬝ᵥ w : K) : KC) • v.x i w = (v.speed.ν i ⬝ᵥ w) • v.x i w :=
    algebraMap_smul KC _ _
  rw [dotProduct_comm w, mul_smul (v.grid.u i), smul_comm KC.I v.speed.d0, smul_smul KC.I,
    KC.I_mul_I, smul_comm KC.I (v.grid.u i), smul_smul KC.I, mul_neg, KC.I_mul_I,
    smul_comm KC.I (v.grid.u i), smul_smul KC.I, ← mul_assoc, KC.I_mul_I, neg_one_mul]
  rw [neg_smul _ (v.x i w), e, neg_one_smul, neg_neg, one_smul, smul_neg, smul_neg, neg_smul,
    sub_eq_add_neg _ (v.grid.u i • (v.speed.ν i ⬝ᵥ w) • v.x i w)]

private theorem kg_bank [FitKit.Sheaves] (v : Boat)
    (ha : ∀ i, v.grid.u i = 0 → v.x i = 0) :
    v.kg = KC.I •
      (fun i => v.grid.u i •
        (v.speed.d0 • Bank.rTime v.grid v.x - Bank.rTurn v.speed.Ω v.x +
          Bank.rPhase v.speed.ν v.x) i : Bank) := by
  funext i
  simp only [kg_site, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Bank.rTime, Bank.rTurn,
    Bank.rPhase]
  rw [smul_add (v.grid.u i), smul_sub (v.grid.u i), smul_comm (v.grid.u i) v.speed.d0]
  by_cases hi : v.grid.u i = 0
  · rw [ha i hi, (Sheaf.linear_rTime _).zero]
    simp only [smul_zero]
  · rw [smul_inv_smul₀ hi]

theorem divU_kg [FitKit.Sheaves] (v : Boat)
    (ha : ∀ i, v.grid.u i = 0 → v.x i = 0) :
    v.grid.divU v.kg =
      KC.I •
        (v.speed.d0 • Bank.rTime v.grid v.x - Bank.rTurn v.speed.Ω v.x +
          Bank.rPhase v.speed.ν v.x) := by
  rw [v.kg_bank ha]
  funext i
  simp only [Grid.divU, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Bank.rTime, Bank.rTurn,
    Bank.rPhase]
  rw [smul_comm _ KC.I]
  by_cases hi : v.grid.u i = 0
  · rw [ha i hi, (Sheaf.linear_rTime _).zero, (Sheaf.linear_rTurn _).zero, Sheaf.rPhase_zero]
    simp only [smul_zero, sub_zero, add_zero]
  · rw [inv_smul_smul₀ hi]

end Boat

theorem Bank.MatchGrid.kg [FitTheory] {v : Boat} {plate : Tray} {e : Bool} {p k : ℝ}
    (h : Bank.MatchGrid v.grid plate e p v.x) (hr : v.grid.Reg k) :
    Bank.MatchGrid v.grid plate e p v.kg := by
  rw [v.kg_bank h.absent]
  have ht := (h.retain.time hr).smul v.speed.d0
  have hi := (ht.sub (h.retain.spin v.speed.Ω)).add (h.retain.freq v.speed.ν)
  exact (h.algebra.scale hi (a := fun t => v.grid.u t.1)
    (LiftsOn.comp hr.lifts_u (.fst .id) (fun _ _ => Set.mem_univ _))).smulC _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
