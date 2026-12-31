module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Wick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericSelect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# A contracting solve for matching

Reflecting proof, ADS lock.

This will serve for matching on any layout, possibly with perturbations;
and also for frozen matching to a prescribed level, by taking a uniform
array datum and reading only one ordinary site in the fixed point step.

We separate the large linear part in each scalar level, so that iteration
contracts with a real factor. Use compactness for existence (not standard
limit of iterates). Use implicit arcs for smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Vapor WGeo
open Mem (Port road pond Palette PaletteOK)
open Mem.Palette

variable [Request] [Design] [Block]

/-- Large slope. -/
def slope : K := K.real Vv * K.logSize

/-- A buffer. -/
def padding : K := light * slope / 100

/-! ### Sizes -/

theorem light_pos : 0 < light := by zprice +sign []

theorem light_lt : light < 1/10 := by
  simpa only [map_div₀, map_one, map_ofNat] using K.real_strictMono (show p₀ < 1/10 by price [])

theorem light_exact : ExactPrice 0 light := by zprice []

theorem slope_pos : 0 < slope := mul_pos (by zprice +sign []) K.logSize_pos

theorem slope_exact : ExactPrice 0 slope := by
  unfold slope; zprice [ExactPrice.logSize]

theorem padding_pos : 0 < padding :=
  div_pos (mul_pos light_pos slope_pos) (by norm_num)

theorem padding_le : 100 * padding ≤ slope := by
  unfold padding; karith [light_lt * slope_pos, slope_pos]

theorem padding_log : 100 * K.logSize ≤ padding := by
  have h : (10000 : K) ≤ light * K.real Vv := by
    simpa only [map_mul, map_ofNat] using
      K.real_strictMono.monotone (show 10000 ≤ p₀ * Vv by price [])
  unfold padding slope
  karith [h * K.logSize_pos]

theorem log_padding : K.logSize ≤ padding :=
  le_trans (by karith [K.logSize_pos]) padding_log

theorem padding_real (C : ℝ) : K.real C ≤ padding :=
  (K.real_lt_logSize C).le.trans log_padding

theorem pond_mem {σ} (h : |σ - 1| ≤ light) : σ ∈ pond := by
  rw [abs_le] at h
  exact ⟨by karith [h.1, light_lt], by karith [h.2, light_lt]⟩

variable {P R : Type} [Reps P R] {U : Set P}

variable [Loom]

section
variable [Palette]

def off (p : Port) (t σ : K) : K := level p t σ - slope * σ

variable [Through] [Book] [Prime] [PaletteOK]
variable {p : Port} {t σ : K}

theorem off_eq (hp : p.Admits) (ht : t ∈ road) (hs : σ ∈ pond) :
    off p t σ = (go p t σ 0).offset := by
  rw [off, Mem.Dye.offset, (PaletteOK.run hp ht hs 0).mass, slope]
  simp only [level]; karith

theorem off_bound (hp : p.Admits) (ht : t ∈ road) (hs : σ ∈ pond) :
    |off p t σ| ≤ padding := by
  rw [off_eq hp ht hs]
  exact (PaletteOK.run hp ht hs 0).offset.trans padding_log

theorem off_lip (hp : p.Admits) (ht : t ∈ road) {x y}
    (hx : x ∈ pond) (hy : y ∈ pond) :
    |off p t x - off p t y| ≤ padding * |x - y| := by
  rw [off_eq hp ht hx, off_eq hp ht hy]
  exact (PaletteOK.level hp ht hx hy 0).trans
    (mul_le_mul_of_nonneg_right padding_log (abs_nonneg _))

omit [Loom] [Through] [Book] [Prime] [Palette] [PaletteOK] in
theorem gasH_eq {β : K} (h : β ≠ 0) :
    gasH β = slope + (K.log 2 - const0) - β.log := by
  have m := (mon_pos Vv).ne'
  rw [gasH, K.log_div (by norm_num) (mul_ne_zero m h), K.log_mul m h, K.log_mon, slope]
  karith

private theorem as_off (hp : p.Admits) (ht : t ∈ road) (hs : σ ∈ pond) :
    (go p t σ 0).stem.b + σ * ((K.log 2 - const0) - (go p t σ 0).beta.log) = off p t σ := by
  simp only [off, level, gasH_eq (PaletteOK.run hp ht hs 0).beta_pos.ne']; karith

theorem lifts_off {p : P → Port} {t σ : P → K}
    (h : ∀ z ∈ U, (p z).Admits ∧ t z ∈ road ∧ σ z ∈ pond)
    (lp : LiftsOn p U) (lt : LiftsOn t U) (ls : LiftsOn σ U) :
    LiftsOn (fun z => off (p z) (t z) (σ z)) U := by
  have g := PaletteOK.joint h lp lt ls (.const 0)
  have l := g.beta.log fun z hz =>
    (PaletteOK.run (h z hz).1 (h z hz).2.1 (h z hz).2.2 0).beta_pos.ne'
  exact (g.stem.bud.b.add (ls.mul ((LiftsOn.const (K.log 2 - const0)).sub l))).congr
    (fun z hz => as_off (h z hz).1 (h z hz).2.1 (h z hz).2.2)

private theorem beta_low (hp : p.Admits) (ht : t ∈ road) (hs : σ ∈ pond) :
    Low 10 (go p t σ 0).beta := by
  have h := PaletteOK.run hp ht hs 0
  zprice [h.beta_inv, h.beta_pos]

private theorem read_lip {t' σ' : K} {r} (hp : p.Admits) (ht : t ∈ road) (ht' : t' ∈ road)
    (hs : σ ∈ pond) (hs' : σ' ∈ pond) (a : Price r (t-t')) (b : Price r (σ-σ')) :
    Price (r-c 33) ((go p t σ 0).beta - (go p t' σ' 0).beta) ∧
    Price (r-c 33) ((go p t σ 0).stem.b - (go p t' σ' 0).stem.b) := by
  have g := PaletteOK.lip hp ht ht' hs hs' (α := 0) (α' := 0) (r := r)
    ⟨a, b, by rw [sub_self]; exact .zero⟩
  exact ⟨g.2.2.2.2.1, g.2.2.1.1.2.1⟩

variable [ElemTheory]

/-- Width used in local arc calculations. -/
abbrev localWidth : ℝ := 3 * c 33

theorem arc_off {t σ : K → K} (hp : p.Admits)
    (ht : ∀ z ∈ delta, t z ∈ road) (hs : ∀ z ∈ delta, σ z ∈ pond)
    (at' : Arc t) (as' : Arc σ)
    (pt : ∀ z ∈ delta, Price localWidth (t z - t 0))
    (ps : ∀ z ∈ delta, Price localWidth (σ z - σ 0)) :
    Arc (fun z => off p (t z) (σ z)) := by
  have e : (c 32 : ℝ) ≤ localWidth := by price []
  have g := Mem.Dye.arc_iff.mp (PaletteOK.arc hp (fun z hz => ⟨ht z hz, hs z hz⟩)
    at' as' (.const 0) (fun z hz =>
      ⟨(pt z hz).mono e, (ps z hz).mono e, by rw [sub_self]; exact .zero⟩))
  have t0 := ht 0 zero_mem_delta
  have s0 := hs 0 zero_mem_delta
  have l := g.2.2.2.2.1.log (beta_low hp t0 s0) fun z hz =>
    (read_lip hp (ht z hz) t0 (hs z hz) s0 (pt z hz) (ps z hz)).1.mono (by price [])
  have b : Arc (fun z => (go p (t z) (σ z) 0).stem.b) := g.2.2.1.1.2.1
  exact (b.add (as'.mul ((Arc.const (K.log 2 - const0)).sub l))).congr
    (fun z hz => as_off hp (ht z hz) (hs z hz))

theorem price_off_t [ArcTheory] {t' : K} {r : ℝ}
    (hp : p.Admits) (ht : t ∈ road) (ht' : t' ∈ road) (hs : σ ∈ pond) (hr : 0 ≤ r)
    (pt : Price (r+localWidth) (t-t')) :
    Price r (off p t σ - off p t' σ) := by
  obtain ⟨b, s⟩ := read_lip hp ht ht' hs hs pt (by rw [sub_self]; exact .zero)
  have e : r + 11 ≤ r + localWidth - c 33 := by price []
  have g := (hol_log (beta_low hp ht' hs)).price_sub_disc (fun _ _ => .log _)
    (mem_disc.mpr (b.high (by karith [e, hr]))) (by zprice []) b
  have hσ : Price 0 σ :=
    (show Price 0 (1.2 : K) by zprice []).of_le (le_trans (by norm_num) hs.1) hs.2
  rw [← as_off hp ht hs, ← as_off hp ht' hs, add_sub_add_comm, ← mul_sub, sub_sub_sub_cancel_left]
  exact (s.mono (by karith [e])).add ((hσ.mul g.sub_symm).mono (by karith [e]))

end

/-! ## A box and bounds -/

def constOrd (σ : K) (i : Site) := if i = 0 then light else σ

theorem lifts_constOrd (σ : K) : Lifts (constOrd σ) :=
  (LiftsOn.id.site_eq (.const 0)).if_then_else (.const _) (.const _)

/-- Solve box. -/
structure Tank (x : Site → K) : Prop where
  lifts : Lifts x
  bound (i : Site) : |x i - constOrd 1 i| ≤ light / 2

def tank : Set (Site → K) := {x | Tank x}

variable {x y : Site → K} {i : Site}

theorem Tank.weights (hx : Tank x) : Weights x where
  lifts := hx.lifts
  ordinary i hi := by
    have g := hx.bound i
    rw [constOrd, ite_eq_right hi] at g
    exact g.trans (by karith [light_pos])
  primary := by simpa only [constOrd, ↓reduceIte] using hx.bound 0

theorem Tank.pond (hx : Tank x) (hi : i ≠ 0) : x i ∈ pond :=
  pond_mem (hx.weights.ordinary i hi)

theorem Tank.price (hx : Tank x) : Price 0 x := by
  intro i
  have h : Price 0 (x i - constOrd 1 i) :=
    (show Price 0 (light/2) by zprice []).of_abs_le ((hx.bound i).trans (le_abs_self _))
  have g : Price 0 (constOrd 1 i) := by unfold constOrd; split; exact light_exact.price; zprice []
  simpa only [sub_add_cancel] using h.add g

theorem tank_constOrd {σ} (h : |σ - 1| ≤ light / 2) : Tank (constOrd σ) := by
  refine ⟨lifts_constOrd _, fun i => ?_⟩
  unfold constOrd
  split
  · rw [sub_self, abs_zero]; exact half_pos light_pos |>.le
  · exact h

theorem tank_nonempty : tank.Nonempty :=
  ⟨constOrd 1, tank_constOrd (by rw [sub_self, abs_zero]; karith [light_pos])⟩

theorem tank_compact [GenericTheory] [TorusTheory] :
    CompactZ {x : Reed | x.val ∈ tank} := by
  have h := lifts_constOrd 1
  have g {a b c : K} : a ∈ Set.Icc (b-c) (b+c) ↔ |a - b| ≤ c := by
    rw [Set.mem_Icc, abs_le, le_sub_iff_add_le, neg_add_eq_sub, ← sub_le_iff_le_add' (a := a)]
  convert Reed.box_compact (h.sub (.const (light/2))) (h.add (.const (light/2))) using 1
  ext x
  exact ⟨fun hx i => g.mpr ((show Tank _ from hx).bound i),
    fun hx => ⟨x.lifts, fun i => g.mp (hx i)⟩⟩

theorem tank_splices : Splices tank := by
  intro x y z hx hy hz e
  change Tank _ at hx hy
  exact ⟨hz, fun i => (e i).elim (fun g => g.symm ▸ hx.bound i) (fun g => g.symm ▸ hy.bound i)⟩

theorem tank_high (hx : ∀ i, |x i - constOrd 1 i| ≤ light / 10)
    (hy : Lifts y) (h : High 0 (y-x)) : Tank y := by
  refine ⟨hy, fun i => (abs_sub_le _ (x i) _).trans ?_⟩
  have g : High 0 (y i - x i) := h.apply i
  have l : |y i - x i| ≤ light / 10 := by zprice +sign [g]
  karith [l, hx i, light_pos]

variable [Vapor]

section

variable [VaporLaw]

theorem pot_bound (hx : Weights x) (i : Site) : |pot x 0 i| ≤ padding := by
  obtain ⟨C, -, h⟩ := VaporLaw.bounded
  exact (h.bound hx.input i).trans (padding_real C)

theorem pot_lipschitz (hx : Weights x) (hy : Weights y) {d}
    (h : ∀ i, |x i - y i| ≤ d) (i : Site) :
    |gap x 0 i - gap y 0 i| ≤ padding * d ∧ |pot x 0 i - pot y 0 i| ≤ padding * d := by
  obtain ⟨C, -, b⟩ := VaporLaw.bounded
  have l := b.lip hx hy h i
  have u := mul_le_mul_of_nonneg_right (padding_real C) ((abs_nonneg _).trans (h i))
  exact ⟨l.1.trans u, l.2.trans u⟩

theorem arc_pot {x : K → Site → K} (hx : ∀ z ∈ delta, Weights (x z)) (a : Arc x) :
    Arc (fun z => pot (x z) 0) :=
  (VaporLaw.arc (fun z hz => (hx z (mem_delta.mpr hz)).input) a (.const 0)).2.2

variable [GenericTheory]

theorem pot_lip (hx : Tank x) (hy : Tank y) (i : Site) :
    |pot x 0 i - pot y 0 i| ≤ padding * size (x - y) :=
  (pot_lipschitz hx.weights hy.weights (abs_le_size (hx.lifts.sub hy.lifts)) i).2

end

/-! ## Modes and step -/

/-- Either a fixed target for matching, or a level term at the primary,
with gas potential and source there also entering the target. -/
inductive Goal
  | fixed (d : K)
  | primary (d : K)

def Goal.Good : Goal → Prop
  | .fixed d => |d - slope| ≤ 3 * padding
  | .primary d => |d - slope| ≤ padding

def Goal.target (g : Goal) (h x : Site → K) : K :=
  match g with
  | .fixed d => d
  | .primary d => pot x 0 0 + d + h 0

variable {g : Goal} {h : Site → K}

theorem Goal.target_bound [VaporLaw] (hg : g.Good) (hx : Tank x) (hh : |h 0| ≤ padding) :
    |g.target h x - slope| ≤ 3 * padding := by
  cases g with
  | fixed => exact hg
  | primary d =>
    change |pot x 0 0 + d + h 0 - slope| ≤ _
    change |d - slope| ≤ _ at hg
    rw [add_sub_right_comm, add_sub_assoc]
    have b := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (pot_bound hx.weights 0) hg)) hh)
    exact b.trans (by karith)

theorem Goal.target_lip [VaporLaw] [GenericTheory] (g : Goal) (hx : Tank x) (hy : Tank y)
    (h : Site → K) : |g.target h x - g.target h y| ≤ padding * size (x - y) := by
  cases g with
  | fixed d =>
    change |d - d| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg padding_pos.le (size_nonneg _)
  | primary d =>
    rw [target, target, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact pot_lip hx hy 0

theorem Goal.arc_target [VaporLaw] (g : Goal) {x h : K → Site → K}
    (hx : ∀ z ∈ delta, Tank (x z)) (ah : Arc h) (ax : Arc x) :
    Arc (fun z => g.target (h z) (x z)) := by
  cases g with
  | fixed => exact Arc.const _
  | primary d => exact ((arc_pot (fun z hz => (hx z hz).weights) ax 0).add (.const d)).add (ah 0)

/-- Setup of the solve. Each ordinary site can read at its own index
(layout solve), or all read at one ordinary index (frozen). -/
structure Rig (g : Goal) (r : Site → Site) (p : Site → Port) (t h : Site → K) : Prop where
  good : g.Good
  lr : Lifts r
  lp : Lifts p
  lt : Lifts t
  lh : Lifts h
  ne_zero {i : Site} : i ≠ 0 → r i ≠ 0
  admits (i : Site) : (p i).Admits
  road (i : Site) : t i ∈ road
  bound (i : Site) : |h i| ≤ padding

variable [Palette]

def update (d v e b : K) : K := (d - v - e - b) * slope⁻¹

def step (g : Goal) (r : Site → Site) (p : Site → Port) (t h x : Site → K)
    (i : Site) : K :=
  if i = 0 then light else
    update (g.target h x) (pot x 0 (r i)) (off (p (r i)) (t (r i)) (x (r i))) (h (r i))

variable {r : Site → Site} {p : Site → Port} {t : Site → K}

theorem step_zero : step g r p t h x 0 = light := ite_eq_left rfl

theorem step_ne (hi : i ≠ 0) : step g r p t h x i =
    update (g.target h x) (pot x 0 (r i)) (off (p (r i)) (t (r i)) (x (r i))) (h (r i)) :=
  ite_eq_right hi

section

omit [Loom] [Vapor] [Palette]

variable {d v e b d' v' e' b' : K}

theorem update_mul : update d v e b * slope = d - v - e - b :=
  inv_mul_cancel_right₀ slope_pos.ne' _

theorem update_bound (hd : |d - slope| ≤ 3 * padding) (hv : |v| ≤ padding)
    (he : |e| ≤ padding) (hb : |b| ≤ padding) :
    |update d v e b - 1| ≤ light / 10 := by
  apply le_of_mul_le_mul_right _ slope_pos
  rw [← abs_of_pos slope_pos, ← abs_mul, abs_of_pos slope_pos, sub_mul, update_mul, one_mul]
  rw [sub_right_comm _ b, sub_right_comm _ e, sub_right_comm _ v]
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hd hv)) he)) hb)).trans ?_
  karith [padding_pos, show padding = light * slope / 100 from rfl]

theorem update_lip {m} (hm : 0 ≤ m) (hd : |d - d'| ≤ padding * m)
    (hv : |v - v'| ≤ padding * m) (he : |e - e'| ≤ padding * m) (b) :
    |update d v e b - update d' v' e' b| ≤ K.real (1/2) * m := by
  apply le_of_mul_le_mul_right _ slope_pos
  rw [← abs_of_pos slope_pos, ← abs_mul, abs_of_pos slope_pos, sub_mul, update_mul, update_mul]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_comm, sub_sub_sub_comm d]
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hd hv)) he)).trans ?_
  rw [map_div₀, map_one, map_ofNat]
  karith [padding_le * hm, padding_pos * hm]

theorem update_price {a} (hd : Price a (d - d')) (hv : Price a (v - v'))
    (he : Price a (e - e')) (hb : Price a (b - b')) :
    Price a (update d v e b - update d' v' e' b') := by
  rw [update, update, ← sub_mul, sub_sub_sub_comm, sub_sub_sub_comm _ e, sub_sub_sub_comm d]
  rw [← div_eq_mul_inv]
  simpa only [sub_zero] using (((hd.sub hv).sub he).sub hb).div slope_exact.low

theorem update_arc {d v e b : K → K} (hd : Arc d) (hv : Arc v) (he : Arc e) (hb : Arc b) :
    Arc (fun t => update (d t) (v t) (e t) (b t)) :=
  (((hd.sub hv).sub he).sub hb).mul (.const _)

theorem update_lifts {d v e b : P → K} (hd : LiftsOn d U) (hv : LiftsOn v U)
    (he : LiftsOn e U) (hb : LiftsOn b U) :
    LiftsOn (fun t => update (d t) (v t) (e t) (b t)) U :=
  (((hd.sub hv).sub he).sub hb).mul (.const _)

end

omit [Vapor] in
theorem update_fixed_iff {p : Port} {t d v b σ : K} :
    update d v (off p t σ) b = σ ↔ d = v + level p t σ + b := by
  rw [← mul_left_inj' slope_pos.ne', update_mul, off]
  constructor <;> intro h <;> karith [h]

/-! ## Liftability -/

section

variable {A B : Type} [Reps A B]

/-- Like Vapor.Joint, general codomain. -/
def Span (U : Set P) (f : P → Site → A) : Prop :=
  LiftsOn (fun s : P × Site => f s.1 s.2) {s | s.1 ∈ U}

namespace Span

omit [Vapor] [Palette]

variable {Q S : Type} [Reps Q S] {V : Set Q}
variable {f : P → Site → A} {z : Q → P} {j : Q → Site}

theorem eval (hf : Span U f) (lz : LiftsOn z V) (lj : LiftsOn j V) (m : Set.MapsTo z V U) :
    LiftsOn (fun q => f (z q) (j q)) V :=
  LiftsOn.comp hf (lz.pair lj) (fun _ h => m h)

theorem comp (hf : Span U f) (lz : LiftsOn z V) (m : Set.MapsTo z V U) :
    Span V (fun q => f (z q)) :=
  hf.eval (lz.comp (.fst .id) (fun _ h => h)) (.snd .id) (fun _ h => m h)

theorem const {x : Site → A} (hx : Lifts x) : Span U (fun _ => x) :=
  hx.comp (.snd .id) (Set.mapsTo_univ _ _)

theorem at_pt (hf : Span U f) {a} (ha : a ∈ U) : Lifts (f a) :=
  hf.eval (.const _) .id (fun _ _ => ha)

end Span

end

variable [Through] [Book] [Prime] [PaletteOK] [VaporLaw]

theorem span_step {p : P → Site → Port} {t h x : P → Site → K}
    (rig : ∀ z ∈ U, Rig g r (p z) (t z) (h z)) (hx : ∀ z ∈ U, Tank (x z))
    (lr : Lifts r) (lp : Span U p) (lt : Span U t) (lh : Span U h) (lx : Span U x) :
    Span U (fun z => step g r (p z) (t z) (h z) (x z)) := by
  have lv : Span U (fun z => pot (x z) 0) :=
    (VaporLaw.lifts (fun z hz => (hx z hz).weights.input) lx (.const 0)).2.2
  have ld : LiftsOn (fun z => g.target (h z) (x z)) U := by
    cases g with
    | fixed => exact .const _
    | primary d =>
      exact ((lv.eval .id (.const 0) (fun _ h => h)).add (.const d)).add
        (lh.eval .id (.const 0) (fun _ h => h))
  refine (LiftsOn.id.snd.site_eq (.const 0)).split ?_ ?_
  · exact (LiftsOn.const light).congr (fun _ hs => (ite_eq_left hs.2).symm)
  let V : Set (P × Site) := {s | s.1 ∈ U ∧ ¬s.2 = 0}
  have m : Set.MapsTo Prod.fst V U := fun _ hs => hs.1
  have lj : LiftsOn (fun s => r s.2) V := lr.comp (.snd .id) (Set.mapsTo_univ _ _)
  refine (update_lifts (ld.comp (.fst .id) m) (lv.eval (.fst .id) lj m)
    (lifts_off ?_ (lp.eval (.fst .id) lj m) (lt.eval (.fst .id) lj m) (lx.eval (.fst .id) lj m))
    (lh.eval (.fst .id) lj m)).congr (fun _ hs => (step_ne hs.2).symm)
  intro s hs
  have rg := rig _ hs.1
  exact ⟨rg.admits _, rg.road _, (hx _ hs.1).pond (rg.ne_zero hs.2)⟩

namespace Rig

theorem lift_step (R : Rig g r p t h) :
    Span {y : Reed | y.val ∈ tank} (fun y => step g r p t h y.val) :=
  span_step (fun _ _ => R) (fun _ hy => hy) R.lr (.const R.lp) (.const R.lt) (.const R.lh)
    (Reed.lifts_eval.restrict _)

theorem step_bound (R : Rig g r p t h) (hx : Tank x) (i : Site) :
    |step g r p t h x i - constOrd 1 i| ≤ light / 10 := by
  by_cases hi : i = 0
  · subst i
    rw [step_zero, constOrd, ite_eq_left rfl, sub_self, abs_zero]
    karith [light_pos]
  rw [step_ne hi, constOrd, ite_eq_right hi]
  exact update_bound (Goal.target_bound R.good hx (R.bound _)) (pot_bound hx.weights _)
    (off_bound (R.admits _) (R.road _) (hx.pond (R.ne_zero hi))) (R.bound _)

theorem step_tank (R : Rig g r p t h) (hx : Tank x) :
    Tank (step g r p t h x) :=
  ⟨R.lift_step.at_pt (a := ⟨x, hx.lifts⟩) hx,
   fun i => (R.step_bound hx i).trans (by karith [light_pos])⟩

theorem damps [GenericTheory] (R : Rig g r p t h) :
    Damps (1/2) (step g r p t h) tank where
  nonneg := by norm_num
  lt := by norm_num
  input _ hx := Tank.lifts hx
  output _ hx := (R.step_tank hx).lifts
  bound x hx y hy := by
    apply size_le
    intro i
    rw [Pi.sub_apply]
    by_cases hi : i = 0
    · rw [hi, step_zero, step_zero, sub_self, abs_zero, map_div₀, map_one, map_ofNat]
      exact mul_nonneg (by norm_num) (size_nonneg _)
    change Tank _ at hx hy
    rw [step_ne hi, step_ne hi]
    have hj := R.ne_zero hi
    refine update_lip (size_nonneg _) (g.target_lip hx hy h) (pot_lip hx hy _) ?_ _
    exact (off_lip (R.admits _) (R.road _) (hx.pond hj) (hy.pond hj)).trans
      (mul_le_mul_of_nonneg_left (abs_le_size (hx.lifts.sub hy.lifts) _) padding_pos.le)

end Rig

/-! ## Solving -/

def packed (g : Goal) (r : Site → Site) (p : Site → Port) (t h : Site → K) : Reed :=
  have : Nonempty Reed := ⟨⟨_, .const 0⟩⟩
  Classical.epsilon fun x : Reed => Tank x.val ∧ step g r p t h x.val = x.val

def solve (g : Goal) (r : Site → Site) (p : Site → Port) (t h : Site → K) : Site → K :=
  (packed g r p t h).val

variable [GenericTheory] [TorusTheory]

namespace Rig

private theorem spec (R : Rig g r p t h) :
    Tank (solve g r p t h) ∧ step g r p t h (solve g r p t h) = solve g r p t h := by
  obtain ⟨x, hx, e⟩ := R.damps.exists_fixed tank_nonempty tank_compact
    (fun _ => R.step_tank) R.lift_step
  exact Classical.epsilon_spec
    (p := fun x : Reed => Tank x.val ∧ step g r p t h x.val = x.val)
    ⟨⟨x, Tank.lifts hx⟩, hx, e⟩

theorem holds (R : Rig g r p t h) : Tank (solve g r p t h) := R.spec.1

theorem fixed (R : Rig g r p t h) :
    step g r p t h (solve g r p t h) = solve g r p t h :=
  R.spec.2

theorem zero (R : Rig g r p t h) : solve g r p t h 0 = light := by
  rw [← R.fixed, step_zero]

theorem close (R : Rig g r p t h) (i) :
    |solve g r p t h i - constOrd 1 i| ≤ light / 10 := by
  rw [← R.fixed]
  exact R.step_bound R.holds i

theorem ordinary (R : Rig g r p t h) (hi : i ≠ 0) :
    |solve g r p t h i - 1| ≤ light / 10 := by
  simpa only [constOrd, ite_eq_right hi] using R.close i

theorem unique (R : Rig g r p t h) (hx : Tank x) (e : step g r p t h x = x) :
    x = solve g r p t h :=
  R.damps.unique hx e R.holds R.fixed

theorem balance (R : Rig g r p t h) (hi : i ≠ 0) (hr : r i = i) :
    g.target h (solve g r p t h) = pot (solve g r p t h) 0 i +
    level (p i) (t i) (solve g r p t h i) + h i := by
  have e := congrFun R.fixed i
  rwa [step_ne hi, hr, update_fixed_iff] at e

end Rig

omit [Through] [Book] [Prime] [Palette] [PaletteOK] [Vapor] [VaporLaw] [TorusTheory] in
private theorem Damps.isMin {T : (Site → K) → Site → K} (d : Damps (1/2) T tank)
    {x : Reed} (hx : Tank x.val) (hy : Tank (T x.val))
    (h : IsMinOn (fun y : Reed => size (T y.val - y.val)) {y | y.val ∈ tank} x) :
    T x.val = x.val :=
  d.eq_of hy hx (h (show (⟨_, hy.lifts⟩ : Reed) ∈ _ from hy))

theorem span_solve {p : P → Site → Port} {t h : P → Site → K}
    (rig : ∀ z ∈ U, Rig g r (p z) (t z) (h z))
    (lr : Lifts r) (lp : Span U p) (lt : Span U t) (lh : Span U h) :
    Span U (fun z => solve g r (p z) (t z) (h z)) := by
  let V := {x : Reed | x.val ∈ tank}
  have lx : Span (U ×ˢ V) (fun s => s.2.val) := (Reed.liftsOn_iff _ _).mp (.snd .id)
  have m : Set.MapsTo Prod.fst (U ×ˢ V) U := fun _ hs => hs.1
  have ls := span_step (fun s hs => rig _ (m hs)) (fun _ hs => hs.2) lr
    (lp.comp (.fst .id) m) (lt.comp (.fst .id) m) (lh.comp (.fst .id) m) lx
  let f z (x : Reed) := size (step g r (p z) (t z) (h z) x.val - x.val)
  have lf : LiftsOn (Function.uncurry f) (U ×ˢ V) := liftsOn_size (LiftsOn.sub ls lx)
  obtain ⟨y, hy⟩ := tank_nonempty
  refine (Reed.liftsOn_iff (fun z => packed g r (p z) (t z) (h z)) _).mp
    (lf.argmin tank_compact ⟨⟨y, Tank.lifts hy⟩, hy⟩ (fun z hz x hx a => ?_))
  have R := rig z hz
  apply Reed.ext
  refine congrFun (R.unique hx ?_)
  exact R.damps.isMin hx (R.step_tank hx) a

/-! ## Variations of the solve -/

variable [ArcTheory] [ElemTheory]

namespace Rig

variable {t' h' : Site → K} {a : ℝ}

omit [GenericTheory] [TorusTheory] [VaporLaw] in
theorem price_step_sub (R : Rig g r p t h) (S : Rig g r p t' h') (ha : 0 ≤ a)
    (pt : Price (a+localWidth) (t-t')) (ph : Price a (h-h')) (hx : Tank x) :
    Price a (step g r p t h x - step g r p t' h' x) := by
  have pd : Price a (g.target h x - g.target h' x) := by
    cases g with
    | fixed => rw [Goal.target, Goal.target, sub_self]; exact .zero
    | primary => rw [Goal.target, Goal.target, add_sub_add_left_eq_sub]; exact ph 0
  intro i
  rw [Pi.sub_apply]
  by_cases hi : i = 0
  · rw [hi, step_zero, step_zero, sub_self]
    exact .zero
  rw [step_ne hi, step_ne hi]
  exact update_price pd (by rw [sub_self]; exact .zero)
    (price_off_t (R.admits _) (R.road _) (S.road _) (hx.pond (R.ne_zero hi)) ha (pt _)) (ph _)

theorem residual (R : Rig g r p t h) (S : Rig g r p t' h') (ha : 0 ≤ a)
    (pt : Price (a+localWidth) (t-t')) (ph : Price a (h-h')) :
    Price a (step g r p t h (solve g r p t' h') - solve g r p t' h') := by
  have u := R.price_step_sub S ha pt ph S.holds
  rwa [S.fixed] at u

theorem price_solve (R : Rig g r p t h) (S : Rig g r p t' h') (ha : 0 ≤ a)
    (pt : Price (a+localWidth) (t-t')) (ph : Price a (h-h')) :
    Price a (solve g r p t h - solve g r p t' h') :=
  R.damps.of_residual R.holds R.fixed S.holds (R.residual S ha pt ph)

end Rig

omit [GenericTheory] [TorusTheory] [ArcTheory] in
theorem arc_step {t h x : K → Site → K}
    (R : ∀ z ∈ delta, Rig g r p (t z) (h z)) (hx : ∀ z ∈ delta, Tank (x z))
    (at' : Arc t) (ah : Arc h) (ax : Arc x)
    (pt : ∀ z ∈ delta, Price localWidth (t z - t 0))
    (px : ∀ z ∈ delta, Price localWidth (x z - x 0)) :
    Arc (fun z => step g r p (t z) (h z) (x z)) := by
  intro i
  by_cases hi : i = 0
  · exact (Arc.const light).congr (fun _ _ => by rw [hi]; exact step_zero.symm)
  have R0 := R 0 zero_mem_delta
  exact (update_arc (g.arc_target hx ah ax)
    (arc_pot (fun z hz => (hx z hz).weights) ax (r i))
    (arc_off (R0.admits _) (fun z hz => (R z hz).road _)
      (fun z hz => (hx z hz).pond (R0.ne_zero hi)) (at' _) (ax _)
      (fun z hz => pt z hz _) (fun z hz => px z hz _))
    (ah (r i))).congr (fun _ _ => (step_ne hi).symm)

theorem arc_solve {t h : K → Site → K}
    (R : ∀ z ∈ delta, Rig g r p (t z) (h z))
    (at' : Arc t) (ah : Arc h)
    (pt : ∀ z ∈ delta, Price (localWidth+localWidth) (t z - t 0))
    (ph : ∀ z ∈ delta, Price localWidth (h z - h 0)) :
    Arc (fun z => solve g r p (t z) (h z)) := by
  have R0 := R 0 zero_mem_delta
  have w : 0 ≤ localWidth := by price []
  refine Damps.arc_fixed localWidth (T := fun z => step g r p (t z) (h z))
    (fun z hz => (R z hz).damps) (fun z hz => (R z hz).holds) (fun z hz => (R z hz).fixed)
    (fun _ l h => tank_high R0.close l (h.mono w)) ?_
    (fun z hz => (R z hz).residual R0 w (pt z hz) (ph z hz))
  intro y a l h
  exact arc_step R (fun z hz => tank_high R0.close (l z hz) ((h z hz).mono w)) at' ah a
    (fun z hz => (pt z hz).mono (le_add_of_nonneg_right w))
    (fun z hz => (h z hz).price.sub_trans (h 0 zero_mem_delta).price.sub_symm)

end

section

open ZoomCalc Vapor WGeo
open Mem (Port road Palette PaletteOK)

variable [Request] [Design] [Block]

/-! ## Scalar derivatives -/

variable {σ : K}

private theorem nearby {τ} (hs : |σ - 1| ≤ light / 2) (h : High 0 (τ-σ)) :
    |τ - 1| ≤ light := by
  have g : |τ - σ| ≤ light / 2 := by zprice +sign [h]
  exact (abs_sub_le τ σ 1).trans (by karith [hs, g])

theorem padding_exact : ExactPrice 0 padding := by
  unfold padding; zprice [slope_exact]

private theorem derivative_bound {f : K → K} {d}
    (hs : |σ - 1| ≤ light / 2) (df : HasDifZ f σ 1 d)
    (h : ∀ x y, |x - 1| ≤ light → |y - 1| ≤ light →
      |f x - f y| ≤ padding * |x - y|) :
    |d| ≤ 2 * padding := by
  obtain ⟨t, ht, tn, g⟩ := (((LimZ.punctured (x := (0 : K))).high 0).and
    (eventually_ne_puncturedZ.and (df.limZ.high 0))).exists
  rw [sub_zero] at ht
  let q := t⁻¹ * (f (σ + t) - f σ)
  have g' : High 0 (q - d) := by simpa only [smul_eq_mul, mul_one] using g
  have a : |q - d| ≤ padding := by zprice +sign [g', padding_pos, padding_exact]
  have b : |q| ≤ padding := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr tn)
    rw [← abs_mul, mul_comm q, show t * q = _ from mul_inv_cancel_left₀ tn _]
    simpa only [add_sub_cancel_left] using
      h (σ + t) σ (nearby hs (by simpa only [add_sub_cancel_left]))
        (hs.trans (by karith [light_pos]))
  rw [← sub_sub_cancel q d]
  exact (abs_sub _ _).trans (by karith [a,b])

variable [Loom]

/-- Where flat potential is read. -/
def center := Site.pick (Loom.N / 2)

theorem weights_constOrd (hs : |σ - 1| ≤ light) : Weights (constOrd σ) where
  lifts := lifts_constOrd _
  ordinary i hi := by rw [constOrd, ite_eq_right hi]; exact hs
  primary := by rw [constOrd, ite_eq_left rfl, sub_self, abs_zero]; karith [light_pos]

section

variable [Vapor] [VaporLaw]

omit [VaporLaw] in
theorem flat_eq : Vapor.flat σ = pot (constOrd σ) 0 center := rfl

theorem holAt_flat (hs : |σ - 1| ≤ light / 2) : HolAt Vapor.flat σ := by
  refine ⟨0, fun x a m => arc_pot
    (x := fun z => constOrd (x z))
    (fun _ hz => weights_constOrd (nearby hs (m hz))) ?_ center⟩
  intro i
  simp only [constOrd]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact .const _
  · simpa only [ite_eq_right hi]

theorem dflat_bound [ArcTheory] (hs : |σ - 1| ≤ light / 2) :
    |difZ Vapor.flat σ 1| ≤ 2 * padding := by
  refine derivative_bound hs ((holAt_flat hs).hasDifZ 1) (fun x y hx hy =>
    (pot_lipschitz (weights_constOrd hx) (weights_constOrd hy) (fun i => ?_) center).2)
  unfold constOrd
  split
  · rw [sub_self, abs_zero]; exact abs_nonneg _
  · exact le_rfl

end

variable [Through] [Book] [Prime] [Palette] [PaletteOK] [ElemTheory]
variable {p : Port} {t : K}

theorem holAt_level (hp : p.Admits) (ht : t ∈ road)
    (hs : |σ - 1| ≤ light / 2) : HolAt (level p t) σ := by
  refine ⟨localWidth, fun x a m => ?_⟩
  have h {z} (hz : z ∈ delta) := mem_disc.mp (m hz)
  have g := arc_off hp (t := fun _ => t) (fun _ _ => ht)
    (fun _ hz => pond_mem (nearby hs ((h hz).mono (by price [])))) (.const t) a
    (fun _ _ => by rw [sub_self]; exact .zero)
    (fun _ hz => (h hz).price.sub_trans (h zero_mem_delta).price.sub_symm)
  simpa only [off, sub_add_cancel] using (g.add ((Arc.const slope).mul a))

variable [ArcTheory]

theorem dlevel_bound (hp : p.Admits) (ht : t ∈ road) (hs : |σ - 1| ≤ light / 2) :
    |difZ (level p t) σ 1 - slope| ≤ 2 * padding :=
  derivative_bound (f := off p t) hs
    (((holAt_level hp ht hs).hasDifZ 1).sub ((HasDifZ.id.const_smul slope).congr_value
      (show slope • (1 : K) = slope from mul_one _)))
    (fun _ _ h g => off_lip hp ht (pond_mem h) (pond_mem g))

variable [Vapor] [VaporLaw]

theorem exact_ice_slope (hp : p.Admits) (ht : t ∈ road) (hs : |σ - 1| ≤ light / 2) :
    ExactPrice 0 (difZ Vapor.flat σ 1 + difZ (level p t) σ 1) := by
  obtain ⟨a,b⟩ := abs_le.mp (dlevel_bound hp ht hs)
  obtain ⟨c,d⟩ := abs_le.mp (dflat_bound hs)
  have lo : slope / 2 ≤ difZ Vapor.flat σ 1 + difZ (level p t) σ 1 := by
    karith [a,c,padding_le,padding_pos]
  have hi : difZ Vapor.flat σ 1 + difZ (level p t) σ 1 ≤ 2 * slope := by
    karith [b,d,padding_le,padding_pos]
  zprice +sign [lo, hi, slope_exact, slope_pos]

end

open ZoomCalc Vapor WGeo
open Mem (Port road Palette PaletteOK)

/-! ## Ice for prescribed target -/

variable [Request] [Design] [Block]

theorem road_zero : (0 : K) ∈ road := ⟨by karith, by karith⟩

variable [Loom]

theorem center_val : (center : K) = Loom.N / 2 := by
  have h := Loom.N_div.mul Loom.R_int
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ Loom.R_pos.ne'] at h
  exact Site.pick_coe_ok h (by karith [Loom.N_pos]) (by karith [Loom.N_pos])

theorem center_ne : center ≠ 0 := by
  intro e
  have h := center_val
  rw [e] at h
  change 0 = _ at h
  karith [h,Loom.N_pos]

theorem rigIce {d} (hd : (Goal.fixed d).Good) {p : Port} {t}
    (hp : p.Admits) (ht : t ∈ road) :
    Rig (.fixed d) (fun _ => center) (fun _ => p) (fun _ => t) 0 where
  good := hd
  lr := .const _
  lp := .const _
  lt := .const _
  lh := .const 0
  ne_zero _ := center_ne
  admits _ := hp
  road _ := ht
  bound _ := by rw [Pi.zero_apply, abs_zero]; exact padding_pos.le

variable [Vapor] [Palette]

def cube (d : K) (p : Port) (t : K) : Site → K :=
  solve (.fixed d) (fun _ => center) (fun _ => p) (fun _ => t) 0

@[instance_reducible] def freezeAt (d : K) : Ice where
  D := d
  mass p t := cube d p t center

variable [Through] [Book] [Prime] [PaletteOK] [VaporLaw] [GenericTheory] [TorusTheory]
variable {d : K}

theorem cube_balance (hd : (Goal.fixed d).Good) {p : Port} {t} (hp : p.Admits) (ht : t ∈ road) :
    d = Vapor.flat (cube d p t center) + level p t (cube d p t center) := by
  have R := rigIce hd hp ht
  unfold cube
  rw [flat_eq]
  let x := solve (.fixed d) (fun _ => center) (fun _ => p) (fun _ => t) 0
  have e : constOrd (x center) = x := by
    funext i
    by_cases hi : i = 0
    · rw [hi, constOrd, ite_eq_left rfl]
      exact R.zero.symm
    · unfold x
      rw [constOrd, ite_eq_right hi, ← R.fixed, step_ne center_ne, step_ne hi]
  rw [e]
  simpa only [Goal.target, Pi.zero_apply, add_zero] using R.balance center_ne rfl

theorem cube_start (hd : (Goal.fixed d).Good) {p q : Port}
    (hp : p.Admits) (hq : q.Admits) (he : p.ell = q.ell) (ht : p.ts = q.ts) :
    cube d p 0 = cube d q 0 := by
  have R := rigIce hd hp road_zero
  unfold cube
  refine (rigIce hd hq road_zero).unique R.holds ?_
  refine Eq.trans ?_ R.fixed
  funext i
  by_cases hi : i = 0
  · rw [hi, step_zero, step_zero]
  · rw [step_ne hi, step_ne hi, off, off]
    simp only [level, PaletteOK.start hp hq he ht (R.holds.pond center_ne) 0]

theorem span_cube (hd : (Goal.fixed d).Good) :
    Span ({p : Port | p.Admits} ×ˢ road) (fun z => cube d z.1 z.2) :=
  span_solve (fun _ hz => rigIce hd hz.1 hz.2) (.const _)
    (LiftsOn.fst (.fst .id)) (LiftsOn.snd (.fst .id)) (LiftsOn.const 0)

variable [ArcTheory] [ElemTheory]

theorem cube_arc (hd : (Goal.fixed d).Good) {p : Port} {t : K → K} (hp : p.Admits)
    (a : Arc t) (ht : ∀ z ∈ delta, t z ∈ road)
    (pt : ∀ z ∈ delta, Price (c 34) (t z - t 0)) :
    Arc (fun z => cube d p (t z)) ∧ ∀ z ∈ delta,
      Price (c 32) (cube d p (t z) - cube d p (t 0)) := by
  have R := fun z hz => rigIce hd hp (ht z hz)
  exact ⟨arc_solve R (fun _ => a) (.const _)
      (fun z hz _ => (pt z hz).mono (by price [])) (fun _ _ => by rw [sub_self]; exact .zero),
    fun z hz => (R z hz).price_solve (R 0 zero_mem_delta) (by price [])
      (fun _ => (pt z hz).mono (by price [])) (by rw [sub_self]; exact .zero)⟩

theorem freezeAt_law (hd : (Goal.fixed d).Good) :
    letI := freezeAt d
    IceLaw := by
  let := freezeAt d
  exact {
    bound := fun hp ht => (rigIce hd hp ht).ordinary center_ne
    balance := cube_balance hd
    start := fun hp hq he ht => congrFun (cube_start hd hp hq he ht) center
    lifts := (span_cube hd).eval .id (.const center) (fun _ h => h)
    arc := fun hp a ht pt =>
      have g := cube_arc hd hp a ht pt
      ⟨g.1 center, fun z hz => g.2 z hz center⟩
    slope := exact_ice_slope
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock
