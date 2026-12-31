module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KLinear

/-!
# The bridge corridor

We work in latitude, using a certain curve within the arch (on its way
down) as a gate. End our layers close to this gate but at **positive**
clearance from it. This ensures contact with the arch in the interior
of the bridge is only with a convenient part of the arch apertures.
Here are coarse estimates, monotonicity along rays, etc. No price or
width calculus at this level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KLinear PairLift TrigBox

open Ultra Set ZoomCalc
open scoped ZoomCalc.Ferry

variable [Zoom]

/-- Curve in the arch. Only need it on `Icc 0.31 0.969`. -/
structure Gate where
  rail : K → K
  lifts : LiftsOn rail (Icc 0.31 0.969)
  hol {y} : y ∈ Icc 0.31 0.969 → HolAt rail y
  deriv {y} : y ∈ Icc 0.31 0.969 → difZ rail y 1 ∈ Icc 0 1
  box {y} : y ∈ Icc 0.31 0.969 → rail y ∈ Icc 0.022 0.06
  low {y} : y ∈ Icc 0.31 0.38 → rail y ≤ 0.027
  mid {y} : y ∈ Icc 0.31 0.918 → rail y ≤ 0.0438
  tall {y} : y ∈ Icc 0.93 0.969 → 0.041 ≤ rail y

def dock (g : K → K) (y : K) := g (max 0.32 (min 0.968 |y|))

lemma dock_in (y : K) : max 0.32 (min 0.968 |y|) ∈ Icc 0.31 0.969 := by klinear

lemma dock_abs (g : K → K) (y : K) : dock g |y| = dock g y := by rw [dock,abs_abs]; rfl

namespace Gate

variable (g : Gate) {x y : K}

lemma dock_box (y) : dock g.rail y ∈ Icc 0.022 0.06 := g.box (dock_in y)

lemma dock_lifts : LiftsOn (dock g.rail) univ :=
  g.lifts.comp ((LiftsOn.const _).max ((LiftsOn.const _).min LiftsOn.id.abs))
    fun y _ => dock_in y

variable [ArcTheory] [IntegrationTheory]

lemma lip (hx : x ∈ Icc 0.31 0.969) (hy : y ∈ Icc 0.31 0.969) (h : y ≤ x) :
    g.rail x - g.rail y ∈ Icc 0 (x-y) := by
  rcases h.eq_or_lt with rfl|l
  · klinear
  let i := Icc_subset_Icc hy.1 hx.2
  obtain ⟨z,hz,e⟩ := mean_valueZ l (g.lifts.mono i) fun z hz =>
    (g.hol (i (Ioo_subset_Icc_self hz))).hasDifZ 1
  have d := g.deriv (i (Ioo_subset_Icc_self hz))
  rw [e]
  exact ⟨mul_nonneg d.1 (sub_nonneg.mpr h), mul_le_of_le_one_left (sub_nonneg.mpr h) d.2⟩

lemma dock_mono (h : |y| ≤ |x|) :
    dock g.rail x - dock g.rail y ∈ Icc 0 (|x|-|y|) := by
  have q := g.lip (dock_in x) (dock_in y) (by klinear [h])
  exact ⟨q.1,q.2.trans (by klinear [h])⟩

lemma dock_lip (x y : K) : |dock g.rail x - dock g.rail y| ≤ |x-y| := by
  rcases le_total |x| |y| with h|h <;> klinear [g.dock_mono h]

end Gate

namespace Board
open scoped RealLinear

variable (b : Board)

lemma scale : K.real b.p ≤ (1e-20:K) ∧ K.real b.p ^ 1 = (K.real b.p : K) := by
  ferry []
  exact ⟨b.small,b.firstpow⟩

lemma posK (m : ℕ) : 0 < (K.real b.p : K)^m := pow_pos (by klinear [b.pos]) m

lemma prevK (n m : ℕ) (h : Nat.ble (n+1) m = true) :
    K.real b.p ^ m ≤ (1e-20:K) * K.real b.p ^ n := by
  ferry []
  exact b.prev n m h

meta section
open Lean Elab Meta Tactic

/-- Like `pencil`, for K. -/
scoped syntax "sketch" ppSpace term:max (colGt &" report")? (colGt " [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| sketch $b:term $[report%$r]? $[[$hs,*]]?) => do
  closeMainGoalUsing `sketch fun goal _ => do
    let e ← elabTerm b (some (mkConst ``Board))
    let facts ← (hs.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    let (_,pows) ← StateT.run (s:= #[1]) do
      for g in (← facts.mapM (fun x => inferType x)).push goal do
        (← instantiateMVars g).forEach fun t => do
          if t.isAppOfArity ``HPow.hPow 6 then
            if let some p := t.appArg!.nat? then
              if p > 1 && !(← get).contains p then modify (·.push p)
    let mut facts := (facts.push (mkApp (mkConst ``small) e)).push (mkApp (mkConst ``firstpow) e)
    let mut n := 1
    let rfl ← mkEqRefl (toExpr true)
    for m in pows.qsort (· ≤ ·) do
      if n < m then
        facts := facts.push (mkApp4 (mkConst ``prev) e (toExpr n) (toExpr m) rfl)
        n := m
    KLinear.prove goal (facts.push (mkApp2 (mkConst ``ppos) e (toExpr n))) #[] r.isSome

end

variable (i : Track)

/-- Nominal top and bottom inequalities in launch coordinate (meridian model). -/
def head (r y : K) := K.real (b.hi i) - (b.plate i).labelK r y

def foot (r y : K) := (b.plate i).labelK r y - K.real (b.lo i)

def bottom (y : K) := (b.plate i).orbitK (K.real (b.lo i)) y

lemma depth_gap (r y : K) : K.real b.p^3 ≤ b.head i r y + b.foot i r y := by
  unfold head foot
  klinear [b.lo_boxK i]

lemma mate_gap (r y : K) (h : i ≠ 0) : K.real b.p^3 = b.head i r y + b.foot i r y := by
  unfold head foot
  klinear [b.lo_mate i h]

lemma bottom_zero (y : K) : b.bottom 0 y = ridgeK 0.072 y := by
  unfold bottom
  ferry [y] via [Plate.Ready.orbit_reads,ridge_reads]
  · intro y
    rw [b.plate_zero,b.lo_zero,Plate.eq_orbit]
  · exact b.ready _

variable {y : K}

private lemma squeeze {x z c : K} (e : x = z*c) (hc : c ∈ Icc 1 4) :
    (z ≤ x ∧ x ≤ 4*z) ∨ (4*z ≤ x ∧ x ≤ z) := by
  rcases le_total z 0 with h|h
  · right; constructor <;> pairlift [h,hc.1,hc.2,e]
  · left; constructor <;> pairlift [h,hc.1,hc.2,e]

lemma roof_depth (hy : |y| < 0.97) (r : K) :
    (b.head i r y ≤ b.topK i y - r ∧ b.topK i y - r ≤ 4*b.head i r y) ∨
      (4*b.head i r y ≤ b.topK i y - r ∧ b.topK i y - r ≤ b.head i r y) := by
  have g := b.ready i
  have e := g.orbit_sub (K.real (b.hi i)) y ((b.plate i).labelK r y)
  rw [g.orbit_label] at e
  exact squeeze e (g.stretchK hy)

lemma floor_depth (hy : |y| < 0.97) (r : K) :
    (b.foot i r y ≤ r - b.bottom i y ∧ r - b.bottom i y ≤ 4*b.foot i r y) ∨
      (4*b.foot i r y ≤ r - b.bottom i y ∧ r - b.bottom i y ≤ b.foot i r y) := by
  have g := b.ready i
  have e := g.orbit_sub ((b.plate i).labelK r y) y (K.real (b.lo i))
  rw [g.orbit_label] at e
  exact squeeze e (g.stretchK hy)

/-- Safely in the slab, meridian label between waterlines to low precision. -/
structure Berth (r y : K) : Prop where
  lat : |y| < 0.97
  head : -1e-6 ≤ b.head i r y
  foot : -1e-6 ≤ b.foot i r y

lemma head_zero_abs (r y : K) : b.head 0 r |y| = b.head 0 r y := by
  unfold head
  ferry [r,y] via [Plate.Ready.label_reads]
  · intro r y
    rw [b.plate_zero,Plate.label,Plate.label,Plate.eq_span,Plate.eq_span,
      show Plate.eq.vel = 0 from rfl]
    rcases abs_cases y with h|h <;> simp [h.1,lap_neg]
  all_goals exact b.ready _

lemma foot_zero_abs (r y : K) : b.foot 0 r |y| = b.foot 0 r y := by
  have e := b.head_zero_abs r y
  unfold head at e; unfold foot
  klinear [e]

lemma berth_zero_abs (r y : K) : b.Berth 0 r |y| ↔ b.Berth 0 r y := by
  constructor
  · rintro ⟨h,a,c⟩
    exact ⟨by rwa [abs_abs] at h,b.head_zero_abs r y ▸ a,b.foot_zero_abs r y ▸ c⟩
  · rintro ⟨h,a,c⟩
    exact ⟨by rwa [abs_abs],by rwa [head_zero_abs],by rwa [foot_zero_abs]⟩

lemma bank_low (hy : |y| < 0.38001) : 0.029 ≤ b.bottom 0 y := by
  rw [bottom_zero]
  revert hy
  ferry [y] via [ridge_reads]
  intro y h
  unfold ridge lap
  trigbox [show y ∈ Icc (-0.38001) 0.38001 by rlinear [h]]

lemma bank_tall (h : |y| ∈ Ioo 0.4199 0.97) : b.bottom 0 y ≤ 0.020 := by
  rw [bottom_zero]
  revert h
  ferry [y] via [ridge_reads]
  intro y h
  rw [show ridge _ y = ridge 0.072 |y| by
    rcases abs_cases y with a|a <;> simp [a.1,ridge_neg]]
  unfold ridge lap
  trigbox [show |y| ∈ Icc 0.4199 0.97 by rlinear [h]]

lemma bank_all (y : K) : b.bottom 0 y ≤ 0.072 := by
  rw [bottom_zero]
  ferry [y] via [ridge_reads]
  exact ridge_bound (by rlinear)

lemma ridge_absK (y : K) : ridgeK 0.24 |y| = ridgeK 0.24 y := by
  ferry [y] via [ridge_reads]
  intro y
  rcases abs_cases y with h|h <;> simp [h.1, ridge_neg]

lemma ridge_north {y : K} (h : |y| < 0.97) :
    (|y| < 0.918001 → 0.04407 ≤ ridgeK 0.24 y) ∧
    (|y| < 0.651 → 0.156 ≤ ridgeK 0.24 y) ∧
    (0.9299 < |y| → ridgeK 0.24 y ≤ 0.039) ∧
    (0.8499 < |y| → ridgeK 0.24 y ≤ 0.100) ∧
    (0.4199 < |y| → ridgeK 0.24 y ≤ 0.211) := by
  rw [← ridge_absK]
  revert h
  ferry [y] via [ridge_reads]
  intro y h
  unfold ridge lap
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro g
  · trigbox [show |y| ∈ Icc 0 0.918001 by rlinear [g]]
  · trigbox [show |y| ∈ Icc 0 0.651 by rlinear [g]]
  · trigbox [show |y| ∈ Icc 0.9299 0.97 by rlinear [h,g]]
  · trigbox [show |y| ∈ Icc 0.8499 0.97 by rlinear [h,g]]
  · trigbox [show |y| ∈ Icc 0.4199 0.97 by rlinear [h,g]]

namespace Berth

variable {b i} {r : K} (a : b.Berth i r y)
include a

lemma label : (b.plate i).labelK r y ∈ Icc 0.0719 0.2401 := by
  klinear (expand := [Board.head,Board.foot]) [a.head,a.foot,b.hi_boxK i,b.lo_boxK i]

lemma cap : r ≤ 0.240004 := by
  klinear [b.roof_depth i a.lat r,a.head,b.roofK a.lat i]

lemma ridge : r ≤ ridgeK 0.24 y + 0.000005 := by
  sketch b [b.nearK a.lat i,b.roof_depth i a.lat r,a.head]

lemma tall (h : 0.93 ≤ |y|) : r ≤ 0.040 := by klinear [a.ridge,ridge_north a.lat,h]

lemma reach (h : 0.108 ≤ r) : |y| < 0.85 := by klinear [a.ridge,ridge_north a.lat,h]

lemma bound (h : 0.42 ≤ |y|) : r ≤ 0.212 := by klinear [a.ridge,ridge_north a.lat,h]

lemma along (h : b.head i r y ≤ 1e-5) : ridgeK 0.24 y - 0.00005 ≤ r := by
  sketch b [b.nearK a.lat i,b.roof_depth i a.lat r,h]

lemma mate (h : i ≠ 0) : b.head i r y ≤ 1e-5 := by
  sketch b [a.foot,b.mate_gap i r y h]

variable (g : Gate)

lemma end_top (h : b.head i r y ≤ 1e-5) (x : |y| ≤ 0.918) :
    0.0002 ≤ r - dock g.rail y := by
  unfold dock
  have l := dock_in y
  klinear [x,a.along h,ridge_north a.lat,g.mid ⟨l.1, by klinear [x]⟩]

lemma roomy (x : |y| ≤ 0.38) : 0.0002 ≤ r - dock g.rail y := by
  by_cases h : i = 0
  · subst i
    unfold dock
    have l := dock_in y
    klinear [a.foot,b.floor_depth 0 a.lat r,b.bank_low (y := y) (by klinear [x]),
      g.low ⟨l.1,by klinear [x]⟩]
  · exact a.end_top g (a.mate h) (by klinear [x])

lemma room (h : dock g.rail y - 1e-5 ≤ r) :
    |y| < 0.93 ∧ 0.021 ≤ r := by
  by_cases e : 0.93 ≤ |y|
  · unfold dock at h
    klinear [h,a.tall e,g.tall ⟨by klinear [e],(dock_in y).2⟩]
  klinear [e,h,g.dock_box y]

lemma exit_top (h : b.head i r y ≤ 1e-5) (x : |r - dock g.rail y| ≤ 1e-5) :
    |y| ∈ Ioo 0.918 0.93 := by
  klinear [x,a.end_top g h,a.room g]

lemma slope_bound : |(b.plate i).speedK r y| ≤ 25 :=
  (b.ready i).speedBox a.lat (by klinear [a.label])

lemma mids (h : b.head i r y ≤ 1e-5) (x : |y| ≤ 0.65) : 0.155 ≤ r := by
  klinear [ridge_north a.lat,x,a.along h]

end Berth

lemma Berth.edge {r : K} {b : Board} (a : b.Berth 0 r y) (g : Gate)
    (h : b.foot 0 r y ≤ 1e-5) (x : dock g.rail y - 1e-5 ≤ r) :
    |y| < 0.42 := by
  have u : |y| ∈ Ioo 0.4199 0.97 → _ := b.bank_tall
  klinear [u,a.lat,h,x,g.dock_box y,b.floor_depth 0 a.lat r]

/-! ## Speeds -/

omit [Zoom] in
private theorem standard {a z : ℝ}
    (ha : a ∈ Icc 0.071 0.241) (hz : z ∈ Icc 0.375 0.97) :
    rate a z ∈ Icc (-1.99) (-0.101) ∧
      (z ∈ Icc 0.564 0.572 → rate a z ≤ -0.224) := by
  unfold rate lap lapRate
  constructor
  · trigbox 2 [ha,hz]
  · intro h
    trigbox [ha,h]

omit [Zoom] in
private theorem all_speeds {r z : ℝ} (hz : z ∈ Icc 0.375 0.97)
    (hr : (b.plate i).label r z ∈ Icc 0.071 0.241)
    (depth : i ≠ 0 → |r - b.top i z| ≤ 1e-4) :
    (b.plate i).speed r z ∈ Icc (-2) (-0.1) ∧
      (z ∈ Icc 0.564 0.572 → (b.plate i).speed r z ≤ -0.223) := by
  by_cases h : i = 0
  · subst i
    rw [plate_zero] at hr ⊢
    rw [Plate.speed,Plate.eq_slope]
    rlinear [standard hr hz]
  have j := standard (a := 0.24) (by rlinear) hz
  have a : z ∈ Icc (-0.97) 0.97 := by rlinear [hz]
  rw [speed]
  pencil b [j,(b.near a i).2,weak_mul ((b.ready i).gain_box a) (depth h)]

lemma Berth.speeds {b : Board} {i : Track} {r : K} (a : b.Berth i r y) (h : 0.38 ≤ y) :
    (b.plate i).speedK r y ∈ Icc (-2) (-0.1) ∧
      (y ∈ Ioo 0.564 0.572 → (b.plate i).speedK r y ≤ -0.223) := by
  let d : ℝ := if i = 0 then 0 else 1
  have s : y ∈ Ioo 0.375 0.97 → (b.plate i).labelK r y ∈ Ioo 0.071 0.241 →
      (K.real d < 1 ∨ |r - b.topK i y| < 1e-4) →
      (b.plate i).speedK r y ∈ Icc (-2) (-0.1) ∧
        (y ∈ Ioo 0.564 0.572 → (b.plate i).speedK r y ≤ -0.223) := by
    ferry [r,y] via [Plate.Ready.label_reads,top_reads,Plate.Ready.speed_reads]
    · intro r y hy hl e
      unfold d at e
      have j := b.all_speeds i (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hl)
        (by rlinear [e])
      exact ⟨j.1,fun g => j.2 (Ioo_subset_Icc_self g)⟩
    all_goals first | exact b.ready _ | exact a.lat
  apply s (by klinear [h,a.lat]) (by klinear [a.label])
  unfold d
  klinear [a.head,b.roof_depth i a.lat r,a.mate]

lemma speed_neg_zero {r : K} (hy : |y| < 0.97) :
    (b.plate 0).speedK r (-y) = -(b.plate 0).speedK r y := by
  have hn : |-y| < 0.97 := by klinear [hy]
  ferry [r,y] via [Plate.Ready.speed_reads]
  · intro r y
    simp only [b.plate_zero,Plate.speed,Plate.label,Plate.eq_span,lap_neg,
      show Plate.eq.vel = 0 from rfl, zero_mul,Plate.eq_slope]
    simp [rate,lap_neg,lapRate]
  all_goals first | exact b.ready _ | assumption

lemma Berth.south {b : Board} {r y : K} (a : b.Berth 0 r y) (h : y ≤ -0.38) :
    (b.plate 0).speedK r y ∈ Icc 0.1 2 := by
  have n : -y = |y| := by klinear [h]
  have q : b.Berth 0 r (-y) := by rwa [n,berth_zero_abs]
  have l := (q.speeds (by klinear [h])).1
  rw [speed_neg_zero b a.lat] at l
  klinear [l]

end Board

/-! ## Along rulings

Our raw dock clearance. Also cut off mates at latitude .47. Thus
small clearance means we are either meeting the arch (in its middle)
or entering a mate (buried in B).

This is only used together with other conditions (including
safety margins and terminal cutoffs); in particular the rail is
only evaluated in its reliable range.
-/

def sill (i : Track) (g : Gate) (r y : K) :=
  if i = 0 then r - dock g.rail y else min (r - dock g.rail y) (y - 0.47)

namespace Board.Berth

variable {b : Board} {i : Track} {r y : K} (a : b.Berth i r y)
include a

lemma on (g : Gate) (h : -1e-5 ≤ sill i g r y) :
    |y| < 0.93 ∧ 0.021 ≤ r ∧ (i ≠ 0 → 0.469 ≤ y) := by
  unfold sill at h
  split at h
  next hi => klinear [hi,h,a.room g]
  · klinear [h,a.room g]

lemma mate_room (g : Gate) (h : i ≠ 0) (x : |y| ≤ 0.918) :
    0.0002 ≤ r - dock g.rail y :=
  a.end_top g (a.mate h) x

lemma mate_low (g : Gate) (h : i ≠ 0) (h₀ : y ≤ 0.65)
    (l : sill i g r y ≤ 1e-4) :
    y ≤ 0.4701 ∧ sill i g r y = y - 0.47 := by
  have n : r - dock g.rail y < y - 0.47 → -0.918 ≤ y := by
    -- Even at southern edge, mate R is positive or nearly so
    have t : 0 ≤ ridgeK 0.24 y := by
      have s : |y| < 0.97 → 0 ≤ ridgeK 0.24 y := by
        ferry [y] via [ridge_reads]
        intro y hy
        unfold Bridge.ridge lap
        trigbox [show y ∈ Icc (-0.97) 0.97 from abs_le.mp hy.le]
      exact s a.lat
    klinear [t,a.along (a.mate h),g.dock_box y]
  rw [sill,ite_eq_right h] at l ⊢
  klinear [n,h₀,l,a.mate_room g h]

end Board.Berth

namespace Board

/-- The meridian path for a viable label. -/
structure Path (b : Board) (i : Track) where
  r : K → K
  y : K → K
  base : y 0 = K.real (launch i)
  berth {t} : t ∈ (b.plate i).range 0 → b.Berth i (r t) (y t)
  slope {t} : t ∈ (b.plate i).range 0 →
    ∃ v, HasDifZ r t 1 v ∧ (0.38 ≤ y t → v ≤ -0.019) ∧
      (i = 0 → y t ≤ -0.38 → 0.019 ≤ v)
  gain {t u} : t ≤ u → t ∈ (b.plate i).range 0 → u ∈ (b.plate i).range 0 →
    y u - y t ∈ Icc (0.2*(u-t)) (2*(u-t))
  lift_r : LiftsOn r ((b.plate i).range 0)
  lift_y : LiftsOn y ((b.plate i).range 0)
  reaches {z} : |z| < 0.96 → ∃ t ∈ (b.plate i).range 0, y t = z

namespace Path
open scoped KArith

variable {b : Board} {i : Track} (p : b.Path i)

def depth (g : Gate) (t : K) := sill i g (p.r t) (p.y t)

lemma lifts (g : Gate) : LiftsOn (p.depth g) ((b.plate i).range 0) := by
  have e := p.lift_r.sub (g.dock_lifts.comp p.lift_y fun _ _ => mem_univ _)
  unfold depth sill
  split
  · exact e
  · exact e.min (p.lift_y.sub (.const _))

variable (g : Gate) {t u : K}

lemma base_box :
    p.y 0 ∈ Icc 0 0.65 ∧ (i = 0 → p.y 0 = 0) ∧ (i ≠ 0 → 0.53 ≤ p.y 0) := by
  rw [p.base]
  refine ⟨by klinear [launch_box i], ?_, ?_⟩
  · rintro rfl
    rw [launch,map_zero]
  · intro h; klinear [launch_mate i h]

lemma center (a : t ∈ (b.plate i).range 0) (h : |t| ≤ 0.01) :
    0.0002 ≤ p.depth g t := by
  have v : |p.y t - p.y 0| ≤ 0.02 := by
    have z := (b.ready i).range_zero
    rcases le_total 0 t with l|l
    · klinear [l,h,p.gain l z a]
    · klinear [l,h,p.gain l a z]
  unfold depth sill
  split
  next e => klinear [e,p.base_box,v,(p.berth a).roomy g]
  next e => klinear [e,p.base_box,v,(p.berth a).mate_room g e]

variable [ArcTheory] [IntegrationTheory]

omit [ArcTheory] in
private lemma sec (l : t ≤ u) (a : t ∈ (b.plate i).range 0) (c : u ∈ (b.plate i).range 0) :
    ∃ v, p.r u - p.r t = v*(u-t) ∧
      (0.38 ≤ p.y t → v ≤ -0.019) ∧ (i = 0 → p.y u ≤ -0.38 → 0.019 ≤ v) := by
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨v,_,x⟩ := p.slope a
    exact ⟨v,by karith,x⟩
  have s := Icc_subset_Icc a.1 c.2
  obtain ⟨z,h,e⟩ := mean_valueZ (f' := fun z => difZ p.r z 1) l (p.lift_r.mono s)
    (fun z hz => by
      obtain ⟨_,v,_⟩ := p.slope (s (Ioo_subset_Icc_self hz))
      rwa [v.difZ])
  have hz := s (Ioo_subset_Icc_self h)
  obtain ⟨v,d,x⟩ := p.slope hz
  rw [d.difZ] at e
  exact ⟨v,e,by klinear [x,h,p.gain h.1.le a hz,p.gain h.2.le hz c]⟩

/-- Towards the arch (positive affine direction), strictly running
out of the corridor once depth is small. -/
lemma positive (a : t ∈ (b.plate i).range 0) (c : u ∈ (b.plate i).range 0)
    (n : 0 ≤ t) (l : t ≤ u) (h : p.depth g t ≤ 1e-4) :
    p.depth g u + 0.019*(u-t) ≤ p.depth g t := by
  have y := p.gain n (b.ready i).range_zero a
  have y0 := p.base_box
  have t₀ : 0.38 ≤ p.y t := by
    unfold depth sill at h
    split at h
    next e => klinear [h,e,y,y0,n,(p.berth a).roomy g]
    next e => klinear [e,y,y0,n]
  obtain ⟨v,e,d,_⟩ := p.sec l a c
  have r : p.r u-p.r t ≤ -0.019*(u-t) := e ▸
    mul_le_mul_of_nonneg_right (d t₀) (sub_nonneg.mpr l)
  have q := (g.dock_mono (show |p.y t| ≤ |p.y u| by klinear [p.gain l a c,l,t₀])).1
  unfold depth sill at h ⊢
  by_cases e0 : i = 0
  · simp only [ite_eq_left e0]
    klinear [r,q]
  · simp only [ite_eq_right e0] at h ⊢
    klinear [e0,h,y,y0,n,r,q]

lemma negative (a : t ∈ (b.plate i).range 0) (c : u ∈ (b.plate i).range 0)
    (n : t ≤ 0) (l : u ≤ t) (h : p.depth g t ≤ 1e-4) :
    p.depth g u + 0.019*(t-u) ≤ p.depth g t := by
  have y := p.gain n a (b.ready i).range_zero
  have y0 := p.base_box
  by_cases e0 : i = 0
  · simp only [depth,sill,ite_eq_left e0] at h ⊢
    have t₀ : p.y t ≤ -0.38 := by klinear [h,y,y0,n,e0,(p.berth a).roomy g]
    obtain ⟨v,e,_,d⟩ := p.sec l c a
    have r : 0.019*(t-u) ≤ p.r t-p.r u := e ▸
      mul_le_mul_of_nonneg_right (d e0 t₀) (sub_nonneg.mpr l)
    have q := (g.dock_mono (show |p.y t| ≤ |p.y u| by klinear [p.gain l c a,l,t₀])).1
    klinear [r,q]
  · rw [depth,depth,((p.berth a).mate_low g e0 (by klinear [y,y0,n]) h).2,sill,ite_eq_right e0]
    klinear [l,p.gain l c a]

lemma prefix_depth (a : t ∈ (b.plate i).range 0) (h : u ∈ uIcc 0 t) :
    min 1e-4 (p.depth g t) ≤ p.depth g u := by
  have z := (b.ready i).range_zero
  rcases mem_uIcc.mp h with l|l
  · klinear [l,p.positive g (Icc_subset_Icc z.1 a.2 l) a l.1 l.2]
  · klinear [l,p.negative g (Icc_subset_Icc a.1 z.2 l) a l.2 l.1]

omit [ArcTheory] in
lemma witness {x : K} (h : |x| ≤ 1e-5) :
    (∃ t ∈ (b.plate i).range 0, 0 ≤ t ∧ p.depth g t = x) ∧
      (∃ t ∈ (b.plate i).range 0, t ≤ 0 ∧ p.depth g t = x) := by
  have z := (b.ready i).range_zero
  have d : x ≤ p.depth g 0 := by klinear [h,p.center g z (by klinear)]
  have v := p.base_box
  have low {t} (a : t ∈ (b.plate i).range 0) (r : 0.93 ≤ |p.y t|) : p.depth g t ≤ x := by
    unfold depth
    klinear [r,(p.berth a).on g,h]
  constructor
  · obtain ⟨t,a,e⟩ := p.reaches (z := 0.94) (by klinear)
    have l : 0 ≤ t := by
      by_contra! w
      klinear [w,p.gain w.le a z,v,e]
    have s := Icc_subset_Icc z.1 a.2
    rw [← uIcc_of_le l] at s
    obtain ⟨u,c,q⟩ := intermediate_valueZ ((p.lifts g).mono s)
      (mem_uIcc.mpr (.inr ⟨low a (by klinear [e]),d⟩))
    refine ⟨u,s c,?_,q⟩
    rw [uIcc_of_le l] at c; exact c.1
  · obtain ⟨t,a,e⟩ := p.reaches (z := -0.94) (by klinear)
    have l : t ≤ 0 := by
      by_contra! w
      klinear [w,p.gain w.le z a,v,e]
    have s := Icc_subset_Icc a.1 z.2
    rw [← uIcc_of_le l] at s
    obtain ⟨u,c,q⟩ := intermediate_valueZ ((p.lifts g).mono s)
      (Icc_subset_uIcc ⟨low a (by klinear [e]),d⟩)
    refine ⟨u,s c,?_,q⟩
    rw [uIcc_of_le l] at c; exact c.2

end Path

variable (b : Board) (i : Track)

def viable (a : K) : Prop :=
  a ∈ Icc (K.real (b.lo i) - 0.9e-6) (K.real (b.hi i) + 0.9e-6)

lemma width {a : K} (h : b.viable i a) : a ∈ Plate.width 0.004 := by
  klinear (expand := [Plate.width,viable]) [h,b.lo_box i,b.hi_box i]

lemma width₀ {a : K} (h : b.viable i a) : a ∈ Plate.width 0 := by
  klinear (expand := [Plate.width]) [b.width i h]

variable {b i} {σ ε : K} {m : KV 4 → KV 4} (h : (b.plate i).Shape σ ε m) {q : KV 4}

open Plate (atTime atTime_mem)

lemma berth (h : (b.plate i).Shape σ ε m) (a : q ∈ (b.plate i).slab 0)
    (w : b.viable i (q 2)) :
    b.Berth i (m q 2) (σ*m q 3) := by
  have e : |(b.plate i).labelK (m q 2) (σ*m q 3)-q 2| ≤ ε :=
    (h.pos a).near (by decide : (2:Fin 4) ≠ 1)
  exact ⟨(h.view a).lat, by klinear (expand := [head,viable]) [e,w,h.tiny],
    by klinear (expand := [foot,viable]) [e,w,h.tiny]⟩

variable [ArcTheory] [IntegrationTheory]

def passage (w : b.viable i (q 2)) (start : σ*m (atTime q 0) 3 = K.real (launch i)) :
    b.Path i where
  r t := m (atTime q t) 2
  y t := σ*m (atTime q t) 3
  base := start
  berth a := berth h (atTime_mem (b.width₀ i w) a) w
  slope {t} a := by
    have x := atTime_mem (q := q) (b.width₀ i w) a
    have f := berth h x w
    refine ⟨_,(h.track_dif x).apply 2,?_,?_⟩
    · intro y
      have r := h.line x
      pairlift [(f.speeds y).1.2,r.pace.1,r.slope,h.tiny.2]
    · rintro rfl y
      have r := h.line x
      pairlift [(f.south y).1,r.pace.1,r.slope,h.tiny.2]
  gain := h.track_gain (b.width₀ i w)
  lift_r := (h.track_lifts (b.width₀ i w)).apply 2
  lift_y := (LiftsOn.const _).mul ((h.track_lifts (b.width₀ i w)).apply 3)
  reaches := h.track_reach (b.width₀ i w)

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
