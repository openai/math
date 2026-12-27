module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Taper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum.Phi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Linear schedules uniform in the invariant coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open Spec P3 Paired Jensen Vol Depth _root_.CategoryTheory CategoryTheory
open scoped ENNReal

/-- Short recurrence shape. -/
abbrev BundlePair (C : Context) := Pair (EntCat (Ban ℂ C.R.sat)) ℤ

/-- A pair admits this linear schedule. -/
structure Posture (C : Context) (s : ℤ → ℝ) (R : BundlePair C) : Prop where
  strict : Fold.Strict Ban.rank R
  ready : SD.Ready (C := C) R s

variable {C : Context} {s : ℤ → ℝ} {R : BundlePair C}

namespace Posture

variable (h : Posture C s R)

/-- Fixed linear realization. -/
def lift : SD.Lift (C := C) R (SD.Lin s) := (SD.linLift h.strict h.ready).some

abbrev pair : Pair (Entire (Ban ℂ C.R.sat)) ℤ := h.lift.pair

abbrev pivots := h.pair.blocks.p

theorem ld_eq (n : ℤ) : ld (h.pivots n) = ld (lanePivot C R n) := by
  funext z
  rw [← det_eq C R h.strict]
  exact (h.lift.fixed h.strict).log_det n z

theorem absSum_eq : absSum h.pivots = absSum (lanePivot C R) := by
  funext z
  simp only [absSum, h.ld_eq]

theorem pot_eq : pot h.pivots = pot (lanePivot C R) := by
  funext z
  simp only [pot, h.ld_eq]

abbrev perturb := h.pair.blocks - Blocks.basic _

theorem emits (t n) :
    Emits ((SD.delta (C := C) R).get t n).mat
      (SD.sd _ (s n)) (SD.sd _ (s (t.dst n))) (h.perturb.get t n).series := by
  exact WaterProof.Link.plays h.lift t n

abbrev coeff (t n) (z r : ℂ) (m) :=
  ((Entire.center z r).map (h.perturb.get t n)).series m

end Posture

variable {R' : BundlePair C}

/-- Fixed-level coefficient (thus in particular value) costs dominated
by the corresponding costs for another realization up to a unit shift. -/
def Follows (h : Posture C s R) (k : Posture C s R') : Prop :=
  ∀ t n z r m x, ocost (k.coeff t n z r m) x ≤ ocost (h.coeff t n z r m) (x-1)

section
open FlagBan
variable {A : Pair (EntCat (FlagBan ℂ C.R.sat)) ℤ}
local notation "forget" => entU ℂ C.R.sat
local notation "minor" => entQ ℂ C.R.sat

private theorem map_get (F : EntCat (FlagBan ℂ C.R.sat) ⥤ EntCat (Ban ℂ C.R.sat))
    [F.Additive] (t n) :
    (SD.delta (C := C) (A.map F)).get t n = F.map ((A.blocks - Blocks.basic _).get t n) := by
  rw [← Blocks.map_get, Blocks.map_sub, Blocks.map_basic]
  rfl

private theorem lift_tag (h : Posture C s (A.map forget)) (t n) :
    ∃ l, EBound l ((A.blocks - Blocks.basic _).get t n).mat ∧
      SD.Good (s n) l ∧ s n / 2 ≤ s (t.dst n) := by
  obtain ⟨l, hl, hg⟩ := h.ready.labels t n
  rw [map_get (C := C)] at hl
  exact ⟨l, (entU_reflects _ _).dBound hl, hg⟩

private theorem posture_minor (h : Posture C s (A.map forget))
    (k : Fold.Strict Ban.rank (A.map minor)) :
    Posture C s (A.map minor) := by
  refine ⟨k, ⟨fun t n => ?_⟩⟩
  obtain ⟨l, hl, hg⟩ := lift_tag h t n
  rw [map_get (C := C)]
  exact ⟨l, hl.map (Q_preserves _ _).pentire, hg⟩

private theorem emits_map (F : EntCat (FlagBan ℂ C.R.sat) ⥤ EntCat (Ban ℂ C.R.sat))
    [F.Additive] (h : Posture C s (A.map F)) (t n) :
    Emits (F.map ((A.blocks - Blocks.basic _).get t n)).mat
      (SD.sd _ (s n)) (SD.sd _ (s (t.dst n))) (h.perturb.get t n).series := by
  rw [← map_get (C := C)]
  exact h.emits t n

private theorem follows_minor (h : Posture C s (A.map forget))
    (k : Posture C s (A.map minor)) :
    Follows h k := by
  intro t n z r m x
  obtain ⟨l, hl, hg, hs⟩ := lift_tag h t n
  apply emit_ocost _ (emits_map _ h t n) (emits_map _ k t n)
  exact hg.linear (X := A.R n) (Y := A.R (t.dst n)) hs
    (h.strict.nonneg n) (h.strict.nonneg _) hl

theorem Posture.on_minor (h : Posture C s R)
    (k : Fold.Strict Ban.rank R') (hr : A.map forget = R) (hr' : A.map minor = R') :
    ∃ h' : Posture C s R', Follows h h' := by
  subst R; subst R'
  exact ⟨posture_minor h k, follows_minor h _⟩

end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {h : Posture C s R} {k : Posture C s R'}

private theorem Posture.eval_pivot (h : Posture C s R) (n) (z : ℂ) :
    @Eq ((Entire.eval z).obj (h.pair.R n) ⟶ (Entire.eval z).obj (h.pair.R n))
      ((Entire.eval z).map (h.pivots n) - 𝟙 _) (h.coeff .p n z 0 0) := by
  rw [← (Entire.eval z).map_id, ← (Entire.eval z).map_sub]
  exact (Formal.center_apply_zero ..).symm

theorem Follows.joint (a : Follows h k) (z t) :
    jointCost k.pivots z t ≤ jointCost h.pivots z (t+1) := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [h.eval_pivot, k.eval_pivot, show -(t+1) = -t - 1 by ring]
  exact a ..

theorem Follows.nuc (a : Follows h k) (n) (hn : NSeries (h.pivots n - 𝟙 _)) :
    NSeries (k.pivots n - 𝟙 _) := by
  obtain ⟨q,hq⟩ := hn
  refine ⟨q.comp (Growth.id + 1), fun m t ht => ?_⟩
  have e := a .p n 0 1 m (-t)
  simp only [Posture.coeff, Entire.center_zero_one, show -t - 1 = -(t+1) by ring] at e
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right (by positivity),
    Growth.one_apply, add_assoc]
  exact e.trans (hq m (t+1) (by positivity))

end BSD.P4.Invariant

namespace BSD.P4.Invariant

open Spec P3 Paired Jensen Vol Depth Fold _root_.CategoryTheory CategoryTheory Filter WaterProof _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

theorem active_schedules (m : ℕ) :
    ∀ᶠ N : ℝ in atTop, Link.Active m (fun i => 1 / (N + |(i : ℝ)|)^m) := by
  filter_upwards [SD.schedules m] with N hs
  obtain ⟨q,hq⟩ : Poly (fun i : ℤ => (i : ℝ)) (fun i => (N+|(i:ℝ)|)^m) := by
    growth_bound
  obtain ⟨n,hn⟩ := q.power
  refine ⟨hs,n,fun i => ?_⟩
  rw [one_div, inv_inv]
  exact (le_abs_self _).trans ((hq i).trans (hn _ (abs_nonneg _)))

structure Ambient (C : Context) (s : ℤ → ℝ) (R : BundlePair C) : Prop where
  posture : Posture C s R
  rapidBounds : RapidBounds posture.pair

variable {C : Context} {s : ℤ → ℝ} {R : BundlePair C}

theorem eventually_ambient (hr : JumpBridge.ReadyPair C R) :
    ∀ᶠ m in atTop, ∀ s, Link.Active m s → Ambient C s R := by
  filter_upwards [Link.linear hr] with m hm s hs
  obtain ⟨_,ht⟩ := hr.ticks
  have h : Posture C s R :=
    ⟨OpenPort.strict_of_ticks hr.nonneg hr.slender ht, (hm s hs).1⟩
  exact ⟨h, (hm s hs).2 h.lift⟩

theorem Ambient.taper (h : Ambient C s R) : UniformTaper h.posture.pivots := by
  exact h.rapidBounds.uniformTaper

theorem Ambient.under {R' : BundlePair C} {k : Posture C s R'}
    (h : Ambient C s R) (a : Follows h.posture k) :
    Under h.posture.pivots k.pivots :=
  ⟨fun n => a.nuc n (h.rapidBounds.sector.nuc n), fun z t _ => a.joint z t⟩

end BSD.P4.Invariant

namespace BSD.P4.Invariant.Datum

open _root_.CategoryTheory CategoryTheory OpenPort Relative Common P3 Vol Paired
open scoped TensorProduct

open Filter Jensen Fold Spec WaterProof
open scoped ENNReal

variable (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)
variable {X : Primary} (hx : Entry S X)
  {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)} (hb : tcomp b b = b)

/-- Admissible linear schedule, inherited from W by **every** invariant coefficient. -/
structure Booklet (s : ℤ → ℝ) : Prop where
  ambient : Ambient B.toContext s (reference B hs hx hb)
  posture (d : Datum B) : Posture B.toContext s (d.leaf hs hx hb)
  follows (d : Datum B) : Follows ambient.posture (posture d)

private theorem booklet_of {s} (h : Ambient B.toContext s (reference B hs hx hb)) :
    Booklet B hs hx hb s := by
  have lift (d : Datum B) : ∃ k : Posture B.toContext s (d.leaf hs hx hb), Follows h.posture k := by
    obtain ⟨A, u, q⟩ := d.lift_leaf hs hx hb
    exact h.posture.on_minor (d.leaf_strict hs hx hb) u q
  exact ⟨h, fun d => (lift d).choose, fun d => (lift d).choose_spec⟩

theorem booklets :
    ∀ᶠ m in atTop, ∀ s, Link.Active m s → Booklet B hs hx hb s := by
  have h : JumpBridge.ReadyPair B.toContext (reference B hs hx hb) :=
    analyticMaskReadyPair B _ hs ⟨X,hx⟩ hb
  exact (eventually_ambient h).mono fun _ ha s h' => booklet_of B hs hx hb (ha s h')

theorem booklet : ∃ s, Booklet B hs hx hb s := by
  obtain ⟨m, h⟩ := (booklets B hs hx hb).exists
  obtain ⟨N, hN⟩ := (active_schedules m).exists
  exact ⟨_, h _ hN⟩

namespace Booklet
variable {B hs hx hb} {s : ℤ → ℝ}
variable (h : Booklet B hs hx hb s) (d : Datum B)

abbrev pivots := (h.posture d).pivots

theorem under : Under h.ambient.posture.pivots (h.pivots d) :=
  h.ambient.under (h.follows d)

theorem formula : d.phi X b S = pot (h.pivots d) := by
  rw [phi_eq _ hs hx hb]
  exact (h.posture d).pot_eq.symm

open MeasureTheory Metric Real Set

/-- Growth with constants uniform in the invariant coefficient. -/
theorem growth : ∃ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ d,
    (∫⁻ z in closedBall 0 R, absSum (h.pivots d) z) ≤ ENNReal.ofReal (R^m) :=
  let ⟨m, hm⟩ := h.ambient.taper.growth
  ⟨m, hm.mono fun _ a d => a _ (h.under d)⟩

/-- Stretched-exponential normalization uniform in the invariant coefficient. -/
theorem taper : ∃ ξ ∈ Ioo (0:ℝ) 1, ∀ β ∈ Ioo (0:ℝ) 1, ∀ᶠ R : ℝ in atTop, ∀ d,
    (∫⁻ z in closedBall (R:ℂ) (β * R), absSum (h.pivots d) z) ≤
      ENNReal.ofReal (exp (-(R ^ ξ))) :=
  let ⟨ξ, hξ, he⟩ := h.ambient.taper.tapered
  ⟨ξ, hξ, fun β hβ => (he β hβ).mono fun _ a d => a _ (h.under d)⟩

end Booklet

end BSD.P4.Invariant.Datum

end OAI.NumberTheory.BirchSwinnertonDyer
