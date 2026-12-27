module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest.Window.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Realm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Bouquet.Fuel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HSystem.Direct
import Mathlib.Tactic.Linarith

/-!
# Further arithmetic and the entropy certificate

Compare the body and ambient optimizers in the bounded case.
Prove grading excess inequality with charge formula from augmented grading.
Construct atlas and realm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open _root_.CategoryTheory CategoryTheory MonoidalCategory

open _root_.Filter Filter Topology Set

variable {P : Places} {G : Rig} {σ : Scale} {A C : Label σ}
  {B : Anchored P G σ} (Q : Bouquet B) {j : Option P}

namespace Bouquet
open Nest Bath

section
variable (S : Finset P)

/-- Optimization with selected references. -/
def aim (z : ∀ j, (Q.nest j).pt A) : (Q.nest none).pt A :=
  ⟨B.optimum S (fun j => Q.reveal (z j)), Q.opt S (fun j => Q.reveal_mem (z j))⟩

theorem aim_act (e : A ≅ C) (z : ∀ j, (Q.nest j).pt A) :
    Q.aim S (fun j => e ◃ z j) = e ◃ (Q.aim S z) := by
  apply Subtype.ext
  exact B.prox_expense_act S (B.F.mapIso e) (fun v => Q.reveal (z (some v)))
    (Q.reveal (z none))

theorem reveal_aim (z : ∀ j, (Q.nest j).pt A) :
    Q.reveal (Q.aim S z) = B.optimum S (fun j => Q.reveal (z j)) := rfl

theorem aim_tensor (z : ∀ j, (Q.nest j).pt A) (w : ∀ j, (Q.nest j).pt C) :
    Q.aim S (fun j => z j ⊗ₛ w j) = Q.aim S z ⊗ₛ Q.aim S w := by
  rw [← reveal_inj, reveal_tensor, reveal_aim, reveal_aim, reveal_aim]
  simp only [reveal_tensor]
  exact Q.opt_split S (fun j => Q.reveal_mem (z j)) (fun j => Q.reveal_mem (w j))

theorem aim_emit {z : ∀ j, (Q.nest j).pt A} {w : ∀ j, (Q.nest j).pt C} {f}
    (h : ∀ j, Emit (z j) f (w j)) : Emit (Q.aim S z) f (Q.aim S w) := by
  rw [Emit, ← aim_tensor, ← aim_act]
  exact congrArg (Q.aim S) (funext h)

private theorem prox_same (T : HSystem P G) (I : G) {y : T.gen.pt I} (hy : T.h y = 0) :
    prox (expense P.weight (T.solar I) T.h S (fun v => T.solar I v y) y) =
      CAT.scale ((∑ v ∈ S, P.weight v) + 1) y := by
  let s := ∑ v ∈ S, P.weight v
  have hs : 0 ≤ s := Finset.sum_nonneg fun v _ => (P.pos v).le
  have hr : 0 ≤ s + 1 := by positivity
  apply Eq.symm
  apply ((T.isAR I).isExpense_expense S _ _).cone.eq_prox_of_le
  intro x
  have h := ((T.isAR I).isExpense_aug S (fun v => T.solar I v y)).cone.support x
  rw [(T.isAR I).prox_geom S hy, pair_scale_right hs] at h
  rw [objective, ((T.isAR I).isExpense_expense ..).map_scale hr, objective,
    expense, expense]
  refine le_trans ?_ (add_le_add (add_le_add h le_rfl) le_rfl)
  rw [aug, hy, zero_add]
  simp only [Jsum, Solar.J_self, ← Finset.sum_mul, pair_self, ← WithTop.coe_add,
    Cost.nn_smul_coe hr, WithTop.coe_le_coe]
  have d := sq_nonneg (dist x (CAT.scale (s + 1) y))
  rw [dist_sq_pair, pair_scale_right hr, dist_zero_scale hr] at d
  rw [dist_zero_scale hr]
  dsimp [s] at *
  linarith only [d]

theorem aim_c (A) (t) :
    Q.aim S (fun j => (Q.nest j).c t A) =
      (Q.nest none).c (((∑ v ∈ S, P.weight v)+1)*t) A := by
  rw [← reveal_inj, reveal_aim]
  simp only [reveal_c]
  have e := prox_same S B.toHSystem _ (B.h_c (t := t) trivial A)
  have hs : 0 ≤ (∑ v ∈ S, P.weight v)+1 :=
    add_nonneg (Finset.sum_nonneg fun v _ => (P.pos v).le) zero_le_one
  simp only [System.solar_apply, Burner.R_c, B.scale_c hs] at e
  exact e

theorem aim_bounds {z : ∀ j, (Q.nest j).pt A} {a b}
    (h : ∀ j, (Q.nest j).Bounds a b (z j)) :
    (Q.nest none).Bounds (((∑ v ∈ S, P.weight v)+1)*a) (((∑ v ∈ S, P.weight v)+1)*b)
      (Q.aim S z) := by
  constructor
  · rw [Therm.Low, ← aim_c]
    exact Q.aim_emit S (fun j => (h j).low)
  · rw [Therm.High, ← aim_c]
    exact Q.aim_emit S (fun j => (h j).high)

theorem exists_optimum (z : ∀ j, (Q.nest j).Bath A) {a b}
    (h : ∀ j, (Q.nest j).Bounds a b (z j).val) :
    ∃ x : Q.Core A, Q.view x = B.optimum S (fun j => Q.view (z j)) :=
  have hx : (Q.nest none).Emitter (Q.aim S (fun j => (z j).val)) :=
    ⟨(Q.aim_bounds S h).capped, Q.aim_emit S (fun j => (z j).self)⟩
  ⟨ofEmitter hx, Q.reveal_aim S _⟩

theorem objective_view (x : Q.Core A) (z : ∀ v, Q.Local v A) (y : Q.Core A) :
    objective
      (expense P.weight (B.solar _) B.h S (fun v => Q.view (z v)) (Q.view x)) (Q.view y) =
    objective (expense P.weight (Q.sun A) Q.height S z x) y := by
  rw [objective, expense, aug_view, pair_view]; rfl

theorem view_prox (z : ∀ j, (Q.nest j).Bath A) {a b}
    (h : ∀ j, (Q.nest j).Bounds a b (z j).val) :
    Q.view (prox (expense P.weight (Q.sun A) Q.height S (fun v => z (some v)) (z none))) =
      B.optimum S (fun j => Q.view (z j)) := by
  obtain ⟨x,hx⟩ := Q.exists_optimum S z h
  rw [← hx]
  symm
  apply congrArg Q.view
  apply ((Q.ar A).isExpense_expense ..).cone.eq_prox_of_le
  intro y
  rw [← objective_view, ← objective_view, hx]
  exact ((B.isAR _).isExpense_expense ..).cone.prox_le _

theorem view_sector {x y : Q.Core A} (hx : Bound 0 x) (hy : Bound 0 y) :
    Q.view (prox (expense P.weight (Q.sun A) Q.height S (fun v => Q.sun A v y) x)) =
      prox (expense P.weight (B.solar _) B.h S (fun v => B.R v (Q.view y)) (Q.view x)) := by
  let z : ∀ j, (Q.nest j).Bath A := Option.rec x (fun v => Q.sun A v y)
  obtain ⟨a,b,ha,hb⟩ := (Q.nest none).joint_bounds ((emitter_iff x).mpr hx).capped
    ((emitter_iff y).mpr hy).capped
  exact Q.view_prox S z (Option.rec ha (fun v => Q.reduce_bounds v hb))

/-! ## Determinant excess -/

/-- Dilation followed by specialization. -/
def land (v : P) (t : ℝ) (x : Q.Core A) : Q.Local v A :=
  Q.sun A v (CAT.scale t x)

variable (v : P) {t : ℝ}

theorem land_vol (ht : 0 ≤ t) (x : Q.Core A) :
    vol (Q.land v t x) = t * vol x := by
  rw [land, Solar.vol_map, vol_scale ht]

theorem land_emit {x : Q.Core A} {y : Q.Core C} {f} (h : Emit x.val f y.val) (t) :
    Emit (Q.land v t x).val f (Q.land v t y).val := by
  apply Q.reduce_emit
  rw [val_scale, val_scale]
  exact Nest.emit_scale _ h t

theorem land_bounds (ht : 0 ≤ t) {x : Q.Core A} (hx : IsInd x) :
    (Q.nest (some v)).Bounds 0 t (Q.land v t x).val := by
  apply Q.reduce_bounds
  rw [val_scale]
  simpa using Nest.bounds_scale _ ((box x 1).mpr ⟨hx.nonneg,hx.le⟩) ht

@[simp] theorem land_zero (A t) : Q.land v t (0 : Q.Core A) = 0 := by simp [land]

theorem land_pairUp (t) (x : Q.Core A) (y : Q.Core C) :
    Q.land v t (pairUp x y) = pairUp (Q.land v t x) (Q.land v t y) := by
  rw [land, land, land, ← sun_pairUp]
  apply congrArg
  rw [← val_inj, val_scale, val_pairUp, val_pairUp, val_scale, val_scale, Nest.tensor_scale]

theorem land_swirl (t) {X Y : Lab σ} {u : X ⟶ Y} {f} (hf : Lab.Rep u f)
    (x : Q.Core X.label) (y : Q.Core Y.label) :
    Q.land v t (swirl hf x y) = swirl hf (Q.land v t x) (Q.land v t y) := by
  rw [swirl, swirl, ← land_pairUp, land, land, ← sun_turn Q v (.shearLeft hf.almostAdd)]
  apply congrArg
  rw [← val_inj, val_scale, val_turn, val_turn, val_scale, Nest.act_scale]

def slack (t : ℝ) (x : Q.Core (A ⊗ C)) : ℝ :=
  t * vol (sndGrade x) - vol (sndGrade (Q.land v t x))

theorem slack_nonneg (ht : 0 ≤ t) (x : Q.Core (A ⊗ C)) :
    0 ≤ Q.slack v t x := by
  rw [slack, sub_nonneg, ← Q.land_vol v ht]
  apply vol_mono
  exact ((Q.land v t x).emit_inr _ C.identity).mp (Q.land_emit v (inr x) t)

theorem J_meter (ht : 0 ≤ t) {x : Q.Core (A ⊗ C)} (hx : IsInd x) :
    (Q.sun _ v).J x (pairUp (shift t 0) 0) =
      t * vol (fstGrade x) + Q.slack v t x := by
  have b (D) : 0 ≤ shift t (0 : Q.Local v D) := by simpa using shift_mono ht le_rfl
  have hb := (box_pairUp ..).mpr ⟨⟨b A,le_rfl⟩,⟨le_rfl,b C⟩⟩
  have e := inf_axis (Q.land_bounds v ht hx)
  rw [shift_zero] at e
  rw [Solar.J_ind _ hx ht hb.1 hb.2]
  change vol (Q.land v t x ⊓ _) = _
  rw [e, vol_pairUp, vol_zero, slack]
  have l := Q.land_vol v ht x
  rw [vol_grade (Q.land v t x), vol_grade x] at l
  linarith only [l]

theorem excess (d : P → ℝ) (hd : ∀ v, 0 ≤ d v)
    {x : Q.Core (A ⊗ C)} (hx : IsInd x) :
    Q.height (fstGrade x) + Q.height (sndGrade x) +
      ↑(∑ v ∈ S, P.weight v * Q.slack v (d v) x) ≤ Q.height x := by
  have h := Q.fuel_grade S (fun v => shift (d v) 0) (fun v => 0) x
  simp only [fuel, aug, Jsum, Solar.J_shift_right, Solar.J_zero,
    Q.J_meter _ (hd _) hx, zero_add, mul_zero, mul_add, Finset.sum_add_distrib,
    Finset.sum_const_zero, neg_zero, WithTop.coe_zero, add_zero] at h

  exact cancel h
where
  cancel {i k h : WithTop ℝ} {a b : ℝ} (e : i + ↑(-a) + k ≤ h + ↑(-(a+b))) :
      i + k + ↑b ≤ h := by
    rw [add_right_comm] at e
    apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := -(a+b)))).mp
    rw [add_assoc, ← WithTop.coe_add, show b+ -(a+b) = -a by ring]
    exact e

open scoped ENNReal

def price (x : Q.Core A) : ℝ≥0∞ := Cost.enn (Q.height x)

theorem lsc_price (A) : LowerSemicontinuous (Q.price (A := A)) :=
  Cost.lsc_enn (Q.lsc_height A)

@[simp] theorem price_zero : Q.price (0 : Q.Core A) = 0 := by simp [price]

@[simp] theorem price_shift (x : Q.Core A) (t) :
    Q.price (shift t x) = Q.price x := by simp [price]

theorem ofENN_price (x : Q.Core A) : Cost.ofENN (Q.price x) = Q.height x :=
  Cost.ofENN_enn ((Q.ar A).nonneg x)

theorem price_grade (d : P → ℝ) (hd : ∀ v, 0 ≤ d v)
    {x : Q.Core (A ⊗ C)} (hx : IsInd x) :
    Q.price (sndGrade x) + Q.price (fstGrade x) +
      ∑ v ∈ S, ENNReal.ofReal (P.weight v * Q.slack v (d v) x) ≤ Q.price x := by
  have hn v : 0 ≤ P.weight v * Q.slack v (d v) x :=
    mul_nonneg (P.pos v).le (Q.slack_nonneg v (hd v) x)
  rw [add_comm (Q.price _) (Q.price _), ← Cost.ofENN_le_ofENN]
  simp only [Cost.ofENN_add, Cost.ofENN_sum, ofENN_price, Cost.ofENN_ofReal (hn _)]
  simpa only [WithTop.coe_sum] using Q.excess S d hd hx

theorem price_swirl {X Y : Lab σ} {u : X ⟶ Y} {f} (hf : Lab.Rep u f)
    (x : Q.Core X.label) (y : Q.Core Y.label) :
    Q.price (swirl hf x y) = Q.price x + Q.price y := by
  rw [← Cost.ofENN_inj, Cost.ofENN_add, ofENN_price, ofENN_price, ofENN_price,
    swirl, height_turn, height_pairUp, add_comm]

end

/-! ## Construction of atlas and realm -/

open H.Restrict SharedCat

variable {X Y : Lab σ}

abbrev lamp := (Q.nest none).spark

abbrev lantern (v : P) (t : ℝ) := (Q.nest (some v)).all t

@[simp] theorem lamp_t : Q.lamp.t = 1 := rfl

theorem mark_ind (x : Q.lamp.cab.Cut X) : IsInd (Q.lamp.mark x) := Q.lamp.mem x

theorem mark_swirl {u : X ⟶ Y} {f} (hf : Lab.Rep u f)
    (x : Q.lamp.cab.Cut X) (y : Q.lamp.cab.Cut Y) :
    IsInd (swirl hf (Q.lamp.mark x) (Q.lamp.mark y)) :=
  Q.lamp.turn_mem (.shearLeft hf.almostAdd)
    ((Q.lamp.pair_mem ..).mpr ⟨Q.lamp.mem y, Q.lamp.mem x⟩)

section
variable (v : P) {t : ℝ} (ht : 0 ≤ t)

theorem lantern_amt (ht : 0 ≤ t) : (Q.lantern v t).t = t := max_eq_left ht

theorem lantern_set (ht : 0 ≤ t) (A) :
    (Q.lantern v t).set A = Icc 0 (shift t 0) := by
  change Icc 0 (shift (Q.lantern v t).t 0) = _
  rw [lantern_amt _ _ ht]

def red (t : ℝ) (x : Q.lamp.cab.Cut X) : (Q.lantern v t).cab.Cut X :=
  (Q.lantern v t).write ((box ..).mp
    (Q.land_bounds v (le_max_right t 0) (Q.mark_ind x)))

include ht

theorem red_eq (x : Q.lamp.cab.Cut X) :
    (Q.lantern v t).mark (Q.red v t x) = Q.land v t (Q.lamp.mark x) := by
  rw [red, Window.mark_write]
  rw [max_eq_left ht]

theorem size_red (x : Q.lamp.cab.Cut X) :
    size (Q.red v t x) = t * size x := by
  rw [Window.size_eq, red_eq Q v ht, lantern_amt Q v ht, Q.land_vol v ht,
    Window.size_eq, lamp_t]
  ring

theorem red_pull (u : X ⟶ Y) (x : Q.lamp.cab.Cut X) (y : Q.lamp.cab.Cut Y)
    (h : x ≤ Q.lamp.cab.pull u y) :
    Q.red v t x ≤ (Q.lantern v t).cab.pull u (Q.red v t y) := by
  obtain ⟨f,hf⟩ := Lab.exists_rep u
  rw [Q.lamp.le_pull hf] at h
  rw [(Q.lantern v t).le_pull hf, red_eq Q v ht, red_eq Q v ht]
  exact Q.land_emit v h t

theorem slack_swirl {u : X ⟶ Y} {f} (hf : Lab.Rep u f)
    (x : Q.lamp.cab.Cut X) (y : Q.lamp.cab.Cut Y) :
    size (Q.red v t x ⊓ (Q.lantern v t).cab.pull u (Q.red v t y)) -
      t * size (x ⊓ Q.lamp.cab.pull u y) =
      Q.slack v t (swirl hf (Q.lamp.mark x) (Q.lamp.mark y)) := by
  rw [Window.size_eq, Window.size_eq, (Window.sort _ hf _ _).1, (Window.sort _ hf x y).1,
    red_eq Q v ht, red_eq Q v ht, ← land_swirl, lantern_amt Q v ht, lamp_t, slack]
  ring

end

def atlas : Atlas.{0} (Lab σ) P.weight where
  gen := Q.lamp.cab
  loc v t := (Q.lantern v t).cab
  ht x := Q.price (Q.lamp.mark x)
  red v t := Q.red v t
  ht_lsc _ := (Q.lsc_price _).comp (Q.lamp.continuous_mark _)
  ht_top _ := by simp
  ht_bot _ := by simp
  red_top v _ ht _ := by rw [← Window.mark_inj, red_eq Q v ht]; simp
  size_red v _ ht := Q.size_red v ht
  red_pull v _ ht _ _ u x y := Q.red_pull v ht u x y
  wt_nonneg v := (P.pos v).le
  excess u x y S d hd := by
    obtain ⟨f,hf⟩ := Lab.exists_rep u
    rw [(Q.lamp.sort hf x y).1, (Q.lamp.sort hf x y).2, ← Q.price_swirl hf (Q.lamp.mark x)]
    simp only [slack_swirl Q _ (hd _) hf x y]
    exact Q.price_grade S d hd (Q.mark_swirl hf x y)

def body (X : Lab σ) : Body (Q.atlas.Emit X) P.weight where
  C := Q.Core X.label
  L v := Q.Local v X.label
  R := Q.sun X.label
  h := Q.height
  ar := Q.ar X.label
  χ x := Q.lamp.mark x.ofDual
  χ_ind _ := Q.mark_ind _
  χ_le := Q.lamp.mark_le
  χ_onto {_} hx := ⟨OrderDual.toDual (Q.lamp.write hx), Q.lamp.mark_write _⟩
  χ_vol x := Q.lamp.vol_mark_dual x

def link : Q.atlas.Link Q.body where
  ht _ := rfl
  loc v _ _ _ x := (Q.lantern v _).mark x.ofDual
  loc_mem v _ ht _ x := by
    have h := (Q.lantern v _).mem x.ofDual
    rwa [Q.lantern_set v ht] at h
  loc_le v _ _ := (Q.lantern v _).mark_le
  onto v t ht X x hx := by
    have h : x ∈ (Q.lantern v t).set X.label := by rwa [Q.lantern_set v ht]
    exact ⟨OrderDual.toDual ((Q.lantern v t).write h), (Q.lantern v t).mark_write _⟩
  vol_loc v _ _ _ x := (Q.lantern v _).vol_mark_dual x
  loc_reduce v _ ht _ x := Q.red_eq v ht x.ofDual
  scalar v t _ _ _ u _ hd _ := (Q.lantern v t).scalar u hd.1 _

theorem test (w : (Q.nest j).Window) {u : X ⟶ Y} {f} (hf : Lab.Rep u f)
    {x} (hx : x ∈ Q.set j X.label) (hl : B.send x 0) (y : w.cab.Cut Y) :
    B.send x (Q.view (w.mark (w.cab.pull u y))) ↔ B.emits x f (Q.view (w.mark y)) := by
  obtain ⟨x, rfl⟩ := Q.exists_reveal hx
  rw [Assignment.send, view, view, reveal_emits, reveal_emits]
  rw [← Q.reveal_zero j X.label, Assignment.send, reveal_emits] at hl
  exact w.pull_test hf x hl y

def portal (j : Option P) (A) : Portal Q j A ((Q.nest j).Bath A) where
  view := Q.view
  view_mem x := Q.reveal_mem x.val
  view_dist := Q.view_dist
  view_zero := Q.view_zero
  view_shift := Q.view_shift
  view_send x y := Q.reveal_emits x.val _ y.val
  onto hx h s t l u := by
    obtain ⟨x,rfl⟩ := Q.exists_reveal hx
    rw [← Q.reveal_c] at l u
    rw [Assignment.send, reveal_emits] at h l u
    exact ⟨ofEmitter ⟨⟨⟨s,l⟩,⟨t,u⟩⟩,h⟩, rfl⟩
  norm_test hx y hy _ _ h := by
    obtain ⟨x,rfl⟩ := Q.exists_reveal hx
    rw [Assignment.send, view, reveal_emits] at h
    exact norm_test hy h

def realm : Realm Q (𝟭 (Lab σ)) where
  atlas := Q.atlas
  body := Q.body
  link := Q.link
  gen X := Q.portal none X.label
  loc v X := Q.portal (some v) X.label
  tight v X := inferInstanceAs (Tight (Q.Local v X.label))
  loc_R v _ := Q.view_sun v
  height _ _ := rfl
  mini _ S _ _ hx hy := Q.view_sector S hx hy
  pull hf _ hx hl y := Q.test Q.lamp hf hx hl y.ofDual
  local_pull v t _ _ _ _ _ hf _ hx hl y := Q.test (Q.lantern v t) hf hx hl y.ofDual

theorem exists_realm_aux {L : Type*} [Category* L] [Preadditive L]
    (F : L ⥤ Lab σ) [F.Additive] : Nonempty (Realm Q F) :=
  ⟨Q.realm.precomp F⟩

end Bouquet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
