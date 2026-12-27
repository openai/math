module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Spin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.Loose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lab
import Mathlib.Tactic.Linarith

/-!
# The entropy certificate

For each label of interest:
* an arithmetic **body** (LT entropy geometry including generic cone,
  local spaces, specialization, height);
* **portals** identifying it with states of a saturated system;
* a **link** of the local and generic predicate atlas to body cuts;
* portal tests for the predicates and norms.

A label argument `X : L` routes to actual label `(F.obj X).label` via a
functor, e.g. to work directly in a counting category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open _root_.CategoryTheory CategoryTheory MonoidalCategory

open H.Restrict SharedCat

variable {P : Places} {G : Rig} {σ : Scale}
  {B : Anchored P G σ}

/-- Identity-label emission test. -/
abbrev Assignment.send (F : Assignment G σ) {X : Raw G} {A : Label σ}
    (x y : F.point X A) : Prop :=
  F.emits x (fun _ a => a) y

/-- Recognition map of entropy geometry at one label and site. -/
structure Portal (Q : Bouquet B) (j : Option P) (A : Label σ) (X : Type)
    [Lattice X] [Shifted X] [MetricSpace X] [Zero X] where
  view : X → B.st j A
  view_mem (x) : view x ∈ Q.set j A
  view_dist (x y) : dist (view x) (view y) = dist x y
  view_zero : view 0 = 0
  view_shift (t x) : view (shift t x) = (B.spin j A).shift t (view x)
  view_send (x y) : B.send (view x) (view y) ↔ y ≤ x
  onto {x} : x ∈ Q.set j A → B.send x x →
    ∀ {s t}, B.send x (B.c j s A) → B.send (B.c j t A) x → ∃ y, view y = x
  norm_test {x} : x ∈ Q.set j A →
    ∀ {y}, 0 ≤ y → ∀ {t}, y ≤ shift t 0 → B.send x (view y) →
    dist 0 y ^ 2 + dist x (view y) ^ 2 ≤ dist 0 x ^ 2

variable {L : Type*} [Category* L] [Preadditive L]

structure Realm (Q : Bouquet B) (F : L ⥤ Lab σ) where
  atlas : Atlas.{0} L P.weight
  body (X : L) : Body (atlas.Emit X) P.weight
  link : atlas.Link body
  gen (X : L) : Portal Q none (F.obj X).label (body X).C
  loc (v : P) (X : L) : Portal Q (some v) (F.obj X).label ((body X).L v)
  tight (v : P) (X : L) : Tight ((body X).L v)

  loc_R (v : P) (X : L) (x) :
    (loc v X).view ((body X).R v x) = B.R v ((gen X).view x)
  height (X : L) (x) :
    B.h ((gen X).view x) = (body X).h x
  mini (X : L) (s : Finset P) {x y} :
    Bound 0 x → Bound 0 y →
      (gen X).view ((body X).mini s x y) =
        prox (expense P.weight (B.solar _) B.h s
          (fun v => B.R v ((gen X).view y)) ((gen X).view x))

  pull {X Y : L} {u : X ⟶ Y} {f} : Lab.Rep (F.map u) f →
    ∀ {x}, x ∈ Q.set none (F.obj X).label → B.send x 0 →
    ∀ y : atlas.Emit Y,
      (B.send x ((gen X).view ((body X).χ (atlas.carry u y))) ↔
        B.emits x f ((gen Y).view ((body Y).χ y)))
  local_pull (v : P) {D} (h : 0 ≤ D) {X Y : L} {u : X ⟶ Y} {f} : Lab.Rep (F.map u) f →
    ∀ {x}, x ∈ Q.set (some v) (F.obj X).label → B.send x 0 →
    ∀ y : atlas.LocalEmit v D Y,
      (B.send x ((loc v X).view (link.loc v h (atlas.travel v D u y))) ↔
        B.emits x f ((loc v Y).view (link.loc v h y)))

namespace Portal

attribute [simp] view_zero view_dist view_send

variable {j : Option P} {Q : Bouquet B} {A : Label σ} {X : Type}
    [Lattice X] [Shifted X] [MetricSpace X] [Zero X] (V : Portal Q j A X)

theorem isometry : Isometry V.view :=
  Isometry.of_dist_eq V.view_dist

@[simp] theorem view_inj {x y} : V.view x = V.view y ↔ x = y :=
  V.isometry.injective.eq_iff

@[simp] theorem norm_view (x) : dist 0 (V.view x) = dist 0 x := by
  simpa using V.view_dist 0 x

theorem centered (x) : Centered (V.view x) := Q.centered (V.view_mem x)

theorem view_const (t) : V.view (shift t 0) = B.c j t A := by
  rw [view_shift, view_zero, B.spin_zero]

@[simp] theorem send_zero (x) : B.send (V.view x) 0 ↔ 0 ≤ x := by
  rw [← V.view_zero, view_send]

@[simp] theorem send_c (x t) : B.send (V.view x) (B.c j t A) ↔ shift t 0 ≤ x := by
  rw [← V.view_const, view_send]

@[simp] theorem c_send (x t) : B.send (B.c j t A) (V.view x) ↔ x ≤ shift t 0 := by
  rw [← V.view_const, view_send]

include V in
theorem mass_eq [Loose X] : mass X = A.rate := by
  have h := dist_sq_shift 1 (0 : X) 0
  rw [← V.view_dist, V.view_const, V.view_zero, dist_comm, B.dist_c_sq] at h
  simpa using h.symm

@[simp] theorem coord_view [Loose X] [Based X] (x) :
    B.coord j (V.view x) = vol x := by
  have h := dist_sq_shift 1 0 x
  rw [← V.view_dist, V.view_const, dist_comm, B.dist_c_sq, V.mass_eq, norm_view,
    vol_zero] at h
  linarith only [h]

theorem view_mix [CAT0 X] (t x y) :
    V.view (mix t x y) = mix t (V.view x) (V.view y) :=
  map_mix_of_dist _ 1 (by simp) ..

theorem view_scale [CAT0 X] [IsCone X] (W : Portal Q none A X) (t x) :
    W.view (scale t x) = scale t (W.view x) :=
  map_scale_of_mix _ W.view_zero W.view_mix ..

end Portal

namespace Realm

variable {Q : Bouquet B} {F : L ⥤ Lab σ} (r : Realm Q F)

attribute [simp] loc_R height

/-- Change labels. -/
def precomp {L' : Type*} [Category* L'] [Preadditive L']
    (K : L' ⥤ L) [K.Additive] : Realm Q (K ⋙ F) where
  atlas := r.atlas.precomp K
  body X := r.body (K.obj X)
  link := r.link.precomp K
  gen X := r.gen (K.obj X)
  loc v X := r.loc v (K.obj X)
  tight v X := r.tight v (K.obj X)
  loc_R v X := r.loc_R v (K.obj X)
  height X := r.height (K.obj X)
  mini X := r.mini (K.obj X)
  pull {_ _ u} := r.pull (u := K.map u)
  local_pull v _ h {_ _ u} := r.local_pull v h (u := K.map u)

/-! ## Cut realization (predicate orientation) -/

open OrderDual
variable {X Y : L}

/-- Generic cut viewed in the ambient cone. -/
def flag (x : r.atlas.gen.Cut X) : B.st none (F.obj X).label :=
  (r.gen X).view ((r.body X).χ (toDual x))

theorem flag_mem (x : r.atlas.gen.Cut X) : r.flag x ∈ Q.set none (F.obj X).label :=
  (r.gen X).view_mem _

@[simp] theorem send_flag (x y : r.atlas.gen.Cut X) :
    B.send (r.flag x) (r.flag y) ↔ x ≤ y := by
  rw [flag, flag, Portal.view_send, Body.χ_le]
  rfl

@[simp] theorem flag_inj {x y : r.atlas.gen.Cut X} : r.flag x = r.flag y ↔ x = y :=
  ⟨fun h => le_antisymm ((r.send_flag ..).mp (by rw [h, send_flag]))
    ((r.send_flag ..).mp (by rw [h, send_flag])), congrArg r.flag⟩

theorem flag_low (x : r.atlas.gen.Cut X) : B.send (r.flag x) 0 := by
  rw [flag, Portal.send_zero]
  exact ((r.body X).χ_ind _).nonneg

theorem flag_high (x : r.atlas.gen.Cut X) :
    B.send (B.c none 1 (F.obj X).label) (r.flag x) := by
  rw [flag, Portal.c_send]
  exact ((r.body X).χ_ind _).le

theorem flag_norm_sq (x : r.atlas.gen.Cut X) :
    dist 0 (r.flag x) ^ 2 = B.coord none (r.flag x) := by
  rw [flag, Portal.norm_view, Portal.coord_view]
  exact ((r.body X).χ_ind _).dist_sq

theorem coord_flag (x : r.atlas.gen.Cut X) :
    B.coord none (r.flag x) = len (r.atlas.gen.inc.obj X) - size x := by
  simp [flag, size_toDual]

theorem ht (x : r.atlas.gen.Cut X) :
    r.atlas.ht x = Cost.enn (B.h (r.flag x)) := by
  rw [flag, height]
  exact r.link.ht (toDual x)

theorem exists_flag {x} (hx : x ∈ Q.set none (F.obj X).label)
    (self : B.send x x) (low : B.send x 0)
    (high : B.send (B.c none 1 (F.obj X).label) x)
    (norm : dist 0 x ^ 2 = B.coord none x) : ∃ y : r.atlas.gen.Cut X, r.flag y = x := by
  obtain ⟨z, rfl⟩ := (r.gen X).onto hx self (s := 0) (by simpa using low) high
  rw [Portal.norm_view, Portal.coord_view] at norm
  rw [Portal.send_zero] at low
  rw [Portal.c_send] at high
  obtain ⟨y, rfl⟩ := (r.body X).χ_onto ⟨low, high, norm⟩
  exact ⟨y.ofDual, rfl⟩

@[simp] theorem flag_bot (X) :
    r.flag (⊥ : r.atlas.gen.Cut X) = B.c none 1 (F.obj X).label := by
  rw [flag, ← (r.gen X).view_const]
  apply congrArg
  apply le_antisymm (((r.body X).χ_ind _).le)
  obtain ⟨y, hy⟩ := (r.body X).χ_onto isInd_top
  rw [← hy, Body.χ_le]
  exact le_top

@[simp] theorem flag_top (X) : r.flag (⊤ : r.atlas.gen.Cut X) = 0 := by
  rw [flag, ← (r.gen X).view_zero]
  apply congrArg
  apply le_antisymm _ (((r.body X).χ_ind _).nonneg)
  obtain ⟨y, hy⟩ := (r.body X).χ_onto isInd_zero
  rw [← hy, Body.χ_le]
  exact bot_le

theorem gen_len (X) : len (r.atlas.gen.inc.obj X) = (F.obj X).label.rate := by
  simpa using (r.coord_flag (⊥ : r.atlas.gen.Cut X)).symm

theorem emits_flag {u : X ⟶ Y} {f} (hf : Lab.Rep (F.map u) f)
    (x : r.atlas.gen.Cut X) (y : r.atlas.gen.Cut Y) :
    B.emits (r.flag x) f (r.flag y) ↔ x ≤ r.atlas.gen.pull u y :=
  (r.pull hf (r.flag_mem x) (r.flag_low x) (toDual y)).symm.trans (r.send_flag ..)

variable (v : P) {D : ℝ} (h : 0 ≤ D)

include h

/-- Local cut in entropy geometry. -/
def patch (x : (r.atlas.loc v D).Cut X) : (r.body X).L v :=
  r.link.loc v h (toDual x)

theorem patch_low (x : (r.atlas.loc v D).Cut X) : 0 ≤ r.patch v h x :=
  (r.link.loc_mem v h _).1

theorem patch_high (x : (r.atlas.loc v D).Cut X) :
    r.patch v h x ≤ shift D 0 :=
  (r.link.loc_mem v h _).2

theorem exists_patch {x : (r.body X).L v} (hx : 0 ≤ x) (hx' : x ≤ shift D 0) :
    ∃ y, r.patch v h y = x := by
  obtain ⟨y, hy⟩ := r.link.onto v h ⟨hx,hx'⟩
  exact ⟨y.ofDual, hy⟩

@[simp] theorem patch_le (x y : (r.atlas.loc v D).Cut X) :
    r.patch v h x ≤ r.patch v h y ↔ y ≤ x := r.link.loc_le v h

@[simp] theorem patch_inj {x y : (r.atlas.loc v D).Cut X} :
    r.patch v h x = r.patch v h y ↔ x = y := by
  rw [le_antisymm_iff, patch_le, patch_le, and_comm, ← le_antisymm_iff]

@[simp] theorem patch_inf (x y : (r.atlas.loc v D).Cut X) :
    r.patch v h (x ⊓ y) = r.patch v h x ⊔ r.patch v h y := by
  refine le_antisymm ?_ (sup_le ((r.patch_le ..).mpr inf_le_left)
    ((r.patch_le ..).mpr inf_le_right))

  obtain ⟨z,e⟩ := r.exists_patch v h ((r.patch_low v h x).trans le_sup_left)
    (sup_le (r.patch_high ..) (r.patch_high v h y))
  rw [← e, patch_le, le_inf_iff, ← r.patch_le v h, ← r.patch_le v h, e]
  exact ⟨le_sup_left, le_sup_right⟩

@[simp] theorem patch_sup (x y : (r.atlas.loc v D).Cut X) :
    r.patch v h (x ⊔ y) = r.patch v h x ⊓ r.patch v h y := by
  refine le_antisymm (le_inf ((r.patch_le ..).mpr le_sup_left)
    ((r.patch_le ..).mpr le_sup_right)) ?_
  obtain ⟨z,e⟩ := r.exists_patch v h (le_inf (r.patch_low v h x) (r.patch_low v h y))
    (inf_le_left.trans (r.patch_high ..))
  rw [← e, patch_le, sup_le_iff, ← r.patch_le v h, ← r.patch_le v h, e]
  exact ⟨inf_le_left, inf_le_right⟩

@[simp] theorem patch_bot (X) : r.patch v h (⊥ : (r.atlas.loc v D).Cut X) = shift D 0 := by
  refine le_antisymm (r.patch_high ..) ?_
  have lo : (0 : (r.body X).L v) ≤ shift D 0 := by simpa using shift_mono h le_rfl
  obtain ⟨x,hx⟩ := r.exists_patch v h lo le_rfl
  rw [← hx, patch_le]
  exact bot_le

@[simp] theorem patch_top (X) : r.patch v h (⊤ : (r.atlas.loc v D).Cut X) = 0 := by
  refine le_antisymm ?_ (r.patch_low ..)
  have lo : (0 : (r.body X).L v) ≤ shift D 0 := by simpa using shift_mono h le_rfl
  obtain ⟨x,hx⟩ := r.exists_patch v h le_rfl lo
  rw [← hx, patch_le]
  exact le_top

theorem vol_patch (x : (r.atlas.loc v D).Cut X) :
    vol (r.patch v h x) = len ((r.atlas.loc v D).inc.obj X) - size x := by
  simp [patch, r.link.vol_loc, size_toDual]

/-- Local cut viewed in the ambient site. -/
def stamp (x : (r.atlas.loc v D).Cut X) : B.st (some v) (F.obj X).label :=
  (r.loc v X).view (r.patch v h x)

theorem stamp_mem (x : (r.atlas.loc v D).Cut X) :
    r.stamp v h x ∈ Q.set (some v) (F.obj X).label :=
  (r.loc v X).view_mem _

@[simp] theorem stamp_bot (X) :
    r.stamp v h (⊥ : (r.atlas.loc v D).Cut X) = B.c (some v) D (F.obj X).label := by
  rw [stamp, patch_bot, Portal.view_const]

@[simp] theorem stamp_top (X) : r.stamp v h (⊤ : (r.atlas.loc v D).Cut X) = 0 := by
  simp [stamp]

@[simp] theorem send_stamp (x y : (r.atlas.loc v D).Cut X) :
    B.send (r.stamp v h x) (r.stamp v h y) ↔ x ≤ y := by
  simp [stamp]

@[simp] theorem stamp_inj {x y : (r.atlas.loc v D).Cut X} :
    r.stamp v h x = r.stamp v h y ↔ x = y := by
  rw [stamp, stamp, Portal.view_inj, patch_inj]

theorem stamp_low (x : (r.atlas.loc v D).Cut X) : B.send (r.stamp v h x) 0 := by
  rw [stamp, Portal.send_zero]
  exact r.patch_low ..

theorem stamp_high (x : (r.atlas.loc v D).Cut X) :
    B.send (B.c (some v) D (F.obj X).label) (r.stamp v h x) := by
  rw [stamp, Portal.c_send]
  exact r.patch_high ..

theorem coord_stamp (x : (r.atlas.loc v D).Cut X) :
    B.coord (some v) (r.stamp v h x) = len ((r.atlas.loc v D).inc.obj X) - size x := by
  rw [stamp, Portal.coord_view, vol_patch]

theorem loc_len (X) :
    len ((r.atlas.loc v D).inc.obj X) = D * (F.obj X).label.rate := by
  simpa using (r.coord_stamp v h (⊥ : (r.atlas.loc v D).Cut X)).symm

theorem pull_stamp {u : X ⟶ Y} {f} (hf : Lab.Rep (F.map u) f)
    {x} (hx : x ∈ Q.set (some v) (F.obj X).label) (low : B.send x 0)
    (y : (r.atlas.loc v D).Cut Y) :
    B.send x (r.stamp v h ((r.atlas.loc v D).pull u y)) ↔ B.emits x f (r.stamp v h y) :=
  r.local_pull v h hf hx low (toDual y)

theorem emits_stamp {u : X ⟶ Y} {f} (hf : Lab.Rep (F.map u) f)
    (x : (r.atlas.loc v D).Cut X) (y : (r.atlas.loc v D).Cut Y) :
    B.emits (r.stamp v h x) f (r.stamp v h y) ↔ x ≤ (r.atlas.loc v D).pull u y := by
  rw [← r.pull_stamp v h hf (r.stamp_mem ..) (r.stamp_low ..), send_stamp]

theorem stamp_red (x : r.atlas.gen.Cut X) :
    r.stamp v h (r.atlas.red v D x) = B.R v (scale D (r.flag x)) := by
  have e : r.patch v h (r.atlas.red v D x) = (r.body X).red v D (toDual x) :=
    r.link.loc_reduce v h (toDual x)
  rw [stamp, e, Body.red, loc_R, Portal.view_scale]
  rfl

theorem exists_stamp {x} (hx : x ∈ Q.set (some v) (F.obj X).label)
    (self : B.send x x) (low : B.send x 0)
    (high : B.send (B.c (some v) D (F.obj X).label) x) :
    ∃ y : (r.atlas.loc v D).Cut X, r.stamp v h y = x := by
  obtain ⟨z,rfl⟩ := (r.loc v X).onto hx self (s := 0) (by simpa using low) high
  rw [Portal.send_zero] at low
  rw [Portal.c_send] at high
  obtain ⟨y,rfl⟩ := r.exists_patch v h low high
  exact ⟨y,rfl⟩

theorem norm_test {x} (hx : x ∈ Q.set (some v) (F.obj X).label)
    (y : (r.atlas.loc v D).Cut X) (e : B.send x (r.stamp v h y)) :
    dist 0 (r.stamp v h y) ^ 2 + dist x (r.stamp v h y) ^ 2 ≤ dist 0 x ^ 2 := by
  rw [stamp, Portal.norm_view]
  exact (r.loc v X).norm_test hx (r.patch_low ..) (r.patch_high ..) e

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
