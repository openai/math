module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Chime
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Columns and sections computing the local reading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

variable {R : Realization} {p : Nat.Primes}

namespace Eye

open Subobject

variable {X : Shore R} (m : X.Mobile p) (r : ℝ)

abbrev source : Subobject (X.spraybank p p) := (m.slot 0).U r 0

abbrev flash (X : Shore R) (p : Nat.Primes) (r : ℝ) :=
  X.foam p (.finite p) 0 r

def shutter (X : Shore R) (p : Nat.Primes) (r : ℝ) :
    flash X p r ⟶ X.wave p (.finite p) :=
  (X.jetNet p (.finite p) 0).app r ≫ X.waveι p (.finite p) r

lemma shutter_app (X : Shore R) (p : Nat.Primes) (r : ℝ) (n : ℕᵒᵖ) :
    (shutter X p r).app n =
      (((X.test p n).X r).band (.finite p)).jetι 0 ≫
        (X.waveι p (.finite p) r).app n := rfl

include m in
lemma shutter_mono (n : ℕᵒᵖ) : Mono ((shutter X p r).app n) := by
  have := m.buoyant.waveι_iso (.finite p) r
  rw [shutter_app]
  infer_instance

lemma point_exists (n : ℕᵒᵖ) :
    ∃ u, u ≫ (shutter X p r).app n = (source m r).arrow ≫ limit.π _ n := by
  have := shutter_mono m r n
  change (mk ((shutter X p r).app n)).Factors _
  rw [← imageSubobject_mono, ← push_top, shutter_app, push_top, image_comp]
  apply (X.factors_beach p p r 0 _).mp _ n
  rw [← m.slot_base]
  exact factors_self _

def point (n : ℕᵒᵖ) : (source m r : R.sat.RAb) ⟶ (flash X p r).obj n :=
  (point_exists m r n).choose

lemma point_shutter (n : ℕᵒᵖ) :
    point m r n ≫ (shutter X p r).app n = (source m r).arrow ≫ limit.π _ n :=
  (point_exists m r n).choose_spec

lemma point_map {n n' : ℕᵒᵖ} (f : n ⟶ n') :
    point m r n ≫ (flash X p r).map f = point m r n' := by
  have := shutter_mono m r n'
  rw [← cancel_mono ((shutter X p r).app n'), assoc, NatTrans.naturality,
    ← assoc, point_shutter, assoc, limit.w, point_shutter]

lemma ux_point (n : ℕᵒᵖ) (k : ℕ) (y : _ ⟶ _)
    (e : y ≫ (shutter X p r).app n = (shutter X p r).app n ≫ (m.roll.x k).app n) :
    ux (m.slot 0) r 0 k ≫ point m r n = point m r n ≫ y := by
  have := shutter_mono m r n
  rw [← cancel_mono ((shutter X p r).app n),
    assoc,point_shutter,ux_arrow_assoc,Mobile.slot_x_π,
    assoc,e,← assoc (point ..),point_shutter,assoc]

variable {L : Raw R.A}

abbrev Shot (X : Shore R) (p : Nat.Primes) (r : ℝ) (L : Raw R.A) :=
  flash X p r ⟶ (powerEval R p).flip.obj L

variable {r} (v : Shot X p r L)

def snap : (source m r : R.sat.RAb) ⟶ (power R p).obj L :=
  limit.lift ((powerEval R p).flip.obj L)
    ⟨(source m r : R.sat.RAb), fun n => point m r n ≫ v.app n, fun n n' f => by
      erw [assoc,← v.naturality,← assoc (point m r n), point_map]
      exact id_comp _⟩

@[reassoc]
lemma snap_π (n : ℕᵒᵖ) :
    snap m v ≫ sampleπ p L n = point m r n ≫ v.app n :=
  by erw [snap, sampleπ, limit.lift_π]

open Wide

/-- Effective wide pole, concentrated at archimedean. -/
structure Pose (X : Shore R) (r : ℝ) where
  a : Caps
  high : (X.X r).High a
  eff : 0 ≤ a
  trivial (p : Nat.Primes) : a (.finite p) = 0

namespace Pose

lemma exists_wide (X : Shore R) (r d : ℝ) : ∃ J : Pose X r, d ≤ deg J.a := by
  let x := max d (max (X.X r).ceil 0)
  have hx : 0 ≤ x := (le_max_right ..).trans (le_max_right ..)
  let a : Caps := Finsupp.single arch x
  have e : deg a = x := deg_single ..
  have hi : (X.X r).High a := e.ge.trans' ((le_max_left ..).trans (le_max_right ..))
  have nn : 0 ≤ a := Finsupp.single_nonneg.mpr hx
  have t (p : Nat.Primes) : a (.finite p) = 0 := Finsupp.single_eq_of_ne (by simp [arch])
  exact ⟨⟨a,hi,nn,t⟩, (le_max_left ..).trans e.ge⟩

variable (J : Pose X r)

abbrev target := (X.X r).E J.a
lemma below : Below J.a 0 := fun p => (J.trivial p).le
lemma jet (p : Nat.Primes) : 0 ≤ -J.a (.finite p) := by rw [J.trivial,neg_zero]

variable (p) in
def ink (n : ℕᵒᵖ) :
    (sampleAt R p n).obj J.target ⟶ (flash X p r).obj n :=
  ((X.test p n).X r).jetRead (.finite p) J.high (J.jet p)

def model :
    (power R p).obj J.target ⟶ (source m r : R.sat.RAb) :=
  X.flot p 0 J.high J.below ≫ m.chord r (by simp)

lemma arrow :
    J.model m ≫ (source m r).arrow = X.flot p 0 J.high J.below ≫ X.flarp p p r 0 := by
  rw [model, assoc, Mobile.chord_arrow]

lemma model_point (n : ℕᵒᵖ) :
    J.model m ≫ point m r n = sampleπ p J.target n ≫ J.ink p n := by
  have := shutter_mono m r n
  rw [← cancel_mono ((shutter X p r).app n), assoc,assoc, point_shutter,
    ← assoc, arrow, assoc, flot_flare]
  congr 1
  erw [shutter_app, ← assoc, intoTotal_expand _ _ J.high (J.jet p), assoc]

lemma model_app (Q : X.QPilot) {s t : ℝ} (k : s ≤ t) :
    J.model m ≫ (singer Q k m 0).app r = glaze p (pinRead Q k r J.high) := by
  rw [model, assoc, singer_chord _ _ _ _ (by rw [pdepth_zero]; exact .refl _)]
  exact ascend_flot ..

end Pose

end Eye
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
