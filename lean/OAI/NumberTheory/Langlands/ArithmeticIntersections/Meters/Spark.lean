module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamGlow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SparkGate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sweep.SweepPlate

/-!
# Active physical charge
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D X : Type} [Finite X] [AddCommGroup D] [Finite D]

def Ignites (y : X → unitBall (Cp p)) (M : ℝ) :=
  ∃ (B I : Type) (_ : Finite B) (_ : Finite I) (e : X ≃ B × I),
    M = Nat.card I ∧ ∀ i j, (e i).1 = (e j).1 → i ≠ j → ‖(y i : Cp p) - y j‖ = 1

structure Spark (p : ℕ) [Fact p.Prime] (X : Type) where
  w : Sweep p
  M : ℝ
  le : w.b ≤ M*w.a
  y : X → unitBall (Cp p)
  ignition : Ignites y M

namespace Spark
variable (k : Spark p X)

def t : Timber := ⟨k.w.a,k.w.b,k.M,.sharp,k.w.pos,k.w.lt,k.le⟩

variable [ProfileAPI]

def beam : Beam p X Unit where
  t := k.t
  read _ := .physical k.y
  weight := 1
  side _ := ()
  wt _ := rfl
  ok _ := Measurements.Reading.valid_physical k.y
  valid _ := by
    obtain ⟨B,_,_,_,e,he,h⟩ := k.ignition
    let f := (Equiv.prodPUnit B).symm
    exact ⟨one_ne_zero,k.w.pos,k.t.one_lt,
      .active (e.trans (.prodCongr f (.refl _))) (fun _ => rfl) he k.y
        (fun i j hij => h i j (f.injective hij)) rfl⟩

def tandem (a : D → unitBall (Cp p)) : Beam p (X × D) D where
  t := k.t
  read _ := .physical (fun i => a i.2 + k.y i.1)
  weight := 1
  side := Prod.snd
  wt _ := rfl
  ok _ := Measurements.Reading.valid_physical _
  valid _ := by
    obtain ⟨B,I,_,_,e,he,h⟩ := k.ignition
    let f : X × D ≃ (B × D) × I := {
      toFun := fun i => (((e i.1).1,i.2),(e i.1).2)
      invFun := fun i => (e.symm (i.1.1,i.2),i.1.2)
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
    refine ⟨one_ne_zero,k.w.pos,k.t.one_lt,.active f (fun _ => rfl) he _ ?_ rfl⟩
    rintro ⟨i,c⟩ ⟨j,d⟩ hij ne
    obtain ⟨he',rfl⟩ := Prod.mk.inj hij
    change ‖((_ : Cp p) + _) - (_ + _)‖ = 1
    rw [add_sub_add_left_eq_sub]
    exact h i j he' (fun e => ne (by rw [e]))


end Spark

namespace Spark

open Epoch Battery

variable [Nonempty X] [PPower p D]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] (r : Epoch p N)

lemma collision [Pricing] (k : Spark p X) {rs : List (Row p D)}
    {d : D →+ DepthRing p (k.w.b*k.w.h)} (hp : HasPlate d rs)
    (z : X → D) (hz : ∀ i, d (z i) = depthMk p _ (k.y i))
    {m q} (hm : 0 ≤ m) (hq : k.w.h ≤ q) :
    let x := pull (fun _ => adds z) (bothClip (r.heat m) (r.sketch (k.w.take m rs)))
    let y := bothClip (k.beam.sound r m k.w.h) (r.heat (m+q) : r.Clip (fun _ => D))
    let e := q^2 * Real.log (Nat.card D)
    r.Curve (fun _ => 1) x y e ∧ r.Curve (fun _ => 1) y x e := by
  intro x y e
  choose a ha using fun c => depthMk_surjective p _ (d c)
  let b := k.tandem a
  let cold := Beam.mode m k.w.h
  let hot : Beam.Mode := ⟨m,k.w.h,m+q⟩
  have cu := hp.coupled k.y z hz
  have emit s : run (r.c s) r.ap m (rise s) k.w (joint z rs) =
      putRead (r.c s) r.ap (b.read s) (rise s) k.w.a k.w.b 0 m k.w.h :=
    (Same.run_eq _ _ _ _ _ hm
      (hp.joint z (fun i => a i.2 + k.y i.1) (fun i => by rw [map_add,map_add,ha,hz]))).trans
    (run_one ..)

  have xe : x = b.clip r cold := by
    funext s
    unfold cold
    rw [ Beam.clip_mode]
    refine Eq.trans ?_ (emit s)
    rw [joint,run_pull _ _ _ _ _ _ _ (adds z).injective,
      run_pair, run_empty, run_rail]
    rfl
  have ye : y = b.clip r hot := by
    funext s
    have h := head (r.c s) r.ap (rise s) _ cu hm (add_le_add le_rfl hq)
    rw [cell, run_one,emit] at h
    refine h.trans ?_
    erw [putHeat,State.pull_sup,Scene.pull_record,Scene.pull_record, ← sup_assoc,
      sup_eq_left.mpr (le_trans ((r.c s).D.record_le _ (fun _ _ h => congrArg Prod.snd h)) (record_le_putRead ..))]
    rfl
  have hc : cold.Ok := Beam.ok_mode hm k.w.nonneg
  have hv : hot.Ok := ⟨hm,k.w.nonneg,le_add_of_nonneg_right (k.w.nonneg.trans hq)⟩
  rw [xe,ye]
  constructor
  · convert b.curve r hc hv using 1; simp [e, cold,hot,Beam.mode,Beam.energy,warmth]; ring
  · convert b.curve r hv hc using 1; simp [e, cold,hot,Beam.mode,Beam.energy,warmth]; ring

end Spark
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
