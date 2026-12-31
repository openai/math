module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Photoscore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.Defrost

/-!
# An album of photos
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

open Epoch
variable {A B : Lab o.kit} {T : PlaceTower}

open Photo
variable {E : Finset Nat.Primes} {sch : Story.Schedule}
variable {c : Crown U o.proto} {σ : Script o.kit}
open scoped NNReal

structure Album (c : Crown U o.proto) (σ : Script o.kit) where
  sample {p : Nat.Primes} (i : σ.samples.Name p) : Photo p (σ.samples.lab i)
  shot (p : Nat.Primes) (i : σ.shots.Name) (h : ℝ≥0) : Photo p (σ.shots.lab i)
  grant (i : σ.shots.Name) (t : PosReal) : Grant (slot o.loom c t (σ.shots.lab i))

namespace Album
variable (d : Album c σ)

@[instance_reducible] def tailor : Tailor o.loom c σ where
  sample i t := gleam c t (d.sample i)
  shot := d.grant

variable [VerticalSystem]

structure Funded (E : Finset Nat.Primes) (sch : Story.Schedule) : Prop where
  on : c.On
  sample {p : Nat.Primes} (hp : p ∈ E) (i : σ.samples.Name p) :
    (d.sample i).Soft U ∧ (d.sample i).Filed
  shot {p : Nat.Primes} (hp : p ∈ E) (i h) : (d.shot p i h).Soft U
  meter {p : Nat.Primes} (hp : p ∈ E) (i : σ.samples.Name p) (z) :
    Metered c (sky U p) (d.sample i) (fever p _ z)
      (σ.samples.sq i - 2*z*σ.samples.lon i + z^2 * o.labScale.rate (σ.samples.lab i))
  wet {p : Nat.Primes} (hp : p ∈ E) (i t h) :
    gleam c t (d.shot p i h) = (d.grant i t).glimpse p h

  illum (i t) : Grant.Illum E U.f (d.grant i t) (t.val * σ.shots.mass i)
    (t.val * σ.shots.mass i)
  paid (i t b) (h : b ∈ σ.shots.budget i) :
    Grant.Paid E sch U.f (d.grant i t) (t.val * b)
  listed (i t) : (d.grant i t).Listed

def Trials (T : PlaceTower) (E : Finset Nat.Primes) : Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ (l : Look T U p) (t : PosReal) (w : Preview d.tailor l t)
    {A e} {x y : σ.T p A} {r},
    σ.test e x y r → e.holds l.v →
      w.dist A (w.P.eval x) (w.P.eval y)^2 = t.val * r

namespace Funded
variable {d} (k : d.Funded E sch)
include k

lemma paidUp [TestAPI] : d.tailor.PaidUp E sch where
  afford hp i := afford (k.sample hp i).1 (k.sample hp i).2 (k.meter hp i 0)
  sailed i t := (k.illum i t).sailed
  paid := k.paid
  listed := k.listed
  crop_sample hp i := (k.sample hp i).1.crop _
  crop_shot {p} hp i h hn := by
    have e : (fun t => (d.tailor.shot i t).glimpse p h) =
        fun t => gleam c t (d.shot p i ⟨h,hn⟩) :=
      funext fun t => (k.wet hp i t ⟨h,hn⟩).symm
    rw [e]
    exact (k.shot hp i _).crop _


variable {l : Look T U p} {t : PosReal} (hp : p ∈ E)
variable (w : Preview d.tailor l t)

include hp in
lemma reader (i) : w.Printed (w.P.sample i) (d.sample i) :=
  Preview.printed (w.sample i) (k.sample hp i).1

include hp in
lemma camera (i h) : w.Printed (w.P.shot i h) (d.shot p i h) :=
  Preview.printed (by rw [k.wet hp]; exact w.shot i h) (k.shot hp i h)

lemma ready [TestAPI] (v : d.Trials T E) :
    d.tailor.Ready T E sch where
  toPaidUp := k.paidUp
  on := k.on
  OK hp t l w := by
    intro X e x y r H he
    cases H with
    | test h => exact v hp l t w h he
    | sample i z =>
      exact (k.reader hp w i).score (w.fervor _ z)
        (((k.meter hp i z).spacing le_rfl (k.sample hp i).1 (soft_fever _)).mono l.sky)
    | shot i h z =>
      rw [Play.eval, Play.eval]
      apply w.length (w.shot i h) (w.anchor _ z)
      have hv := c.tendsto_inertia k.on (o.part t (σ.shots.lab i))
      rw [o.rate_part] at hv
      have hs := ((k.illum i t).amount hp hv z h.2).mono_left l.sky
      rw [← warmth_scale] at hs
      rw [show _ = warmth _ _ _ _ _ from
        show h^2 * σ.shots.mass i - 2*z*(h*σ.shots.mass i) + z^2 * o.loom.rate (σ.shots.lab i)
          = warmth (σ.shots.mass i) (σ.shots.mass i) (o.loom.rate (σ.shots.lab i)) (-z) h
        by unfold warmth; ring]
      exact hs

end Funded
end Album
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
