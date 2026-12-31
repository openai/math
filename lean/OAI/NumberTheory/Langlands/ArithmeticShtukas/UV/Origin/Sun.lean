module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pledge
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights

/-!
# Sunny pose slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open CategoryTheory.Langlands

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Supply
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (x : ℕ)

variable {I : Type} (D : Daylight S) (T : I → Terrain l (fun _ => a))

/-- Epoch dawn for one unary URI slot at the sticker. -/
structure Sunny (U : UFrame I)
    (t : Terrain l (fun _ => a)) (g : I → Badge → ℕ) (A : Badges) : Prop where
  fits : Terrain.Fits A.face t
  morn (d : Fleck (fun i => (T i).venue) x) :
    d.FirstLight U z.root → d.blot.w = z.w →
      D.Morn U T t g A d z.j

structure Sunshine {U : UFrame I} (d : Deck U) (w : I → Sigils) : Prop where
  locked : z.Locked U x (fun i => (T i).venue)
  years : ∀ᶠ i in U.f, ∃ t g A,
    z.Sunny x D T (d.epoch.inn i) t g A ∧
      (∀ᶠ j in (d.epoch.inn i).f, w j = A.withZoom (g j))

variable [VelocityKit.{0}]

/-- Unary point command for the terrain coupon. -/
abbrev ask (f : Pose l) (w : I → Sigils) : ∀ i, o.Cuts S (w i) :=
  fun i => z.signet f x (T i) (w i)

/-- Error to split a coupon at finite width. -/
def patchError (f : Pose l) (π : Finpartition f.u) (i : I) (w : Sigils) (W : ℝ) : ℝ :=
  rdist (genRed W (z.signet f x (T i) w))
    (π.parts.sup fun v => genRed W (z.signet (f.shrink v) x (T i) w)) /
    ((T i).unit B.gears w * W)

/-- Yearly guarantees needed at actual widths bounded below. -/
structure Clear {U : UFrame I} (d : Deck U) (w : I → Sigils) : Prop where
  wax {f} : z.Valid f →
    KH.WaxYears d T (z.fleck f x _) f.price (z.ask x T f w)
  split {f} : z.Valid f →
    ∀ (π : Finpartition f.u) (W : I → ℝ), (∃ b > 0, ∀ᶠ i in U.f, b ≤ W i) →
      Tendsto (fun i => z.patchError x T f π i (w i) (W i)) U.f (𝓝 0)

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
