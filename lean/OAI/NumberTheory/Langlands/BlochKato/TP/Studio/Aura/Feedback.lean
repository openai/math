module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy

/-!
# Feedback actions for Aura

Input operations at individual levels; at the batch stage they return
to actions running through the dust dock.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale CX DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (A : Aura K)

structure Feedback (p : ℕ) [Fact p.Prime] (x : ℕ) extends Toll K x where
  mDark : A.ink.Pen
  mLight : (A.shade p).Pen

namespace Feedback

variable {A} {p : ℕ} [Fact p.Prime] {x : ℕ}
variable (u : A.Feedback p x)

abbrev license : A.ink.system.License A.ink.system :=
  fun n δ f => δ = u.fee n ∧ f = u.mDark n

abbrev darkRaw (I : Batch) := A.ink.strokeRaw I u.mDark

abbrev darkPool (I : Batch) := A.ink.strokePool I u.mDark

abbrev lightPool (I : Batch) := (A.shade p).strokePool I u.mLight

structure OK : Prop where
  dark : A.ink.Stroke u.toToll u.mDark
  light : (A.shade p).Stroke u.toToll u.mLight
  square (n) : (A.reduct p n).comp (u.mDark n) = (u.mLight n).comp (A.reduct p n)
  rows (r : HR) (hr : 1 ≤ r) :
    (A.veil r).Rows (A.veil r) (A.P.space A.b).rectDomain x u.license

structure Returns : Prop extends u.OK where
  ink_ok : A.ink.OK
  shade_ok : (A.shade p).OK
  wand (I : Batch) : (A.salt I).Wand (u.darkRaw I)

namespace Returns

variable {u} (h : u.Returns) (I : Batch)
include h

theorem darkBase_carries (n) :
    (A.ink.base n).Carries (A.ink.base n) (A.ink.strokeBase u.mDark n) (u.stamp n) :=
  h.dark.carriesBase h.ink_ok n

theorem darkRaw_carries :
    (A.ink.F I).Carries (A.ink.F I) (u.darkRaw I) (u.charge I) :=
  h.dark.carriesRaw I h.ink_ok

theorem darkPool_carries :
    (A.ink.pool I).Carries (A.ink.pool I) (u.darkPool I) (u.charge I) :=
  h.dark.carriesPool I h.ink_ok

theorem lightBase_carries (n) :
    ((A.shade p).base n).Carries ((A.shade p).base n) ((A.shade p).strokeBase u.mLight n) (u.stamp n) :=
  h.light.carriesBase h.shade_ok n

theorem lightPool_carries :
    ((A.shade p).pool I).Carries ((A.shade p).pool I) (u.lightPool I) (u.charge I) :=
  h.light.carriesPool I h.shade_ok

abbrev XOp : (A.salt I).X.Op (A.salt I).X ∅ (u.charge I) :=
  ((h.wand I).carriesX (h.darkRaw_carries I)).op ∅

abbrev BridgeOp : (A.salt I).bridge.Op (A.salt I).bridge ∅ (u.charge I) :=
  ((h.wand I).carriesBridge (h.darkRaw_carries I)).op ∅

abbrev POp : (A.reef p I).F.Op (A.reef p I).F ∅ (u.charge I) :=
  (h.lightPool_carries I).op ∅

theorem dark_square (c) :
    (((h.ink_ok.migrate_goes I).carries).op c).comp ((h.darkRaw_carries I).op c) =
      (((h.darkPool_carries I).op c).comp
        (((h.ink_ok.migrate_goes I).carries).op c)).pay (add_comm ..).le :=
  (h.darkRaw_carries I).square_op (h.ink_ok.migrate_goes I).carries
    (h.ink_ok.migrate_goes I).carries (h.darkPool_carries I) (A.ink.stroke_migrate I _) c

end Returns

theorem dark_comm (I : Batch) (z : Zrows I) (y) :
    (A.ink.diag I z).f ((u.darkRaw I).f y) =
      (u.darkRaw I).f ((A.ink.diag I z).f y) :=
  congrArg (fun r => r.f y)
    (A.ink.diag_flock A.ink I z (fun n _ => u.mDark n))

theorem dark_migrate (I : Batch) (y) :
    (A.ink.migrate I).f ((u.darkRaw I).f y) =
      (u.darkPool I).f ((A.ink.migrate I).f y) :=
  A.ink.stroke_migrate I _ _

end Feedback
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
