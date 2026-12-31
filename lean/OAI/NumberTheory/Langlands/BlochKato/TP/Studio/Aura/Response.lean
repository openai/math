module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MigrationStir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Feedback
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Braces
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pitchfork

/-!
# Feedback compatibility through Aura's dock
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale CX DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (A : Aura K)

namespace Feedback.Returns

variable {A} {p : ℕ} [Fact p.Prime] {x : ℕ}
variable {u : A.Feedback p x} (h : u.Returns)
variable (b : A.Braces) (I : Batch)

include h in
private theorem spill_square (y) :
    ((A.shade p).migrate I).f ((A.spill p I).f ((u.darkRaw I).f y)) =
      (u.lightPool I).f (((A.shade p).migrate I).f ((A.spill p I).f y)) := by
  rw [show (A.spill p I).f ((u.darkRaw I).f y) =
      ((A.shade p).strokeRaw I u.mLight).f ((A.spill p I).f y) from
    Raw.spigot_stroke I h.square y, Raw.stroke_migrate]

theorem p_square :
    (h.POp I).comp (b.dock p I).p =
      ((b.dock p I).p.comp (h.BridgeOp I)).pay (add_comm ..).le :=
  (b.shadow p I).p_square (P := A.reef p I) (b.stir I)
    ((b.shade_ok p).migrate_goes I) (h.wand I) (h.darkRaw_carries I)
    (h.lightPool_carries I) (h.spill_square I)

theorem x_square :
    (h.XOp I).comp (b.dock p I).x =
      ((b.dock p I).x.comp (h.BridgeOp I)).pay (add_comm ..).le :=
  (b.shadow p I).x_square (P := A.reef p I) (b.stir I)
    ((b.shade_ok p).migrate_goes I) (h.wand I) (h.darkRaw_carries I)

theorem dark_inks {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))} (hc : Cart c c') :
    A.T.InksOp (fun n _ => A.ink.base n) (fun n _ => A.ink.base n)
      hc (u.draw I)
      ((h.darkPool_carries I).op c)
      (fun n i => (h.darkBase_carries n).op (c' n i)) :=
  A.T.inks_carries hc (u.draw I) (h.darkPool_carries I)
    (Filter.Eventually.of_forall fun n _ => ⟨h.darkBase_carries n, rfl⟩)

theorem light_inks {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))} (hc : Cart c c') :
    A.T.InksOp (fun n _ => (A.shade p).base n) (fun n _ => (A.shade p).base n)
      hc (u.draw I)
      ((h.lightPool_carries I).op c)
      (fun n i => (h.lightBase_carries n).op (c' n i)) :=
  A.T.inks_carries hc (u.draw I) (h.lightPool_carries I)
    (Filter.Eventually.of_forall fun n _ => ⟨h.lightBase_carries n, rfl⟩)

end Feedback.Returns

namespace Braces
variable {A} (b : A.Braces) (p : ℕ) [Fact p.Prime] (I : Batch)

theorem spin_spill (f : I.Mix) (x) :
    ((A.shade p).migrate I).f ((A.spill p I).f (((A.ink.spin I b.ink_ok).mix f).f x)) =
      ((A.reef p I).spin.mix f).f
        (((A.shade p).migrate I).f ((A.spill p I).f x)) := by
  rw [spill, Raw.spin_spigot I b.ink_ok (b.shade_ok p)]
  exact Raw.migrate_spin _ I (b.shade_ok p) _ _

end Braces
namespace Feedback.Returns

variable {A} {p : ℕ} [Fact p.Prime] {x : ℕ}
variable {u : A.Feedback p x} (h : u.Returns)
variable (a : A.Alloy) (I : Batch)

theorem p_stirs (f : I.Mix) :
    (h.POp I).Stirs (A.reef p I).spin (A.reef p I).spin f :=
  (h.lightPool_carries I).stirs
    (fun y => ((A.shade p).pool_spin_stroke I f u.mLight y).symm) ∅

theorem x_stirs (f : I.Mix) :
    (h.XOp I).Stirs (a.sky I).spin (a.sky I).spin f :=
  ((h.wand I).carriesX (h.darkRaw_carries I)).stirs
    ((a.stir I).commX (h.wand I) (fun y => (Raw.spin_stroke I a.ink_ok f u.mDark y).symm)) ∅

theorem bridge_stirs (f : I.Mix) :
    (h.BridgeOp I).Stirs (a.raft I).spin (a.raft I).spin f :=
  ((h.wand I).carriesBridge (h.darkRaw_carries I)).stirs
    ((a.stir I).commBridge (h.wand I)
      (fun y => (Raw.spin_stroke I a.ink_ok f u.mDark y).symm)) ∅

end Feedback.Returns
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
