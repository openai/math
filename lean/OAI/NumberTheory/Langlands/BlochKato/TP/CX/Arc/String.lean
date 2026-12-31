module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Flare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cowl

/-!
# Sections at the nominal and patch cap

Maps on sections for bare/light/raise, with composites.
We factor the restore, hook and arm maps into these.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

open Gazette Function
variable {s : Theater K p} {k x z : ℕ}

section
variable {R : Type} [Ring R] {F G H : Fabric R (Paint K)}
    {L : Set (Paint K)}

theorem cap_putR {d e u} (f : Op F G L 0) (g : Op G H L u)
    (h : d+u ≤ e) (S) :
    (g.putR f).capMap S h = (g.capMap S h).comp (f.capDiag S d) := by
  unfold Op.putR Op.capDiag
  rw [Op.capMap_pay]
  exact Op.capMap_comp _ _ _ _ _


variable {U V W : Warp R (Paint K)}
variable (p) in
abbrev strum (f : U.CoOp V ∅ 0) (m x L d) :=
  (((f.op m).cut (empty_subset L)).capDiag (caps K p x) d).cycles 0

theorem strum_putR (f : U.CoOp V ∅ 0) (g : V.CoOp W ∅ 0) (m x L d u) :
    strum p (g.putR f) m x L d u = strum p g m x L d (strum p f m x L d u) := by
  unfold strum Op.capDiag
  rw [Warp.CoOp.putR_op,Op.cut_putR,cap_putR]
  rfl

theorem strum_id (m x L d u) :
    strum p (Warp.CoOp.id U ∅) m x L d u = u := by
  unfold strum Op.capDiag
  rw [Warp.CoOp.id_op, Op.cut, Op.restrict_id, Op.capMap_id]
  exact Subtype.ext (Fabric.capUp_self ..)

end

variable {S : Shader p Unit} {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}

namespace Band
variable (b : Band s S)

abbrev bare (y m x L d) := strum p (b.staff.bare y) m x L d
abbrev light (y m x L d) := strum p (b.staff.light y) m x L d
abbrev step (y a c a' c' m x L d) := strum p (b.staff.raise y a c a' c') m x L d

namespace Plays
variable {b} (h : b.Plays ρ)
include h

theorem bare_light (y m x L d u) :
    b.bare y m x L d (b.light y m x L d u) = u := by
  unfold bare light
  rw [← strum_putR,h.crew.bare_light,strum_id]

theorem light_bare (y m x L d u) :
    b.light y m x L d (b.bare y m x L d u) = u := by
  unfold bare light
  rw [← strum_putR,h.crew.light_bare,strum_id]

theorem light_bij (y m x L d) : Bijective (b.light y m x L d) :=
  ⟨(show LeftInverse _ _ from h.bare_light y m x L d).injective,
    fun _ => ⟨_,h.light_bare _ _ _ _ _ _⟩⟩
end Plays
end Band

theorem Down.restores (b : Down s k) (x r m L d e u) :
    ((b.clip x r).restore L d e m).sec u
    = b.bare x m x L _ (b.step x 0 r 0 0 m x L _ u) :=
  strum_putR ..

namespace Up
variable (b : Up s k) (x z : ℕ) (r v : ℝ) (P : Outpost K)

/-- Movement, alone. -/
abbrev moves (m L d e) :=
  ((((b.move x z r v P).op m).cut ((off x z P.e).trans (into x z P.e L))).capMap
    (caps K p x) ((b.lever x z r v P).cost d e)).cycles 0

theorem arms (m L d e u) :
    ((b.lever x z r v P).arm L d e m).sec u =
      b.moves x z r v P m L d e
        (b.step x 0 0 r 0 m x _ _ (b.light x m x _ _ u)) := by
  unfold Band.step Band.light
  rw [←strum_putR]
  let inc := into x z P.e L
  let g := ((b.move x z r v P).op m).cut (off ..)
  change (((Op.cut (g.putR (Op.cut _ (empty_subset _))) inc).capMap _
    ((b.lever x z r v P).cost d e)).cycles 0) u = _
  unfold g
  rw [Op.cut_putR,Op.cut_cut,Op.cut_cut,cap_putR]
  rfl

abbrev reach (m L d) :=
  ((s.g.cell.F m).capRes (caps K p x) (addIn x z P.e L) d).cycles 0

theorem hooks (m L d e u) :
    ((b.lever x z r v P).hook L d e m).sec u =
      b.step z 0 0 v 0 m x _ _
        (b.light z m x _ _ (reach (s := s) x z P m L _ u)) := by
  unfold Band.step Band.light
  rw [← strum_putR]
  rfl

theorem col_reach (m L d u) :
    col s x m _ _ (reach (s := s) x z P m L d u) =
      (((s.g.W.F m).capRes (caps K p x) (addIn x z P.e L) d).cycles 0)
        (col s x m L d u) :=
  Subtype.ext (((s.g.W.F m).powSpokes Unit).capPr_res _ _ _ () u.val)

end Up

theorem single_column {A C : Type} {f : A → Unit → C}
    (h : Bijective f) : Bijective (fun x => f x ()) :=
  ⟨fun _ _ e => h.1 (funext fun | () => e),
    fun y => let ⟨x,hx⟩ := h.2 (fun _ => y); ⟨x, congrFun hx ()⟩⟩

theorem col_bij (s : Theater K p) (x m L d) : Bijective (col s x m L d) :=
  single_column (((s.g.W.F m).powSpokes Unit).cap_cycles_bij (caps K p x) L d 0)

namespace Band
variable (b : Band s S)

abbrev Guard (s : Theater K p) (y m x L) :=
  (s.g.W.F m).CapGuard (timer p (tack K y)) (caps K p x) L

abbrev lens (y a c m) {x L} (g : Guard s y m x L) (d) :=
  (b.coat.decode y a c m g d ()).cycles 0

abbrev lens1 (x a c m L d) :=
  b.lens x a c m ((s.g.W.F m).capGuard_one _ L) d

namespace Plays
variable {b} (h : b.Plays ρ)
include h


theorem lens_bij (y a c m) {x L} (g : Guard s y m x L)
    (f : ((b.staff.patch y a c).F m).CapGuard (timer p (tack K y)) (caps K p x) L) (d) :
    Bijective (b.lens y a c m g d) :=
  single_column (b.coat.decode_cycles_bij y a c m g ((h.crew.ok ..).good m) f d 0)

theorem lens1_bij (x a c m L d) : Bijective (b.lens1 x a c m L d) :=
  h.lens_bij x a c m (Fabric.capGuard_one _ _ L) (Fabric.capGuard_one _ _ _) d

end Plays
end Band

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
