module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.String
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Lace

/-!
# Restores pull back

A cap-lattice rule on rising implies pull-back on restoring.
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

theorem follow_pull {R : Type} [Ring R] {A B C : Welt R}
    {f : Welt.Map A B} {g : Welt.Map B C}
    (h : (g.comp f).Pull) (i : Injective g.body.f) :
    f.Pull where
  mono _ _ e := h.mono (congrArg g.body.f e)
  pull x := by
    rintro ⟨w,e⟩
    obtain ⟨y,hy⟩ := h.pull (g.body.f x) ⟨w,by
      rw [g.comm,←e]; rfl⟩
    exact ⟨y,i hy⟩

def LacePull {R : Type} [Ring R] {A B : Welt R}
    (f : Welt.Map A B) : Prop :=
  DC.Lace f.body f.cap A.cut B.cut

theorem LacePull.pull {R : Type} [Ring R] {A B : Welt R}
    {f : Welt.Map A B} (h : LacePull f) : f.Pull :=
  ⟨h.top, fun x => (DC.Lace.range h x).mpr⟩

section
variable {R : Type} [Ring R] {X Y Z : Warp R (Paint K)}
variable (p)
abbrev tie (x L m q) (f : X.CoOp Y ∅ 0) :=
  hem (caps K p x) ((f.op m).cut (empty_subset L)) (add_zero q).le

theorem tie_put (x L m q) (f : X.CoOp Y ∅ 0) (g : Y.CoOp Z ∅ 0) :
    tie p x L m q (g.putR f) = (tie p x L m q g).comp (tie p x L m q f) := by
  unfold tie
  rw [Warp.CoOp.putR_op, Op.cut_putR]
  exact Welt.Map.ext (Op.putR_map ..) (cap_putR ..)

theorem tie_id (x L m q) :
    (tie p x L m q (Warp.CoOp.id X ∅)).body = DC.id _ := by
  unfold tie
  rw [Warp.CoOp.id_op, Op.cut, Op.restrict_id]
  exact Op.id_diag _

theorem tie_injective (x L m q) {f : X.CoOp Y ∅ 0} {g : Y.CoOp X ∅ 0}
    (h : g.putR f = .id _ _) : Injective (tie p x L m q f).body.f := by
  let h' := tie_put p x L m q f g
  rw [h] at h'
  intro u v e
  change (DC.id _).f u = (DC.id _).f v
  rw [← tie_id, h']
  exact congrArg (tie p x L m q g).body.f e

variable {p}
omit [Fact p.Prime] in
theorem play_cancel {f : Y.CoOp Z ∅ 0} {g : Z.CoOp Y ∅ 0}
    (h : g.putR f = .id _ _) (a : X.CoOp Y ∅ 0) :
    g.putR (f.putR a) = a := by
  refine Warp.CoOp.ext fun m => ?_
  rw [Warp.CoOp.putR_op,Warp.CoOp.putR_op,← Op.putR_assoc,
    ← Warp.CoOp.putR_op,h,Warp.CoOp.id_op,Op.putR_zeroFee,Op.id_putL]

end


theorem pull_clip {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
    {b : Down s k} (h : b.Plays ρ)
    (x r L d e m)
    (lace : LacePull (tie p x L m (s.g.line x d e) (b.staff.raise x 0 r 0 0))) :
    ((b.clip x r).restore L d e m).Pull := by
  change (tie p x L m _ (b.fall x 0 r)).Pull
  refine follow_pull (g := tie p x L m _ (b.staff.light x)) ?_
    (tie_injective _ _ _ _ _ (h.crew.bare_light x))
  rw [← tie_put, Band.fall, play_cancel (h.crew.light_bare x)]
  exact lace.pull

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
