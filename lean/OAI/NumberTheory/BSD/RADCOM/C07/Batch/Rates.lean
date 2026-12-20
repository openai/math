module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Two
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Diagonal

/-!
# Trial moments

Combine polynomial readings, diagonal shifts, two-pair vanishing
on the clipped event, and Casimir.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws] [VMark.PECTheory]
  {a b : Ask} {A : Box}

theorem binds_left (A a b) : (clip A (two a b)).Binds a.t.y :=
  ⟨a.test, Finset.mem_singleton_self _, .inl (.inl rfl), fun _ h => h.1.1⟩

theorem binds_right (A a b) : (clip A (two a b)).Binds b.t.y :=
  ⟨b.test, Finset.mem_singleton_self _, .inl (.inr rfl), fun _ h => h.1.2⟩

namespace Active
variable (h : k.Active L D)
include h

theorem add_twist {U} (hu : U ∈ L.fieldDom D)
    {i j} (hi : i ∈ fieldAxes L.v.y D) (hj : j ∈ fieldAxes L.v.y D)
    (ci : color i = .E) (cj : color j = .E) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    U + twist i j z ∈ L.fieldDom D := by
  have s : (twist i j z).Step :=
    ⟨.E, _, 1, Diamond.ray_twistRow ci cj z, by norm_num, by rw [one_smul, twist]⟩
  refine (tail_domain ..).upper hu ((h.field_pd hu).width.add (s.width ?_))
    (le_add_of_nonneg_right s.nonneg)
  apply QMat.Cols.sq
  rw [twistRow]
  apply (QMat.cols_unitRow hi).add
  rcases hz with rfl|rfl
  · rw [one_smul]; exact QMat.cols_unitRow hj
  · rw [neg_smul, one_smul]
    intro x y g
    have n : (QMat.unitRow j) x y ≠ 0 := by simpa using g
    exact QMat.cols_unitRow hj n

variable [VMark.TwoPair]

theorem diamond (ha : a.Live L.B D) (hb : b.Live L.B D) (hne : a.t ≠ b.t) (c : A ≤ L.B) :
    Diamond a.t b.t (k.scale L D (clip A (two a b)) ∅) (L.fieldPt D) := by
  have x : Small L.B D (clip A (two a b)) := .inf (.inf (.cone ha) (.cone hb)) (.box c)
  intro z hz
  have v := VMark.TwoPair.vanish h.ready.toStrong k.good h.room h.plays.batchPair_valid
    (batchPair_signed _) x.valid (binds_left ..) (binds_right ..)
    (mt (h.compat.y_inj ha.mem hb.mem) hne) (a.t.ey.trans b.t.ey.symm)
    (fun _ => rfl) (fun _ => rfl) (h.small_tail x h.field_mem) hz one_pos one_pos L.w

  simp only [one_smul, batchPair_j, h.compat.mate_y ha.mem, h.compat.mate_y hb.mem] at v
  have s := h.plays.tuned ha.mem
  have t := h.plays.tuned hb.mem
  have l := h.add_twist h.field_mem s.y t.y a.t.ey b.t.ey hz
  dsimp only
  rw [h.scale_base x (h.add_twist l s.z t.z a.t.ez b.t.ez hz), h.scale_base x l,
    h.scale_base x (h.add_twist h.field_mem s.z t.z a.t.ez b.t.ez hz), h.scale_base x h.field_mem,
    ← mul_sub, ← mul_sub, ← mul_add]
  exact (congrArg (_ * ·) v).trans (mul_zero _)

end Active

variable [FusionLaw] [GramTheory] [VMark.TwoPair]

theorem rates (k : Kit T W P) : k.Rates where
  one {a L} h ha := by
    have ta : a.Live L.B {a.t} := ⟨by simp, ha⟩
    intro A c i
    have x : Small L.B {a.t} (clip A a.cone) := .inf (.cone ta) (.box c)
    rw [h.rate ta c]
    exact (h.scale_score x).mono (h.plays.tuned ta.mem) (h.mono_wave ta c) i
  two {a b L} h n ha hb := by
    have ta : a.Live L.B {a.t,b.t} := ⟨by simp, ha⟩
    have tb : b.Live L.B {a.t,b.t} := ⟨by simp, hb⟩
    intro A c
    have x : Small L.B {a.t,b.t} (clip A (two a b)) :=
      .inf (.inf (.cone ta) (.cone tb)) (.box c)
    have s := h.scale_score x
    have m := h.stereo ta tb n c
    have e := h.compat.harmony ta.mem tb.mem n
    have f := h.plays.tuned ta.mem
    have g := h.plays.tuned tb.mem
    simp_rw [h.rate2 ta tb n c]
    exact ⟨s.stereo f g e m, s.dot f g e m (h.diamond ta tb n c)⟩

public theorem ratesLaw : RatesLaw where
  get := rates

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
