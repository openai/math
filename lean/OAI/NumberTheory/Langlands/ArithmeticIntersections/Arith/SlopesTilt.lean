module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HN
public import OAI.NumberTheory.Langlands.NAction
public import OAI.CategoryTheory.Langlands.Tilt
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.Resolves.Lift

/-!
# Slope tilt

Exact-completion tilt for positive truncation. Its degree length need not be faithful.
This unlocalized tilt retains inclusion information even at zero length cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable (R : Arith)

/-- High means all slopes nonnegative (torsion allowed). Low strict. -/
def signPair [Truncates R] : TorsionPair R.C where
  high := SlopeGE 0
  low := SlopeLT 0
  orth := SlopeGE.orth
  high_iso e h := h.iso e
  low_iso e h := h.iso e
  part := R.trunc 0
  part_high := R.trunc_ge 0
  part_low := R.trunc_lt 0

variable [Compatible R]

/-- A tilt with degree length and neutral action. -/
structure SlopeTilt extends AbTilt R.signPair where
  length : Length cat ℝ
  degree : ∀ X, length (i X) = R.deg (R.signPair.inc X)
  act : ActionA cat R.N
  exact_right : ∀ a, (act.right a).Exact
  coherent : act.Coherent
  bridge : R.nAction.ModData act toAbTilt.cut

theorem SlopeGE.act {s : ℝ} {X : R.C} (hx : SlopeGE s X) (a : R.N) :
    SlopeGE s (R.nAction X a) := by
  have ha : SlopeGE 0 (R.nObj a) :=
    (R.ofN a).slopeGE_of_neutral (R.neutral_ofN a)
  exact (add_zero s) ▸ hx.tensor ha

theorem SlopeLT.act {s : ℝ} {X : R.C} (hx : SlopeLT s X) (a : R.N) :
    SlopeLT s (R.nAction X a) := by
  have ha : SlopeLE 0 (R.nObj a) :=
    (R.ofN a).slopeLE_of_neutral (R.neutral_ofN a)
  exact (add_zero s) ▸ hx.tensor ha

theorem nonempty_slopeTilt [ExRegAPI] : Nonempty R.SlopeTilt := by
  obtain ⟨t⟩ := R.signPair.nonempty_tilt
  obtain ⟨l, hl⟩ := t.exists_length R.deg (fun h => R.deg_exact h)
    (by
      intro X hx
      simpa [net] using (show SlopeGE 0 X from hx).net_nonneg)
    (by
      intro X hx
      simpa [net] using (show SlopeLT 0 X from hx).le.net_nonpos)
  obtain ⟨S, k, hk, hS, hco⟩ := t.lift_action R.nAction R.exact_nAction_right
    (fun _ _ hx => SlopeGE.act R hx _) (fun _ _ hx => SlopeLT.act R hx _)
  exact ⟨⟨t, l, hl, S, hS, hco R.coherent_nAction, hk ▸ k.toModData⟩⟩

namespace SlopeTilt

variable {R} (t : R.SlopeTilt)

theorem length_cut (X : R.C) :
    t.length (t.cut X) = R.call 0 X := by
  rw [call, net, zero_mul, sub_zero]
  exact t.degree _

theorem length_high {X : R.C} (h : SlopeGE 0 X) : t.length (t.cut X) = R.deg X := by
  rw [length_cut, (R.call_eq_net_iff ..).mpr h, net, zero_mul, sub_zero]

/-- Degree is multiplicative under the neutral action. -/
theorem deg_act (X : R.C) (a : R.N) :
    R.deg (R.nAction X a) = R.deg X * len R.N a := by
  have hd : R.deg (R.nObj a) = 0 := (R.neutral_ofN a).deg
  have hr : len R.N a = R.rk (R.nObj a) := (R.ofN a).rank_eq_rk
  change R.deg (X ⊗ₒ R.nObj a) = _
  rw [hr, R.deg_tensor_right, hd]
  ring

def moveLeft (X : R.C) : AI (t.act.left (t.cut X)) ((R.nAction.left X).seq t.cut) where
  app a := t.bridge.move X a
  natural f := by
    have h := t.bridge.natural (aid X) f
    rw [AF.map_aid] at h
    exact h

def moveHigh (X : R.signPair.High) :
    AI (t.act.left (t.i X)) ((R.nAction.left (R.signPair.inc X)).seq t.cut) :=
  let e := (t.round.app X).symm
  AI.trans (G := t.act.left (t.cut (R.signPair.inc X))) {
    app a := (t.act.right a).iso e
    natural f := ((t.act.leftAT e.hom).natural f)
  } (t.moveLeft _)

theorem exact_left (X : t.cat) : (t.act.left X).Exact := by
  obtain ⟨Y, p, hp⟩ := t.resolves.cover X
  obtain ⟨Z, k, h⟩ := t.resolves.present hp
  have hi (A : R.signPair.High) : (t.act.left (t.i A)).Exact := by
    refine AF.Exact.of_iso ?_ (t.moveHigh A).symm
    intro _ _ _ _ _ he
    exact t.cut_short (R.exact_nAction_left _ he) (SlopeGE.act R A.2 _)
  exact t.act.exact_left_cokernel t.exact_right h (hi Z) (hi Y)

theorem length_act (X : t.cat) (a : R.N) :
    t.length (t.act X a) = t.length X * len R.N a := by
  have hi (A : R.signPair.High) :
      t.length ((t.act.right a) (t.i A)) = t.length (t.i A) * len R.N a := by
    rw [t.degree]
    exact (t.length.iso ((t.moveHigh A).app a)).trans
      ((t.length_high (SlopeGE.act R A.2 _)).trans (deg_act _ _))
  obtain ⟨Y, p, hp⟩ := t.resolves.cover X
  obtain ⟨Z, k, h⟩ := t.resolves.present hp
  have hlen := t.length.add (t.exact_right a h)
  rw [hi, hi, t.length.add h, add_mul] at hlen
  exact (add_left_cancel hlen).symm

theorem rk_cut {X Y : R.C} (f : Mor X Y) :
    t.length.rk (t.cut.map f) = R.call 0 X - R.call 0 f.ker.obj := by
  let g := t.cut.map f
  obtain ⟨e, m⟩ := t.leftExact f.exact_ker f.ker.incl_monic
  rw [← t.length_cut, ← t.length_cut,
    t.length.iso (m.iso g.ker.incl_monic (e.range.trans g.ker.range_incl.symm)),
    t.length.add g.short_factor, add_sub_cancel_left]
  rfl

end SlopeTilt
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
