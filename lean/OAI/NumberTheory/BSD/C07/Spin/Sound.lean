module

public import OAI.NumberTheory.BSD.C07.Spin.Tune
public import OAI.NumberTheory.BSD.C07.Spin.Gear

/-!
# The two measurements

On an anchor we verify soundness using the Euler polynomial.
On a joint anchor we evaluate the mixed entry. Both follow from
the probe-link rule.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Quaternion

namespace OAI.NumberTheory.BSD.Spin
open LexMod EP C07

private theorem Window.shape (w : Window) (q : UQuat) (t u : ℚ) :
    w.V t u = x.w (w.ε t) + (test q).diag (-t) t +
      (u : ℝ) • FMat.outer ((w.p t : ℝ) • x.row - (test q).a.row) := by
  rw [V, root, probe_eq q, zero_sub, Rat.cast_neg, Rat.cast_smul_eq_qsmul,
    Rat.cast_smul_eq_qsmul, spine, ← neg_sub _ a.row, FMat.outer_neg,
    add_comm ((test q).diag ..)]
  rfl

/-- Mixed entry of the RHS of the probe link rule. -/
private theorem link_bz (q : UQuat) (m r p : ℝ) (g : QPair) :
    (m • (test q).gram +
      r • g.comp ((test q).linkMap (MarkRow.toQ (p • x.row)))).entry b z =
      (r*p) • ((q : ℍ) * g.entry x z) := by
  have hz : z ∉ (test q).scope := Finset.disjoint_right.mp ab_xz.disj z_mem
  have f : (test q).gram b.qrow z.qrow = 0 := (test q).gram_on.right hz b
  rw [QPair.entry, QPair.add_apply, QPair.smul_apply, f, smul_zero, zero_add,
    QPair.smul_apply, QPair.comp_apply, (test q).linkMap_of_notMem _ hz,
    show b = (test q).b from rfl, Test.linkMap_b, MarkRow.toQ_smul, Axis.toQ_row,
    QPair.smul_left, QPair.smul_left', mul_smul_comm, smul_smul]
  rfl

variable {E : Geo} {S : ArithSys} {s : Spindle E S}
  [LinkAPI] [Probes.API] [XPStageAPI] [XPAPI] [EulerAPI]
  [AG.stage.GradeAPI] [AG.stage.PDDAPI] [LexSiteAPI]

private theorem sound [LexCogenAPI] {M : LexMod (widthChart E {x}) S.A.G}
    {L : LexMod (widthChart E abx) S.A.G}
    (bx : IsBox₂ s.foot M L)
    (lin : M.IsLinear S.k.G.toScalars)
    {d} (hm : M.Good (x.w d)) :
    Sound L d (M.eval (x.w d)).vol := by
  refine ⟨(s.P.gen.H M (x.w d)).diag x.qrow, ?_⟩
  intro w t hw u hu
  have g := good_V bx hm hw hu
  refine ⟨g, ?_⟩
  have hr : M.Regular S.k.G := ⟨lin,hm.hasGood⟩
  have px : x ∈ ({x} : Scope) := by simp
  rw [← L.volEuler_eval g, w.shape s.q, add_comm _ (d • x.sq), ← add_assoc, ← add_assoc]
  have hz : GoodWidthIn {x} (x.w d + x.w (w.ε t)) := (gwX d).add (gwX _)
  refine (s.good.gen.api.volEuler_gear hr bx ab_x
    ((RealRowIn.axis px rfl rfl).smul _) hz.2 t u).trans ?_
  have h := s.good.gen.api.volEuler_add_smul_sq hr hm.valid.2 px rfl (w.ε t)
  rw [Rat.cast_smul_eq_qsmul, M.volEuler_eval hm] at h
  exact congrArg ((u:ℝ) * ·) h

variable [VoiceBuildAPI]

theorem Spindle.tuned [LexCogenAPI] [AG.EncodeAPI] [AG.stage.SetupAPI] [MarkAPI]
    (s : Spindle E S) : s.Tuned := by
  intro p X v A hv a
  obtain ⟨bx⟩ := a.box s.linear hv
  refine ⟨bx.isLinear_left (ab_x.boxOK E) s.linear, fun d hd => ?_⟩
  rw [← (hv.buildIso hd).vol_eq]
  exact sound bx hv.build_linear (hv.build_good hd)

theorem Joint.chime [TestAPI] [Probes.ShortAPI] [Probes.SubstAPI]
    {X : ℚ → ℚ → S.A.G.Obj} {p r} {u : Duet X} (J : s.joint p r u) :
    J.Chime := by
  apply J.chime_of
  intro w t ht
  have hr : (u.build E S.k.G.toScalars x z p r).Regular S.k.G :=
    let ⟨_,hd⟩ := J.valid.pne
    let ⟨_,he⟩ := J.valid.qne
    ⟨J.valid.build_linear ne_xz, (J.valid.build_good ne_xz hd he).hasGood⟩
  have hz : GoodWidthIn xz (x.w (w.ε t)) := (gwX _).mono Finset.subset_union_left
  have c : (w.τ t : ℝ) * (w.p t : ℝ) = (w.N : ℝ) := by
    rw [← Rat.cast_mul, Window.p, mul_div_cancel₀ _ ht.τ_pos.ne']
  rw [ht.D_eq, w.shape s.q, s.good.gen.api.H_gear hr J.linear J.box ab_xz
    ((RealRowIn.axis x_mem rfl rfl).smul _) hz.2 t _, link_bz, c]
  rw [show x.w (w.ε t) = chord (w.ε t) 0 by simp [chord, Axis.w]]
  exact congrArg (fun y => (w.N : ℝ) • ((s.q : ℍ) * y)) (entry_chord s hr _ _)

end OAI.NumberTheory.BSD.Spin
