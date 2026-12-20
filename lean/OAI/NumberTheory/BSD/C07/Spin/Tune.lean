module

public import OAI.NumberTheory.BSD.C07.Spin.Resonate
public import OAI.NumberTheory.BSD.C06.XP.Good
public import OAI.NumberTheory.BSD.C12.Test.Subst
import OAI.NumberTheory.BSD.C12.Test.Sum

/-!
# Window measurement setup

The widths used are good; reduction of the measurement
to a single entry of H on the stationary linked module.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Quaternion
open Filter

namespace OAI.NumberTheory.BSD.Spin
open C07 LexMod

variable {E : Geo} {S : ArithSys} {s : Spindle E S}
  {X : ℚ → ℚ → S.A.G.Obj} {p r : Set ℚ} {u : Duet X}

open Pin in
private theorem bow_rf {w j i} (hi : i ∈ xz) :
    (bow w j).A.rf i = (send i).row := by
  ext k
  change ((graphW xz send).rf i) k = _
  simp only [graphW, FMat.rf_apply, FMat.graph_apply, Axis.row, Finsupp.single_apply, hi, true_and]

private def pick : QPair →ₗ[ℝ] ℍ where
  toFun g := g.entry x z
  map_add' _ _ := QPair.add_apply ..
  map_smul' _ _ := QPair.smul_apply ..

theorem entry_chord [Probes.API] (s : Spindle E S)
    {L : LexMod (widthChart E xz) S.A.G} (hr : L.Regular S.k.G) (d e) :
    (s.P.gen.H L (chord d e)).entry x z = (s.P.gen.H L 0).entry x z := by
  have h := s.good.gen.api.reads hr
  rw [show chord d e = 0 + (d:ℝ) • x.sq + (e:ℝ) • z.sq from by
    rw [Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul, zero_add]; rfl]
  rw [(h _).add_sq_entry_right (h _), (h _).add_sq_entry (h _)]

variable [XPAPI] [XPStageAPI] [Probes.API]

theorem Joint.linear (J : s.joint p r u) :
    J.L.IsLinear S.k.G.toScalars :=
  J.box.isLinear_left (ab_xz.boxOK E) s.linear

theorem Spindle.has_joint [VoiceBuildAPI] (s : Spindle E S)
    (h : u.Valid E S.k.G.toScalars x z p r) :
    Nonempty (s.joint p r u) :=
  ⟨⟨h, _, (ab_xz.canBox S.k.G s.linear (h.build_linear ne_xz)
    (fun _ => TensorFlat.flat _) (fun _ => TensorFlat.flat _)).isBox⟩⟩

variable [AG.stage.GradeAPI] [AG.stage.PDDAPI] [LexSiteAPI]

theorem good_V {M : LexMod (widthChart E {x}) S.A.G}
    {L : LexMod (widthChart E abx) S.A.G}
    (bx : IsBox₂ s.foot M L)
    {d : ℚ} (hm : M.Good (d • x.sq))
    {w : Window} {t u} (h : w.Clear t) (hu : 0 < u) :
    L.Good (w.V t u + d • x.sq) := by
  obtain ⟨i,g,hg,pd⟩ := h.exists_probe hu
  refine (bx.good ab_x (good_fly s.good.gen _ i hg) hm).of_pd
    ((w.gw_V ..).add ((gwX d).mono ab_x.right)) ?_
  rwa [add_sub_add_right_eq_sub]

namespace Joint
open Pin

variable [VoiceBuildAPI] (J : s.joint p r u)

private theorem good {d e} (hd : d ∈ p) (he : e ∈ r)
    {w : Window} {t} (ht : w.Clear t) :
    J.L.Good (w.D t + chord d (e+1)) := by
  obtain ⟨i,g,hg,pd⟩ := ht.exists_probe ht.τ_pos
  refine (J.box.good ab_xz (good_fly s.good.gen _ i hg)
    (J.valid.build_good ne_xz hd he)).of_pd
     (((w.gw_D _).mono abx_z.left).add ((gw_chord ..).mono ab_xz.right)) ?_
  rw [ht.D_eq, add_sub_add_comm, chord_z, add_sub_cancel_left]
  exact abx_z.addPD pd (pd_sq one_pos z)

private theorem change {d e} (hd : d ∈ p) (he : e ∈ r)
    {w : Window} (hw : w.Ready d) (j : w.J) :
    J.L.ChangeGood (bow w j) (chord d (e+1)) := by
  refine Good.changeGood_diag _ (gw_chord ..) ?_ (fun _ hu => (hu.rename ren).mono image)
  rw [bow_wt, w.tip_eq, add_assoc]
  exact J.good hd he (hw.target j.property)

variable [Probes.SubstAPI]

private theorem note {d e} (hd : d ∈ p) (he : e ∈ r)
    {w : Window} (hw : w.Ready d) (j : w.J) :
    (s.P.gen.H (w.note J.L j) 0).entry x z = (s.P.gen.H J.L (w.D j)).entry b z := by
  have h := (s.good.gen.H_fits J.linear (J.change hd he hw j) .zero).entry_relabel
    (k:=b) (l:=z) x_mem z_mem rfl rfl (by rw [bow_rf x_mem, sx]) (by rw [bow_rf z_mem, sz])
  rw [WidthAffine.wt_eq _ .zero, pullW_zero, zero_add] at h
  exact h

variable [Probes.ShortAPI] [EP.EulerAPI]

theorem chime_of
    (key : ∀ (w : Window) t, w.Clear t →
      (s.P.gen.H J.L (w.D t)).entry b z =
        (w.N : ℝ) • ((s.q : ℍ) * mix s.P.gen S.k.G p r u)) :
    J.Chime := by
  obtain ⟨d,hd⟩ := J.valid.pne
  obtain ⟨e,he⟩ := J.valid.qne
  refine ⟨fun w => w.ring_linear _ _ J.linear, chord d (e+1), ?_⟩
  filter_upwards [Window.eventually_ready d, Window.eventually_ready 0] with w hw h0
  have good (j : w.J) : (w.note J.L j).Good _ := (J.change hd he hw j).change_good
  refine ⟨w.ring_good _ _ good, ?_⟩
  have hr : (LexMod.pi (w.note J.L)).Regular S.k.G :=
    ⟨.pi (fun _ => J.linear.change _), (Good.pi (gw_chord ..) good).hasGood⟩
  have value (j : w.J) :
      pick (s.P.gen.H (w.note J.L j) 0) =
        (w.N : ℝ) • ((s.q : ℍ) * mix s.P.gen S.k.G p r u) :=
    (J.note hd he hw j).trans (key w _ (by simpa using h0.target j.property))
  change pick _ = _
  erw [s.good.gen.api.H_tensLeft hr, s.scale_vol, s.good.gen.H_pi hr,
    Finset.sum_apply, map_smul, _root_.map_sum]
  simp only [value, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
  rw [smul_comm w.r, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul w.r, smul_smul,
    w.normalized, one_smul]

end Joint
end OAI.NumberTheory.BSD.Spin
