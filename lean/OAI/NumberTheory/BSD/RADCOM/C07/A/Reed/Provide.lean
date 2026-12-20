module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Jet
import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Plane
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.AxisMap

/-!
# Ordinary directness on external unary threads
-/

namespace OAI.NumberTheory.BSD.RADCOM.Cones

open Sheet Arr Ob

section
variable {W : Coh} [W.Here] {Ps : GoodSet} {s : CombStage W Ps}
  {J : Type} {a c : ℝ}

private lemma axes_pull {u z z' : Weft s J}
    (hu : u.Good a) (hz : z.Good c) {f} (i : z.IsIso z' f)
    (h : u.Axes z' a c) : u.Axes z a c := by
  unfold Weft.Axes at h ⊢
  have sc := ((Ob.iso_id _).mul i.iso).scaleOn_charge (s.on_id_mul i.on u.obj) s.q
  refine Single.AxisDirect.pull sc (hu.right hz.bundle).fan.mem
    (hz.left hu.bundle).fan.mem ?_ ?_ h zero_lt_one
  · intro g t
    change ((s.F.ob u.obj).id * f).map (u.pkt g t * s.hi z.obj) = u.pkt g t * s.hi z'.obj
    have le := (hu.fan.mem g t).2
    rw [map_mul_cut le (i.on.src ▸ le_rfl), map_id, inf_eq_left.mpr le,
      map_full i.on.src, i.iso.epi.im, i.on.tgt]
  · intro g t
    change ((s.F.ob u.obj).id * f).map (s.hi u.obj * z.pkt g t) = s.hi u.obj * z'.pkt g t
    rw [map_mul_cut (show s.hi u.obj ≤ _ from le_rfl)
      (i.on.src.symm ▸ (hz.fan.mem g t).2), map_id, inf_eq_left.mpr le_rfl, i.map]
end

namespace Reed
open Coh

section
variable [HJetAPI] [HorizontalAPI]
  {W : Coh} [W.Coords] {Ps : GoodSet}
  (s : CombStage W Ps) (E : Curve)
  {a c : ℝ} (ha : Bulk a) (hc : Bulk c)
include ha hc

omit s ha hc [HorizontalAPI] in
private lemma axis_eq (W : Coh) [W.Coords] {i : ℕ} (hi : color i = .E)
    {w : ℝ} (hw : Bulk w) (j : E.dyadic) (t : ℝ) :
    W.hjet E .E (w • HMat.diagId {i}) i j.val t = W.jet E i w j t := by
  obtain ⟨r,rfl⟩ := hw.rat
  rw [Rat.cast_smul_eq_qsmul, W.hjet_axis E hi (Rat.cast_pos.mp hw.pos)]
  rfl

private lemma pktX :
    pkt s E a c 0 = ((jetWeft s E 0 a).right (W.unary 2 c)).pkt := by
  funext j t
  have hi : color 0 = .E := rfl
  rw [pkt, hdy, diag, W.horiz_add E (ha.axis 0).toPD (hc.axis 2).toPD (by simp),
    W.hjet_add_left E (ha.axis 0) (hc.axis 2) (by simp) (by simp) hi,
    s.sp_right (W.reg_hjet E (ha.axis 0) (by simp) hi _ _).toHost
      (W.neutral_horiz E (hc.axis 2).toPD).bundle,
    horiz_axis E W 0 ha, horiz_axis E W 2 hc, axis_eq E W hi ha j t]
  rw [Nat.cast_zero, Nat.cast_ofNat]
  rfl

private lemma pktY :
    pkt s E a c 2 = ((jetWeft s E 2 c).left (W.unary 0 a)).pkt := by
  funext j t
  have hi : color 2 = .E := rfl
  rw [pkt, hdy, diag, W.horiz_add E (ha.axis 0).toPD (hc.axis 2).toPD (by simp),
    W.hjet_add_right E (ha.axis 0) (hc.axis 2) (by simp) (by simp) hi,
    s.sp_left (W.neutral_horiz E (ha.axis 0).toPD).bundle
      (W.reg_hjet E (hc.axis 2) (by simp) hi _ _).toHost,
    horiz_axis E W 0 ha, horiz_axis E W 2 hc, axis_eq E W hi hc j t]
  rw [Nat.cast_zero, Nat.cast_ofNat]
  rfl

private lemma axes_jet [W.TorComplete] [HWallsAPI] [JetShortenAPI]
    (good : ∀ p ∈ Ps, E.Good p) :
    (jetWeft s E 0 a).Axes (jetWeft s E 0 c) a c := by
  have h := direct s E good ha hc
  rw [obj s E ha hc, horiz_diag E ha hc W, pktX s E ha hc, pktY s E ha hc] at h
  obtain ⟨_,i⟩ := jetWeft_iso E good s hc.rat hc.pos 2 .id
  exact axes_pull (jetWeft_good E good s ha.rat ha.pos _)
    (jetWeft_good E good s hc.rat hc.pos _) i h
end

public theorem provide [HJetAPI] [HorizontalAPI] [HWallsAPI] [JetShortenAPI] :
    JetAxesThm where
  axes s E good _ _ ra ha rc hc := axes_jet s E ⟨ra,ha⟩ ⟨rc,hc⟩ good

end Reed
end OAI.NumberTheory.BSD.RADCOM.Cones
