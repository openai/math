module
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C04.Stab.PacketGap
import OAI.NumberTheory.BSD.C04.Packet.WallPull
import OAI.NumberTheory.BSD.C04.Wall.MarkerRay
import OAI.NumberTheory.BSD.C04.Wall.JointCover
import OAI.NumberTheory.BSD.C04.Wall.Subwall
import OAI.NumberTheory.BSD.C04.Wall.Koszul
import OAI.NumberTheory.BSD.C04.Wall.CoverLex
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.RF.Action
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Central.Point.Transfer

/-!
# Shortening of packets: proof

Wall and marker pencil exactness from the one-ray lemma.
Packet pullback: for walls use binary complement + transverse lemma;
for marker pencils use harmonic joint lemma with the wall monic.
Shortened wall system at rational depth via lex transfer.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD

variable {ι : Type} [Finite ι]

section Wall

variable {C : Stage} {W : Herm ι ℚ → C.Obj}
    {D : WallAct WallPos.weight W} {m : PktMode} {c : ℝ}

namespace PktMode.WallOK

variable (h : m.WallOK D c)
include h

private theorem line {v} (hv : m.Ray v) : GOp.DeltaLine W v := by
  intro A
  by_cases ha : m.Width A
  · refine ⟨c, fun t => ?_⟩
    simpa using h.vol_delta (ha.add (hv.sq.smul t))
  · refine ⟨0, fun t => ?_⟩
    rw [zero_mul]
    exact h.vol_zero (fun h => ha (by simpa using h.width.sub (hv.sq.smul t)))

private theorem wallShort [C.Strict] : PacketSys.WallShort D m where
  mono p hp := by
    refine hp.induction ?_ (fun a ha s => ?_) (fun p q _ _ ip iq => ?_)
    · rw [D.zero]; exact GOp.iso_one.1
    · obtain ⟨b, hab⟩ := a.exists_alt
      exact (D.ray_of_deltaLine (h.line ha) hab (h.cover ha hab)).mono s
    · rw [D.add]; exact ip.comp iq
  lex ha hab := (D.ray_of_deltaLine (h.line ha) hab (h.cover ha hab)).lex

end WallOK

open HeckeWeil.AR

variable [C.Strict] [PacketPullGap] {v : Col ι} {U : ∀ A, ℝ → (W A).Cut}

private theorem kernel_wall (h : WallPacket full D c v U) (s : Thick ℚ) :
    ∃ K : WallSys ι ℚ C c, ∃ i : GOp K.obj W,
      i.deg = s.val • v.sq ℚ ∧ i.Mono ∧ K.D.Intertwine D i ∧
        ∀ A, i.range A = U A s.val := by
  obtain ⟨Y, i, di, hi, ri⟩ := GOp.exists_mono_range (fun A => U A s.val) (s.val • v.sq ℚ)
  obtain ⟨E, hE⟩ := D.exists_subwall hi (fun p a b => by rw [ri]; exact h.respects ..)
  have vol (A) : (Y A).vol = c * algebraMap ℚ ℝ A.delta := by
    rw [← len_top, ← Hom.len_map_of_injective (hi (show A+i.deg=_ from rfl)), Hom.map_top,
      ← i.range_eq rfl, ri, di, h.length_shift s rfl]
    simp
  have cov : E.Cover := by
    apply E.cover_of_lex vol
    intro a b hab s' t _ _
    apply GOp.lex_of_saturated (h.toWallOK.wallShort.lex ray_full hab s' t) hi
      (hE _) (hE _)
    intro A B B' e _
    rw [WallAct.deg_single] at e
    rw [ri]
    exact inf_le_left.trans_eq (h.pull (active_full _) e _)
  exact ⟨⟨Y, E, vol, cov⟩, i, di, hi, hE, congrFun ri⟩

private theorem WallPacket.pencil {κ : Type} [Finite κ] {M : MarkAlg}
    {inc : Herm κ ℚ →+ Herm ι ℚ} {N : MarkerAct M inc W}
    (h : WallPacket m D c v U) (hc : N.Commutes D)
    (hcov : N.Cover) (d : ℝ)
    (hn : ∀ a A B, ((N a).run A B).map (U A d) ≤ U B d)
    {a b : M.Lbl κ} (hab : a.Pencil b) {w : Col ι} {t : ℚ}
    (e : inc a.wt = t • w.sq ℚ) (ht : 0 < t) (hw : m.Ray w)
    {A B} (de : A + (N a).deg = B) :
    ((N a).run A B).comap (U B d) ⊓ ((N b).run A B).comap (U B d) = U A d := by
  by_cases hA : m.PD A
  swap; · exact (h.subsingle_cut hA).elim ..
  let p := WallPos.single (w.wall 0) (⟨t, ht.le⟩ : Thick ℚ)
  have hp : m.Active p := ((m.ray_wall _).mpr hw).active _
  refine GOp.inf_comap_of_cover (U := fun A => U A d) (N.commute a b) (hc a p) (hc b p)
    ?_ ?_ (fun _ _ _ => (Hom.gc ..).mp (hn ..)) (fun _ _ _ => (Hom.gc ..).mp (hn ..))
    (fun _ _ e => h.pull hp (by rwa [← D.deg]) _) de ?_
  · rw [N.deg, N.deg, hab.1.1]
  · unfold p
    rw [N.deg, e, D.deg, WallPos.weight_single, Wall.sq_wall]
  · intro k
    apply hcov hab
    rw [N.deg, ← hab.1.1, succ_nsmul, ← add_assoc, add_sub_cancel_right,
      succ_nsmul, ← add_assoc, add_sub_cancel_right, e]
    exact hA.pd.add_nonneg (nsmul_nonneg (smul_nonneg ht.le (w.sq_nonneg _)) _)

end PktMode
end Wall

private theorem disjoint_at {T : AC} [T.Tensor] {α : Type} {v : α → T.Place}
    {P : T.Point} (hp : P.Good v) {X Y : T.Bundle} {f : X ⟶ᵦ Y} (hf : f.IsStrict)
    {u : Y.Cut}
    (h : u ⊓ f.fiber.range = ⊥ ∧
      ∀ i {t}, 0 < t → (v i).spec t Y u ⊓ (f.red (v i) t).range = ⊥) :
    P.spec Y u ⊓ (P.map f).range = ⊥ := by
  apply le_bot_iff.mp
  refine (inf_le_inf le_rfl (P.range_le_spec f)).trans ?_
  rw [← hp.spec_inf, h.1, P.spec_bot]
  intro i t ht
  rw [h.1, AC.Place.spec_bot, (v i).spec_range t f hf]
  exact (h.2 i ht).symm

namespace PacketSys

section
variable [RFClosed] {S : ArithSys} {E : Geo} {X : PacketSys S E ι}
    {P : S.A.Point} {m : PktMode} {c : ℝ}

private abbrev phi (E : Geo) (P : S.A.Point) (B : Box) (w : ℝ) :=
  rfPoint (S.goodEnv E) P (.slot B w)

private abbrev cut (X : PacketSys S E ι) (P : S.A.Point) (B w v g A d) :=
  P.spec _ (ofDual (X.Y A B w v g d))

private theorem Respects.at_point {A C} {f : X.W A ⟶ₒ X.W C} (h : X.Respects f)
    (P : S.A.Point) (B w v g d) :
    ((phi E P B w).map f).map (X.cut P B w v g A d) ≤ X.cut P B w v g C d :=
  (P.map_spec_le (f.rf.slot B w) _).trans (P.spec_mono _ (h ..))

namespace Base

variable (h : X.Base m c)
include h

private theorem cut_off (P : S.A.Point) (B w) {v} (hv : ¬m.Column v) (g A d) :
    X.cut P B w v g A d = ⊤ := by
  unfold cut
  rw [h.off hv]
  exact P.spec_top _

private theorem packetAt (hp : P.Good (S.goodEnv E).place) (B w) {v} (hv : m.Column v) (g) :
    m.WallPacket (X.D.proj (phi E P B w)) (c * B.m) v (X.cut P B w v g) where
  vol A := by
    rw [phi, rfPoint_obj, P.vol_obj, mul_right_comm]
    exact h.rank A B w
  cover ha hab A := (h.wall.cover ha hab A).proj _
  wall_mono p hp := (h.wall.wallShort.mono p hp).proj _
  ray := hv.ray
  anti A := fun _ _ hle => P.spec_mono _ (h.mono A B w v g hle)
  length A d := by
    change _ = (P.obj (X.slot A B w)).vol * _
    rw [P.vol_obj]
    exact (P.len_dspec _ (X.Y A B w v g d)).trans (h.len_Y hv ..)
  respects p A C d := (h.respects p A C).at_point ..
  complement {A C} hC j s hs e :=
    disjoint_at hp (rfC_range_tf (.slot B w) _) (h.complement hC hv B w s hs j g A e)

private theorem shortProof [PacketPullGap] : X.Short m c where
  point_wall {P} hp p ha {A C} e B w v g d := by
    apply ofDual.injective
    change (((X.D.proj (phi E P B w)) p).run A C).comap (X.cut P B w v g C d) =
      X.cut P B w v g A d
    by_cases hv : m.Column v
    · exact (h.packetAt hp B w hv g).pull ha e d
    rw [h.cut_off P B w hv, h.cut_off P B w hv, Hom.comap_top]
  pencil := by
    intro κ _ M inc N hn a b hab v t e ht hv
    have hr := (m.ray_wall 0).mpr hv
    obtain ⟨ha, hb, hl⟩ := hn.cover.pencil hn.commutes hab ht (a := v.wall 0)
      (by rwa [Wall.sq_wall]) (h.wall.line hr) (fun _ => h.wall.cover hr)
    refine ⟨ha, hb, hl, ?_⟩
    intro P hp A C de B w u g d y
    apply ofDual.injective
    let F := phi E P B w
    change ((N.proj F a).run A C).comap (X.cut P B w u g C d) ⊓
      ((N.proj F b).run A C).comap (X.cut P B w u g C d) = X.cut P B w u g A d
    by_cases hu : m.Column u
    · exact (h.packetAt hp B w hu g).pencil (hn.commutes.proj F) (hn.cover.proj F) d
        (fun _ _ _ => (hn.respects _ _ _).at_point ..) hab e ht hv de
    rw [h.cut_off P B w hu, h.cut_off P B w hu, Hom.comap_top, Hom.comap_top, top_inf_eq]
  kerWall hm B w {v} hv g s := by
    subst m
    exact PktMode.kernel_wall (h.packetAt (S.A.genPoint_good _) B w hv g) s

end Base
end

public theorem shortening [PacketPullGap] : Shortening where
  wall h := h.wallShort
  short h := h.shortProof

end PacketSys
end OAI.NumberTheory.BSD
