module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Route
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Markers
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.C07.A.RectBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Raw
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Helpers

/-!
# Raw marker looms in a trial
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section

variable {n d : ℕ} {p : Fin d → Post n} (hp : Spread p)
    {a c : ℚ} {Λ : Type*}

include hp

private lemma law_change {L : Type*} [Lattice L] [InfSet L] [SupSet L]
    {net : Net Λ L} {B : Box} {rk : L → ℝ} {M : ℝ} {m : Pairing Λ}
    (h : net.Law B (.diag (Y d) (zs p) (vw d a) (hw p c)) rk M m) :
    net.Law B (shape p a c) rk M m := by
  have wd (k) (hk : k ∈ (shape p a c).axes) :
      (shape p a c).width k = (Shape.diag (Y d) (zs p) (vw d a) (hw p c)).width k := by
    cases k with
    | inl i => exact (vw_diag _ (Shape.inl_axes.mp hk)).symm
    | inr i => exact (hw_diag hp _ (Shape.inr_axes.mp hk)).symm
  refine
    { pairing := h.pairing
      bij := h.bij
      isRank := h.isRank
      mass := h.mass
      grid := h.grid
      fans := ⟨h.fans.le, ?_, ?_⟩
      stable := fun _ hb => ⟨(h.stable hb).mem, ?_⟩
      single := ?_ }
  · exact fun hi => (wd _ hi).symm ▸ h.fans.fan hi
  · intro i j hi hj ne g t
    rw [wd _ hi]
    exact h.fans.stable hi hj ne g t
  · intro i hi
    rw [wd _ hi]
    exact (h.stable ‹_›).stable hi
  · intro i hi
    change (net.frame m i).Law B rk M a c
    rw [← vw_diag a (h.pairing.left hi), ← hw_diag hp c (h.pairing.right i hi)]
    exact h.single hi

end

section
variable {n d : ℕ} {D : Coh} [D.Here] {Λ : Type*} [Add Λ]

/-- Typed loom with paired Net laws. -/
structure Tight (Ps : GoodSet) (p : Fin d → Post n) (a c : ℚ) (l : Loom D Λ) : Prop where
  rf : l.R.IsRF Ps
  bun : D.Bundle l.Z
  y {i} : i ∈ Y d → ∀ B u g h, l.packY i B u g h ≤ (D.η.ob (l.R.S B u)).full
  z {i} : i ∈ zs p → ∀ g h, l.packZ i g h ≤ (D.η.ob l.Z).full
  law (τ) : l.Law Ps (shape p a c) (offset p τ)

lemma Tight.box {Ps p a c} {l : Loom D Λ}
    (h : Tight (d := d) (n := n) Ps p a c l) (B u C) :
    boxCut l.R B u C ≤ (D.η.ob (l.R.S B u)).full :=
  (D.η.arr_on (h.rf.valid.res B C u)).src ▸ (D.η.arr _).ker_le_full

end

namespace Route

variable [EvalTheory] (r : Route)

lemma spread : Spread r.p := r.posts.spread

/-- Reference factor. -/
abbrev H := (refs r.M r.p).obj 0

abbrev hz := r.M.pen (frames r.p)
abbrev ray := rays r.p r.t r.A

abbrev hzPkt (Q) := r.M.hpacket (frames r.p) Q

abbrev hor (c) := r.D.horiz r.T.E (hw r.p c)

abbrev horPkt (c) := r.D.hdy r.T.E .E (hw r.p c)

/-- Raw diagonal loom using the bank model. -/
abbrev src (a c) := raw r.p r.q a c

/-- Its parent, before renewal spectator. -/
abbrev parent (a c) := raw r.p r.s.q a c

lemma neutral : r.D.Neutral r.H := r.stock.cal.neutral rfl

lemma rank : r.D.r r.H = 1 := r.stock.cal.rank rfl (refs_zero r.M r.p)

lemma ray_ok : (frames r.p).OK r.ray := r.spread.ok r.t r.Ap

lemma ref_ok : (refFrame r.p).OK 0 := (refFrame_ok r.p).mpr .zero

variable {a c : ℚ}

lemma z_ok (hc : 0 < c) : (zFrame r.p).OK (hw r.p c) :=
  zWidth_ok r.spread fun _ => hc

lemma hw_ok (hc : 0 < c) : (frames r.p).OK (hw r.p c) := by
  simpa only [split_frames, add_zero] using (r.z_ok hc).add r.ref_ok (apart_frames r.p)

lemma hz_obj (hc : 0 < c) : r.hz.obj (hw r.p c) = r.hor c * r.H := by
  have t := r.M.obj_add (apart_frames r.p) (r.z_ok hc) r.ref_ok
  rw [add_zero, split_frames, literal] at t
  exact t

lemma hor_bundle (hc : 0 < c) : r.D.Bundle (r.hor c) := by
  rw [hor, ← literal r.M]
  exact r.M.bundle (r.z_ok hc)

variable [MarkerAPI]

lemma hz_pkt [PacketAPI] (hc : 0 < c) {k} (hk : k ∈ zs r.p) (g x) :
    r.hzPkt (hw r.p c) k g x = r.horPkt c k g x * (r.D.η.ob r.H).full := by
  have t := r.M.packets.packet_add_left (P := g) (r := x) (apart_frames r.p) (r.z_ok hc)
    r.ref_ok ((z_valid r.p).row_unitRow hk)
  rw [add_zero, split_frames] at t
  rw [horPkt, ← literal_packet r.spread r.M hc hk]
  exact t

lemma hor_pkt (hc : 0 < c) {k} (hk : k ∈ zs r.p) (g x) :
    r.horPkt c k g x ≤ (r.D.η.ob (r.hor c)).full := by
  rw [horPkt, ← literal_packet r.spread r.M hc hk, hor, ← literal r.M]
  exact r.M.packet_le ..

variable [LoomTheory]

private lemma tight (ha : 0 < a) (hc : 0 < c) {q : PacketRF r.D r.Ps r.T.E}
    (hq : q.Full (Y r.d) 1 r.K) :
    Tight r.Ps r.p a c (raw r.p q a c) where
  rf := r.D.isRF _
  bun := r.hor_bundle hc
  y hi := hq.le (vw_dp ha).wallPD.valid (.axis hi)
  z hi := r.hor_pkt hc hi
  law τ := by
    have h := LoomTheory.law r.T.E .E hq (fun _ => r.stock.good)
      (frames_valid r.p).color_mark (vw_dp ha) (hw_dp r.spread hc)
      (offset_valid r.spread τ) (fun _ _ => SignedTag.plus _)
    exact ⟨fun _ _ => law_change r.spread (h.generic ..),
      fun _ _ {_ _} hp hd => law_change r.spread (h.loc _ _ hp hd)⟩

lemma src_tight (ha : 0 < a) (hc : 0 < c) : Tight r.Ps r.p a c (r.src a c) :=
  r.tight ha hc r.model.full

lemma parent_tight (ha : 0 < a) (hc : 0 < c) : Tight r.Ps r.p a c (r.parent a c) :=
  r.tight ha hc r.stock.finalStage.full

end Route

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
