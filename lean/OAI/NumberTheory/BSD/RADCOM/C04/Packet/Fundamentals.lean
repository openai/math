module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MapDefs
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Spec
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh

/-!
# Basic packet calculus on slots

Wall systems and packets evaluated on slots and on reductions of slots,
including compatibility between different axes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {s t : Finset ℕ} {v : QRow ℕ} {A : HMat ℕ}

namespace PacketRow

open WallDom

lemma mono (h : PacketRow s v) (hst : s ⊆ t) : PacketRow t v := by
  cases h with
  | axis hi => exact .axis (hst hi)
  | pair hi hj ne z => exact .pair (hst hi) (hst hj) ne z

lemma ray (h : PacketRow s v) : (rat s).Ray v := by
  cases h with
  | axis hi => exact ray_unitRow _ hi
  | pair hi hj ne z =>
    rcases z with rfl|rfl
    · simpa using ray_unitRow_add false hi hj
    · simpa [sub_eq_add_neg] using ray_unitRow_sub false hi hj ne

lemma step (h : PacketRow s v) (j : ℤ) {x : ℝ} (r : RatReal x) (n : 0 ≤ x) :
    (rat s).Step ⟨v,j,x⟩ :=
  ⟨h.ray,r,n⟩

lemma cols (h : PacketRow s v) : v.Cols s := h.ray.cols
lemma ne (h : PacketRow s v) : v ≠ 0 := h.ray.ne
lemma entries (h : PacketRow s v) : v.EntriesIn qRat := h.ray.entries

lemma ren {f : ℕ → ℕ} (h : PacketRow s v) (b : Set.BijOn f s t) :
    PacketRow t (v.renR f) := by
  cases h with
  | axis hi => rw [QMat.renR_unitRow]; exact .axis (b.mapsTo hi)
  | @pair i j hi hj ne z hz =>
    rw [QMat.renR_add, QMat.renR_unitRow, ← Int.cast_smul_eq_zsmul ℝ, QMat.renR_smul,
      QMat.renR_unitRow, Int.cast_smul_eq_zsmul]
    exact .pair (b.mapsTo hi) (b.mapsTo hj) (b.injOn.ne hi hj ne) hz

lemma span_pos (h : PacketRow s v) (pd : A.PosDefOn s) : 0 < A.span s v :=
  pd.span_pos h.cols h.ne

end PacketRow

namespace PacketRF
variable {W : Coh} {P : GoodSet} {E : Curve} {c : ℝ} {p : Nat.Primes} {d : ℝ}

lemma bundle_S [W.Here] [W.RRegular P] (q : PacketRF W P E) (A B w) :
    W.Bundle (q.S A B w) :=
  W.bundle_vertex (.slot B w) (q.X A)

section
variable [W.Zonal] [W.RRegular P] {q : PacketRF W P E}

namespace Core
variable (h : q.Core s c)
include h

lemma wall_slot (B w) :
    (q.toWallRep.map (W.gv P (.slot B w))).IsRat s (c * B.mass) := by
  rw [mul_comm]
  exact h.wall.map_scale _ fun X => (W.rk_gv _ X).trans (mul_comm ..)

lemma rk_gS (a : (WallDom.rat s).Valid A) (B w) :
    (q.gS A B w).rk = c * B.mass * (A.restr s).detP :=
  (h.wall_slot B w).rk a

lemma wall_localV (B w) (r : RP) (hd : 0 ≤ d) :
    (q.toWallRep.map (W.localV P (.slot B w) (W.place r) d)).IsDet
      (.rat s) W.charge.loc s (d * (c * B.mass)) where
  laws := h.wall.laws.map _ (WallDom.axes_closed ..)
  cover := h.wall.cover.map _
  isLocal _ _ := by
    rw [WallRep.map_X, W.ob_localV]
    exact Charge.loc_local.mpr ((W.place r).tor_red hd _).strict
  len {A} a := by
    rw [WallRep.map_X, W.ob_localV, mul_assoc, ← h.rk_gS a B w]
    change W.charge ((W.place r).red d (q.S A B w)).full = _
    have m := W.monoScaleOn_spec r hd (q.bundle_S A B w)
    simpa only [m.hi, W.charge.zero, Cut.len_bot, sub_zero] using! m.scale (Set.right_mem_Icc.mpr bot_le)

lemma host (a : (WallDom.rat s).Valid A) (hv : PacketRow s v) (B w g b) :
    W.Host (q.S A B w) (q.cut A B w v g b) :=
  ⟨q.bundle_S .., h.le a hv ..⟩

lemma spec_le (a : (WallDom.rat s).Valid A) (hv : PacketRow s v)
    (p : Nat.Primes) (hd : 0 ≤ d) (B w g b) :
    q.spec p d A B w v g b ≤ ((W.place p).red d (q.S A B w)).full :=
  ((W.extended _).dom (h.host a hv ..)).spec_le hd

lemma map_wall_spec {k : Wall ℤ} (a : (WallDom.rat s).Valid A)
    (step : (WallDom.rat s).Step k) (hv : PacketRow s v)
    (p : Nat.Primes) (hd : 0 ≤ d) (B w g b) :
    ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (q.d k A))).map
        (q.spec p d A B w v g b) ≤ q.spec p d (A + k.wt) B w v g b :=
  ((W.extended _).dom (h.host a hv ..)).map_spec hd
    ((W.extended _).dom (h.host ((WallDom.axes_closed ..).step a step) hv ..))
    ((W.vertex ..).arr_on (h.wall.laws.on a step))
    (h.map_wall a step hv ..)

lemma packet_axis (a : (WallDom.rat s).Valid A) (pd : A.PosDefOn s)
    (diag : A.Diagonal) {i} (hi : i ∈ s) :
    (q.rf A).IsRFPacket P (A.diagonal i) (q.axes A i) := by
  rw [← pd.span_unitRow (fun _ hij => diag hij) hi]
  exact h.packet a pd (.axis hi)

end Core

namespace Laws
variable (h : q.Laws s c)
include h

lemma axes (a : (WallDom.rat s).Valid A) (pd : A.PosDefOn s)
    (diag : A.Diagonal) :
    (q.rf A).IsRFPacketFam P s A.diagonal (q.axes A) :=
  ⟨fun hi => h.packet_axis a pd diag hi, h.fam a pd diag⟩

end Laws
end

lemma MarkedOn.map_spec [W.Coords] [W.RRegular P] {q : PacketRF W P E}
    {T : Tower} {m : MarkMap T (W.R P)} {G D}
    (M : q.MarkedOn s G D m) (h : q.Core s c)
    {H f} (a : (WallDom.rat s).Valid A) (e : G H) (av : (WallDom.rat s).Valid (A + H))
    (hf : f ∈ T.H H) (hv : PacketRow s v) (ha : D A v)
    (p : Nat.Primes) (hd : 0 ≤ d) (B w g b) :
    ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (m H A f))).map
      (q.spec p d A B w v g b) ≤ q.spec p d (A + H) B w v g b :=
  ((W.extended _).dom (h.host a hv ..)).map_spec hd
    ((W.extended _).dom (h.host av hv ..))
    ((W.vertex ..).arr_on (M.laws.on a e hf))
    (M.map_cut a e hf hv ha ..)

end PacketRF
variable {W : Coh} [W.Zonal] {P : GoodSet} {E : Curve} {p : Nat.Primes} {d : ℝ}

namespace Sheet.Table.IsRFPacketFam
variable {ι : Type*} {t : Set ι} {a : ι → ℝ} {σ : ι → W.RFPacket E}
    {F : W.C.RF} (h : F.IsRFPacketFam P t a σ)
    (hp : p ∈ P) (hd : 0 ≤ d) {B : Box} {w : ℝ} (bundle : W.Bundle (F.S B w))

include h hp hd bundle

lemma spec_fam :
    IsFanFam ⊥ ((W.place p).red d (F.S B w)).full t a
      (fun i => F.specPacket p d (σ i) B w) :=
  (W.monoScaleOn_spec p hd bundle).isFanFam (.ofLen bot_le)
    (((W.place p).tor_red hd _).strict.isStrictOn bot_le) (h.fam B w)
    (fun _ hi => (h.packet hi).spec_fan hp hd ..) (fun _ _ _ _ => rfl)

lemma spec_packetRect {I : Finset ι} (hi : ↑I ⊆ t) (g b) :
    (W.place p).spec d (F.S B w) (packetRect ⊥ (fun i => σ i B w) I g b) =
      packetRect ⊥ (fun i => F.specPacket p d (σ i) B w) I g b := by
  have m := W.monoScaleOn_spec p hd bundle
  simpa only [m.lo] using m.map_packetRect (.ofLen bot_le)
    (((W.place p).tor_red hd _).strict.isStrictOn bot_le) (h.fam B w)
    (fun _ hi => (h.packet hi).spec_fan hp hd ..) (fun _ _ _ _ => rfl)
    (h.fam B w).stable_lo hi g b

lemma spec_sup {i j} (hi : i ∈ t) (hj : j ∈ t) (ne : i ≠ j) (g b g' b') :
    (W.place p).spec d (F.S B w) (σ i B w g b ⊔ σ j B w g' b') =
      F.specPacket p d (σ i) B w g b ⊔ F.specPacket p d (σ j) B w g' b' :=
  (W.monoScaleOn_spec p hd bundle).sup_packet (.ofLen bot_le)
    (((W.place p).tor_red hd _).strict.isStrictOn bot_le)
    ((h.fam B w).fan hj) ((h.packet hj).spec_fan hp hd ..)
    (fun _ _ => rfl) ((h.fam B w).stable hj hi ne.symm g b) g' b'

end Sheet.Table.IsRFPacketFam

namespace PacketRF.Laws
variable [W.RRegular P] {q : PacketRF W P E} {c : ℝ} (h : q.Laws s c)
    (a : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (diag : A.Diagonal)
    (hp : p ∈ P) (hd : 0 ≤ d)
include h a pd diag hp hd

lemma spec_fam (B w) :
    IsFanFam ⊥ ((W.place p).red d (q.S A B w)).full s A.diagonal
      (fun i => q.spec p d A B w (QMat.unitRow i)) :=
  (h.axes a pd diag).spec_fam hp hd (q.bundle_S ..)

lemma spec_packetRect (B w) {I : Finset ℕ} (hi : I ⊆ s) (g b) :
    (W.place p).spec d (q.S A B w) (packetRect ⊥ (fun i => q.axes A i B w) I g b) =
      packetRect ⊥ (fun i => q.spec p d A B w (QMat.unitRow i)) I g b :=
  (h.axes a pd diag).spec_packetRect hp hd (q.bundle_S ..) hi g b

lemma pair_spec {i j} {z : ℤ} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (hz : z = 1 ∨ z = -1)
    (B w g g') {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    q.spec p d A B w (QMat.unitRow i + z • QMat.unitRow j) (g + z • g') (b + b') ≤
      q.spec p d A B w (QMat.unitRow i) g b ⊔ q.spec p d A B w (QMat.unitRow j) g' b' :=
  le_trans
    (((W.extended _).dom (h.host a (.pair hi hj ne hz) ..)).mono hd
      (((W.extended _).dom (h.host a (.axis hi) ..)).sup
        ((W.extended _).dom (h.host a (.axis hj) ..)))
      (h.pair a pd diag hi hj ne hz B w g g' hb hb'))
    ((h.axes a pd diag).spec_sup hp hd (q.bundle_S ..) hi hj ne g b g' b').le

end PacketRF.Laws
end OAI.NumberTheory.BSD.RADCOM
