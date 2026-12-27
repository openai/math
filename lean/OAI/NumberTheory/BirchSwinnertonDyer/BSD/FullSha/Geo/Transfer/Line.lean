module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Transfer.Lock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Localize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

set_option maxHeartbeats 50000
namespace Transfer
attribute [-simp] End.one_def End.mul_def

open SimpleScore
open scoped RHom

variable {X M : A.C} {m : Mask V N α b}

variable {d : Grain} {O : Type} {p : Packet d b O} {r : Probe b M}

/-!
# Transfers for one packet

Our static transfer per packet follows the packet motion from the
current option back to base, in the site-controlled frame.
-/

abbrev Motion (X M : A.C) := RIso (X ⊗ M) (X ⊗ M)

/-- Static motions don't get in the way of moving the probe. -/
structure Fixed (r : Probe b M) (T : Motion X M) : Prop where
  blocks (i) : Commute ((r.blocks.rat.p i).left X) T.hom
  swap : Commute ((RIso.map r.swap).hom.left X) T.hom
  trans (q) : Commute ((r.H q).hom.left X) T.hom

variable {T T' P P' : Motion X M} {q : Request b}

omit [AddCommGroup Y] in
lemma Fixed.mul (h : Fixed r T) (h' : Fixed r T') : Fixed r (T*T') where
  blocks i := (h.blocks i).mul_right (h'.blocks i)
  swap := h.swap.mul_right h'.swap
  trans q := (h.trans q).mul_right (h'.trans q)

omit [AddCommGroup Y] in
lemma Fixed.one : Fixed r (1 : Motion X M) where
  blocks _ := Commute.one_right _
  swap := Commute.one_right _
  trans _ := Commute.one_right _

abbrev Hull.beat (h : Hull m X) (M : A.C) := h.signal.cylL M

abbrev Hull.span (h : Hull m X) (r : Probe b M) := h.signal ⊠ₐ r.off

structure Sail (h : Hull m X) (r : Probe b M) (q : Request b)
    (T T' P P' : Motion X M) (δ : ℝ) : Prop where
  left : (T ▶ᵣ h.span r).d₁ (P ▶ᵣ h.span r) ≤ δ
  right : (T' ▶ᵣ h.span r).d₁ (P' ▶ᵣ h.span r) ≤ δ
  west : P.Valid (q.shift A).zone
  east : P'.Valid (q.shift A).zone
  lock (D : ℝ) (pos : 0 < D) (le : D ≤ 2 * q.κ) :
    Lock (q.shift A D) (r.first.left X) ((r.H q).hom.left X) P P'

section
omit [AddCommGroup Y]

lemma first_valid (r : Probe b M) (z : Meter A) : r.first.Valid z := by
  rw [Probe.first, Blocks.rat_sel]
  exact .map ..

lemma first_idem (r : Probe b M) : r.first * r.first = r.first :=
  r.blocks.rat.sel_mul_self _

lemma Fixed.first (h : Fixed r T) : Commute T.hom (r.first.left X) := by
  rw [Probe.first]
  classical
  rw [Blocks.sel_def, RHom.left_sum]
  exact Commute.sum_right _ _ _ fun i _ => (h.blocks i).symm

end

namespace Sail

variable [Bundle X] [Bundle M]
variable {h : Hull m X}


lemma steady (fx : Fixed r T) (v : T.Valid (q.shift A).zone) :
    Sail h r q T T T T 0 where
  left := by rw [d₁_self]
  right := by rw [d₁_self]
  west := v
  east := v
  lock D _ _ :=
    Lock.steady (by rw [← RHom.left_mul, first_idem]) ((first_valid r _).left X)
      (((r.valid q).zone D).hom.left X) (v.zone D) fx.first (fx.trans q).symm

lemma mul {U U' Q Q' : Motion X M} {δ ε}
    (a : Sail h r q T T' P P' δ) (b : Sail h r q U U' Q Q' ε)
    (htu : Commute T U) (hpu : Commute P U)
    (htu' : Commute T' U') (hpu' : Commute P' U') :
    Sail h r q (T*U) (T'*U') (P*Q) (P'*Q') (δ+ε) where
  left := (gap_mul _ _ _ _ _ htu hpu).trans (add_le_add a.left b.left)
  right := (gap_mul _ _ _ _ _ htu' hpu').trans (add_le_add a.right b.right)
  west := a.west.mul b.west
  east := a.east.mul b.east
  lock D p l := Lock.mul ((first_valid r _).left X) (a.lock D p l) (b.lock D p l)

end Sail

structure Line (α : Type) (p : Packet d b O) (r : Probe b M) where
  rig : Rig p r
  lift : rig.Lifted
  coef : α → Fin s.r

namespace Line

variable (n : Line α p r)

def label (e : Y) : α → Y :=
  fun m => (n.coef m).val • e

abbrev siteLabel := fun i => n.label (p.label i)

variable (h : Hull m X)

abbrev load := h.ship n.rig.sites n.siteLabel

def back (G : RIso M M) := n.rig.V p.base * G⁻¹

/-- The controlled static transfer. -/
def move (z : O) := n.load h (n.back (n.rig.V z))

lemma send (z) :
    (h.chart.right M).conjIso (n.move h z) = n.move (plain m) z :=
  h.send_ship ..

lemma safe {D : A.C} (c : Cut (D ⊗ X))
    (stable : ∀ f, (RHom.left D (RHom.map (h.gate f).hom)).push c = c)
    (z) : Safe c (n.move h z) :=
  h.safe_ship _ _ _ stable _

private lemma commute_back {G : RIso M M} {f : RHom M M}
    (hb : Commute f (n.rig.V p.base).hom) (hg : Commute f G.hom) :
    Commute f (n.back G).hom :=
  hb.mul_right (RIso.commute_inv_of_commute_hom hg)

lemma commute_radio (z f) : Commute (n.move h z) (h.radio M f) :=
  (h.ship_commute_radio ..).symm

lemma fixed (z) : Fixed r (n.move h z) where
  blocks i :=
    h.ship_commute_left _ _ (fun j => (n.lift.still_sites j).blocks i)
      (n.commute_back ((n.lift.still _).blocks i) ((n.lift.still _).blocks i))
  swap :=
    h.ship_commute_left _ _ (fun j => (n.lift.still_sites j).swap)
      (n.commute_back (n.lift.still _).swap (n.lift.still _).swap)
  trans q :=
    h.ship_commute_left _ _ (fun j => (n.lift.still_sites j).trans q)
      (n.commute_back ((n.lift.still _).trans q) ((n.lift.still _).trans q))

/-- Motions that can occur along a path for this line. -/
def Used (T : Motion X M) : Prop :=
  ∃ G : RIso M M, (n.rig.Active G ∨ ∃ z, G = n.rig.V z) ∧
    T = n.load h (n.back G)

lemma used (z) : n.Used h (n.move h z) := ⟨_, .inr ⟨_, rfl⟩, rfl⟩

private lemma aside_back {f : RHom M M} (a : n.rig.Aside f) (z) :
    Commute (n.back (n.rig.V z)).hom f :=
  (n.commute_back (a.static _).symm (a.static z).symm).symm

lemma commute_used {d' : Grain} {O' : Type} {p' : Packet d' b O'}
    (n' : Line α p' r) (cross : n'.rig.Across n.rig)
    (used : n.Used h T) (z) :
    Commute T (n'.move h z) := by
  obtain ⟨G, hG, rfl⟩ := used
  have asg : n'.rig.Aside G.hom := by
    rcases hG with hg | ⟨g,rfl⟩
    · exact cross.path hg
    · exact cross.static g
  exact h.ship_commute_ship _ _ _ _
    (fun i j => ((cross.sites i).sites j).symm)
    (fun i => (n'.aside_back (cross.sites i) z).symm)
    (fun j => (n.commute_back ((cross.static _).sites j) (asg.sites j)).symm)
    (n.commute_back (n'.aside_back (cross.static _) z) (n'.aside_back asg z)).symm

variable [Bundle X] [Bundle M]

lemma valid (z) (v) (hv : v ∈ b.test) :
    (n.move h z).Valid (A.shiftAt K (.finite v)).zone :=
  h.valid_ship _ _ ((n.lift.valid _ v hv).mul (n.lift.valid z v hv).symm)

lemma pole (z) (hx : mass X = 1) :
    (n.move h z).hom.pole ⊤ ≤ 2 * d.fee s := by
  rw [move, load, Hull.pole_ship, hx, one_mul, back, RIso.mul_hom, two_mul]
  refine (RHom.pole_mul_le ..).trans (add_le_add (n.lift.pole _) ?_)
  exact (RIso.pole_inv (n.rig.V z)).trans_le (n.lift.pole z)

omit [Bundle X] [Bundle M] in
/-- Transfer a localization bound to the working hull. -/
private lemma tracks {F : SimpleScore (Cut (X ⊗ M))} {R : RIso M M} {e}
    (ht : m.Tracks d p.label n.rig.sites R e n.coef (h.chart.right M ▶ᵣ F)) :
    (n.load h R ▶ᵣ F).d₁ (h.radio M (n.label e) ▶ᵣ F) ≤ s.P ^ (-2 * d.x k) := by
  rw [← RIso.d₁_act (h.chart.right M), ← RIso.conjIso_act, ← RIso.conjIso_act,
    load, h.send_ship, h.send_radio]
  exact ht

section

variable [Bundle (V ⊗ N)] [TensorSlope A]

omit [Bundle X] in
lemma endpt (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    {z e} (hz : p.Endpt z e) :
    (n.move h z ▶ᵣ h.beat M).d₁
      (h.radio M (-n.label e) ▶ᵣ h.beat M) ≤ s.P ^ (-2 * d.x k) := by
  rw [← gap_inv _ _ _ (n.commute_radio ..), h.radio_neg, inv_inv, move, ← map_inv]
  apply n.tracks
  rw [back, mul_inv_rev, inv_inv, Hull.beat, Hull.signal,
    RIso.right, RIso.act_tensor_cylL, RIso.act_act_symm]
  apply m.loc_static hx hm (n.lift.endpt hz)
  · exact fun i j => ((n.lift.still_sites i).blocks j).symm
  · intro i
    exact (((n.lift.still z).blocks i).mul_right
      (RIso.commute_inv_of_commute_hom ((n.lift.still _).blocks i))).symm

omit [Bundle X] in
private lemma gap (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    {z G} (hg : n.rig.Thread q z G) :
    (n.move h z ▶ᵣ h.span r).d₁
      (n.load h (n.back G) ▶ᵣ h.span r) ≤ s.P ^ (-2 * d.x k) := by
  obtain ⟨R, Z, hc, hb, hq, he⟩ := hg.cert
  have t := m.loc_scale hx hm hc Z (fun i => (hb i).symm) (fun i => (hq i).symm) n.coef
  have chart : h.chart.right M ▶ᵣ h.span r = m.W.cylR V ⊠ₐ r.off := by
    rw [Hull.span, RIso.act_right, Hull.signal, RIso.act_act_symm]
  rw [← chart] at t
  have u := n.tracks h t
  have e : (n.back G)⁻¹ * n.back (n.rig.V z) = Z.conjIso R := by
    rw [back, back, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, he]
    rfl
  rw [show n.label 0 = 0 by funext; exact smul_zero _, h.radio_zero, RIso.act_one] at u
  rw [← RIso.d₁_act (n.load h (n.back G))⁻¹, RIso.act_inv_act, ← RIso.act_mul,
    move, ← map_inv, ← map_mul, e]
  exact u

/-- Static transfers at two ends of a packet walk admit close proxies
intertwined by translation. The proxies are built from the path motions. -/
lemma walk (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    {z z'} (hw : p.Walk q z z') :
    ∃ P P', n.Used h P ∧ n.Used h P' ∧
    Sail h r q (n.move h z) (n.move h z') P P' (s.P ^ (-2 * d.x k)) := by
  obtain ⟨G, G', hg, hg', knot⟩ := n.lift.walk hw
  have v : (n.rig.V p.base).Valid (q.shift A).zone := n.lift.valid _ q.v q.test
  refine ⟨_, _, ⟨G, .inl hg.active, rfl⟩, ⟨G', .inl hg'.active, rfl⟩,
    n.gap h hx hm hg, n.gap h hx hm hg',
    h.valid_ship _ _ (v.mul hg.valid.symm), h.valid_ship _ _ (v.mul hg'.valid.symm),
    fun D pos le => ?_⟩
  have vp := first_valid r (q.shift A D).zone
  have vh := ((r.valid q).zone D).hom
  have vg := hg.valid.zone D
  have vg' := hg'.valid.zone D
  have fc {f} (hf : r.Still f) : Commute f r.first :=
    r.blocks.rat.commute_sel (fun i => (hf.blocks i).symm) _
  apply h.ship_lock _ _ (first_idem r) vp vh
      (fun i => (fc (n.lift.still_sites i)).symm)
      (fun i => (n.lift.still_sites i).trans q)
  have s0 := n.lift.still p.base
  exact Lock.mul vp
    (Lock.steady (first_idem r) vp vh (v.zone D) (fc s0) (s0.trans q).symm)
    ⟨vg.symm, vg'.symm, hg'.triangular, (vp.mul vh).mul vg.inv,
      (vp.mul vg'.inv).mul vh, congrArg End.coeHom (knot D pos le)⟩

end

end Line
end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
