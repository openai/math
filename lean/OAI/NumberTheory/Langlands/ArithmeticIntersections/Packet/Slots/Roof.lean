module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Rise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.RiseAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh

/-!
# Invariant transport beyond amplified packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable [Zoom]
variable {P Q R T : Chart G ι} {F F' : MP G ι}

/-- An interval with slot flags, in magnification. -/
structure Roof (A : Slots G ι S) where
  obj : Ivl (zoom S 1)
  flag : MP G ι → Cut (zoom S 1)
  has (X) : obj.Has (flag X)

/-- Amplified roof. -/
def house (A : Slots G ι S) (P R : Chart G ι) (F : MP G ι) : A.Roof where
  obj := (A.obj P).amp (A.zTab 1 R F)
  flag X := (A.obj P).ampSub (A.zTab 1 R F) (A.slot P X)
  has _ := ⟨le_sup_right, sup_le
    (Cut.tensor_mono (Cut.map_mono _ (A.slot_le ..)) le_rfl) (Ivl.le _)⟩

lemma Port.hasPayload (p : A.Port P R F) {x} (hx : (A.obj P).Has x) :
    p.side.up.Has (p.side.payload x) :=
  ⟨le_sup_right, sup_le
    (Cut.tensor_mono (Cut.map_mono _ hx.2) le_rfl) (Ivl.le _)⟩

namespace Roof

open Langlands

/-- A roof isomorphism identifying small single slots in E. -/
structure BridgeOn (M N : A.Roof) (E : Set ι) (a : Cut (zoom S 1)) : Prop where
  iso : a.Iso M.obj N.obj
  small : ∃ δ : ℝ, 0 < δ ∧ ∀ X : MP G ι, X.mass < δ →
    (∃ i ∈ E, ∃ f, Finsupp.single i f = X) → a.image (M.flag X) = N.flag X

abbrev Bridge (M N : A.Roof) := M.BridgeOn N Set.univ

variable {M N L : A.Roof} {E : Set ι} {a b : Cut (zoom S 1)}

lemma ident (M : A.Roof) : M.Bridge M M.obj.ident :=
  ⟨M.obj.iso_ident,1,zero_lt_one,fun X _ _ => (M.has X).image_ident⟩

lemma BridgeOn.seq (ha : M.BridgeOn N E a) (hb : N.BridgeOn L E b) :
    M.BridgeOn L E (a ≫ₖ b) := by
  obtain ⟨_,da,fa⟩ := ha.small
  obtain ⟨_,db,fb⟩ := hb.small
  exact ⟨ha.iso.seq hb.iso,_,lt_min da db,fun X d e =>
    by rw [Cut.image_seq, fa X (lt_min_iff.mp d).1 e, fb X (lt_min_iff.mp d).2 e]⟩

lemma BridgeOn.rev (ha : M.BridgeOn N E a) : N.BridgeOn M E a.rev := by
  obtain ⟨_,da,fa⟩ := ha.small
  exact ⟨ha.iso.rev,_,da,fun X d e => by rw [← fa X d e,ha.iso.rev_image_image (M.has X)]⟩

lemma BridgeOn.weaken (ha : M.Bridge N a) (E : Set ι) : M.BridgeOn N E a := by
  obtain ⟨_,da,fa⟩ := ha.small
  exact ⟨ha.iso,_,da,fun X d ⟨i,_,w⟩ => fa X d ⟨i,trivial,w⟩⟩

/-- The roof models width d: there's a bridge from an amplified packet. -/
def Models (M : A.Roof) (d : ℝ) : Prop :=
  ∃ P R F, A.Port P R F ∧ P.width = d ∧ ∃ a, (A.house P R F).Bridge M a

def IsRidge (M : A.Roof) (d : ℝ) (W : Chart G ι → Cut S) (y : Cut (zoom S 1)) : Prop :=
  ∃ P R F, ∃ p : A.Port P R F, P.width = d ∧ ∃ a,
    (A.house P R F).Bridge M a ∧ a.image (p.side.payload (W P)) = y

/-- Transport of an invariant to a width model roof. -/
def ridge (M : A.Roof) (d : ℝ) (W : Chart G ι → Cut S) : Cut (zoom S 1) :=
  Classical.epsilon (M.IsRidge d W)

variable {d : ℝ} {W : Chart G ι → Cut S}

lemma Models.map (m : M.Models d) (ha : M.Bridge N a) : N.Models d := by
  obtain ⟨_,_,_,p,hp,_,hb⟩ := m
  exact ⟨_,_,_,p,hp,_,hb.seq ha⟩

lemma Models.isRidge (m : M.Models d) : M.IsRidge d W (M.ridge d W) := by
  obtain ⟨_,_,_,p,hp,_,ha⟩ := m
  exact Classical.epsilon_spec ⟨_,_,_,_,p,hp,_,ha,rfl⟩

lemma Models.has (m : M.Models d) (W) : M.obj.Has (M.ridge d W) := by
  obtain ⟨_,_,_,p,hp,_,ha,e⟩ := m.isRidge (W:=W)
  rw [← e]
  exact ha.iso.rel.has_image _

lemma house_models (p : A.Port P R F) (hp : P.width = d) : (A.house P R F).Models d :=
  ⟨_,_,_,p,hp,_,ident _⟩

variable [Replay S 1] (w : A.Invariant d W)
include w

lemma BridgeOn.transport (p : A.Port P R F) (q : A.Port Q T F')
    (hp : P.width = d) (hq : Q.width = d) (he : E.Infinite)
    (ha : (A.house P R F).BridgeOn (A.house Q T F') E a) :
    a.image (p.side.payload (W P)) = q.side.payload (W Q) := by
  obtain ⟨_,δ,f⟩ := ha.small
  obtain ⟨_,⟨b,hb,hh⟩,hx,hy⟩ :=
    ((p.ev_horizontal_aux q p.sat.play ha.iso.hom he δ (fun X d e => (f X d e).le)).and
      ((p.ev_sub _ (w.has hp) (w.apart hp (Chart.apart_iff.mpr p.ne.symm)).symm).and
       (q.ev_sub _ (w.has hq) (w.apart hq (Chart.apart_iff.mpr q.ne.symm)).symm))).exists
  exact ((hb.image hx).eq_iff hy).mpr <|
    w.image hp hq (p.mds.hiso_of_iso hh (hb.iso ha.iso))

lemma BridgeOn.ridge_of (ha : M.BridgeOn N E a) (he : E.Infinite)
    {x y} (mx : M.IsRidge d W x) (ny : N.IsRidge d W y) : a.image x = y := by
  obtain ⟨_,_,_,p,hp,_,hu,rfl⟩ := mx
  obtain ⟨_,_,_,q,hq,_,hv,rfl⟩ := ny
  rw [← BridgeOn.transport w p q hp hq he (((hu.weaken E).seq ha).seq (hv.weaken E).rev),
      Cut.image_seq, Cut.image_seq, hv.iso.image_rev_image (ha.iso.rel.has_image _)]

lemma BridgeOn.image_ridge (ha : M.BridgeOn N E a) (he : E.Infinite)
    (m : M.Models d) (n : N.Models d) : a.image (M.ridge d W) = N.ridge d W :=
  ha.ridge_of w he m.isRidge n.isRidge

variable [Infinite ι]

lemma ridge_eq (p : A.Port P R F) (hp : P.width = d)
    (ha : (A.house P R F).Bridge N a) :
    N.ridge d W = a.image (p.side.payload (W P)) := by
  have ix : (A.house P R F).IsRidge d W (p.side.payload (W P)) :=
    ⟨_,_,_,p,hp,_,ident _,(p.hasPayload (w.has hp)).image_ident⟩
  exact (ha.ridge_of w Set.infinite_univ ix ((house_models p hp).map ha).isRidge).symm

lemma house_ridge (p : A.Port P R F) (hp : P.width = d) :
    (A.house P R F).ridge d W = p.side.payload (W P) :=
  (ridge_eq w p hp (ident _)).trans (p.hasPayload (w.has hp)).image_ident

lemma ridge_le (m : M.Models d) {V} (v : A.Invariant d V)
    (le : ∀ P : Chart G ι, P.width = d → W P ≤ V P) :
    M.ridge d W ≤ M.ridge d V := by
  obtain ⟨_,_,_,p,hp,_,ha⟩ := m
  rw [ridge_eq w p hp ha,ridge_eq v p hp ha]
  obtain ⟨_,hx,hy⟩ :=
    ((p.ev_sub p.sat.play (w.has hp) (w.apart hp (Chart.apart_iff.mpr p.ne.symm)).symm).and
     (p.ev_sub _ (v.has hp) (v.apart hp (Chart.apart_iff.mpr p.ne.symm)).symm)).exists
  exact Cut.image_mono_right ((hx.le_iff hy).mpr (le _ hp))

end Roof

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry]

/-- A seam as width model. -/
def peak (A : Slots G ι S) (P Q : Chart G ι) : A.Roof where
  obj := A.delta 1 P Q
  flag := A.deltaSlot 1 P Q
  has := A.has_deltaSlot 1 P Q

/-- Seam invariant. -/
abbrev over (A : Slots G ι S) (W : Chart G ι → Cut S) (P Q : Chart G ι) : Cut (zoom S 1) :=
  (A.peak P Q).ridge (P.width + Q.width) W

variable [Infinite ι]

namespace Berth

variable (p : A.Berth P R F)
include p

lemma stitchBridge :
    (A.house P R F).Bridge (A.peak (P.cut F) R) (A.stitch P R F) :=
  ⟨p.stitchLaws.iso,_,p.cut_pos,fun _ d _ => p.stitchLaws.slot d⟩

lemma over [Replay S 1] {W} (w : A.Invariant P.width W) :
    A.over W (P.cut F) R =
    (A.stitch P R F).image ((A.obj P).ampSub (A.zTab 1 R F) (W P)) := by
  rw [Slots.over,Chart.width_cut,p.eqn,sub_add_cancel]
  exact Roof.ridge_eq w p.toPort rfl p.stitchBridge

end Berth

namespace Port

variable (p : A.Port P Q F) (q : A.Port Q P F)
include p q

omit [Infinite ι] in
lemma thetaBridge :
    (A.house P Q F).Bridge (A.house Q P F) (A.theta P Q F) :=
  ⟨(p.thetaLaws q).iso,1,zero_lt_one,fun X _ _ => (p.thetaLaws q).slot X⟩

lemma theta_ridge [Replay S 1] {d W} (w : A.Invariant d W) (hp : P.width = d) :
    (A.theta P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (W P)) =
      (A.obj Q).ampSub (A.zTab 1 P F) (W Q) :=
  (p.thetaBridge q).transport w p q hp (by rw [← p.eqn,q.eqn,hp]) Set.infinite_univ

end Port

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
