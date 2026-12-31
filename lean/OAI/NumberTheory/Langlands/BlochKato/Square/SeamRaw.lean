module

public import OAI.NumberTheory.Langlands.PostBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix

/-!
# Raw binary delta
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open _root_.Filter

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable (A : Slots G ι S) (P Q : Post G ι)

abbrev snip (F : Packets G ι) (j : ZIdx) : Packets G ι :=
  fun i => trim (F i) j

theorem framedI_tab (F) : FramedI (tab A P F) :=
  Framed.const (P.box A).hi

theorem bare_tab (F j) : (tab A P F j).Bare := Post.bare_box ..

theorem tab_eq (F j) :
    tab A P F j = A.tab P.h (F false) j ⊗ᵥ A.tab P.v (F true) j := rfl

section
variable {A} (h : A.Seams)
include h

theorem smul_tab (g : Sym) (F j) : g • tab A P F j = tab A (g • P) F j :=
  (P.cut (snip F j)).smul_box h g

theorem supports_tab (F j) : Supports P.wires (tab A P F j) :=
  (P.cut (snip F j)).supports_box h

variable {P} {F : Packets G ι}

theorem ev_rk_tab (hp : P.Pos) (hf : weight F = P.w) :
    ∀ᶠ j in thinU.f, (tab A P F j).rk = zMass j ^ 2 := by
  have t (i) : ∀ᶠ j in thinU.f, (P.cut (snip F j)).w i = zMass j :=
    Slots.ev_width_trim (Q := P.get i) (hp i) (congrFun hf i)
  filter_upwards [t false,t true] with j jh jv
  rw [show tab A P F j = (P.cut (snip F j)).box A from rfl,
    Post.rk_box _ h, vol,jh,jv,max_eq_left (zMass_pos j).le,sq]

end

section
variable [Zoom]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem zRep_zBox : (zBox A P).ZRep (fun _ => P.box A) := .std ..

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem bare_zBox : (zBox A P).Bare := (P.bare_box A).map _

theorem zRep_zTab (F) : (zTab A P F).ZRep (tab A P F) :=
  (framedI_tab A P F).zRep 2

theorem hi_zTab (F) : (zTab A P F).hi = (zBox A P).hi :=
  (zRep_zTab ..).hi.uniq (zRep_zBox ..).hi

theorem bare_zTab (F) : (zTab A P F).Bare := by
  rw [Ivl.Bare, hi_zTab]; exact bare_zBox ..

variable {A} (h : A.Seams)
include h

theorem smul_zTab (g : Sym) (F) : g • zTab A P F = zTab A (g • P) F :=
  ((zRep_zTab ..).smul g).eq (zRep_zTab ..) (.of_forall fun _ => smul_tab _ h ..)

theorem supports_zTab (F) : Supports P.wires (zTab A P F) :=
  (zRep_zTab ..).supports (.of_forall (supports_tab _ h F))

theorem lo_le_lo_zTab (F) : (zBox A P).lo ≤ (zTab A P F).lo :=
  (zRep_zBox ..).lo.le (zRep_zTab ..).lo (.of_forall fun _ => (P.has_kernel h _).1)

theorem rk_zTab {F} (hp : P.Pos) (hf : weight F = P.w) :
    (zTab A P F).rk = ZRank.lead 2 1 := by
  rw [(zRep_zTab ..).rk, ZRank.cls_congr (ev_rk_tab h hp hf)]
  simpa using ZRank.cls_lead 1

end

section
variable {A P Q} (h : A.Seams)
include h

theorem apart_box_objs (d : Apart P Q) (i j) :
    Apart (A.obj (P.get i)) (A.obj (Q.get j)) :=
  h.mobile.apart_obj (h.mobile.apart_obj ((d.getP j).symm.getP i)).symm

theorem box_exchange (d : Apart P Q) :
    P.box A ⊗ᵥ Q.box A = A.box P.h Q.h ⊗ᵥ A.box P.v Q.v :=
  Ivl.tensor_exchange (A.bare_obj _) (A.bare_obj _) (A.bare_obj _)
    (P.apart_objs h true) (apart_box_objs h d false false) (apart_box_objs h d false true)
    (apart_box_objs h d true false) (apart_box_objs h d true true) (Q.apart_objs h true)

end

variable [T2Space G] [SecondCountableTopology G]
variable [ZoomGeometry]

theorem band_comm (j) : band A P Q j = band A Q P j := by
  unfold band
  rw [← A.tri_dual, ← A.tri_dual Q.v P.v, Lens.symm, A.box_comm P.h Q.h,A.box_comm P.v Q.v]

def bandObj (j : ZIdx) : Ivl S :=
  (P.box A ⊗ᵥ Q.box A).sub (band A P Q j)

section
variable {A} (h : A.Seams)
include h

theorem smul_band (g : Sym) (j) : g • band A P Q j = band A (g • P) (g • Q) j := by
  rw [band,Cut.smul_rect,h.mobile.smul_tri,h.mobile.smul_tri,h.mobile.smul_box,h.mobile.smul_box]
  rfl

theorem smul_bandObj (g : Sym) (j) : g • bandObj A P Q j = bandObj A (g • P) (g • Q) j := by
  unfold bandObj
  rw [Ivl.smul_sub,Ivl.smul_tensor,P.smul_box h,Q.smul_box h,smul_band _ _ h]

variable {P Q} (d : Apart P Q)
include d

theorem has_band (j) : (P.box A ⊗ᵥ Q.box A).Has (band A P Q j) := by
  rw [box_exchange h d]
  exact (A.has_tri ..).rect (A.has_tri ..)

theorem hi_bandObj (j) : (bandObj A P Q j).hi = band A P Q j :=
  (has_band h d _).clamp_eq

end

variable [Zoom]

theorem delta_comm : delta A P Q = delta A Q P := by
  unfold delta
  rw [show band A P Q = band A Q P from funext (band_comm A P Q), Ivl.tensor_comm]

theorem lo_delta : (delta A P Q).lo = (zBox A P ⊗ᵥ zBox A Q).lo := rfl

theorem has_delta : (zBox A P ⊗ᵥ zBox A Q).Has (delta A P Q).hi :=
  Ivl.has_clamp ..

theorem bare_delta : (delta A P Q).Bare :=
  Cut.In.of_le ((bare_zBox A P).tensor (bare_zBox A Q)) (has_delta ..).2

variable {A P Q} (h : A.Seams) (d : Apart P Q)
include h d

theorem zRep_delta : (delta A P Q).ZRep (bandObj A P Q) :=
  ((zRep_zBox ..).tensor (zRep_zBox ..)).sub
    (.of_bdd 2 (.of_forall fun j => (has_band h d j).2))

theorem zRep_hi_delta : (delta A P Q).hi.ZRep (band A P Q) :=
  (zRep_delta h d).hi.congr (.of_forall (hi_bandObj h d))

theorem smul_delta (g : Sym) : g • delta A P Q = delta A (g • P) (g • Q) :=
  ((zRep_delta h d).smul g).eq (zRep_delta h (d.smul g)) (.of_forall (smul_bandObj _ _ h g))

variable (g : Sym)

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] d in
theorem smul_zBox : g • zBox A P = zBox A (g • P) := by
  unfold zBox; rw [Ivl.smul_zStd,P.smul_box h]

theorem smul_pitch (F) : g • pitch A P Q F = pitch A (g • P) (g • Q) F := by
  unfold pitch
  rw [Cut.smul_seq,Cut.smul_ident,Cut.smul_wk,Cut.smul_ident,smul_zBox h,
    smul_zBox h,smul_zTab _ h,smul_delta h d]

theorem smul_deltaAct (R a) :
    g • deltaAct A P Q R a = deltaAct A (g • P) (g • Q) (g • R) (g • a) := by
  unfold deltaAct
  rw [Cut.smul_seq,Cut.smul_ident,Ivl.smul_ampRel,smul_delta h d,P.smul_box h,R.smul_box h,
    smul_zBox h]

theorem smul_clip (F) : g • clip A P Q F = clip A (g • P) (g • Q) F := by
  rw [clip,smul_deltaAct h d,Cut.smul_ident,Post.smul_box _ h]
  rfl

theorem smul_stitch (F) : g • stitch A P Q F = stitch A (g • P) (g • Q) F := by
  unfold stitch
  rw [Cut.smul_seq,Cut.smul_rev,smul_pitch h d,smul_clip h d]

theorem smul_theta (F) : g • theta A P Q F = theta A (g • P) (g • Q) F := by
  unfold theta
  rw [Cut.smul_seq,Cut.smul_rev,smul_pitch h d,smul_pitch h d.symm]

omit d h [ZoomGeometry] [Zoom] [T2Space G] [SecondCountableTopology G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private theorem wires_supports {α : Type*} [SMul Sym α] (f : Post G ι → Post G ι → α)
    (hf : ∀ g : Sym, g • f P Q = f (g • P) (g • Q)) :
    Supports (P.wires ∪ Q.wires) (f P Q) := by
  intro g hg
  rw [hf, P.supports g (fun w hw => hg w (.inl hw)), Q.supports g (fun w hw => hg w (.inr hw))]

theorem supports_delta : Supports (P.wires ∪ Q.wires) (delta A P Q) :=
  wires_supports (fun p q => delta A p q) (smul_delta h d)

theorem supports_pitch (F) : Supports (P.wires ∪ Q.wires) (pitch A P Q F) :=
  wires_supports (fun p q => pitch A p q F) (fun g => smul_pitch h d g F)

theorem supports_clip (F) : Supports (P.wires ∪ Q.wires) (clip A P Q F) :=
  wires_supports (fun p q => clip A p q F) (fun g => smul_clip h d g F)

theorem supports_stitch (F) : Supports (P.wires ∪ Q.wires) (stitch A P Q F) :=
  wires_supports (fun p q => stitch A p q F) (fun g => smul_stitch h d g F)

theorem supports_theta (F) : Supports (P.wires ∪ Q.wires) (theta A P Q F) :=
  wires_supports (fun p q => theta A p q F) (fun g => smul_theta h d g F)

end OAI.NumberTheory.Langlands.BlochKato.Square
