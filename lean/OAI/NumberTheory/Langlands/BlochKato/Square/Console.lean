module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Unwind
public import OAI.NumberTheory.Langlands.BlochKato.Square.Source
public import OAI.NumberTheory.Langlands.BlochKato.Square.Studio
public import OAI.NumberTheory.Langlands.BlochKato.Square.Station.StationExternal
public import OAI.NumberTheory.Langlands.BlochKato.Actuator.Gated

/-!
# Concrete viewer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Mark

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {K K' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}
variable {B : Surface G}

theorem shear_smul (g : Sym) (hc : Admit c) (x : Fronds A) :
    g • shear hc x = shear hc (g • x) :=
  (Knob.rename S g).turn_shear hc x

theorem shadow_fixed (c : Compound A) (g : Sym) : g • shadow c = shadow c :=
  (Knob.rename S g).turn_shadow c

theorem readout_shadow (c : Compound A) (P : Post G ι) :
    readout P (shadow c) = P.compound c := by
  obtain ⟨g,p,i⟩ := sent_exists (P.supported.apart (.of_fixed (shadow_fixed c)))
  apply wire_eq g
  rw [p.spec i,ev_shadow,Post.smul_compound dataOk]

theorem CutOp.readout_shear (s : CutOp c P Q a) (hc : Admit c) (d : Apart (P,Q,a) x) :
    readout P (shear hc x) = a.rev.image (readout Q x) := by
  obtain ⟨g,p,i⟩ := sent_exists d
  have t : Sent user g (shear hc x) := i.imp fun _ h => by rw [shear_smul,h]
  apply wire_eq g
  rw [Cut.smul_image,Cut.smul_rev,p.fst.spec t,p.snd.fst.spec i]
  exact (s.smul dataOk g).ev_shear _ p.snd.snd.internal ..

theorem Book.ev_promote (b : Book A) (hx : b.reader.Natural x) (i : Inside P) (j : Inside (P.cut K)) :
    ev x i ≤ ev x j := by
  by_cases t : (P.cut K).Pos
  · have s := Post.op_proj (A:=A) dataOk t
    apply le_trans (b:= (P.proj A K).image (ev x i))
    · rw [P.image_proj bs _ (ev_has ..)]; exact le_sup_left
    · apply (s.hom.image_le_iff (ev_has ..) (ev_has ..)).mpr
      rw [← s.ev_shear (.tickets _) j.box.ident x i j,← b.shift_tag]
      exact fronds_le.mp (hx.shift_le _) i
  · apply le_trans _ (ev_has ..).1
    rw [Post.thin t]
    exact (ev_has ..).2

theorem Book.readout_promote (b : Book A) (hx : b.reader.Natural x) (d : Apart P x) (K) :
    readout P x ≤ readout (P.cut K) x := by
  obtain ⟨g,p,i⟩ := sent_exists d
  have q : Sent pkt g (P.cut K) :=
    p.imp fun _ h => congrArg (Post.cut · K) h
  rw [← Cut.smul_le_smul g,p.spec i,q.spec i]
  exact b.ev_promote hx ..

variable {T : Source A B} {L : Grove T.orchard} {F : Fam B.D} [Scene F]
variable {α : Actuator S}

/-- Lift of external circuit clicks to the station. -/
def Clicks (Z : Station L F) (α : Actuator S) (f : Circuit →* F.Aut) : Prop :=
  ∀ c x, Z.view (f c x) = tap α c (Z.view x)

structure Console (α : Actuator S) (Z : Station L F) [Gates F] : Prop where
  nom : Z.Nominal
  clicks : Clicks Z α F.gate
  ext_mem (u : Pigment S) : wash A u ∈ L.sub

namespace Console

variable {Z : Station L F} [Gates F] (h : Console α Z)

theorem external (h : Console α Z) :
    ∃ e : External F (Pigment S), ∀ u, Z.view (e.inc u) = wash A u :=
  Z.external h.nom (washHom A) (wash_inj A) h.ext_mem
    (fun m _ => shear_wash _ (T.book.ok m)) wash_smul wash_cost

theorem sliver_mem (i U) : sliver A i U ∈ L.sub := by
  have k := (L.shift (T.book.tag (Pi.single i U)) ⊤).mpr L.sub.top_mem
  rwa [T.book.shift_tag,shear_top] at k

def slide (Z : Station L F) (i U) := Z.make _ (sliver_mem i U)

def showAt (Z : Station L F) (P : Post G ι) (x : F) := readout P (Z.view x)

include h

theorem tap_view (c : Circuit) (x : F) : Z.view (c • x) = tap α c (Z.view x) :=
  h.clicks c x

theorem apart {Y : Type} [MulAction Sym Y] {y : Y} {x : F} (d : Apart y x) :
    Apart y (Z.view x) :=
  d.map _ (fun g => h.nom g _)

theorem scalar (P) {d} (hd : 0 ≤ d) :
    showAt Z P (F.scalar d) = P.compound (T.mark d) := by
  rw [showAt,Z.view_scalar hd]; exact readout_shadow ..

theorem cut {x : F} (d : Apart (P,Q,a) x) (ix : x ≤ F.scalar 0)
    {p : B.D.pr} (hp : 0 ≤ p) (hw : Q.w = P.w - B.D.deg p) (hq : Q.Pos)
    (ha : Epic A P Q a) (hk : a.ker = showAt Z P (F.scalar p)) :
    showAt Z P (F.cut p x) = a.rev.image (showAt Z Q x) := by
  rw [h.scalar P hp] at hk
  have t := ha.op T.pay (T.eff hp) ((B.mem_pr p).mp p.prop) (by rw [hw,T.load_mark hp]) hq hk
  rw [showAt,Z.view_cut hp ix]
  change readout P (shear (T.book.ok (T.ink p)) _) = _
  rw [shear_congr _ (T.admit_mark hp) (T.op_ink hp)]
  exact t.readout_shear _ (h.apart d)

theorem slide_sym (g : Sym) (i U) : g • slide Z i U = slide Z i U := by
  unfold slide
  have k := (F.ren g).iso.monotone (Z.make_le _ (sliver_mem i U))
  change g • slide Z i U ≤ g • F.scalar 0 at k
  rw [smul_scalar] at k
  unfold slide at k
  apply Z.eq_of_view k (Z.make_le ..)
  rw [h.nom,Z.view_make]
  exact shadow_fixed ..

theorem slide_click (c : Circuit) (i U) : c • slide Z i U = slide Z i U := by
  unfold slide
  have k := (F.gate c).iso.monotone (Z.make_le _ (sliver_mem i U))
  change c • slide Z i U ≤ c • F.scalar 0 at k
  rw [circuit_scalar] at k
  unfold slide at k
  apply Z.eq_of_view k (Z.make_le ..)
  rw [h.tap_view,Z.view_make]
  exact (click α c).turn_shadow _


def viewer (h : Console α Z) : Viewer A F where
  ext := h.external.choose
  eval := showAt Z
  has P x := readout_has ..
  eval_smul g P x := by rw [showAt,h.nom,readout_smul];rfl
  eval_inf u v := by rw [showAt,Z.view_inf]; exact readout_inf (h.apart u) (h.apart v)
  eval_sup u v i j := by rw [showAt,Z.view_sup i j]; exact readout_sup (h.apart u) (h.apart v)
  eval_bot P := by rw [showAt,Z.view_bot,readout_bot]
  eval_free P := by rw [h.scalar P le_rfl,T.mark_zero,Post.compound_zero]
  ell u v i j := by rw [Z.ell _ i j,showAt,showAt,readout_gap (h.apart v) (h.apart u)]
  eval_iInf d := by
    rw [showAt,Z.view_iInf]
    exact readout_iInf (d.map (fun f i => Z.view (f i)) (fun g => funext fun _ => h.nom g _))
  eval_ext d := by
    rw [showAt,h.external.choose_spec]
    exact (readout_wash (u:=OrderDual.toDual _) d).trans (tint_spec (pebble_has _) _)

  eval_rel P _ f := by rw [h.scalar P (B.rel_nonneg.mpr f),T.mark_rel,Post.compound_rel]
  slot := slide Z
  slot_le _ _ := Z.make_le ..
  smul_slot := h.slide_sym
  eval_slot P i X := by
    rw [showAt,slide,Z.view_make,sliver,readout_shadow,
      Post.compound_tickets dataOk,P.kernel_single bs]
  promote d K := T.book.readout_promote (Z.nat _) (h.apart d) K
  twin d u w := readout_twin u w (h.apart d)
  eval_cut := h.cut

theorem fits : h.viewer.Fits T.sp.axis := by
  intro P i u hu
  change showAt _ _ _ = _
  rw [h.scalar P ((B.axis i).nonneg hu),T.mark_axis,Post.compound_singleAxis]; rfl

theorem compatible (a : α.Exact) :
    letI := α.gated a
    h.viewer.Compatible := by
  let := α.gated a
  refine ⟨?_,fun c P x => ?_, h.slide_click⟩
  · intro c u
    change h.external.choose.inc _ = c • h.external.choose.inc u
    apply Station.ext_family (S:=Z)
    intro p
    rw [← circuit_cut,External.cut,External.cut,h.tap_view,h.external.choose_spec,h.external.choose_spec]
    exact ((click α c).turn_wash _ _ (pulse_act ..)).symm
  · change showAt Z _ _ = _
    rw [showAt,h.tap_view,readout_tap]
    rfl

end Console
end OAI.NumberTheory.Langlands.BlochKato.Square
