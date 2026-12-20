module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Frame
public import OAI.NumberTheory.BSD.C07.Pair.Plus.HorizontalPacket
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Horiz.Point.API
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Many
import OAI.NumberTheory.BSD.C07.Pair.SplitAction
import OAI.NumberTheory.BSD.Central.Point.TensorMaps
import OAI.NumberTheory.BSD.C14.Box.PointSpec

/-!
# Horizontal cut window

Split off the axis of the step.

* For packet also on that axis, use reflection there and box
with spectator top.
* For packet on a different axis, use reflection for top on the
changing axis and box with a fixed packet on the spectator.

These statements work at good points because boxing with the
specialization of a fixed dual cut preserves sums, and is natural
for dmap in the changing factor.
-/

@[expose] public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {E G : Geo} {η : Type} [Finite η]

section
variable {A : AC} [A.Tensor] {B D X Y : A.Bundle}

private def Reflects (P : A.Point) (E : Geo) (z : Axis) (r : ℚ)
    (f : MarkVal → B ⟶ᵦ D) (U : B.DCut) (V : D.DCut) : Prop :=
  Reflection E z r (fun s => P.map (f s)) (P.dspec B U) (P.dspec D V)

variable {P : A.Point} {z : Axis} {r : ℚ}
variable {f : MarkVal → B ⟶ᵦ D} {U : B.DCut} {V : D.DCut}

private theorem Reflects.iso [MarkAPI] (h : Reflects P E z r f U V)
    (i : X ≅ᵦ B) (j : Y ≅ᵦ D) {g : MarkVal → X ⟶ᵦ Y}
    (e : ∀ s, j.hom ∘ᵦ g s = f s ∘ᵦ i.hom) :
    Reflects P E z r g (i.fiber.hom.dmap U) (j.fiber.hom.dmap V) := by
  change Reflection _ _ _ _ (P.dspec _ (i.hom.fiber.dmap U)) (P.dspec _ (j.hom.fiber.dmap V))
  rw [← P.dmap_dspec_iso, ← P.dmap_dspec_iso]
  exact Reflection.dmap h _ _ (fun s _ => by rw [← P.map_comp, e, P.map_comp])

open scoped HeckeWeil.AR.DualLen in
private theorem Reflects.tens (h : Reflects P E z r f U V) (T : X.DCut) :
    Reflects P E z r (fun s => f s ⊗ₕᵦ X.id) (U ⊗ᵈ T) (V ⊗ᵈ T) := by
  unfold Reflects at *
  simp only [P.dspec_tens, P.map_tens, P.map_id]
  constructor
  · intro s hs
    rw [P.dmap_tensHom_id_dbox_dspec]
    exact P.dbox_mono _ _ (h.step s hs) le_rfl
  · intro hd
    refine (P.dbox_mono _ _ (h.basic hd) le_rfl).trans (le_of_eq ?_)
    rw [P.dmap_tensHom_id_dbox_dspec, P.dmap_tensHom_id_dbox_dspec]
    exact (P.stretch_dbox_dspec_right B X T).sup _ _

private theorem Reflects.tensCast (h : Reflects P E z r f U V)
    (C : A.Coord ⊤) {a b : η → ℚ} (e : ∀ i, a i = b i)
    (T : ∀ c, (horizObj C (η := η) c).DCut) :
    Reflects P E z r (fun s => f s ⊗ₕᵦ (horizCast C e).hom) (U ⊗ᵈ T a) (V ⊗ᵈ T b) := by
  obtain rfl : a = b := funext e
  exact h.tens (T a)

end

open Horiz

variable {S : ArithSys}

section
variable [MarkAPI] [Reflected]

section
variable {P : S.A.Point} {z : Axis}
    (hp : P.Good (S.goodEnv G).place)
    (hz : z.div = true) (hg : G = z.color.geo E)
include hp hz hg

private theorem reflectsZop (a b : ℚ) (g : Dyad) (d : ℝ) :
    Reflects P E z (b-a) (Zop S.coord E z a b)
      (pkt S.coord G a g d) (pkt S.coord G b g d) := by
  subst G
  constructor
  · exact fun _ hs => P_pkt_Zop S P hz hp hs g d
  · intro hd
    refine (P_pkt_Zop_sup S P hz hp ?_ ?_ ((markZX_noBase E z).pow_left 2) g d).ge
    · change _ ∈ marks E (z.w (b-a))
      rw [hd, Axis.w_two]
      exact pow_mem_sections (markZ_mem ..) _
    · change _ ∈ marks E (z.w (b-a))
      rw [hd, Axis.w_two]
      exact markX_mem ..

private theorem reflectsOne (a b : Unit → ℚ) (g : Dyad) (d : ℝ) :
    Reflects P E z (b () - a ()) (horizOp S.coord E z () a b)
      (horizPkt S.coord G a () g d) (horizPkt S.coord G b () g d) := by
  rw [← dmap_horizOne S.coord a G g d, ← dmap_horizOne S.coord b G g d]
  refine (reflectsZop hp hz hg _ _ g d).iso _ _ (fun s => ?_)
  rw [horizOp_def, horizOne_nat, ite_eq_left (show (default : Unit) = () from rfl)]

end

variable [PktPanelAPI] [LocalPanel.TensorAPI]

private theorem reflectsTop {P : S.A.Point} {z : Axis}
    (hp : P.Good (S.goodEnv G).place)
    (hz : z.div = true) (hg : G = z.color.geo E)
    (a b : Unit → ℚ) (ha : 0 < a ()) (hb : 0 < b ()) :
    Reflects P E z (b () - a ()) (horizOp S.coord E z () a b) ⊤ ⊤ := by
  have h := reflectsOne hp hz hg a b 0 (max (a () : ℝ) (b () : ℝ))
  rwa [(horizPkt_localPanel S G Set.Subset.rfl () ha).top 0 (le_max_left ..),
    (horizPkt_localPanel S G Set.Subset.rfl () hb).top 0 (le_max_right ..)] at h

variable [PlainAPI] [OKAPI] [UnaryAPI]

private theorem reflectsPacket {P : S.A.Point} {z : Axis}
    (hp : P.Good (S.goodEnv G).place)
    (hz : z.div = true) (hg : G = z.color.geo E)
    {i : η} {a b : η → ℚ} (s : AxisStep i a b) (ha : 0 < a i) (hb : 0 < b i)
    (j : η) (g : Dyad) (d : ℝ) :
    Reflects P E z (b i - a i) (horizOp S.coord E z i a b)
      (horizPkt S.coord G a j g d) (horizPkt S.coord G b j g d) := by
  let e := axisSplit i
  have t k : a (e (.inr k)) = b (e (.inr k)) := s _ k.property
  have m r := horizSplit_op S.coord E e hz () r t
  obtain ⟨(u|k),rfl⟩ := e.surjective j
  · rw [← dmap_horizSplit_inl _ _ _ e, ← dmap_horizSplit_inl _ _ _ e]
    exact ((reflectsOne hp hz hg _ _ g d).tensCast S.coord t (fun _ => ⊤)).iso _ _ m
  · rw [← dmap_horizSplit_inr _ _ _ e, ← dmap_horizSplit_inr _ _ _ e]
    exact ((reflectsTop hp hz hg _ _ ha hb).tensCast S.coord t
      (fun c => horizPkt S.coord G c k g d)).iso _ _ m

end

omit [Finite η] in
private theorem equivStep {β : Type} {e : β ≃ η} {z : β} {a b : η → ℚ}
    (s : AxisStep z (a ∘ e) (b ∘ e)) : AxisStep (e z) a b := by
  intro i hi
  obtain ⟨j,rfl⟩ := e.surjective i
  exact s j (ne_of_apply_ne _ hi)

variable [RFClosed] [PlainAPI] [DiagAPI]
variable {cv ch : Color} {κ : Type} [Finite κ] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J}

namespace Coupled.Valid

variable (h : C.Valid)

def zWindow : Window C.H (η → ℚ) where
  fit a := ∀ i, 0 < a i
  coord a := a ∘ C.z.symm
  wt := C.zwidth
  obj := horizObj S.coord
  map := C.zMap
  Q P := P.Good (S.goodEnv G).place
  gen := S.A.genPoint_good _
  div := h.uni.2
  inj _ _ e := funext (C.z.symm.surjective.forall.mpr (congrFun e))
  up {_ d} ha le := ⟨d ∘ C.z, fun _ => (ha _).trans_le (le _), by ext; simp⟩
  diag _ := rfl
  good := h.good_H
  bij _ := h.zMap_bijective

include h in
private theorem zrank {a : η → ℚ} (ha : ∀ i, 0 < a i) :
    (horizObj S.coord a).rank = widthProd a := by
  have pos : Pos Z (C.zwidth a) := ⟨h.zvalid,diagW_pd.mpr (fun _ => ha _)⟩
  refine (h.zIso a).rank_eq.symm.trans (((plainLaws _ _).rank pos).trans ?_)
  let := Fintype.ofFinite η
  rw [zwidth, diagW_det, widthProd, finprod_eq_prod_of_fintype,
    ← Complex.ofReal_re (∏ i, (a i : ℝ)), Complex.ofReal_prod]
  simp only [Complex.ofReal_ratCast]
  exact congrArg Complex.re (C.z.symm.prod_comp (fun i => (a i : ℂ)))

end Coupled.Valid

variable [MarkAPI] [Reflected] [PktPanelAPI] [LocalPanel.TensorAPI] [OKAPI] [UnaryAPI]
variable [MarkRR] [AG.EncodeAPI] [AG.stage.GradeAPI]
variable [AG.Curve.CoordAPI] [AG.Curve.ThetaAPI] [AG.stage.SetupAPI]
variable [LexCogenAPI] [LexSiteAPI] [LexRedAPI] [AmbientAPI] [CoupledActAPI]

namespace Coupled.Valid

variable (h : C.Valid)

theorem liftable_zPacket (j : η) (g : Dyad) (d : ℝ) :
    h.zWindow.Liftable (fun a => horizPkt S.coord G a j g d) := by
  intro P hp
  refine h.zWindow.lifts h.linear_H P _ (fun a b ha hb _ z s => ?_)
  let i := C.z.symm z
  have t : AxisStep i a b := equivStep (e := C.z.symm) s
  have geo : G = (C.zaxis i).color.geo E := by rw [(h.zFits i).color]; exact h.geo
  have eq : z.val = C.zaxis i := congrArg Subtype.val (C.z.apply_symm_apply z).symm
  rw [eq]
  exact Reflection.dmap (reflectsPacket hp (h.zFits i).div geo t (ha i) (hb i) j g d)
    _ _ (fun _ hs => h.zAt_act P ha hb t hs)

private def zFrame : h.zWindow.Frame η where
  width a := a
  mono _ hx := C.z.symm.surjective.forall.mpr hx.le
  axis _ := ⟨_, fun _ _ => rfl, fun _ _ _ _ => equivStep (e := C.z.symm)⟩
  pkt j g d a := horizPkt S.coord G a j g d
  cut := C.zPacket
  lifts := h.liftable_zPacket
  reads j g d := C.zPacket_spec (h.liftable_zPacket j g d).reads
  rank := ⟨1, fun _ ha => (zrank h ha).trans (one_mul _).symm⟩
  primes := goodPrimes G
  env := S.goodEnv G
  good _ := id
  span a j := a j
  span_eq _ _ := rfl
  law ha j := horizPkt_localPanel S G Set.Subset.rfl j (ha j)
  comm ha _ _ ne := horizPkt_comm S G Set.Subset.rfl (ha _) (ha _) ne

end Coupled.Valid

variable [LexLength] [LexJoin]

theorem fillHorizontalPacketAPI : HorizontalPacketAPI where
  zPacketLaw h := {
    reads := h.zFrame.reads
    single := fun ha i g _ hd => (h.zFrame.single ha i g hd).here ha
    double := fun ha _ _ hne g g' _ _ hd hd' => (h.zFrame.double ha hne g g' hd hd').here ha
  }

end OAI.NumberTheory.BSD.C07
