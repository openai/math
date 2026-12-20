module

public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.BSD.C07.Trial.Samples
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Endpoint events

Taking an actual cut in the category of restriction families gives:

* an exact specializes-as-kernel identity, even at an arbitrary point;
* crossing preservation, from representing it by a quotient;
* a cost bound at mass width, from representing it by a subobject.

Apply to the kernel of all the pencil rows, interpreted dually.
-/

open OrderDual OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

section RF

variable {A : AC} [A.Tensor] [A.RFExact] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr}

section

variable {X : (rfStage V).Obj} (U : X.Cut)

private theorem sp_rfG (v : A.Place) (t : ℝ) (i : RV) :
    Samples.sp v t (X.rf.obj i) (toDual ((rfG V i).cut U)) =
      ((U.proj.rf.app i).red v t).drange := by
  have surj := (rfC V i).map_surjective U.proj_surjective
  have spec := v.spec_ker t (U.proj.rf.app i)
    ((U.proj.rf.app i).isStrict_of_surjective surj)
  have h : (rfG V i).cut U = (U.proj.rf.app i).fiber.ker := by
    simpa only [Cut.ker_proj] using! (rfG V i).cut_ker U.proj
  rw [h]
  exact congrArg toDual spec

variable [SlotAPI]

private theorem cross_rfG (p : pr) {t : ℝ} {B C : Box} (h : CrossSpec p t B C) (w : ℝ) :
    (X.rf.cross (V.place p) t B C w).dmap
        (Samples.sp (V.place p) t (X.rf.slot C w) (toDual ((rfG V (.slot C w)).cut U))) ≤
      Samples.sp (V.place p) t (X.rf.slot B w) (toDual ((rfG V (.slot B w)).cut U)) := by
  rw [sp_rfG, sp_rfG]
  have hx := X.rfPre
  have hy := U.quot.rfPre
  have sq := hx.natural_cross hy U.proj.rf (hx.hasCross p h) (hy.hasCross p h) w
  rw [← Hom.dmap_top, ← Hom.comp_dmap, sq, Hom.comp_dmap]
  exact Hom.dmap_le_drange ..

private theorem cost_rfG (B : Box) :
    (X.rf.slot B B.m).cost (toDual ((rfG V (.slot B B.m)).cut U)) ≤
      (X.rf.slot B B.m).mass := by
  rw [Bundle.cost_le_iff, ofDual_toDual, deg_rfG_cut, WithBot.coe_le_coe, sub_self]
  change 0 ≤ (U.sub.rf.slot B B.m).mass
  simpa using U.sub.rfPre.slot_price_le_mass (B := B) le_rfl (Bundle.good_bot _)

end

/-! Kernel intersections. -/

variable {α : Type} [Fintype α]

private theorem ker_fin {C D : Stage} [D.Full]
    (F : AddFun C D) [F.Exact] {X Y : C.Obj} (f : α → X ⟶ₒ Y) :
    (⨆ a, (F.map (f a)).drange) =
      toDual (F.cut (Finset.univ.inf (fun a => (f a).ker))) := by
  classical
  apply ofDual.injective
  simp only [ofDual_iSup, ofDual_toDual, Hom.ofDual_drange]
  have aux (s : Finset α) :
      F.cut (s.inf (fun a => (f a).ker)) =
        s.inf (fun a => (F.map (f a)).ker) := by
    induction s using Finset.induction_on <;> simp [*, F.cut_ker]
  rw [aux, Finset.inf_eq_iInf]; simp

private theorem witness {X Y : (rfStage V).Obj} (f : α → X.rf ⟶ᴰ Y.rf) :
    ∃ U : X.Cut, ∀ P : A.Point, ∀ i : RV,
      (⨆ a, (P.map ((f a).app i)).drange) =
        toDual ((rfPoint V P i).cut U) := by
  let g (a) := ofRFHom X Y (f a)
  refine ⟨Finset.univ.inf (fun a => (g a).ker), fun P i => ?_⟩
  rw [← ker_fin]
  simp only [rfPoint_map, g, rf_ofRFHom]

end RF

namespace Nook
open RankCircuits.EC (Geo)

variable [RFClosed] {E : Geo} {S : ArithSys} {d : Dial}
    {ι : Type} [Finite ι] {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}
    (n : Nook T R X)

private theorem witness_end
    (hf : X.Full (S.goodEnv E)) (hr : R.Valid) (k : Sig) :
    ∃ U : (X.rfObj hf).Cut, ∀ B w,
      n.wing B w none k =
        toDual ((rfG (S.goodEnv E) (.slot B w)).cut U) ∧
      ∀ P, n.wingAt B w P none k =
        toDual ((rfPoint (S.goodEnv E) P (.slot B w)).cut U) := by
  let Y := (T.X (d.hot n.i n.a)).rten (R.flask k)
  have hy : Y.Full (S.goodEnv E) :=
    (T.pkt.full _).rten (hr.flask k)
  let f : Colr → X ⟶ᴰ Y := fun α =>
    R.burstD T n.i n.a k α ∘ᴰ n.iso.hom
  obtain ⟨U,h⟩ := witness (X := X.rfObj hf) (Y := Y.rfObj hy) f
  refine ⟨U, fun B w => ?_⟩
  suffices H : ∀ P, n.wingAt B w P none k =
      toDual ((rfPoint (S.goodEnv E) P (.slot B w)).cut U) from
    ⟨H S.A.genPoint, H⟩
  intro P
  refine Eq.trans ?_ (h P (.slot B w))
  rw [wingAt, Recipe.hitAt_none, Recipe.sparkAt, Point.tug,
    (P.map (n.slot B w).hom).dgc.l_iSup]
  refine iSup_congr fun α => ?_
  change _ = (P.map (R.burst T n.i n.a B w k α ∘ᵦ (n.slot B w).hom)).drange
  rw [Point.map_comp]
  exact (Hom.comp_dmap ..).symm

variable (hf : X.Full (S.goodEnv E)) (hr : R.Valid)
include hf hr

public theorem dspec_endpoint (B w) (P : S.A.Point) (k : Sig) :
    P.dspec _ (n.wing B w none k) = n.wingAt B w P none k := by
  obtain ⟨U,h⟩ := n.witness_end hf hr k
  rw [(h B w).1, (h B w).2]
  exact congrArg toDual (spec_rfG_cut P (.slot B w) U)

variable [SlotAPI]

public theorem cost_endpoint (B : Box) (k : Sig) :
    (X.slot B B.m).cost (n.wing B B.m none k) ≤ (X.slot B B.m).mass := by
  obtain ⟨U,h⟩ := n.witness_end hf hr k
  rw [(h _ _).1]
  exact cost_rfG U B

public theorem cross_endpoint (p : goodPrimes E) {t : ℝ} {B C : Box}
    (hc : CrossSpec p t B C) (w : ℝ) (k : Sig) :
    let v := (S.goodEnv E).place p
    (X.cross v t B C w).dmap (Samples.sp v t _ (n.wing C w none k)) ≤
      Samples.sp v t _ (n.wing B w none k) := by
  obtain ⟨U,h⟩ := n.witness_end hf hr k
  rw [(h B w).1, (h C w).1]
  exact cross_rfG U p hc w

end Nook
end OAI.NumberTheory.BSD.C07.Trial
