module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Compat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DeskBasics

/-!
# Reading global recipes through bead gauges

* Compatibility formula for `evalG0` of ascent, geometric maps.
* Shortening and doubling transition in gauges.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log

open QSlot
variable {C : Context} {W : WX C}

private lemma pushXMap_eval {x y : W.α → Wrd W.I} (g : Glass C.R)
    (f : ∀ i, WOp (x i) (y i)) :
    W.pushXMap g (W.station.evalX 0 f).nat = (W.bareG g 0 f).nat := by
  change _ = ((W.shelf [] x).castSat (W.shelf [] y) (.clear _) g (W.station.evalX 0 f)).nat
  rw [← Tray.castSat_nat, Tray.castHom_dab]
  simp only [Tray.castSlot, shelf, Dab.slot_nil]

namespace Header

variable (H : W.Header) (g : Glass C.R) (τ : ℕ)

private lemma beadAction_eval {x y : W.α → Wrd W.I} {f : ∀ i, WOp (x i) (y i)}
    (hf : W.station.Works .glob 0 f) :
    QSlot.map (H.cuts τ) (W.pushXMap g (W.station.evalX 0 f).nat) =
      W.evalG0 g (H.cuts τ) f := by
  rw [pushXMap_eval, ← Sat.nat_qslot,
    bareG_qslot g hf.has ((H.ward τ).orderly hf.src) ((H.ward τ).orderly hf.tgt)]

private lemma record_eval (u v : Wrd Unit)
    {f : ∀ i, WOp (W.beadWord H.x u i) (W.beadWord H.x v i)}
    (hf : W.station.Works .glob 0 f) {m}
    (rel : (H.rep g (u,τ)).Rel (H.rep g (v,τ))
      (W.beadAction H.b.light H.x H.s g τ (W.station.evalX 0 f).nat) m) :
    H.record g (u,τ) (v,τ) (W.evalG0 g (H.cuts τ) f) = m := by
  rw [← H.beadAction_eval g τ hf]
  exact rel.send

variable (V : Primary)

abbrev fam := family C H.s

abbrev rise : H.slot g (H.L V τ) ⟶ H.slot g (H.D V τ) :=
  W.evalG0 g (H.cuts τ) (fun _ => WOp.cutoff (.plus V) H.x H.s.lo H.s.hi)
abbrev asc : H.vp g (H.L V τ) ⟶ H.vp g (H.D V τ) :=
  (H.load g).map (H.fam.asc V τ)

lemma record_rise :
    H.record g (H.L V τ) (H.D V τ) (H.rise g τ V) = H.asc g τ V :=
  H.record_eval g τ (plus V H.s.lo) (plus V H.s.hi)
    (W.beadPlus_cutoff H.b.light H.x H.s V)
    (W.beadBoxRep_asc H.b.light H.x H.s V τ (H.loose g))

section
variable (Y : Primary) (f : Coeff.GeoMap V.obj Y.obj)

abbrev geo : H.slot g (H.D V τ) ⟶ H.slot g (H.D Y τ) :=
  W.evalG0 g (H.cuts τ) (fun _ =>
    (WAtom.coeff (.ins (.plus V) H.x H.s.hi) (.ins (.plus Y) H.x H.s.hi) f.matrix).op)
abbrev dmap : H.vp g (H.D V τ) ⟶ H.vp g (H.D Y τ) :=
  (H.load g).map (H.fam.pmap V Y f H.s.hi τ)

lemma record_geo :
    H.record g (H.D V τ) (H.D Y τ) (H.geo g τ V Y f) = H.dmap g τ V Y f :=
  H.record_eval g τ (plus V H.s.hi) (plus Y H.s.hi)
    (W.beadPlus_geo H.b.light H.x V Y f H.s.hi)
    (W.beadBoxRep_pmap H.b.light H.x H.s V Y f H.s.hi τ (H.loose g))

end

lemma double : H.cut 2 ≤ H.cut 1 + H.cut 1 :=
  (W.beadCut_two ..).le

lemma le_two : H.cut 1 ≤ H.cut 2 := W.beadCut_le_two ..

lemma restrict : W.station.Restr (H.cuts 2) (H.cuts 1) :=
  W.station.restr_of_le (by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨_, List.mem_singleton_self _, H.le_two⟩)

section
variable (w : Wrd Unit)
abbrev shrink : H.slot g (w,2) ⟶ H.slot g (w,1) :=
  QSlot.shrink _ H.le_two
abbrev short : H.vp g (w,2) ⟶ H.vp g (w,1) :=
  (H.load g).map (H.fam.short w)
lemma record_shrink :
    H.record g (w,2) (w,1) (H.shrink g w) = H.short g w :=
  (W.beadBoxRep_short H.b.light H.x H.s w (H.loose g)).send

abbrev tail : Sat (H.slot g (w,1)) (H.slot g (w,2)) (H.cut 1).val :=
  QSlot.tailTo _ _ _ _ H.double

abbrev layer : W.vpG g := (H.load g).obj (H.fam.word w 1 (-H.s.leg))
abbrev layerRep :
    RepBy ((Γ (H.slot g (w,1))).obj (H.d - (H.cut 1).val)) (H.layer g w) :=
  W.beadLayerRep H.b.light H.x H.s w (H.loose g)

abbrev inc : H.layer g w ⟶ H.vp g (w,2) := (H.load g).map (H.fam.inc w)

lemma send_tail :
    (H.layerRep g w).send (H.rep g (w,2)) ((Γmap (H.tail g w).asNat').app H.d) =
      H.inc g w :=
  (W.beadBoxRep_inc H.b.light H.x H.s w (H.loose g)).send

/-- Recognize an iso of layers via the tail map factorization. -/
lemma recognizes_layer (f : H.slot g (w,2) ⟶ H.slot g (w,2))
    (e : (Γ (H.slot g (w,1))).obj H.d ≅ (Γ (H.slot g (w,1))).obj (H.d - (H.cut 1).val))
    (h : (Γmap f).app H.d =
      (Γmap (H.shrink g w)).app H.d ≫ e.hom ≫ (Γmap (H.tail g w).asNat').app H.d) :
    ∃ i : H.vp g (w,1) ≅ H.layer g w,
      H.record g (w,2) (w,2) f = H.short g w ≫ i.hom ≫ H.inc g w := by
  refine ⟨(H.rep g (w,1)).sendIso (H.layerRep g w) e, ?_⟩
  rw [← record_shrink, ← send_tail, RepBy.sendIso_hom]
  unfold record
  rw [← RepBy.send_comp, ← RepBy.send_comp, h]

end

end Header
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
