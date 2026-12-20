module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Power
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.AG.Rel.Relative
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Gauging external products

Construction of gauges on a power, calculation on the base, compatibility
with actions. The AG content needed here is just testing equality on fibers
for the constructor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Gauge

open AG AuxGeom ShaFiniteness Stage
open scoped AuxFast

variable {C : Stage} [C.Tensor] {W : C.Obj}
  {ι : Type} [Fintype ι] {J : Type} [Fintype J]
  {G : Gauge W ι} {P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι)}

lemma Power.gauge_via (x : G.Power P) (t : J × ι → Tors)
    (e : VB.FramePerm (taut t).vb
      (VB.prodTensor fun j => (taut (atRow t j)).vb.pull (rowMap j).hom)) :
    (P.gauge t).hom =
      Obj.Hom.tensor (fun j => (G.gauge (atRow t j)).hom) ∘ₒ
        (x.toXP.via (fun _ => .ofVB _) (.ofVB _) e.iso).hom := by
  have h := x.gauges_nat t (fun _ => VB.id _) e.iso.inv (fun _ _ => rfl)
  simp only [LexMod.hom_id, Obj.Hom.comp_id] at h
  rw [LexMod.XP.via_hom, ← Obj.Hom.assoc, ← h]
  change _ = _ ∘ₒ P.F.hom e.iso.hom
  rw [Obj.Hom.assoc, ← LexMod.hom_comp, e.iso.inv_hom, LexMod.hom_id, Obj.Hom.comp_id]

lemma Power.gauge_via_cast (x : G.Power P) (t : J × ι → Tors)
    {L : J → Line (pow ι).sp} (hL : ∀ j, L j = taut (atRow t j))
    {N} (hN : N = taut t)
    (e : VB.FramePerm N.vb
      (VB.prodTensor fun j => (L j).vb.pull (rowMap j).hom)) :
    (P.gauge t).hom ∘ₒ P.F.hom (lineCast N _) =
      Obj.Hom.tensor (fun j =>
        (G.gauge (atRow t j)).hom ∘ₒ G.F.hom (lineCast (L j) _)) ∘ₒ
          (x.toXP.via (fun _ => .ofVB _) (.ofVB _) e.iso).hom := by
  have := funext hL
  subst L N
  simp only [lineCast_refl, LexMod.hom_id, Obj.Hom.comp_id]
  exact x.gauge_via t e

lemma Power.gaugeBase_eq (x : G.Power P) :
    P.gaugeBase.hom = Obj.Hom.tensor (fun _ : J => G.gaugeBase.hom) ∘ₒ x.toXP.base.hom :=
  x.gauge_via_cast 0 (L := fun _ => 0) (fun _ => taut_zero.symm) taut_zero.symm
    (Line.basePartsFrame _)

/-- The splitting of the tautological line. -/
def tautFrame (t : J × ι → Tors) : VB.FramePerm (taut t).vb
    (VB.prodTensor fun j => (taut (atRow t j)).vb.pull (rowMap j).hom) :=
  Line.partsFrame (fun j => (taut (atRow t j)).pull (rowMap j).hom) (taut_rows t)

lemma Power.action_of_isMap (x : G.Power P) {a : J → W.End} {f : J → G.F.Hom G.F}
    (ha : ∀ j, G.Action (a j) (f j))
    {g : P.F.Hom P.F} (hg : x.toXP.IsMap x.toXP f g) :
    P.Action (Obj.Hom.tensor a) g := by
  intro t
  rw [x.gauge_via t (tautFrame t), Obj.Hom.assoc, hg.via]
  rw [← Obj.Hom.assoc, ← Obj.Hom.tensor_comp]
  unfold Action at ha
  simp_rw [ha]
  rw [Obj.Hom.tensor_comp, Obj.Hom.assoc]

section Construction

variable (G) {F : LexMod (powChart (J × ι)) C}
  (x : LexMod.XP (fun j => (rowMap j).hom) (fun _ => G.F) F)

/-- The power Gauge obtained from given external product data. -/
def fromXP : Gauge (Obj.tensor (fun _ : J => W)) (J × ι) where
  F := F
  gauge t := (x.via (fun _ => .ofVB _) (.ofVB _) (tautFrame t).iso).trans
    (Obj.Iso.tensor fun j => G.gauge (atRow t j))

private theorem tautFrame_comm [FibAPI] (t : J × ι → Tors)
    {U : J → VB (pow ι).sp}
    (f : ∀ j, U j ⟶ᵥ (taut (atRow t j)).vb)
    (h : (VB.prodTensor fun j => (U j).pull (rowMap j).hom) ⟶ᵥ (taut t).vb)
    (hh : ∀ y (x : ∀ j, Fib (U j)), fib h y (AG.Tensor.vec x) () =
      ∏ j, fib (f j) (atRow y j) (x j) ()) :
    (tautFrame t).iso.hom.comp h =
      VB.Hom.prodTensor fun j => (f j).pull (rowMap j).hom := by
  refine FibAPI.ext fun y => AG.Tensor.ext_vec fun x => ?_
  refine Eq.trans ?_ (VB.Hom.prodTensor_fiber_vec
    (fun j => (f j).pull (rowMap j).hom) ((pow _).point y) x).symm
  exact funext fun _ => hh y x

def powerFromXP [FibAPI] : G.Power (G.fromXP x) where
  toXP := x
  gauges_nat t U f h hh := by
    change (Obj.Hom.tensor (fun j => (G.gauge (atRow t j)).hom) ∘ₒ
      (x.iso (fun j => .ofVB (taut (atRow t j)).vb)).hom ∘ₒ F.hom (tautFrame t).iso.hom) ∘ₒ F.hom h = _
    rw [Obj.Hom.assoc, Obj.Hom.assoc, ← LexMod.hom_comp, tautFrame_comm t f h hh,
      Obj.Hom.tensor_comp, Obj.Hom.assoc]
    exact congrArg _ (x.naturality (fun j => .ofVB (U j))
      (fun j => .ofVB (taut (atRow t j)).vb) f)

end Construction
end OAI.NumberTheory.BSD.C11.Gauge
