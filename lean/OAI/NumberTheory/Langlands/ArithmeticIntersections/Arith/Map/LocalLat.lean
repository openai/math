module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalBounded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalLat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Compatibility of local passage with rendering and lattices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
open scoped Ac
open Rendering

variable {R S : Arith} (m : Map R S)
variable {v : Place R} {w : Place S} (h : m.place v = w)
variable [v.Central] [w.Central]
variable {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem onL_read (A B : R.Bundle) (u : Mor A.obj B.obj) :
    (m.onL h).map (read v.atL A B u) = read w.atL (m.bundle A) (m.bundle B) (m.c.map u) :=
  m.onL_atL h (show Mor A.inB B.inB from u)

/-- Showing a map visible on both sides is compatible with local passage. -/
theorem onL_showing (hf : v.Visible A B f)
    (hk : w.Visible (m.bundle A) (m.bundle B) (m.g.map f)) :
    (m.onL h).map (v.showing A B f) =
      w.showing (m.bundle A) (m.bundle B) (m.g.map f) := by
  obtain ⟨D,o,r⟩ := hf
  apply ((m.onL h).map_isIso (o.iso B)).cancel_right.mp
  have p : f ≫ₐ B.map (B.twist D) (B.grow o.nonneg) =
      A.map (B.twist D) r.lift := by
    rw [r.map_lift,Bundle.map_grow,Mor.seq_aid]
  have q := Can.works (J := v.atL) (f := f) (A := A) (B := B) ⟨D,o,r⟩ _ _ _ p
  unfold Place.showing
  rw [← AF.map_seq,q, onL_read,onL_read]
  exact (Can.works hk _ _ _ (by rw [m.bundle_map,m.bundle_map, ← AF.map_seq,p])).symm

open BF BL

def formalBdIso (A : R.Bundle) :
    IsoA (bd _ ((m.localExact h).fb (v.formal A))) (w.formalBF (m.bundle A)) :=
  (bd _).iso (m.formalIso h A)

theorem formalShow_sq (hf : v.Visible A B f)
    (hk : w.Visible (m.bundle A) (m.bundle B) (m.g.map f)) :
    (m.localExact h).bmap (v.formalShow A B f) ≫ₐ (m.formalBdIso h B).hom =
      (m.formalBdIso h A).hom ≫ₐ
        w.formalShow (m.bundle A) (m.bundle B) (m.g.map f) := by
  unfold Place.formalShow
  rw [← m.onL_showing h hf hk]
  exact (m.boundedAI h).natural (v.showing A B f)

private theorem act_sq {C : Ac} [Abel C] [Tau C] {A B A' B' : FB C}
    (a : IsoA (bd C A) (bd C A')) (b : IsoA (bd C B) (bd C B'))
    (i : IsoA (bd C A) (bd C B)) (j : IsoA (bd C A') (bd C B'))
    (r : i.hom ≫ₐ b.hom = a.hom ≫ₐ j.hom) (L : BL A) :
    act b (act i L) = act j (act a L) := by
  rw [← act_trans, ← act_trans,
    show i.trans b = a.trans j from IsoA.ext r]

theorem formalLat_lat (x : v.Lat A) :
    w.formalLat _ (m.lat h x) =
      act (m.formalBdIso h A) ((m.localExact h).bl (v.formalLat A x)) := by
  let B := x.form.rep
  let y : w.Lat (m.bundle B) := 0
  let z := m.lat h x
  let e : IsoA (m.bundle B).gen (m.bundle A).gen := m.g.iso (.refl A.gen)
  have hz : y.form.Integral z.form e.hom := by
    change y.form.Integral y.form (m.g.map (aid A.gen))
    erw [m.g.map_aid A.gen]
    exact Form.integral_aid _
  have hy : z.form.Integral y.form e.inv := hz
  have he := w.visible_of_integralLat hz
  let j := w.formalIso (e := e) he (w.visible_of_integralLat hy)
  have k : act j (w.formalLat _ y) = w.formalLat _ z :=
    (act_eq _).mpr ⟨w.sends_formalLat hz,w.sends_formalLat hy⟩
  have k' : act (m.formalBdIso h B) (base _) = w.formalLat _ y :=
    (act_bd_base _).trans (w.formalLat_zero _).symm
  rw [← k'] at k
  have s := act_sq (m.formalBdIso h B) (m.formalBdIso h A)
    ((m.localExact h).biso x.repIso) j (m.formalShow_sq h x.repOut he) (base _)
  rw [v.formalLat_apply,Place.Lat.toFormal,AF.LocalExact.bl_act,AF.LocalExact.bl_base]
  exact (s.trans k).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
