module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.Expand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.ArrayPort
public import OAI.NumberTheory.Langlands.Port.PortLat

/-! # Array lattices under tensor identifications -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac
open Packet Mat

variable {R : Arith} {v : R.Place} {A B C D : R.Bundle}
    {x : v.Lat A} {y : v.Lat B} {x' : v.Lat C} {y' : v.Lat D}
    {f : Mor A.inB B.inB} {g : Mor C.inB D.inB}

theorem Admits.tensor (hf : x.Admits y f) (hg : x'.Admits y' g) :
    (x.tensor x').Admits (y.tensor y') (f ⊗ₐ g) := by
  rw [Admits, form_tensor, form_tensor]
  have e :
      R.gen.map (X := (A.tensor C).inB) (Y := (B.tensor D).inB) (f ⊗ₐ g) =
      R.gen.map f ⊗ₐ R.gen.map g :=
    Bundle.map_tensor _ _ _ _ _ _
  rw [e]
  exact Form.Integral.tensor hf hg

theorem admits_act (e : IsoA A.inB B.inB) :
    x.Admits (act e x) e.hom ∧ (act e x).Admits x e.inv := by
  unfold Admits
  rw [form_act]
  exact ⟨x.form.integral_reframe_hom (R.gen.iso e), x.form.integral_reframe_inv (R.gen.iso e)⟩

theorem Admits.act (hf : x.Admits y f) (e : IsoA A.inB C.inB) (d : IsoA B.inB D.inB)
    (sq : e.hom ≫ₐ g = f ≫ₐ d.hom) :
    Admits (A := C) (B := D) (act e x) (act d y) g := by
  have sq' : g = e.inv ≫ₐ (f ≫ₐ d.hom) := by rw [← sq]; simp
  rw [sq']
  exact (admits_act e).2.seq (hf.seq (admits_act d).1)

theorem expand_act (x : v.Lat A) (e : IsoA A.inB B.inB) (i : Mat) :
    (act e x).expand i =
      act (Mat.liftIso A.arrays B.arrays e i) (x.expand i) := by
  suffices Expands (A := B) (d := i) (act e x)
      (act (Mat.liftIso A.arrays B.arrays e i) (x.expand i)) from
    (expands _ _).unique this
  constructor
  · intro u
    exact ((x.expands i).pr u).act _ _ (Mat.lift_pr A.arrays B.arrays e.hom u)
  · intro u
    exact ((x.expands i).iota u).act _ _ (Mat.iota_lift A.arrays B.arrays e.hom u).symm

theorem expand_act_tensor (x : v.Lat A) (y : v.Lat B)
    (e : IsoA (A.inB ⊗ₒ B.inB) C.inB) {i j : Mat}
    (d : IsoA (A.arrays i ⊗ₒ B.arrays j) (C.arrays (Mat.prod i j)))
    (hp : ∀ (k : Idx i) (l : Idx j),
      d.hom ≫ₐ C.arrays.map (pr (pair k l)) =
        (A.arrays.map (pr k) ⊗ₐ B.arrays.map (pr l)) ≫ₐ e.hom)
    (hi : ∀ (k : Idx i) (l : Idx j),
      e.hom ≫ₐ C.arrays.map (iota (pair k l)) =
        (A.arrays.map (iota k) ⊗ₐ B.arrays.map (iota l)) ≫ₐ d.hom) :
    (act e (x.tensor y)).expand (Mat.prod i j) =
      act d ((x.expand i).tensor (y.expand j)) := by
  suffices Expands (A := C) (d := Mat.prod i j) (act e (x.tensor y))
      (act d ((x.expand i).tensor (y.expand j))) from
    (expands _ _).unique this
  constructor
  · intro u
    induction u using Mat.prodCases with | _ k l =>
      exact (((x.expands i).pr k).tensor ((y.expands j).pr l)).act d e (hp k l)
  · intro u
    induction u using Mat.prodCases with | _ k l =>
      exact (((x.expands i).iota k).tensor ((y.expands j).iota l)).act e d (hi k l)

theorem Admits.whiskerRight (hf : x.Admits y f) (z : v.Lat C) :
    (x.tensor z).Admits (y.tensor z) (f ▷ₐ C.inB) :=
  hf.tensor (admits_aid.mpr le_rfl)

theorem expand_act_tensor_right (x : v.Lat A) (y : v.Lat B)
    (e : IsoA (A.inB ⊗ₒ B.inB) C.inB) (i : Mat) :
    (act e (x.tensor y)).expand i =
      act (liftRight A.arrays C.arrays e i) ((x.expand i).tensor y) := by
  let d := liftRight A.arrays C.arrays e i
  suffices Expands (A := C) (d := i) (act e (x.tensor y))
      (act d ((x.expand i).tensor y)) from
    (expands _ _).unique this
  constructor
  · intro u
    exact (((x.expands i).pr u).whiskerRight y).act d e
      (liftRight_pr A.arrays C.arrays e u)
  · intro u
    have h := liftRight_nat A.arrays C.arrays e (iota u)
    erw [liftRight_one] at h
    exact (((x.expands i).iota u).whiskerRight y).act e d h.symm

set_option backward.isDefEq.respectTransparency.types false in
theorem expand_lat (p : Port A.inB C.inB) (x : v.Lat A) (i : Mat) :
    (p.lat x).expand i =
      (liftPort A.arrays C.arrays p i).lat (x.expand i) := by
  obtain ⟨B,e,rfl⟩ := p.exists_mk
  let P := (show R.Bundle from B)
  let d := liftRight A.arrays C.arrays e i
  calc
    _ = (act e (x.tensor (0 : v.Lat P))).expand i :=
      congrArg (fun u : v.Lat C => u.expand i) (Port.lat_mk P e x)
    _ = act d ((x.expand i).tensor (0 : v.Lat P)) := expand_act_tensor_right ..
    _ = (Port.mk B d).lat (x.expand i) := (Port.lat_mk P d (x.expand i)).symm
    _ = _ :=
      congrArg (fun p : Port (A.arrays i) (C.arrays i) => p.lat (x.expand i))
        (liftPort_mk A.arrays C.arrays e i).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
