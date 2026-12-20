module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial

/-!
# Detection after restriction

Detect H¹ classes in a subbundle via restriction of a short exact sequence.
-/

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {A B C : X.Mod} {i : A.Hom B} {p : B.Hom C}

private lemma sq (i : A.Hom B) (f : Y ⟶ X) :
    (A.unit f).postcomp (i.pb f) = (B.unit f).precomp i := by
  ext y m
  exact i.pb_unit f y m

public lemma ShortExact.injective_pull_H (h : ShortExact i p) (hc : C.VB)
    (f : Y ⟶ X) {n m : ℤ} (e : n+1 = m)
    (ha : Subsingleton (A.H m)) (hs : Surjective ((C.unit f).H n)) :
    Injective ((i.pb f).H m) := by
  have h' := h.pb hc f
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  obtain ⟨y,rfl⟩ := (h'.les.left e x).mp hx
  obtain ⟨z,rfl⟩ := hs y
  rw [h.conn_arrow h' _ _ _ (sq i f) (sq p f), Subsingleton.elim (h.conn e z) 0, map_zero]

public lemma Hom.injective_H_of_square {M N : X.Mod} {j : M.Hom N}
    (e : A.Equiv M) (d : B.Equiv N) (h : j.comp e.toHom = d.toHom.comp i)
    {n : ℤ} (hi : Injective (i.H n)) :
    Injective (j.H n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (e.toHom.bijective_H (fun z => (e z).bijective) n).surjective x
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, h, Hom.comp_H,
      AddMonoidHom.comp_apply,
      map_eq_zero_iff _ (d.toHom.bijective_H (fun z => (d z).bijective) n).injective,
      map_eq_zero_iff _ hi] at hx
  rw [hx,map_zero]

public lemma Hom.injective_H_of_pb {M N : Y.Mod} {j : M.Hom N}
    {f : Y ⟶ X} {u : Map f.map𝒪 A M} {v : Map f.map𝒪 B N}
    (hu : u.IsBC) (hv : v.IsBC) (h : ∀ y x, j y (u y x) = v y (i (f y) x))
    {n : ℤ} (hi : Injective ((i.pb f).H n)) :
    Injective (j.H n) := by
  refine Hom.injective_H_of_square hu.pbEquiv hv.pbEquiv ?_ hi
  refine (A.isBC_unit f).ext_hom fun y x => ?_
  change j y (hu.pbEquiv y (A.unit f y x)) = hv.pbEquiv y (i.pb f y (A.unit f y x))
  rw [hu.pbEquiv_unit, h, i.pb_unit, hv.pbEquiv_unit]

end OAI.NumberTheory.Transcendence.ModSh
