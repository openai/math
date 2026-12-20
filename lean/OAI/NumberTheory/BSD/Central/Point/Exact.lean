module

public import OAI.NumberTheory.BSD.Central.Point.Basic
public import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Exact sequences of bundles specialize to exact sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj Function

variable {A : AC} [A.Tensor] (P : A.Point)

section

variable {X Y Z : A.C.Obj}

theorem vol_tf (h : TF X) :
    (P.F.obj X).vol = X.vol := by
  let B := Bundle.mkObj A X h
  exact (P.link B).iso.vol_eq.trans ((P.vol_obj B).trans B.vol_obj.symm)

theorem vol_link {x : P.D.Obj} (l : P.F.Link X x) (h : TF X) : x.vol = X.vol :=
  l.iso.vol_eq.symm.trans (P.vol_tf h)

theorem short_tf {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    {x y z : P.D.Obj} {l : P.F.Link X x} {m : P.F.Link Y y} {n : P.F.Link Z z}
    {f' : x ⟶ₒ y} {g' : y ⟶ₒ z}
    (hf : l.relHom m f f') (hg : m.relHom n g g')
    (hY : TF Y) (hZ : TF Z) (h : f.Short g) : f'.Short g' := by
  have hr := hf.rexact hg h.rexact
  refine ⟨Hom.rk_eq_src.mp ?_, hr⟩
  have hX := hY.of_injective f h.injective
  rw [Hom.rk_eq, hr.exact.range, Hom.len_ker_eq_sub, Hom.rk_of_surjective hr.surjective,
    P.vol_link l hX, P.vol_link m hY, P.vol_link n hZ, h.vol, add_sub_cancel_right]

theorem map_short_tf {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hY : TF Y) (hZ : TF Z) (h : f.Short g) :
    (P.F.map f).Short (P.F.map g) :=
  P.short_tf (P.F.root_rel_map f) (P.F.root_rel_map g) hY hZ h

end

section

variable {B C D : A.Bundle} {f : B ⟶ᵦ C} {g : C ⟶ᵦ D}

theorem map_short (h : f.obj.Short g.obj) :
    (P.map f).Short (P.map g) :=
  P.short_tf (P.rel_map f) (P.rel_map g) C.free D.free h

theorem map_rexact (h : f.obj.RExact g.obj) :
    (P.map f).RExact (P.map g) :=
  (P.rel_map f).rexact (P.rel_map g) h

theorem map_surjective (h : Surjective f.obj) : Surjective (P.map f) :=
  (P.rel_map f).surjective h

end

section

variable (B : A.Bundle) (X : B.Cut) (h : B.Good X)

theorem short :
    (P.map (B.incl X h)).Short (P.map (B.proj X h)) :=
  P.map_short (B.short X h)

@[simp] theorem range_map_incl :
    (P.map (B.incl X h)).range = P.spec B X := by
  have e := P.map_spec_of_injective (P.short B X h).injective ⊤
  rw [P.spec_top, Hom.map_top, Hom.map_top, show (B.incl X h).fiber.range = X from X.range_incl]
    at e
  exact e

@[simp] theorem ker_map_proj :
    (P.map (B.proj X h)).ker = P.spec B X :=
  (P.short B X h).exact.range.symm.trans (P.range_map_incl B X h)

include h in
theorem cut_sat :
    (P.link B).cut (B.sat X) = P.spec B X := by
  have e : (P.link (B.sub X h)).map (P.link B) (B.sat X).incl = P.map (B.incl X h) :=
    P.rel_map (B.incl X h)
  rw [(P.link B).cut_eq_map_incl (P.link (B.sub X h)), e, P.range_map_incl]

/-- Comparison isomorphism for a rational subbundle. -/
def subIso :
    P.obj (B.sub X h) ≅ₒ (P.spec B X).sub :=
  Hom.subIso _ (P.short B X h).injective (P.range_map_incl B X h)

theorem incl_subIso :
    (P.spec B X).incl ∘ₒ (P.subIso B X h).hom = P.map (B.incl X h) := rfl

/-- Comparison isomorphism for a rational quotient bundle. -/
def quotIso :
    P.obj (B.quot X h) ≅ₒ (P.spec B X).quot :=
  (Hom.quotIso _ (P.short B X h).surjective (P.ker_map_proj B X h)).symm

theorem quotIso_proj :
    (P.quotIso B X h).hom ∘ₒ P.map (B.proj X h) = (P.spec B X).proj := by
  apply Hom.ext
  intro a
  change (P.quotIso B X h) (P.map (B.proj X h) a) = _
  rw [← Hom.quotIso_proj _ (P.short B X h).surjective (P.ker_map_proj B X h)]
  exact Iso.symm_apply_apply ..

end

end OAI.NumberTheory.BSD.AC.Point
