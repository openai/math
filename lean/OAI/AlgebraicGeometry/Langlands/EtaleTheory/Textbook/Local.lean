module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ShStalk

/-!
# From local quasi-isomorphism to local exactness

Cycles in a resolution of constant coefficients locally come from the
previous term, or from constants at degree zero.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Local

open Function CategoryTheory Site

set_option autoImplicit false

variable {S : Site} {X : Spc} {M : Ab} {B : Coeff X}

private lemma kill (p : S.Pt X) {i} {c : B.Ob.H i}
    (h : (B.η S p.x).H i c = 0) :
    ∃ N : S.Nhd p.x, (B.ρ N.u).H i c = 0 := by
  obtain ⟨N, f, hf⟩ := ((B.colim S p.x).H i).kill (i := Nhd.self S p.x) c h
  have : f = N.fromSelf := Nhd.Hom.ext f.over
  subst f
  exact ⟨N, hf⟩

variable (S X M)

abbrev A := (Sh.const S X M).psh.one

def constants : M →+ (A S X M).Ob.X 0 where
  toFun m := ⟨fun _ => m, Sh.const_mem S _ m⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {S X}

private lemma bijective_constants (p : S.Pt X) :
    let C := A S X M
    Bijective fun m => (C.η S p.x).H 0 (C.Ob.cls (constants S X M m) rfl) := by
  let C := A S X M
  let r := fun c => (Sh.const S X M).atPoint p ((C.stalk S p.x).H0 c)
  have inj : Injective r :=
    ((Sh.const S X M).injective_atPoint p).comp (Cx.H0_inj _)
  have e (m) : r ((C.η S p.x).H 0 (C.Ob.cls (constants S X M m) rfl)) = m :=
    (Sh.const S X M).atPoint_eval (S.id X) p (constants S X M m)
  exact ⟨LeftInverse.injective e, fun c => ⟨r c, inj (e _)⟩⟩

variable {M} (f : (A S X M).Hom B)

def unit : M →+ B.Ob.X 0 := (f.atX.f 0).comp (constants S X M)

lemma closed (m) : B.Ob.d 0 (unit f m) = 0 :=
  f.atX.cocycle rfl

lemma pull {Y} (u : Y ⟶ X) (m) :
    (B.ρ u).f 0 (unit f m) = (f.app u).f 0 (constants S Y M m) :=
  f.natural (𝟙 X) u 0 (constants S X M m)

variable {f} (h : f.Local S) (p : S.Pt X)
include h

private lemma bijective_unit :
    Bijective fun m => (B.η S p.x).H 0 (B.Ob.cls (unit f m) (closed ..)) := by
  refine (congrArg Bijective ?_).mp ((h p 0).comp (bijective_constants M p))
  funext m
  simp only [comp_apply, Cx.Hom.H_cls]
  exact Cx.cls_congr _ (f.stalk_germ (Nhd.self S p.x) 0 (constants S X M m))

include p in
lemma injective : Injective (unit f) :=
  fun _ _ e => (bijective_unit h p).1 (congrArg _ (B.Ob.cls_congr e))

lemma exact_zero {x} (hx : B.Ob.d 0 x = 0) :
    ∃ (N : S.Nhd p.x) (m : M),
      (f.app N.u).f 0 (constants S N.U M m) = (B.ρ N.u).f 0 x := by
  obtain ⟨m, e⟩ := (bijective_unit h p).2 ((B.η S p.x).H 0 (B.Ob.cls x hx))
  obtain ⟨N, d⟩ := kill p (c := B.Ob.cls _ (closed f m) - B.Ob.cls x hx)
    (by rw [map_sub, sub_eq_zero]; exact e)
  refine ⟨N, m, ?_⟩
  rw [map_sub, sub_eq_zero] at d
  rw [← pull]
  exact congrArg (B.val N.u).H0 d

lemma exact_succ {i x} (hx : B.Ob.d (i+1) x = 0) :
    ∃ (N : S.Nhd p.x) (y : (B.val N.u).X i),
      (B.val N.u).d i y = (B.ρ N.u).f (i+1) x := by
  obtain ⟨N, e⟩ := kill p (c := B.Ob.cls x hx) (by
    let : Subsingleton (((A S X M).stalk S p.x).X (i+1)) := Psh.one_local_succ S _ p i
    let := ((A S X M).stalk S p.x).subsingleton (i+1)
    exact ((h p (i+1)).2.subsingleton).allEq _ _)
  rw [Cx.Hom.H_cls] at e
  exact ⟨N, Cx.exact_of_cls _ e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Local
