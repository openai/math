module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChange

/-! Vanishing of a cohomology class upon pullback. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}
variable {A : AbSh S} {B : AbSh T}

lemma AbSh.Arrow.IsPull.single {u : A.Arrow B} (h : u.IsPull) (n : ℤ) :
    (u.single n).IsPull :=
  fun p i => ⟨Cx.single.map_f_injective n i _ (h p).1, Cx.single.map_f_surjective n i _ (h p).2⟩

namespace Geom

lemma Compare.arrow_H {f : Geom T S} (c : f.Compare (A.single 0))
    (u : A.Arrow B) (e : u.base = f) (h : u.IsPull) (i : ℤ) :
    Bijective (u.H i) :=
  c.arrow (u.single 0) e (h.single 0) i

variable {i : ℤ}

def Vanishes (f : Geom T S) (x : A.H i) : Prop :=
  (f.pullAbArrow A).H i x = 0

namespace Vanishes

variable {f : Geom T S} {x : A.H i}

private lemma apply_of_arrow {R : Site} {C : AbSh R}
    (u : A.Arrow B) (hu : u.IsPull) (h : u.H i x = 0)
    (v : A.Arrow C) (g : Geom R T) (e : v.base = u.base.comp g) :
    v.H i x = 0 := by
  rw [← hu.factor_comp v g e, AbSh.Arrow.comp_H, AddMonoidHom.comp_apply, h, map_zero]

lemma apply_comp {C : AbSh R} (h : f.Vanishes x)
    (v : A.Arrow C) (g : Geom R T) (e : v.base = f.comp g) :
    v.H i x = 0 :=
  apply_of_arrow _ (f.isPull_pullAbArrow A) h v g e

lemma apply (h : f.Vanishes x) (v : A.Arrow B) (e : v.base = f) :
    v.H i x = 0 :=
  h.apply_comp v (.id _) (e.trans (comp_id _).symm)

lemma of_arrow (u : A.Arrow B) (hu : u.IsPull) (e : u.base = f) (h : u.H i x = 0) :
    f.Vanishes x :=
  apply_of_arrow u hu h (f.pullAbArrow A) (.id _) (e.symm.trans (comp_id _).symm)

lemma iff_arrow (u : A.Arrow B) (hu : u.IsPull) (e : u.base = f) :
    f.Vanishes x ↔ u.H i x = 0 :=
  ⟨(·.apply u e), of_arrow u hu e⟩

lemma of_eq_zero (f : Geom T S) (h : x = 0) : f.Vanishes x :=
  h ▸ map_zero _

lemma id : (Geom.id S).Vanishes x ↔ x = 0 := by
  rw [iff_arrow (f := .id S) (.id A) AbSh.Arrow.isPull_id rfl, AbSh.Arrow.id_H]; rfl

lemma comp (h : f.Vanishes x) (g : Geom R T) : (f.comp g).Vanishes x :=
  h.apply_comp _ g rfl

lemma arrow {g : Geom R T} (u : A.Arrow B) (h : (u.base.comp g).Vanishes x) :
    g.Vanishes (u.H i x) := by
  simpa only [Vanishes, AbSh.Arrow.comp_H, AddMonoidHom.comp_apply] using
    h.apply ((g.pullAbArrow B).comp u) rfl

lemma arrow_iff (g : Geom R T) (u : A.Arrow B) (hu : u.IsPull) :
    g.Vanishes (u.H i x) ↔ (u.base.comp g).Vanishes x := by
  refine ((iff_arrow ((g.pullAbArrow B).comp u)
    ((g.isPull_pullAbArrow B).comp hu) rfl).trans ?_).symm
  rw [AbSh.Arrow.comp_H]; rfl

lemma map {A' : AbSh S} (h : f.Vanishes x) (u : A.Hom A') :
    f.Vanishes (u.H i x) := by
  rw [← u.arrow_H]
  apply arrow
  rwa [show u.arrow.base = Geom.id S from rfl, id_comp]

lemma map_iff {A' : AbSh S} (u : A.Hom A') (hu : ∀ p, Bijective (u.app p)) :
    f.Vanishes (u.H i x) ↔ f.Vanishes x := by
  rw [← u.arrow_H, arrow_iff f u.arrow hu,
    show u.arrow.base = Geom.id S from rfl, id_comp]

lemma of_compare (h : f.Vanishes x) (c : f.Compare (A.single 0)) : x = 0 :=
  (c.arrow_H _ rfl (f.isPull_pullAbArrow A) i).1 (h.trans (map_zero _).symm)

lemma of_comp {g : Geom R T} (h : (f.comp g).Vanishes x)
    (c : g.Compare ((f.pullAb A).single 0)) : f.Vanishes x :=
  (arrow (f.pullAbArrow A) h).of_compare c

end Vanishes
end Geom
end OAI.NumberTheory.Transcendence
