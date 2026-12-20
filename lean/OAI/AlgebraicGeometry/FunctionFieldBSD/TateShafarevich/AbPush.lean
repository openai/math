module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Vanish
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushBC

/-! API for direct images of abelian sheaves. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S T R : Site}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R}

namespace Geom

@[implicit_reducible]
def counitAbArrow (f : Geom T S) (B : AbSh T) : (f.pushAb B).Arrow B :=
  .ofHom f (f.counitAb B)

@[simp] lemma counitAbArrow_base (f : Geom T S) (B : AbSh T) :
    (f.counitAbArrow B).base = f := rfl

lemma isPush_counitAbArrow (f : Geom T S) (B : AbSh T) :
    (f.counitAbArrow B).IsPush :=
  f.isPush_counit B.sheets

end Geom

namespace AbSh.Arrow

lemma isPush_id : (id A).IsPush :=
  (Geom.isPush_id_iff _).mpr (fun _ => bijective_id)

namespace IsPush

variable {u : B.Arrow C}

lemma comp_iff (h : u.IsPush) (v : A.Arrow B) :
    (u.comp v).IsPush ↔ v.IsPush :=
  Geom.IsPush.comp_iff h _ _ fun _ _ => rfl

lemma comp (h : u.IsPush) {v : A.Arrow B} (hv : v.IsPush) : (u.comp v).IsPush :=
  (h.comp_iff v).mpr hv

lemma cancel (h : u.IsPush) {v w : A.Arrow B} (b : v.base = w.base)
    (e : u.comp v = u.comp w) : v = w := by
  obtain ⟨f, a, ha⟩ := v
  obtain ⟨f', b', hb⟩ := w
  obtain rfl : f = f' := b
  let x : (f.pullAb A).sheets.Hom B.sheets := ⟨fun p => a p, ha⟩
  let y : (f.pullAb A).sheets.Hom B.sheets := ⟨fun p => b' p, hb⟩
  have z : x = y := Geom.IsPush.ext h fun p j =>
    DFunLike.congr_fun (eq_of_heq (app_heq_of_eq e p)) j
  exact ext rfl fun p => heq_of_eq (AddMonoidHom.ext fun j =>
    congrArg (fun w : (f.pullAb A).sheets.Hom B.sheets => w p j) z)

section

variable (h : u.IsPush) (v : A.Arrow C) (g : Geom T S) (e : v.base = g.comp u.base)

include h e

lemma exists_factorHom :
    ∃ m : (g.pullAb A).Hom B, u.comp (ofHom g m) = v := by
  obtain ⟨f,a,ha⟩ := v
  obtain rfl : f = g.comp u.base := e
  rw [Geom.pull_comp] at ha
  let D := g.pullAb A
  let s : (u.base.pullAb D).sheets.Hom C.sheets := ⟨fun p => a p, ha⟩
  let m : D.sheets.Hom B.sheets := Geom.IsPush.lift h s

  have spec (p x) : u.app p (m (u.base p) x) = a p x :=
    Geom.IsPush.lift_apply h s p x
  have add : ∀ p x y, m p (x+y) = m p x + m p y := by
    refine Geom.IsPush.ext₂ h (d := D.sheets) (e := D.sheets)
      (v := fun p x y => m p (x+y)) (w := fun p x y => m p x + m p y)
      ?_ ?_ (fun p x y => ?_)
    · intro _ _ _ hx hy
      exact m.map (hx.add hy)
    · intro _ _ _ hx hy
      exact (m.map hx).add (m.map hy)
    · change u.app p _ = u.app p _
      rw [map_add, spec, spec, spec]
      exact map_add (a p) x y
  exact ⟨⟨fun p => .mk' _ (add p), m.map⟩,
    ext rfl (fun p => heq_of_eq (AddMonoidHom.ext (spec p)))⟩

@[implicit_reducible]
def factor : A.Arrow B :=
  ofHom g (h.exists_factorHom v g e).choose

@[simp] lemma factor_base : (h.factor v g e).base = g := rfl

@[simp] lemma comp_factor : u.comp (h.factor v g e) = v :=
  (h.exists_factorHom v g e).choose_spec

end

variable {D : AbSh T}

def verticalFactor (h : u.IsPush) (v : D.Arrow C) (e : v.base = u.base) : D.Hom B :=
  (h.factor v (.id _) (e.trans (Geom.id_comp _).symm)).vertical rfl

@[simp] lemma comp_verticalFactor (h : u.IsPush) (v : D.Arrow C) (e : v.base = u.base) :
    u.comp (h.verticalFactor v e).arrow = v := by
  rw [verticalFactor, vertical_arrow, comp_factor]

lemma verticalFactor_bijective (h : u.IsPush) {v : D.Arrow C} (hv : v.IsPush)
    (e : v.base = u.base) : ∀ p, Bijective ((h.verticalFactor v e).app p) := by
  have w : (h.verticalFactor v e).arrow.IsPush :=
    (h.comp_iff _).mp (by rw [comp_verticalFactor]; exact hv)
  exact (Geom.isPush_id_iff _).mp w

end IsPush
end AbSh.Arrow

/-! ## Base change -/

namespace CxSh.Arrow

variable {X Y X' Y' : Site} {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}

/-- Across a push-BC square, given the right vertical is push and the top horizontal
is pull, the left vertical is push iff the bottom horizontal is pull. -/
lemma push_iff_pull
    {F : CxSh X} {F' : CxSh X'} {G : CxSh Y} {G' : CxSh Y'}
    {u : G.Arrow F} {v : G'.Arrow F'} {a : F.Arrow F'} {b : G.Arrow G'}
    (hu : u.IsPush) (ha : a.IsPull) (e : a.comp u = v.comp b)
    (eu : u.base = f) (ev : v.base = g) (ea : a.base = j) (eb : b.base = i)
    {w : i.comp g = f.comp j} (bc : Geom.PushBaseChange w F) :
    v.IsPush ↔ b.IsPull := by
  subst f g i j
  let U := u.base.adjoint u rfl
  let V := v.base.adjoint v rfl
  -- As in Radjoint_naturality for derived adjunction.
  have sq : V.arrow.comp b = (a.push _ _ _ w).comp U.arrow := by
    refine v.base.intoPush_ext ?_ ?_
    · exact ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    · unfold U V
      rw [← comp_assoc, Geom.counit_adjoint, ← comp_assoc, counit_push, comp_assoc, Geom.counit_adjoint, e]
  have hb : (V.arrow.comp b).IsPull :=
    sq.symm ▸ (bc.arrow a rfl ha).comp
      (fun p n => isPush_iff_adjoint.mp hu n p)

  rw [isPush_iff_adjoint]
  exact ⟨fun h p n => ((h n p).of_comp_iff' _).mp (hb p n), fun h => fun n p =>
    h.of_comp hb p n⟩

end CxSh.Arrow

namespace AbSh

lemma Hom.isPush_iff {D : AbSh S} (u : A.Hom D) :
    u.arrow.IsPush ↔ ∀ p, Bijective (u.app p) :=
  Geom.isPush_id_iff _

private lemma retract (u : A.Arrow B) (n : ℤ) :
    ((single.val n B n).arrow.comp ((u.single n).term n)).comp
      (single.mk n A).arrow = u :=
  (show ((single.val n B n).arrow.comp ((u.single n).term n)).comp
      (single.mk n A).arrow =
      ((Arrow.id B).comp u).comp (Arrow.id A) from
    Arrow.ext rfl (fun _ => heq_of_eq (AddMonoidHom.ext (fun _ => rfl)))).trans
    (by rw [Arrow.id_comp, Arrow.comp_id])

private lemma val_bij (B : AbSh T) (n : ℤ) (p) :
    Bijective ((single.val n B n).app p) :=
  bijective_iff_has_inverse.mpr ⟨(single.mk n B).app p, fun _ => rfl, fun _ => rfl⟩
private lemma mk_bij (B : AbSh T) (n : ℤ) (p) :
    Bijective ((single.mk n B).app p) :=
  bijective_iff_has_inverse.mpr ⟨(single.val n B n).app p, fun _ => rfl, fun _ => rfl⟩

namespace Arrow

lemma isPush_single (u : A.Arrow B) (n : ℤ) :
    (u.single n).IsPush ↔ u.IsPush := by
  refine ⟨fun h => ?_, (·.single n)⟩
  rw [← retract u n]
  exact (((Hom.isPush_iff _).mpr (val_bij B n)).comp (h n)).comp
    ((Hom.isPush_iff _).mpr (mk_bij A n))

lemma isPull_single (u : A.Arrow B) (n : ℤ) :
    (u.single n).IsPull ↔ u.IsPull := by
  refine ⟨fun h => ?_, (·.single n)⟩
  rw [← retract u n]
  exact .comp (.comp (val_bij B n) (fun p => h p n)) (mk_bij A n)

variable {X Y X' Y' : Site} {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}

lemma push_iff_pull
    {F : AbSh X} {F' : AbSh X'} {G : AbSh Y} {G' : AbSh Y'}
    {u : G.Arrow F} {v : G'.Arrow F'} {a : F.Arrow F'} {b : G.Arrow G'}
    (hu : u.IsPush) (ha : a.IsPull) (e : a.comp u = v.comp b)
    (eu : u.base = f) (ev : v.base = g) (ea : a.base = j) (eb : b.base = i)
    {w : i.comp g = f.comp j} (bc : Geom.PushBaseChange w (F.single 0)) :
    v.IsPush ↔ b.IsPull := by
  rw [← isPush_single v 0, ← isPull_single b 0]
  exact CxSh.Arrow.push_iff_pull (hu.single 0) (ha.single 0)
    (congrArg (single 0) e) eu ev ea eb bc

lemma IsPush.base_change
    {F : AbSh X} {F' : AbSh X'} {G : AbSh Y} {G' : AbSh Y'}
    {u : G.Arrow F} (hu : u.IsPush)
    (a : F.Arrow F') (ha : a.IsPull)
    (b : G.Arrow G') (hb : b.IsPull)
    (eu : u.base = f) (ea : a.base = j) (eb : b.base = i)
    {w : i.comp g = f.comp j} (bc : Geom.PushBaseChange w (F.single 0)) :
    ∃ v : G'.Arrow F', v.base = g ∧ v.IsPush ∧ v.comp b = a.comp u := by
  subst f j i
  exact ⟨hb.factor (a.comp u) g w.symm, rfl,
    (push_iff_pull hu ha (hb.factor_comp (a.comp u) g w.symm).symm rfl rfl rfl rfl bc).mpr hb,
    hb.factor_comp ..⟩

end Arrow
end AbSh
end OAI.NumberTheory.Transcendence
