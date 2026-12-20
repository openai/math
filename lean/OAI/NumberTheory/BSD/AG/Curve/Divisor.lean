module
public import OAI.NumberTheory.BSD.AG.Curve.Theta

/-!
# Point divisors

* `Line.Cuts`, `Line.Cartier`: multiplication/divisibility properties of
  a section.
* `Curve.pointLine`, `Curve.pointZ`: the line and section shifted from the
  origin to any relative point.
* `Curve.DivisorAPI`: Cartier property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Line

variable {X : Space}

/-- A section that tests divisibility on all other sections: vanishing
on all local points of its zero locus suffices to have a unique division. -/
structure Cuts (D : Line X) (s : Val X) : Prop where
  isSection : D.Section s
  cancel {L : Line X} {t u : Val X} :
    L.Section t → L.Section u → s*t = s*u → t = u
  divide {L : Line X} {t : Val X} :
    L.Section t → (∀ ⦃R : LR⦄ (x : X R), s x = 0 → t x = 0) →
      ∃ u, (L-D).Section u ∧ t = s*u

/-- A Cartier section in the sense that the cuts property also holds
on all opens. -/
structure Cartier (D : Line X) (s : Val X) : Prop extends Cuts D s where
  on_open (U : Open X) : Cuts (D.pull U.incl) (U.incl.val s)

namespace Cuts

variable {D L : Line X} {s t u : Val X}

theorem cancel_right (h : Cuts D s) (ht : L.Section t) (hu : L.Section u)
    (e : t*s = u*s) : t = u :=
  h.cancel ht hu (by rw [mul_comm s, e, mul_comm u])

theorem eq_zero (h : Cuts D s) (ht : L.Section t) (e : s*t = 0) : t = 0 :=
  h.cancel ht (L.section_zero) (by rwa [mul_zero])

theorem unique (h : Cuts D s) (ht : L.Section t)
    (hz : ∀ ⦃R : LR⦄ (x : X R), s x = 0 → t x = 0) :
    ∃! u, (L-D).Section u ∧ t = s*u := by
  obtain ⟨u,hu,rfl⟩ := h.divide ht hz
  exact ⟨u,⟨hu,rfl⟩,fun _ hv => h.cancel hv.1 hu hv.2.symm⟩

theorem cancel_pow (h : Cuts D s) (n : ℕ) (ht : L.Section t) (hu : L.Section u)
    (e : s^n*t = s^n*u) : t = u := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at e
    exact ih (h.cancel ((h.isSection.pow n).mul ht) ((h.isSection.pow n).mul hu) e)

end Cuts
end OAI.NumberTheory.BSD.AG.Line

namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits.EC (Geo)

variable {E : Geo} {S T : Space} {R : LR}

@[implicit_reducible]
def ZOver (E : Geo) (S : Space) : Val (Curve.over E S) :=
  (Hom.snd _ _).val (Z E)

@[simp] theorem ZOver_apply (p : Curve.over E S R) : ZOver E S p = Z E p.2 := rfl

theorem section_ZOver [ThetaAPI] (E : Geo) (S : Space) :
    (θOver E S).Section (ZOver E S) :=
  section_pull_Z _

@[implicit_reducible]
def pointLine (f : Hom S (Curve E)) : Line (Curve.over E S) :=
  (θ E).pull (Hom.snd _ _ - f.comp (Hom.fst _ _))

@[implicit_reducible]
def pointZ (f : Hom S (Curve E)) : Val (Curve.over E S) :=
  (Hom.snd _ _ - f.comp (Hom.fst _ _)).val (Z E)

@[simp] theorem pointZ_apply (f : Hom S (Curve E)) (p : Curve.over E S R) :
    pointZ f p = Z E (p.2 - f p.1) := rfl

theorem section_pointZ [ThetaAPI] (f : Hom S (Curve E)) :
    (pointLine f).Section (pointZ f) :=
  section_pull_Z _

theorem pointZ_zero_iff [CoordAPI] (f : Hom S (Curve E)) (p : Curve.over E S R) :
    pointZ f p = 0 ↔ p.2 = f p.1 := by simp [sub_eq_zero]

@[simp] theorem pointLine_graph (f g : Hom S (Curve E)) :
    (pointLine f).pull (graph g) = (θ E).pull (g - f) := rfl

@[simp] theorem pointLine_bc (g : Hom S T) (f : Hom T (Curve E)) :
    (pointLine f).pull (bc E g) = pointLine (f.comp g) := rfl

theorem pointLine_eq (f : Hom S (Curve E)) :
    pointLine f = (θOver E S).pull (shift (-f)) := by
  rw [pointLine, sub_eq_add_neg]; rfl

theorem pointZ_eq (f : Hom S (Curve E)) :
    pointZ f = (shift (-f)).val (ZOver E S) := by
  rw [pointZ, sub_eq_add_neg]; rfl

@[simp] theorem pointLine_zero :
    pointLine (0 : Hom S (Curve E)) = θOver E S := by simp [pointLine_eq]

@[simp] theorem pointZ_zero :
    pointZ (0 : Hom S (Curve E)) = ZOver E S := by
  rw [pointZ_eq, neg_zero, shift_zero]; rfl

@[simp] theorem pointLine_shift (f g : Hom S (Curve E)) :
    (pointLine f).pull (shift g) = pointLine (f-g) := by
  rw [pointLine_eq, ← Line.pull_comp, shift_shift, pointLine_eq, neg_sub, sub_eq_add_neg]

class DivisorAPI : Prop where
  point {E : Geo} {S : Space} (h : GoodOn E S) (f : Hom S (Curve E)) :
    (pointLine f).Cartier (pointZ f)

variable [DivisorAPI]

theorem cartier_Z (h : GoodOn E S) : (θOver E S).Cartier (ZOver E S) := by
  simpa using DivisorAPI.point h 0

variable [CoordAPI]
variable {L : Line (Curve.over E S)} {t : Val (Curve.over E S)}

theorem divide_point (h : GoodOn E S) (f : Hom S (Curve E)) (ht : L.Section t)
    (hz : (graph f).val t = 0) :
    ∃ u, (L - pointLine f).Section u ∧ t = pointZ f * u := by
  apply (DivisorAPI.point h f).divide ht
  rintro R ⟨s,p⟩ e
  have : p = f s := (pointZ_zero_iff ..).mp e
  subst p
  exact congrArg (Val.eval s) hz

theorem divide_Z (h : GoodOn E S) (ht : L.Section t)
    (hz : (origin E S).val t = 0) :
    ∃ u, (L - θOver E S).Section u ∧ t = ZOver E S * u := by
  simpa using divide_point h 0 ht hz

end OAI.NumberTheory.BSD.AG.Curve

namespace OAI.NumberTheory.BSD.AG

/-- A section on Spec of a local ring vanishes if it vanishes at its point. -/
theorem Curve.section_zero_local {R : LR} {L : Line (Spec R)} {t : Val (Spec R)}
    (ht : L.Section t) (h : t (RingHom.id R : Spec R R) = 0) : t = 0 := by
  let p : Point (Spec R) := ⟨R,RingHom.id R⟩
  let u := (L.frame p)⁻¹
  obtain ⟨U,hp,hU⟩ := ht p
  obtain ⟨a,ha,ha'⟩ := principal_at U.2 p hp
  obtain ⟨b,hb⟩ := reg_iff.mp hU
    (U.lift (Hom.id _) (fun q => ha' q ((show IsUnit a from ha).map q.x)))
  change ∀ (R' : LR) (i : Spec R R'), u.val i * t i = i b at hb
  have z : b = 0 := by
    have := hb R (RingHom.id R)
    simpa [h] using this.symm
  refine Val.ext _ _ (fun {R} i => ?_)
  have hi : IsUnit (u.val i) := u.isUnit.map (Val.eval i)
  change t i = 0
  exact hi.mul_right_eq_zero.mp (by rw [hb, z, map_zero])

namespace Curve

open RankCircuits.EC (Geo)

theorem divide_atPt [DivisorAPI] [CoordAPI]
    {R : LR} {E : Geo} [Smooth E R]
    {L : Line (Curve.over E (Spec R))} {t : Val (Curve.over E (Spec R))}
    (p : Curve E R) (ht : L.Section t) (h : t (atPt p) = 0) :
    ∃ u, (L - pointLine (test p)).Section u ∧ t = pointZ (test p) * u :=
  divide_point (good_spec E R) _ ht
    (section_zero_local (ht.pull _) (by simpa [atPt] using h))

end Curve
end OAI.NumberTheory.BSD.AG
