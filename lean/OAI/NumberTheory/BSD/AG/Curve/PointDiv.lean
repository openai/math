module
public import OAI.NumberTheory.BSD.AG.Curve.Model
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Rel.Pic

/-!
# Point divisors in the internal model

We use the universal characterization that the section has exactly
the graph of the point as its zero locus (including on all local
ring tests). The CartierAPI gap is the proof obligation for:
existence over good affine bases; Cartier property over good bases.

We also discharge the public DivisorAPI gap up to these obligations
and the model identification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo} {A B : Type} [CommRing A] [CommRing B] {S T : Space} {R : LR}

namespace Model

/-- A section vanishing precisely along the given graph. -/
structure PointDiv (m : Model E) (p : Hom S m.C)
    (L : Line (m.over S)) (s : Val (m.over S)) : Prop where
  isSection : L.Section s
  zeros {R : LR} (q : m.over S R) : s q = 0 ↔ q.2 = p q.1

class CartierAPI : Prop where
  exists_div {E : Geo} (m : Model E) {A : Type} [CommRing A] [Smooth E A]
      (p : Hom (Spec A) m.C) :
    ∃ L s, m.PointDiv p L s
  cartier_pow {E : Geo} {m : Model E} {S : Space} (h : GoodOn E S)
      {p : Hom S m.C} {L : Line (m.over S)} {s : Val (m.over S)}
      (hs : m.PointDiv p L s) (n : ℕ) :
    (n • L).Cartier (s^n)

variable {m : Model E} {p : Hom S m.C}
  {L M : Line (m.over S)} {s t : Val (m.over S)}

namespace PointDiv

theorem vanishes (hs : m.PointDiv p L s) : (m.graph p).val s = 0 :=
  Val.ext _ _ (fun q => (hs.zeros (m.graph p q)).mpr rfl)

theorem bc (hs : m.PointDiv p L s) (g : Hom T S) :
    m.PointDiv (p.comp g) (L.pull (m.bc g)) ((m.bc g).val s) :=
  ⟨hs.isSection.pull _, fun q => hs.zeros (m.bc g q)⟩

theorem iso (hs : m.PointDiv p L s) (e : L.Iso M) : m.PointDiv p M (e.val * s) :=
  ⟨e.transport hs.isSection, fun q =>
    (e.isUnit.map (Val.eval q)).mul_right_eq_zero.trans (hs.zeros q)⟩

theorem point (hs : m.PointDiv p L s) {q : Hom S m.C}
    (hq : (m.graph q).val s = 0) : q = p :=
  Hom.ext _ _ (fun x => (hs.zeros (m.graph q x)).mp (congrArg (Val.eval x) hq))

variable [CartierAPI]

theorem cartier (hs : m.PointDiv p L s) (h : GoodOn E S) : L.Cartier s := by
  simpa using CartierAPI.cartier_pow h hs 1

theorem divide (hs : m.PointDiv p L s) (h : GoodOn E S) (ht : M.Section t)
    (hz : (m.graph p).val t = 0) :
    ∃ u, (M-L).Section u ∧ t = s*u := by
  refine (hs.cartier h).divide ht ?_
  rintro R ⟨x,q⟩ hq
  obtain rfl : q = p x := (hs.zeros _).mp hq
  exact congrArg (Val.eval x) hz

theorem isomorphic (hs : m.PointDiv p L s) (ht : m.PointDiv p M t)
    (h : GoodOn E S) :
    ∃ e : L.Iso M, e.val * s = t := by
  obtain ⟨u,hu,eu⟩ := hs.divide h ht.isSection ht.vanishes
  obtain ⟨v,hv,ev⟩ := ht.divide h hs.isSection hs.vanishes
  have huv := hu.mul hv
  rw [sub_add_sub_cancel, sub_self] at huv
  have e : u*v = 1 := (hs.cartier h).cancel huv .one (by
    rw [← mul_assoc, ← eu, ← ev, mul_one])
  exact ⟨⟨⟨u,v,e,(mul_comm _ _).trans e⟩,hu⟩,(mul_comm _ _).trans eu.symm⟩

theorem cl_eq (hs : m.PointDiv p L s) (ht : m.PointDiv p M t) (h : GoodOn E S) :
    Pic.cl L = Pic.cl M :=
  (hs.isomorphic ht h).choose.cl_eq

end PointDiv

variable (m)

theorem thetaDiv (S : Space) :
    m.PointDiv (m.zero S) (m.thetaO S) (m.zO S) :=
  ⟨m.section_zO S, fun q => m.z_zero q.2⟩

def chosenDiv (p : Hom S m.C) : Line (m.over S) × Val (m.over S) :=
  Classical.epsilon (fun d => m.PointDiv p d.1 d.2)

/-- The line of a point (use over good affine base). -/
@[irreducible] def divisor (p : Hom S m.C) : Line (m.over S) :=
  (m.chosenDiv p).1

/-- Its section cutting out the graph. -/
@[irreducible] def equation (p : Hom S m.C) : Val (m.over S) :=
  (m.chosenDiv p).2

/-- Class of a point. -/
def cp (p : Hom S m.C) : Pic (m.over S) :=
  Pic.cl (m.divisor p)

variable [CartierAPI]

theorem thetaCartier (h : GoodOn E S) :
    (m.thetaO S).Cartier (m.zO S) :=
  (m.thetaDiv S).cartier h

theorem divide (h : GoodOn E S) (ht : M.Section t)
    (hz : (m.origin S).val t = 0) :
    ∃ u, (M - m.thetaO S).Section u ∧ t = m.zO S * u :=
  (m.thetaDiv S).divide h ht hz

variable [Smooth E A]

theorem pointDiv (p : Hom (Spec A) m.C) :
    m.PointDiv p (m.divisor p) (m.equation p) := by
  obtain ⟨L,s,h⟩ := CartierAPI.exists_div m p
  unfold divisor equation chosenDiv
  exact Classical.epsilon_spec (p := fun d : _ × _ => m.PointDiv p d.1 d.2) ⟨⟨L,s⟩,h⟩

theorem PointDiv.cl {m : Model E} {p : Hom (Spec A) m.C}
    {L : Line (m.over (Spec A))} {s}
    (hs : m.PointDiv p L s) :
    Pic.cl L = m.cp p :=
  hs.cl_eq (m.pointDiv p) (good_spec E A)

theorem cl_cp {p : Hom (Spec A) m.C} {L : Line (m.over (Spec A))} :
    Pic.cl L = m.cp p ↔ ∃ s, m.PointDiv p L s := by
  refine ⟨fun h => ?_, by rintro ⟨s,hs⟩; exact hs.cl⟩
  obtain ⟨e⟩ := Pic.cl_eq.mp h.symm
  exact ⟨_,(m.pointDiv p).iso e⟩

@[simp] theorem cp_zero : m.cp (m.zero (Spec A)) = Pic.cl (m.thetaO (Spec A)) :=
  (m.thetaDiv _).cl.symm

@[simp] theorem cp_pull (p : Hom (Spec A) m.C) (g : Hom (Spec B) (Spec A)) :
    Pic.pull (m.bc g) (m.cp p) = m.cp (p.comp g) := by
  have := (good_spec E A).smooth g
  exact ((m.pointDiv p).bc g).cl

theorem point_eval [Smooth E R] (p : m.C R) (q : m.C R) :
    m.equation (test p) (m.atPt q) = 0 ↔ q = p := by
  rw [(m.pointDiv _).zeros]
  change q = test p (RingHom.id _) ↔ _
  rw [test_id]

theorem divide_eval [Smooth E R] (p : m.C R) {L : Line (m.over (Spec R))} {s}
    (hs : L.Section s) (hz : s (m.atPt p) = 0) :
    ∃ u, (L - m.divisor (test p)).Section u ∧ s = m.equation (test p)*u :=
  (m.pointDiv _).divide (good_spec E _) hs
    (section_zero_local (hs.pull _) (by simpa [atPt] using hz))

end Model

theorem public_pointDiv [CoordAPI] [ThetaAPI] (f : Hom S (Curve E)) :
    (publicModel E).PointDiv f (pointLine f) (pointZ f) :=
  ⟨section_pointZ f, fun _ => pointZ_zero_iff _ _⟩

theorem divisorAPI [Model.CartierAPI] [CoordAPI] [ThetaAPI] : DivisorAPI :=
  ⟨fun h f => (public_pointDiv f).cartier h⟩

end OAI.NumberTheory.BSD.AG.Curve
