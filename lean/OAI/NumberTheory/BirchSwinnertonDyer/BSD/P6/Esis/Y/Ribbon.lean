module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Pew.Pew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LocalYoneda

/-!
# Cubic families

A Ribbon presents a projection as a short Weierstrass cubic.
Here we provide the double covering projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Esis.Y

open CategoryTheory BSD.Common BSD.Common.Cubic BSD.Plate

variable {X Z : QP ℚ}

/-- Presentation as a short cubic family over the target. -/
structure Ribbon (q : X ⟶ Z) where
  W {R : Type} [CommRing R] {a : ℚ →+* R} : Z.space.pt a → WeierstrassCurve R
  W_short {R : Type} [CommRing R] {a : ℚ →+* R} (z : Z.space.pt a) : (W z).IsShortNF
  W_map {R S : Type} [CommRing R] [CommRing S] {a : ℚ →+* R} {b : ℚ →+* S}
    (f : R →+* S) (w : f.comp a = b) (z : Z.space.pt a) :
    (W z).map f = W (Z.space.map f w z)
  pt {R : Type} [CommRing R] {a : ℚ →+* R} (x : X.space.pt a) :
    Point (W (q.hom.app a x))
  pt_map {R S : Type} [CommRing R] [CommRing S] {a : ℚ →+* R} {b : ℚ →+* S}
    (f : R →+* S) (w : f.comp a = b) (x : X.space.pt a) :
    (pt (X.space.map f w x)).proj = (pt x).proj.map f
  inj {R : Type} [CommRing R] {a : ℚ →+* R} {x x' : X.space.pt a} :
    q.hom.app a x = q.hom.app a x' → (pt x).proj = (pt x').proj → x = x'
  onto {R : Type} [CommRing R] {a : ℚ →+* R} (z : Z.space.pt a) (p : Point (W z)) :
    ∃ x : X.space.pt a, q.hom.app a x = z ∧ (pt x).proj = p.proj

namespace Ribbon

attribute [instance] W_short

variable {q : X ⟶ Z} (r : Ribbon q)
  {R S : Type} [CommRing R] [CommRing S] {a : ℚ →+* R} {b : ℚ →+* S}

lemma natural (f : R →+* S) (w : f.comp a = b) (x : X.space.pt a) :
    r.pt (X.space.map f w x) =
      (r.pt x).map f (by rw [r.W_map f w, q.hom.naturality]) :=
  Point.ext (r.pt_map f w x)

private theorem exists_line :
    ∃ ℓ : X ⟶ QP.ps ℚ Bool, ∀ {R : Type} [CommRing R] [IsLocalRing R]
      (a : ℚ →+* R) (x : X.space.pt a),
      ℓ.hom.app a x = Pew.ray (r.pt x) := by
  let s : Sketch X.space (QP.ps ℚ Bool).space := {
    apply := fun _ x => Pew.ray (r.pt x)
    natural := by
      intro R S _ _ _ _ a b f w x
      rw [r.natural,Pew.ray_map]
      rfl }
  obtain ⟨f,hf⟩ := s.realize
  exact ⟨⟨f⟩,hf⟩

/-- Projection to the line in the double cover (pair it with the base projection). -/
@[no_expose] def line : X ⟶ QP.ps ℚ Bool := r.exists_line.choose

/-- The double chart expression. -/
def At (x : X.space.pt a) (i : Bool) (t e : R) : Prop :=
  Pew.At (r.pt x) i t e

lemma origin {x : X.space.pt a} (h : r.pt x = Point.origin _) :
    r.At x true 0 0 := by
  unfold At Pew.At
  rw [h, _root_.ite_eq_left rfl]
  exact .inl ⟨0,by simp,by simp, by simpa using Point.coords_origin _⟩

variable {r} {x x' : X.space.pt a} {i : Bool} {t e u g : R}

lemma At.map (h : r.At x i t e) (f : R →+* S) (w : f.comp a = b) :
    r.At (X.space.map f w x) i (f t) (f e) := by
  rw [At,r.natural]
  exact Pew.At.map h f _

lemma At.unique (h : r.At x i t e) (k : r.At x i u g) : t=u ∧ e=g :=
  Pew.At.unique h k

lemma At.change (h : r.At x i t e) (p : t*u=1) : r.At x (!i) u (u^2*e) :=
  Pew.At.change h p

lemma At.square (h : r.At x i t e) : e^2 = Pew.rhs (r.W (q.hom.app a x)) i t :=
  Pew.At.square h

lemma At.point (h : r.At x i t e) (k : r.At x' i t e)
    (b : q.hom.app a x = q.hom.app a x') : x=x' := by
  apply r.inj b
  unfold At at *
  generalize r.pt x = p at *
  generalize r.pt x' = p' at *
  generalize q.hom.app a x = z, q.hom.app a x' = z' at *
  subst z'
  rw [h.point k]

variable [IsLocalRing R]

lemma At.coords (h : r.At x i t e) :
    PS.Point.Coords (r.line.hom.app a x) (Pew.row i t) := by
  rw [line,r.exists_line.choose_spec]
  exact Pew.At.coords h

lemma At.inChart (h : r.At x i t e) :
    PS.Point.InChart (r.line.hom.app a x) i :=
  (h.coords.inChart_iff i).mpr (by simp)

lemma At.t_eq (h : r.At x i t e)
    (c : PS.Point.Coords (r.line.hom.app a x) (Pew.row i u)) : t=u := by
  simpa using h.coords.cross c (!i) i

variable (r)

lemma cover (x : X.space.pt a) : ∃ i t e, r.At x i t e :=
  Pew.cover _

lemma exists_at (h : PS.Point.InChart (r.line.hom.app a x) i) : ∃ t e, r.At x i t e := by
  rw [line,r.exists_line.choose_spec] at h
  exact Pew.exists_at h

lemma exists_of_coords (h : PS.Point.Coords (r.line.hom.app a x) (Pew.row i t)) :
    ∃ e, r.At x i t e := by
  obtain ⟨_,e,k⟩ := r.exists_at ((h.inChart_iff i).mpr (by simp))
  exact ⟨e,k.t_eq h ▸ k⟩

lemma make (z : Z.space.pt a) (h : e^2 = Pew.rhs (r.W z) i t) :
    ∃ x : X.space.pt a, q.hom.app a x = z ∧ r.At x i t e := by
  obtain ⟨p,hp⟩ := Pew.make h
  obtain ⟨x,rfl,g⟩ := r.onto z p
  obtain rfl := Point.ext g
  exact ⟨x,rfl,hp⟩

end Ribbon

end BSD.P6.Esis.Y

namespace BSD.P6.Esis.Y

open CategoryTheory BSD.Common BSD.Plate Edge Polar Garden

variable {D t : ℕ} [Tall D]

/-- A ribbon compatible with a particular uniformization. -/
structure Voucher (s : Seed D) (q : s.vine (t+1) ⟶ s.vine t) where
  ribbon : Ribbon q
  x : Label D → ℂ → Tor → ℂ
  y : Label D → ℂ → Tor → ℂ
  diff (h M z a) : s.W h M z a = x M z a - x M z (spot M h)
  zero (r M z) (hz : 0 < z.im) (w) (hw : w (Fin.last t) = 0) :
    ribbon.At (s.ch r M z w) true 0 0
  affine (r M z) (hz : 0 < z.im) (w) (hw : w (Fin.last t) ≠ 0) :
    ribbon.At (s.ch r M z w) false (x M z (w (Fin.last t))) (y M z (w (Fin.last t)))
  parity (M z) (hz : 0 < z.im) (a) (ha : a ≠ 0) :
    x M z (-a) = x M z a ∧ y M z (-a) = - y M z a

end BSD.P6.Esis.Y

end OAI.NumberTheory.BirchSwinnertonDyer
