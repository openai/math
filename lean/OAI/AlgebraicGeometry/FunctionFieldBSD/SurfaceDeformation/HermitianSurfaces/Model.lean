module
import OAI.NumberTheory.Transcendence.Geo.Point.Params
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Book
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# Spectral presentation of a Fermat surface

For the Hermitian endpoint, project to the x,y,w-plane from
t^d - x^d + y^d - (-w)^d = 0. This file constructs the
spectral cover and proves the pointwise universal property with coordinates.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

variable {A B : Type} [CommRing A] [CommRing B]

def form (d : ℕ) (x y w t : A) := t^d + (-x^d + y^d - (-w)^d)

lemma map_form (f : A →+* B) (x y w t : A) :
    f (form d x y w t) = form d (f x) (f y) (f w) (f t) := by
  simp [form]

lemma form_scale (u x y w t : A) :
    form d (u*x) (u*y) (u*w) (u*t) = u^d * form d x y w t := by
  simp only [form, ← mul_neg, mul_pow]
  ring

def poly (k : Type) [Field k] (d : ℕ) : Polynomial (Plane (Sp k)).Raw :=
  Polynomial.X^d + Polynomial.C
    (-(F (Sp k)).x^d + (F (Sp k)).y^d - (-(F (Sp k)).w)^d)

open Polynomial in
lemma book (hd : 0 < d) : Book d (F (Sp k)).H (poly k d) where
  deg := by
    unfold poly
    exact natDegree_add_le_of_degree_le (natDegree_X_pow_le ..) (by rw [natDegree_C]; omega)
  lead := by rw [poly, coeff_add, coeff_X_pow, coeff_C, ite_eq_left rfl, ite_eq_right hd.ne', add_zero]
  reg i := by
    rw [poly, coeff_add, coeff_X_pow, coeff_C]
    rcases eq_or_ne i 0 with rfl|hi
    · rw [ite_eq_right hd.ne, ite_eq_left rfl, zero_add, Nat.sub_zero]
      exact (((F (Sp k)).reg_x.pow d).neg.add ((F (Sp k)).reg_y.pow d)).sub
        ((F (Sp k)).reg_w.neg.pow d)
    rw [ite_eq_right hi, add_zero]
    split
    · subst i
      rw [Nat.sub_self, pow_zero]
      exact LineBundle.reg_one _
    · exact LineBundle.reg_zero _

lemma eval {T : Scheme} (p : T ⟶ Plane (Sp k)) (v : T.Raw) :
    (poly k d).eval₂ p.rawMap v = form d (flag p).x (flag p).y (flag p).w v := by
  rw [poly, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp [form, flag]

structure Model (k : Type) [Field k] (d : ℕ) where
  X : Scheme
  p : X ⟶ Plane (Sp k)
  t : X.Raw
  cast_ok : Casts (F (Sp k)).H (poly k d) p t
  cover : IsCover d p

namespace Model

lemma exists_model [Spectral] (hd : 0 < d) : Nonempty (Model k d) := by
  obtain ⟨X,p,t,h,c⟩ := Spectral.realize (book (k := k) hd)
  exact ⟨⟨X,p,t,h,c⟩⟩

variable (M : Model k d)

abbrev Fg := flag M.p
abbrev D := M.Fg.D 1
abbrev i : M.D ⟶ M.X := M.Fg.ι 1
abbrev s := M.p ≫ π _

def tri {R : Type} (x y w : R) : Axis → R
  | none => x
  | some .Y => y
  | some .W => w

/-- Coordinates representing a point. -/
def Rep (a : M.X.pt A) (x y w t : A) : Prop :=
  ∃ u : (Sp A).Rawˣ,
    (∀ j, u.val * Sp.raw (tri x y w j) = a.hom.rawMap (M.Fg.coord j)) ∧
    u.val * Sp.raw t = a.hom.rawMap M.t

variable {M} {x y w t : A} {a b : M.X.pt A}

lemma Rep.unique (ha : M.Rep a x y w t) (hb : M.Rep b x y w t)
    (e : M.s.pt a = M.s.pt b) : a = b := by
  obtain ⟨u,ua,ut⟩ := ha
  obtain ⟨v,vb,vt⟩ := hb
  have ca := (flag_coords M.p).comp a.hom
  have cb := (flag_coords M.p).comp b.hom
  have q : a.hom ≫ M.p = b.hom ≫ M.p := by
    rw [prod.hom_ext_iff, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc]
    refine ⟨congrArg Scheme.pt.hom e, (ca.eq_iff cb).mpr ?_⟩
    exact ⟨v / u, fun j => by rw [← ua, ← vb]; simp [div_eq_mul_inv,mul_assoc]⟩

  refine Scheme.pt.ext (M.cast_ok.ext q ?_)
  rw [← ut, ← vt]
  suffices u.val = v.val by rw [this]
  ext z
  obtain ⟨j,hj⟩ := ca.exists_isUnit z
  have E : a.hom.rawMap (M.Fg.coord j) = b.hom.rawMap (M.Fg.coord j) := by
    rw [Fg, flag, pull_coord, ← RingHom.comp_apply, ← RingHom.comp_apply,
      ← Scheme.Hom.comp_rawMap, ← Scheme.Hom.comp_rawMap, q]
  rw [← ua, Pi.mul_apply] at hj
  rw [← ua, ← vb] at E
  exact (IsUnit.mul_iff.mp hj).2.mul_left_inj.mp (congrFun E z)

lemma Rep.map (h : M.Rep a x y w t) (f : A →+* B) :
    M.Rep (a.map f) (f x) (f y) (f w) (f t) := by
  obtain ⟨u,ua,ut⟩ := h
  have m {x r} (e : u.val * Sp.raw x = a.hom.rawMap r) :
      (Sp.map f).rawMap u * Sp.raw (f x) = (a.map f).hom.rawMap r := by
    rw [← Sp.rawMap_map, ← map_mul, e, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap]
    rfl
  exact ⟨Units.map (Sp.map f).rawMap.toMonoidHom u, by
    intro j
    rw [show tri (f x) (f y) (f w) j = f (tri x y w j) by rcases j with _ | (_ | _) <;> rfl]
    exact m (ua j), m ut⟩

lemma Rep.x_zero (h : M.Rep a x y w t) :
    a.hom.rawMap M.Fg.x = 0 ↔ x = 0 := by
  obtain ⟨u,ua,_⟩ := h
  rw [← show _ = a.hom.rawMap M.Fg.x from ua none, u.isUnit.mul_right_eq_zero,
    map_eq_zero_iff _ Sp.raw_injective]
  rfl

variable (M)

lemma lift (r : (Sp k).pt A)
    (gen : ∀ z : Sp A, IsUnit (Sp.raw x z) ∨ IsUnit (Sp.raw y z) ∨ IsUnit (Sp.raw w z))
    (E : form d x y w t = 0) :
    ∃ a, M.s.pt a = r ∧ M.Rep a x y w t := by
  have reg (x : A) : (1 : (Sp A).Line).Reg (Sp.raw x) := fun z => (Sp.regAt_raw _ z).line
  have g : (1 : (Sp A).Line).Generates (fun j => Sp.raw (tri x y w j)) := by
    refine ⟨fun _ => reg _, fun z => ?_⟩
    rcases gen z with h | h | h
    · exact ⟨none,h⟩
    · exact ⟨some .Y,h⟩
    · exact ⟨some .W,h⟩
  let p := prod.lift r.hom g.hom
  have cg := g.hasCoords
  rw [← show p ≫ prod.snd = _ from prod.lift_snd ..] at cg
  obtain ⟨u,hu⟩ := cg.exists_scale (flag_coords p)
  have eq := (g.scale u).unique (M := (flag p).H) fun j => by
    rw [hu]
    exact (flag p).reg_coord rfl _
  have rt : (flag p).H.Reg (u.val * Sp.raw t) := by
    rw [← eq]
    exact LineBundle.reg_principalLine_mul.mpr (reg _)
  have Et : (poly k d).eval₂ p.rawMap (u.val * Sp.raw t) = 0 := by
    have hx : _ = (flag p).x := hu none
    have hy : _ = (flag p).y := hu (some .Y)
    have hw : _ = (flag p).w := hu (some .W)
    rw [eval, ← hx, ← hy, ← hw, form_scale, ← map_form]
    simp [tri, E]
  obtain ⟨a,pa,ta⟩ := M.cast_ok.lift p rt Et
  refine ⟨⟨a⟩, Scheme.pt.ext ?_, u, fun j => ?_,ta.symm⟩
  · show a ≫ M.p ≫ π _ = _
    rw [← Category.assoc, pa]
    exact prod.lift_fst ..
  · show _ = a.rawMap _
    rw [hu, Fg, flag, flag, pull_coord, pull_coord, ← RingHom.comp_apply,
      ← Scheme.Hom.comp_rawMap, pa]

section Local

variable [IsLocalRing A] (a : M.X.pt A)

lemma rep_eval :
    M.Rep a (a.eval M.Fg.x) (a.eval M.Fg.y) (a.eval M.Fg.w) (a.eval M.t) := by
  let v (i : Option Axis) := i.elim M.t M.Fg.coord
  have g : M.Fg.H.Generates v := by
    constructor
    · rintro (_ | j)
      · exact M.cast_ok.reg
      · exact M.Fg.reg_coord rfl j
    · intro z
      obtain ⟨j,h⟩ := (flag_coords M.p).exists_isUnit z
      exact ⟨some j,h⟩
  obtain ⟨u,h⟩ := (g.hasCoords.rep_iff a).mp (g.hasCoords.rep a)
  refine ⟨u⁻¹, fun j => ?_, u.inv_mul_eq_iff_eq_mul.mpr (h none).symm⟩
  rw [show tri (a.eval M.Fg.x) (a.eval M.Fg.y) (a.eval M.Fg.w) j = a.eval (v (some j)) by
    rcases j with _ | (_ | _) <;> rfl]
  exact u.inv_mul_eq_iff_eq_mul.mpr (h (some j)).symm

lemma eval_unit :
    IsUnit (a.eval M.Fg.x) ∨ IsUnit (a.eval M.Fg.y) ∨ IsUnit (a.eval M.Fg.w) := by
  simp only [Scheme.pt.eval_def,isUnit_map_iff]
  exact M.Fg.unit_cases _

lemma form_eval :
    form d (a.eval M.Fg.x) (a.eval M.Fg.y) (a.eval M.Fg.w) (a.eval M.t) = 0 := by
  rw [← map_form, Fg, ← eval, M.cast_ok.root, map_zero]

end Local
end Model

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
