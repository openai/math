module

public import OAI.NumberTheory.Langlands.ED.K0
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Point
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

/-!
# The elliptic curve

We take the double-cover model
`y² = xt(x²−t²)` over the projective line.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG QC Line

abbrev BasePt := Space.pt K0
abbrev BaseAlg := CommAlgCat.of K0 K0
abbrev P := ProjSpace BasePt (Fin 2)
abbrev H := ProjSpace.O1 BasePt (Fin 2)
abbrev H2 := H.mul H

section ambient

abbrev D := H2.sheaf.total
abbrev pr : D ⟶ P := H2.sheaf.totalProj
abbrev dH : Line D := H.pull pr
def dx : dH.sheaf.Sec := (ProjSpace.coord BasePt (0 : Fin 2)).pull pr
def dt : dH.sheaf.Sec := (ProjSpace.coord BasePt (1 : Fin 2)).pull pr
def dy : (dH.sheaf.tensor dH.sheaf).Sec := H2.sheaf.taut

/-- Quartic equation. -/
def equation : ((dH.mul dH).mul (dH.mul dH)).sheaf.Sec :=
  dy.tensor dy - (dx.tensor dt).tensor (dx.tensor dx - dt.tensor dt)

variable {A : CommAlgCat.{0} K0}

/-- Quartic binary form. -/
def branch {R : Type*} [CommRing R] (x t : R) : R := (x*t)*(x*x-t*t)

lemma equation_zero (p : D A) (e : dH.Frame p) :
    equation.eval p = 0 ↔ (e.mul e).coeff (dy.eval p) ^ 2 =
      branch (e.coeff (dx.eval p)) (e.coeff (dt.eval p)) := by
  rw [← ((e.mul e).mul (e.mul e)).coeff_injective.eq_iff]
  unfold equation branch
  erw [Sec.eval_sub, Sec.eval_tensor, Sec.eval_tensor, Sec.eval_tensor, Sec.eval_sub,
    Sec.eval_tensor, Sec.eval_tensor]
  erw [Frame.coeff_sub, Frame.coeff_mul, Frame.coeff_mul, Frame.coeff_mul, Frame.coeff_sub,
    Frame.coeff_mul, Frame.coeff_mul]
  simp [sq, sub_eq_zero]

end ambient

/-- Elliptic curve. -/
def C := equation.zeros.space

/-- Map to the projective line. -/
def π : C ⟶ P := equation.zeros.ι ≫ pr
def L : Line C := H.pull π
def xs : L.sheaf.Sec := (ProjSpace.coord BasePt (0 : Fin 2)).pull π
def ts : L.sheaf.Sec := (ProjSpace.coord BasePt (1 : Fin 2)).pull π
def ys : (L.mul L).sheaf.Sec := dy.pull equation.zeros.ι

variable {A B : CommAlgCat.{0} K0} {p q : C A} {x t y : A}

/-- What it means that a point has given homogeneous coordinates. -/
def Rep (p : C A) (x t y : A) : Prop :=
  ∃ e : L.Frame p, e.coeff (xs.eval p) = x ∧ e.coeff (ts.eval p) = t ∧
    (e.mul e).coeff (ys.eval p) = y

lemma range_fin_two {α : Type} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext; simp [Fin.exists_fin_two, eq_comm]

namespace Rep

lemma eqn (h : Rep p x t y) : y ^ 2 = branch x t := by
  obtain ⟨e, rfl, rfl, rfl⟩ := h
  exact (equation_zero p.val ⟨e.coeffL⟩).mp p.property

lemma map (h : Rep p x t y) (φ : A ⟶ B) :
    Rep (C.map φ p) (φ x) (φ t) (φ y) := by
  obtain ⟨e, rfl, rfl, rfl⟩ := h
  exact ⟨e.map φ rfl, e.coeff_eval_map .., e.coeff_eval_map ..,
    by rw [← Frame.mul_map, Frame.coeff_eval_map]⟩

lemma scale (h : Rep p x t y) (a : Aˣ) :
    Rep p (↑a * x) (↑a * t) ((a : A)^2 * y) := by
  obtain ⟨e, rfl, rfl, rfl⟩ := h
  exact ⟨e.scale a⁻¹, by rw [Frame.coeff_scale, inv_inv],
    by rw [Frame.coeff_scale, inv_inv],
    by rw [Frame.mul_scale, Frame.coeff_scale, mul_inv_rev, inv_inv, sq, Units.val_mul]⟩

lemma coprime_frame (p : P A) (e : H.Frame p) :
    IsCoprime (e.coeff ((ProjSpace.coord BasePt 0).eval p))
      (e.coeff ((ProjSpace.coord BasePt 1).eval p)) := by
  have h := ProjSpace.span_coord p
  rw [range_fin_two] at h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (h.ge (Submodule.mem_top (x := e.vec)))
  exact ⟨a, b, by rw [← e.coeff_smul, ← e.coeff_smul, ← e.coeff_add, hab, e.coeff_vec]⟩

lemma coprime (h : Rep p x t y) : IsCoprime x t := by
  obtain ⟨e, rfl, rfl, _⟩ := h
  exact coprime_frame (π.app p) ⟨e.coeffL⟩

lemma frame_unique (p : P A) (e d : H.Frame p)
    (h : ∀ i, e.coeff ((ProjSpace.coord BasePt i).eval p) =
      d.coeff ((ProjSpace.coord BasePt i).eval p)) :
    e = d := by
  have he : e.coeffL.toLinearMap = d.coeffL.toLinearMap :=
    LinearMap.ext_on (ProjSpace.span_coord p) (by rintro _ ⟨i, rfl⟩; exact h i)
  apply Frame.ext
  apply d.coeff_injective
  change d.coeffL.toLinearMap e.vec = _
  rw [← he, d.coeff_vec]
  exact e.coeff_vec

lemma eq (h : Rep p x t y) (g : Rep q x t y) : p = q := by
  obtain ⟨⟨r, v⟩, hr⟩ := p
  obtain ⟨⟨s, w⟩, hs⟩ := q
  obtain ⟨e, rfl, rfl, rfl⟩ := h
  obtain ⟨d, hx, ht, hy⟩ := g
  let a : H.Frame r := ⟨e.coeffL⟩
  let b : H.Frame s := ⟨d.coeffL⟩
  have h i : a.coeff ((ProjSpace.coord BasePt i).eval r) =
      b.coeff ((ProjSpace.coord BasePt i).eval s) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hx.symm
    exact ht.symm
  obtain rfl := ProjSpace.point_ext_frame (by rfl) a b h
  change (b.mul b).coeff w = (a.mul a).coeff v at hy
  rw [frame_unique _ _ _ h] at hy
  obtain rfl := (b.mul b).coeff_injective hy
  rfl

lemma ratio {x' t' y' : A} (h : Rep p x t y) (g : Rep p x' t' y') :
    ∃ a : Aˣ, (a : A) * x = x' ∧ (a : A) * t = t' ∧ (a : A)^2 * y = y' := by
  obtain ⟨e, rfl, rfl, rfl⟩ := h
  obtain ⟨d, rfl, rfl, rfl⟩ := g
  obtain ⟨a, rfl⟩ : ∃ a, e.scale a = d := ⟨_, e.scale_ratio d⟩
  refine ⟨a⁻¹, by rw [Frame.coeff_scale], by rw [Frame.coeff_scale], ?_⟩
  rw [Frame.mul_scale, Frame.coeff_scale, mul_inv_rev, Units.val_mul, sq]

end Rep

-- Build a representative using ProjSpace.lift via Spec

lemma exists_base (hc : IsCoprime x t) :
    ∃ p : P A, ∃ e : H.Frame p, e.coeff ((ProjSpace.coord BasePt 0).eval p) = x ∧
      e.coeff ((ProjSpace.coord BasePt 1).eval p) = t := by
  let v : Fin 2 → A := fun i => if i = 0 then x else t
  let s (i : Fin 2) : (Line.one (Spec A)).sheaf.Sec :=
    ⟨fun φ => (show A ⟶ _ from φ) (v i), by intros; subst_vars; rfl⟩
  have h (B) (φ : Spec A B) : Submodule.span B (Set.range fun i => (s i).eval φ) = ⊤ := by
    rw [range_fin_two]
    exact (Ideal.eq_top_iff_one _).mpr
      (Ideal.mem_span_pair.mpr (hc.map (show A ⟶ B from φ).hom.toRingHom))
  let f := Space.toPt (Spec A)
  let g := ProjSpace.lift f (Line.one _) s h
  let e := ProjSpace.liftIso f (Line.one _) s h
  let d : H.Frame (g.app (𝟙 A)) := ⟨{
    __ := e.hom.appL (𝟙 A)
    invFun := e.inv.app (𝟙 A)
    left_inv := QC.inv_hom_app e _
    right_inv := QC.hom_inv_app e _
  }⟩
  have hi i := congrArg (fun t => Sec.eval t (𝟙 A)) (ProjSpace.liftIso_hom_coord f _ s h i)
  exact ⟨_, d, hi 0, hi 1⟩

lemma rep_over (p : P A) (e : H.Frame p)
    (hx : e.coeff ((ProjSpace.coord BasePt 0).eval p) = x)
    (ht : e.coeff ((ProjSpace.coord BasePt 1).eval p) = t)
    (h : y ^ 2 = branch x t) :
    ∃ q : C A, Rep q x t y ∧ π.app q = p := by
  subst x t
  let r : D A := ⟨p, (e.mul e).coeffL.symm y⟩
  let d : dH.Frame r := ⟨e.coeffL⟩
  have hy : (d.mul d).coeff (dy.eval r) = y := (e.mul e).coeffL.apply_symm_apply y
  have hr : equation.eval r = 0 := by rw [equation_zero _ d, hy]; exact h
  exact ⟨⟨r, hr⟩, ⟨⟨d.coeffL⟩, rfl, rfl, hy⟩, rfl⟩

lemma exists_rep (hc : IsCoprime x t) (h : y ^ 2 = branch x t) :
    ∃ q : C A, Rep q x t y := by
  obtain ⟨p, e, hx, ht⟩ := exists_base hc
  obtain ⟨q, hq, _⟩ := rep_over p e hx ht h
  exact ⟨q, hq⟩

def mk (x t y : A) (hc : IsCoprime x t) (h : y ^ 2 = branch x t) : C A :=
  (exists_rep hc h).choose

lemma rep_mk (hc : IsCoprime x t) (h : y ^ 2 = branch x t) :
    Rep (mk x t y hc h) x t y := (exists_rep hc h).choose_spec

@[simp] lemma branch_one {R : Type*} [CommRing R] (x : R) :
    branch x 1 = x ^ 3 - x := by unfold branch; ring

@[simp] lemma branch_zero {R : Type*} [CommRing R] (x : R) :
    branch x 0 = 0 := by simp [branch]

def origin (A) : C A := mk 1 0 0 ⟨1, 0, by simp⟩ (by simp)
def finitePt (x y : A) (h : y ^ 2 = x ^ 3 - x) : C A := mk x 1 y ⟨0, 1, by simp⟩ (by simpa)

lemma rep_origin : Rep (origin A) 1 0 0 := rep_mk ..
lemma rep_finite (h : y ^ 2 = x ^ 3 - x) : Rep (finitePt x y h) x 1 y := rep_mk ..

@[simp] lemma map_origin (φ : A ⟶ B) : C.map φ (origin A) = origin B := by
  have h := rep_origin.map φ
  simp only [map_one, map_zero] at h
  exact h.eq rep_origin

lemma has_rep [IsLocalRing A] (p : C A) : ∃ x t y, Rep p x t y :=
  let ⟨e⟩ := Frame.nonempty L p
  ⟨_, _, _, e, rfl, rfl, rfl⟩

end OAI.NumberTheory.Langlands.ED.Model
