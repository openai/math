module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.GaloisAction
public import OAI.AlgebraicGeometry.EtalePathTransport

/-!
An interface to the OAI.NumberTheory.Transcendence.PeriodSystems lemmas, for the π₁ calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves.Paths _root_.AlgebraicGeometry CategoryTheory OverPoint

variable {X Y Z T : Scheme.{0}} [IrreducibleSpace X] {x y : X.pt ℂ}
variable (f : Z ⟶ X) [Etale f] [IsFinite f]

def arrival (r : ComplexEtalePath x y) (z : Z.pt ℂ) (hz : f.pt z = x) : Z.pt ℂ :=
  ⟨(OAI.AlgebraicGeometry.EtalePath.transport (.of f) r ⟨z.hom,congrArg Scheme.pt.hom hz⟩).hom⟩

lemma pt_arrival (r : ComplexEtalePath x y) (z : Z.pt ℂ) (hz : f.pt z = x) :
    f.pt (arrival f r z hz) = y :=
  Scheme.pt.ext (Lift.fac _)

lemma arrival_send [IrreducibleSpace Y] (g : T ⟶ Y) [Etale g] [IsFinite g]
    (h : Z ⟶ T) (i : X ⟶ Y) (comm : h ≫ g = f ≫ i)
    {a b : Y.pt ℂ} (ea : i.pt x = a) (eb : i.pt y = b) (r : ComplexEtalePath x y)
    (z : Z.pt ℂ) (hz : f.pt z = x) (hz' : g.pt (h.pt z) = a) :
    arrival g (mapEtalePath i ea eb r) (h.pt z) hz' = h.pt (arrival f r z hz) := by
  subst a b
  exact Scheme.pt.ext (congrArg Lift.hom (OAI.AlgebraicGeometry.EtalePath.transport_map (U := .of g) (V := .of f)
    (f := i) (i := h) ⟨comm⟩ r ⟨z.hom,congrArg Scheme.pt.hom hz⟩))

lemma arrival_res (g : T ⟶ X) [Etale g] [IsFinite g]
    (h : Z ⟶ T) (comm : h ≫ g = f)
    (r : ComplexEtalePath x y) (z : Z.pt ℂ) (hz : f.pt z = x) (hz' : g.pt (h.pt z) = x) :
    arrival g r (h.pt z) hz' = h.pt (arrival f r z hz) :=
  Scheme.pt.ext (congrArg Lift.hom (OAI.AlgebraicGeometry.EtalePath.transport_natural (U := .of f) (V := .of g)
    ⟨h,comm⟩ r ⟨z.hom,congrArg Scheme.pt.hom hz⟩))

lemma arrival_one (z : Z.pt ℂ) (hz : f.pt z = x) :
    arrival f (x := x) (y := x) 1 z hz = z := by
  change arrival f (.refl _) z hz = z
  unfold arrival
  rw [OAI.AlgebraicGeometry.EtalePath.transport_refl]
  rfl

lemma arrival_section (g : T ⟶ X) (h : T ⟶ Z) (comm : h ≫ f = g)
    {a b : T.pt ℂ} (ea : g.pt a = x) (eb : g.pt b = y) (r : ComplexEtalePath a b)
    (hz : f.pt (h.pt a) = x) :
    arrival f (mapEtalePath g ea eb r) (h.pt a) hz = h.pt b := by
  subst x y
  exact Scheme.pt.ext (congrArg Lift.hom (OAI.AlgebraicGeometry.EtalePath.transport_section g (.of f) h comm r))

lemma arrival_send_self {a b : Z.pt ℂ} (ea : f.pt a = x) (eb : f.pt b = y)
    (r : ComplexEtalePath a b) : arrival f (mapEtalePath f ea eb r) a ea = b := by
  have A : Scheme.Hom.pt (𝟙 Z) a = a := by simp
  have B : Scheme.Hom.pt (𝟙 Z) b = b := by simp
  simpa only [A,B] using arrival_section f f (𝟙 Z) (Category.id_comp _) ea eb r
    (by rwa [A])

lemma basis (r : ComplexEtalePath x y) {N : Set (ComplexEtalePath x y)} (hN : N ∈ nhds r) :
    ∃ (Z : Scheme.{0}) (f : Z ⟶ X) (_ : Etale f) (_ : IsFinite f)
      (z : Z.pt ℂ) (hz : f.pt z = x),
      ∀ p, arrival f p z hz = arrival f r z hz → p ∈ N := by
  obtain ⟨U,_,u,hu⟩ := OAI.AlgebraicGeometry.EtalePath.exists_finiteEtale_transport_subset r _ hN
  exact ⟨_,U.hom,inferInstance,inferInstance,⟨u.hom⟩,Scheme.pt.ext u.fac,
    fun p hp => hu p (Lift.ext (congrArg Scheme.pt.hom hp))⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route
