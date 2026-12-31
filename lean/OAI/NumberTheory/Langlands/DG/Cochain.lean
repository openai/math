module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.Shape
public import OAI.NumberTheory.Langlands.DG.Hom

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable (K : Shape)

/-- Cochains from one vertex assignment to another. -/
abbrev Co (D : DGCat) (f g : K.Obj → D.Obj) : Ch :=
  Ch.pi (fun z : K.Obj × K.Obj =>
    (K.edge z.1 z.2).hom (D.hom (f z.1) (g z.2)))

variable {K} {D : DGCat} {f g : K.Obj → D.Obj}

def val {i j} : K.Co D f g →ₗ[ℚ] K.edge i j →ₗ[ℚ] D.hom (f i) (g j) :=
  Gr.app ∘ₗ Gr.proj (i,j)

theorem ext_co {x y : K.Co D f g}
    (h : ∀ ⦃i j⦄ (a : K.edge i j), val x a = val y a) : x = y :=
  Gr.pi_ext fun _ => Gr.hom_ext (fun _ => h _)

theorem deg_co {x : K.Co D f g} {m} :
    Deg m x ↔ ∀ {i j}, OfDeg m (val (i := i) (j := j) x) := by
  constructor
  · intro h i j
    exact Gr.deg_hom_iff.mp (h.proj (i,j))
  · intro h
    exact Gr.deg_pi_iff.mpr fun _ => Gr.deg_hom_iff.mpr h

def mkCo (x : ∀ {i j}, K.edge i j →ₗ[ℚ] D.hom (f i) (g j))
    (m : ℤ) (h : ∀ i j, OfDeg m (@x i j)) : K.Co D f g :=
  Gr.piMk (fun z => Gr.mkHom x m (h z.1 z.2)) m (fun _ => Gr.deg_mkHom ..)

@[simp] theorem val_mkCo (x : ∀ {i j}, K.edge i j →ₗ[ℚ] D.hom (f i) (g j)) m h {i j} :
    val (mkCo x m h) = @x i j := rfl

def coMap {A : Gr} (φ : ∀ i j, A →ₗ[ℚ] K.edge i j →ₗ[ℚ] D.hom (f i) (g j))
    (n : ℤ) (h : ∀ m x, Deg m x → ∀ i j, OfDeg (n+m) (φ i j x)) :
    A →ₗ[ℚ] K.Co D f g :=
  Gr.family (fun z => Gr.curry (φ z.1 z.2) n (fun _ _ hx => h _ _ hx _ _))
    n (fun _ _ _ hx => Gr.deg_hom_iff.mpr (h _ _ hx _ _))

@[simp] theorem val_coMap {A : Gr} (φ : ∀ i j, A →ₗ[ℚ] K.edge i j →ₗ[ℚ] D.hom (f i) (g j)) n h
    (x) {i j} : val (coMap φ n h x) = φ i j x := rfl

theorem val_d {m} {x : K.Co D f g} (hx : Deg m x) {i j} (a : K.edge i j) :
    val ((K.Co D _ _).d x) a =
      (D.hom ..).d (val x a) - sign m • val x ((K.edge _ _).d a) :=
  Ch.app_d _ _ (hx.proj (i,j)) _

end Shape

theorem Deg.val {K : Shape} {D : DGCat} {f g} {m} {x : K.Co D f g} (hx : Deg m x) {i j n}
    {a : K.edge i j} (ha : Deg n a) :
    Deg (m+n) (Shape.val x a) :=
  Shape.deg_co.mp hx ha

end OAI.NumberTheory.Langlands.DG
