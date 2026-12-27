module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Haul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp

/-!
# The placement assertion from a spectator functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Tide.Warp

open SharedCat Canvas Rect Motion

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

variable {B : Basin} {A : B.toContext.AxisRegion} {I : Type} [Fintype I]
  {p : Site} {M : Type} (x : Warp B A I) (w : Swatch p M)
  {D : Type*} [Category.{1} D] [Abelian D]
  (F : MatP A.ring ⥤ D) [F.Additive]

abbrev depth (_x : Warp B A I) : ℤ := Fintype.card I - 1

def b := Finset.univ.map x.k

abbrev port (j) := (w.palette B).panel (x.std j) (x.fits j)

abbrev door (_x : Warp B A I) (w : Swatch p M) := (w.palette B).gate A

variable [Finite M]

abbrev key := (x.door w).key

local notation "↑ₕ" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

abbrev matrix := (↑ₕ(MatP.free A.ring)).obj (x.key w).K

/-- Truncation of reference packet. -/
def home := (tack x.depth).obj ((↑ₕF).obj (x.matrix w))

def homeEval (N : RObj A.ring D) :
    x.home w N.evalP ≅ (tack x.depth).obj ((↑ₕN.eval).obj (x.key w).K) :=
  (tack _).mapIso ((Door.freeK N).app _)

variable [fl : Flooring p.cfg]

/-- The truncated marked complex. -/
def Z (j) :=
  (tack x.depth).obj (((x.port w j).apply F).sketch.chain x.b)

structure Flight (e : x.External w) where
  functor : MatP e.S ⥤ StdD D
  [add : functor.Additive]
  band : ∀ a, Band x.depth (functor.obj a)
  see (j) : moor.obj (functor.obj (e.lamp j)) ≅ x.Z w F j
  base : functor.obj (MatP.unit e.S) ≅ x.home w F

attribute [instance] Flight.add

private lemma projective {R : Type*} [Ring R] (a : MatP R)
    {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    (G : MatP R ⥤ E) [G.Additive] {U} (e : G.obj (MatP.unit _) ≅ U) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Retract (G.obj a) (⨁ fun _ : ι => U)) := by
  obtain ⟨ι,_,p,s,h⟩ := MatP.generator R a
  let r : Retract a (⨁ fun _ : ι => MatP.unit R) :=
    ⟨biproduct.lift p, biproduct.desc s, biproduct.lift_desc.trans h⟩
  exact ⟨ι, inferInstance, ⟨(r.map G).trans
    (G.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => e)).retract⟩⟩

private lemma small {R : Type*} [Ring R] (G : MatP R ⥤ D) [G.Additive]
    {P : ObjectProperty D} [P.IsSerreClass] (h : P (G.obj (MatP.unit _))) (a) : P (G.obj a) := by
  obtain ⟨ι,_,⟨r⟩⟩ := projective a G (.refl _)
  have : P.IsClosedUnderBinaryProducts := by
    -- as in Mathlib's Triangulated/Subcategory
    constructor
    rintro X ⟨q⟩
    refine P.prop_of_iso (biprod.isoProd _ _ ≪≫ ?_)
      (P.prop_biprod (q.prop_diag_obj (.mk .left)) (q.prop_diag_obj (.mk .right)))
    let l := (IsLimit.postcomposeHomEquiv (diagramIsoPair q.diag) _).2 q.isLimit
    exact (prodIsProd _ _).conePointUniqueUpToIso l
  have : P.IsClosedUnderFiniteProducts := .mk'
  exact P.prop_of_mono r.i (P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_product (fun _ => h)))

omit fl in
theorem small_home {P : ObjectProperty D} [P.IsSerreClass]
    (hp : P (F.obj (MatP.unit _))) {i : ℤ} (hi : i ≤ x.depth) :
    P ((heart D i).obj (x.home w F)) := by
  let K := (↑ₕF).obj (x.matrix w)
  exact P.prop_of_iso (heartTack K hi).symm
    (P.prop_of_epi (K.homologyπ i) (P.prop_of_mono (K.iCycles i) (small F hp _)))

namespace Flight
variable {x w F} {e : x.External w} (m : Flight x w F e)

abbrev value (j) := m.functor.obj (e.lamp j)

def valueNom : m.value x.nom ≅ x.home w F := m.functor.mapIso e.unit ≪≫ m.base

theorem retract (j) :
    ∃ (ι : Type) (_ : Fintype ι),
      Nonempty (Retract (m.value j) (⨁ fun _ : ι => x.home w F)) :=
  projective _ _ m.base

theorem rational (j) (u v : I → ℕ) (hv : ∀ i, 0 < v i)
    (h : ∀ i, Pos.wt (j i) = (u i / (v i : ℝ)) * b₀) :
    Nonempty ((⨁ fun _ : Fin (∏ i, v i) => m.value j) ≅
      ⨁ fun _ : Fin (∏ i, u i) => x.home w F) := by
  have h' (i : I) : Pos.wt (j i) = (u i / (v i : ℝ)) * Pos.wt (x.nom i) := by
    rw [x.nom_wt, h]
  obtain ⟨t⟩ := e.binder.rational u v hv h'
  exact ⟨(m.functor.mapBiproduct _).symm ≪≫ m.functor.mapIso t ≪≫
    m.functor.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => m.valueNom)⟩

variable {P : ObjectProperty D} [P.IsSerreClass]
  (hp : P (F.obj (MatP.unit _))) {i : ℤ} (hi : i ≤ x.depth)
include hp hi

lemma small_value (a) : P ((heart D i).obj (m.functor.obj a)) :=
  small (m.functor ⋙ heart D i) (P.prop_of_iso ((heart D i).mapIso m.base.symm)
    (small_home x w F hp hi)) _

theorem scaling
    (L : D → ℝ) (nn : ∀ X, P X → 0 ≤ L X)
    (iso : ∀ {X Y}, P X → (X ≅ Y) → L X = L Y)
    (add : ∀ {X Y}, P X → P Y → L (X ⊞ Y) = L X + L Y)
    (j) (r : I → ℝ) (h : ∀ a, Pos.wt (j a) = r a * b₀) :
    L ((heart D i).obj (m.value j)) = (∏ a, r a) * L ((heart D i).obj (x.home w F)) := by
  let G := m.functor ⋙ heart D i
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  have s (a) : P (G.obj a) := m.small_value hp hi a
  rw [iso (small_home x w F hp hi) ((heart D i).mapIso m.valueNom.symm)]
  exact e.binder.scaling (fun a => L (G.obj a)) (fun a => nn _ (s a))
    (fun t => iso (s _) (G.mapIso t))
    (fun a b => (iso (s _) (G.mapBiprod a b)).trans (add (s a) (s b))) r
    (fun a => by rw [x.nom_wt, h])

end Flight

lemma b_eq : (x.b : Set ℝ) = Set.range x.k := by
  ext y
  simp [b]

lemma sub : (x.b : Set ℝ) ⊆ A.axes := x.b_eq.symm ▸ x.incl

abbrev universal (A : B.toContext.AxisRegion) := Env.free (MatP A.ring)

local notation "W" => Wash.free F

def pushHome :
    (haul (W).tunnel.base).obj (x.home w (universal A)) ≅ x.home w F :=
  haulTack _ _ _ ≪≫ (tack x.depth).mapIso (asIso ((W).unitK (x.matrix w)))

def pushZ (j) :
    (haul (W).tunnel.pip).obj (x.Z w (universal A) j) ≅ x.Z w F j :=
  let i := asIso (((x.port w j).restrict x.sub).leave W)
  haulTack _ _ _ ≪≫ (tack x.depth).mapIso i

variable {x w}

def Flight.eval {e : x.External w} (m : x.Flight w (universal A) e) :
    x.Flight w F e where
  functor := m.functor ⋙ haul (W).tunnel.base
  band a := (m.band a).send _
  see j := chute (W).tunnel _ ≪≫ (haul _).mapIso (m.see j) ≪≫ x.pushZ w F j
  base := (haul _).mapIso m.base ≪≫ x.pushHome w F

end BSD.P4.Tide.Warp

end OAI.NumberTheory.BirchSwinnertonDyer
