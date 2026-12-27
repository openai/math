module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Manifest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Both edges of a coast, and the solid cutoffs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {V : Type}

/-- Depth sites at many places, each mapping to a central slot.
We will descend this centre also to a quotient using the depth-∞ parts. -/
structure Coast (p : Aster ι G → Prop) (V : Type) (C : Type*) [Category* C] [Abelian C] where
  tide : V → Depth p C
  Y : Subtype p ⥤ C
  arrow (v : V) : (tide v).L ⟶ Y
  Z : Subtype p ⥤ C
  q : Y ⟶ Z

namespace Coast

variable (F : Coast p V C)

/-- The cutoff profile on a fixed mesh. -/
structure Cut (A : Sample p) where
  level (v : V) : (F.tide v).Level A

variable [Finite V]

/-- Depth-∞ arrows at a single star. -/
def sky (a : Subtype p) : Manifest V C :=
  .of (fun v => (F.tide v).J a ⊤) (F.Y.obj a)
    (fun v => ((F.tide v).J a ⊤).arrow ≫ (F.arrow v).app a)

def Clear : Prop := ∀ a, IsSES (F.sky a).arrow (F.q.app a)

namespace Cut

instance : Preorder (F.Cut A) := .lift level
instance : OrderTop (F.Cut A) where
  top := ⟨fun _ => ⊤⟩
  le_top _ _ := le_top

variable {F} (a : F.Cut A)

def Real : Prop := ∀ v, (a.level v).Real
def Deep (r : V → ℝ) : Prop := ∀ v, (a.level v).Deep (r v)

/-- In face diagrams: depth slots mapping to centre. -/
def manifest : Manifest V (FaceIx A.block ⥤ C) :=
  .of (fun v => (a.level v).mark.diagram) (A.stars ⋙ F.Y)
    (fun v => (a.level v).mark.arrow ≫ Functor.whiskerLeft _ (F.arrow v))

variable [LinearOrder ι]

def simplexManifest : Manifest V (CochainComplex C ℤ) :=
  a.manifest.post ((simplex A.block).offset (-1)).cochainFunctor

/-- Cutoff complex in the 'principal parts' presentation. -/
def complex := a.simplexManifest.fiber

abbrev Q (k : ℤ) : C := a.complex.homology k

def δ (k : ℤ) : ((A.cochain (-1)).obj F.Y).homology (k-1) ⟶ a.Q k :=
  mappingFiber.δ' a.simplexManifest.arrow _ _ (by omega)

lemma simplexMap (v : V) :
    a.simplexManifest.map v = (a.level v).arrow ≫ (A.cochain (-1)).map (F.arrow v) :=
  ((simplex A.block).offset (-1)).cochainFunctor.map_comp ..

variable {a} {b c : F.Cut A}

def resHom (h : a ≤ b) : b.simplexManifest.Hom a.simplexManifest where
  left v := Depth.Level.res (h v)
  right := 𝟙 _
  comm v := by
    erw [Category.comp_id, simplexMap, simplexMap, Depth.Level.res_arrow_assoc]

def res (h : a ≤ b) : b.complex ⟶ a.complex := (resHom h).fiber

def resQ (h : a ≤ b) (k : ℤ) : b.Q k ⟶ a.Q k := homologyMap (res h) k

lemma res_id : res (a := a) le_rfl = 𝟙 _ := by
  refine (resHom _).fiber_id (fun v => ?_) rfl
  exact (cancel_mono (a.level v).arrow).mp
    ((Depth.Level.res_arrow le_rfl).trans (Category.id_comp _).symm)

lemma res_comp (h : a ≤ b) (i : b ≤ c) :
    res i ≫ res h = res (h.trans i) := by
  refine (resHom i).fiber_comp _ _ (fun v => ?_) (Category.id_comp _)
  apply (cancel_mono (a.level v).arrow).mp
  change (_ ≫ Depth.Level.res (h v)) ≫ _ = _
  rw [Category.assoc, Depth.Level.res_arrow]
  exact (Depth.Level.res_arrow (i v)).trans (Depth.Level.res_arrow (h.trans i v)).symm

lemma resQ_id (k : ℤ) : resQ (a := a) le_rfl k = 𝟙 _ := by
  unfold resQ
  rw [res_id]
  exact homologyMap_id ..

@[reassoc]
lemma resQ_comp (h : a ≤ b) (i : b ≤ c) (k : ℤ) :
    resQ i k ≫ resQ h k = resQ (h.trans i) k := by
  unfold resQ
  rw [← homologyMap_comp, res_comp]

@[reassoc]
lemma δ_resQ (h : a ≤ b) (k : ℤ) :
    b.δ k ≫ resQ h k = a.δ k :=
  (mappingFiber.δ'_natural _ _ _ (𝟙 _) (resHom h).square _ _ _).symm.trans (by
    rw [homologyMap_id, Category.id_comp]; rfl)

end Cut

/-- A deepening nest of cutoffs. -/
structure Dive (A : Sample p) where
  cut : ℕ → F.Cut A
  mono : Monotone cut
  real (n) : (cut n).Real
  deep (r : ℝ) : ∃ n, (cut n).Deep (fun _ => r)

variable [LinearOrder ι]

/-- UP for a compatible family, tested on probes in U. -/
def Dive.Lim {F : Coast p V C} (D : Dive F A) (U : C → Prop) (k : ℤ)
    {X : C} (e : ∀ n, X ⟶ (D.cut n).Q k) : Prop :=
  ∀ (P : C), U P → ∀ f : ∀ n, P ⟶ (D.cut n).Q k,
    (∀ ⦃i j⦄ (h : i ≤ j), f j ≫ Cut.resQ (D.mono h) k = f i) →
    ∃! u : P ⟶ X, ∀ n, u ≫ e n = f n

/-- On probes in class U, limit away from the centre; on probes W, from the roof. -/
structure Calm (U W Fin : C → Prop) : Prop where
  small : Fin ≤ U
  retract ⦃X Y⦄ : Retract X Y → Fin Y → Fin X
  finite {A : Sample p} (a : F.Cut A) : a.Real → ∀ k, Fin (a.Q k)
  center (A : Sample p) (i) : U (((A.cochain (-1)).obj F.Y).homology i)
  roof (A : Sample p) (k) : W ((⊤ : F.Cut A).Q k)
  lim_center {A : Sample p} (D : F.Dive A) (k : ℤ) : D.Lim U k (fun n => (D.cut n).δ k)
  lim_roof {A : Sample p} (D : F.Dive A) (k : ℤ) : D.Lim W k (fun _ => Cut.resQ le_top k)

end Coast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
