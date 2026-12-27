module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std

/-!
# Rank ultralimits: functors from families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable {A : Type*} [Category* A]

/-- Bounded on objects. -/
def Lands (F : ∀ i, A ⥤ C i) : Prop :=
  ∀ X, U.Bounded (fun i => (F i).obj X)

variable (F : ∀ i, A ⥤ C i)

section Bounded

variable (h : U.Lands F)

/-- The functor before quotienting. -/
@[instance_reducible]
def intoBdd : A ⥤ U.Bdd where
  obj X := ⟨fun i => (F i).obj X, h X⟩
  map f := ⟨fun i => (F i).map f⟩
  map_id := (U.Bounded.lift (Functor.pi' F) h).map_id
  map_comp := (U.Bounded.lift (Functor.pi' F) h).map_comp

/-- Functor into rank ultralimit induced by functors in each component. -/
@[instance_reducible]
def into : A ⥤ U.UL where
  obj X := ⟨fun i => (F i).obj X, h X⟩
  map f := U.arrow _ _ fun i => (F i).map f
  map_id := (U.intoBdd F h ⋙ U.Q).map_id
  map_comp := (U.intoBdd F h ⋙ U.Q).map_comp

@[simp] lemma into_obj_rep (X) :
    ((U.into F h).obj X).rep = fun i => (F i).obj X := rfl

lemma into_map {X Y} (f : X ⟶ Y) :
    (U.into F h).map f = U.arrow _ _ (fun i => (F i).map f) := rfl

lemma fmap_into {X} (S : Subobject X) :
    S.fmap (U.into F h) = U.cut _ (fun i => S.fmap (F i)) :=
  (U.cut_image ((U.into F h).obj S) ((U.into F h).obj X) (fun i => (F i).map S.arrow)).symm

instance [Preadditive A] [∀ i, (F i).Additive] : (U.intoBdd F h).Additive :=
  inferInstanceAs ((U.Bounded.lift (Functor.pi' F) h).Additive)

instance [∀ i, PreservesFiniteLimits (F i)] : PreservesFiniteLimits (U.intoBdd F h) :=
  inferInstanceAs (PreservesFiniteLimits (U.Bounded.lift (Functor.pi' F) h))

instance [∀ i, PreservesFiniteColimits (F i)] : PreservesFiniteColimits (U.intoBdd F h) :=
  inferInstanceAs (PreservesFiniteColimits (U.Bounded.lift (Functor.pi' F) h))

instance [Preadditive A] [∀ i, (F i).Additive] : (U.into F h).Additive :=
  inferInstanceAs ((U.intoBdd F h ⋙ U.Q).Additive)

instance [∀ i, PreservesFiniteLimits (F i)] : PreservesFiniteLimits (U.into F h) :=
  comp_preservesFiniteLimits (U.intoBdd F h) U.Q

instance [∀ i, PreservesFiniteColimits (F i)] : PreservesFiniteColimits (U.into F h) :=
  comp_preservesFiniteColimits (U.intoBdd F h) U.Q

variable {F} {G : ∀ i, A ⥤ C i} (k : U.Lands G)

/-- Induced natural transformation. -/
def intoTrans (f : ∀ i, F i ⟶ G i) : U.into F h ⟶ U.into G k where
  app X := U.arrow _ _ (fun i => (f i).app X)
  naturality X Y g := by
    rw [into_map, into_map, arrow_comp_arrow, arrow_comp_arrow]
    exact congrArg _ (funext fun i => (f i).naturality g)

lemma intoTrans_app (f : ∀ i, F i ⟶ G i) (X) :
    (U.intoTrans h k f).app X = U.arrow _ _ (fun i => (f i).app X) := rfl

/-- Induced natural isomorphism. -/
def intoIso (e : ∀ i, F i ≅ G i) : U.into F h ≅ U.into G k where
  hom := U.intoTrans h k (fun i => (e i).hom)
  inv := U.intoTrans k h (fun i => (e i).inv)
  hom_inv_id := by
    ext X
    rw [NatTrans.comp_app, intoTrans_app, intoTrans_app, arrow_comp_arrow,
      NatTrans.id_app, ← U.arrow_id]
    exact congrArg _ (funext fun i => ((e i).app X).hom_inv_id)
  inv_hom_id := by
    ext X
    rw [NatTrans.comp_app, intoTrans_app, intoTrans_app, arrow_comp_arrow,
      NatTrans.id_app, ← U.arrow_id]
    exact congrArg _ (funext fun i => ((e i).app X).inv_hom_id)

lemma intoIso_hom_app (e : ∀ i, F i ≅ G i) (X) :
    (U.intoIso h k e).hom.app X = U.arrow _ _ (fun i => (e i).hom.app X) := rfl

lemma intoIso_inv_app (e : ∀ i, F i ≅ G i) (X) :
    (U.intoIso h k e).inv.app X = U.arrow _ _ (fun i => (e i).inv.app X) := rfl

end Bounded

section Raw

/-- Functor into raw rank ultralimit induced by functors in each component. -/
@[instance_reducible]
def rawInto : A ⥤ U.Raw where
  obj X := ⟨fun i => (F i).obj X⟩
  map f := U.rawArrow _ _ fun i => (F i).map f
  map_id := (Functor.pi' F ⋙ U.rawQ).map_id
  map_comp := (Functor.pi' F ⋙ U.rawQ).map_comp

@[simp] lemma rawInto_obj_rep (X) :
    ((U.rawInto F).obj X).rep = fun i => (F i).obj X := rfl

lemma rawInto_map {X Y} (f : X ⟶ Y) :
    (U.rawInto F).map f = U.rawArrow _ _ (fun i => (F i).map f) := rfl

lemma fmap_rawInto {X} (S : Subobject X) :
    S.fmap (U.rawInto F) = U.rawCut _ (fun i => S.fmap (F i)) :=
  (U.rawCut_image ((U.rawInto F).obj S) ((U.rawInto F).obj X) (fun i => (F i).map S.arrow)).symm

instance [Preadditive A] [∀ i, (F i).Additive] : (U.rawInto F).Additive :=
  inferInstanceAs ((Functor.pi' F ⋙ U.rawQ).Additive)

instance [∀ i, PreservesFiniteLimits (F i)] : PreservesFiniteLimits (U.rawInto F) :=
  comp_preservesFiniteLimits (Functor.pi' F) U.rawQ

instance [∀ i, PreservesFiniteColimits (F i)] : PreservesFiniteColimits (U.rawInto F) :=
  comp_preservesFiniteColimits (Functor.pi' F) U.rawQ

variable {F} {G : ∀ i, A ⥤ C i}

/-- Induced natural transformation. -/
def rawIntoTrans (f : ∀ i, F i ⟶ G i) : U.rawInto F ⟶ U.rawInto G where
  app X := U.rawArrow _ _ (fun i => (f i).app X)
  naturality X Y g := by
    rw [rawInto_map, rawInto_map, rawArrow_comp_rawArrow, rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun i => (f i).naturality g)

lemma rawIntoTrans_app (f : ∀ i, F i ⟶ G i) (X) :
    (U.rawIntoTrans f).app X = U.rawArrow _ _ (fun i => (f i).app X) := rfl

/-- Induced natural isomorphism. -/
def rawIntoIso (e : ∀ i, F i ≅ G i) : U.rawInto F ≅ U.rawInto G where
  hom := U.rawIntoTrans (fun i => (e i).hom)
  inv := U.rawIntoTrans (fun i => (e i).inv)
  hom_inv_id := by
    ext X
    rw [NatTrans.comp_app, rawIntoTrans_app, rawIntoTrans_app, rawArrow_comp_rawArrow,
      NatTrans.id_app, ← U.rawArrow_id]
    exact congrArg _ (funext fun i => ((e i).app X).hom_inv_id)
  inv_hom_id := by
    ext X
    rw [NatTrans.comp_app, rawIntoTrans_app, rawIntoTrans_app, rawArrow_comp_rawArrow,
      NatTrans.id_app, ← U.rawArrow_id]
    exact congrArg _ (funext fun i => ((e i).app X).inv_hom_id)

lemma rawIntoIso_hom_app (e : ∀ i, F i ≅ G i) (X) :
    (U.rawIntoIso e).hom.app X = U.rawArrow _ _ (fun i => (e i).hom.app X) := rfl

lemma rawIntoIso_inv_app (e : ∀ i, F i ≅ G i) (X) :
    (U.rawIntoIso e).inv.app X = U.rawArrow _ _ (fun i => (e i).inv.app X) := rfl

end Raw

section PreservesLength

variable [Abelian A] [Length A]

/-- Sufficient criterion to induce a length-preserving functor. -/
def Approaches : Prop :=
  ∀ X, Tendsto (fun i => U.L i ((F i).obj X)) U.u (𝓝 (ENNReal.ofReal (len X)))

variable {U F}

lemma Approaches.lands (h : U.Approaches F) : U.Lands F :=
  fun X => .of_tendsto ENNReal.ofReal_ne_top (h X)

lemma Approaches.lenPres (h : U.Approaches F) : (U.into F h.lands).LenPres := by
  intro X
  apply (ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) (len_nonneg _)).mp
  exact tendsto_nhds_unique (U.tendsto_len _) (h X)

variable [∀ i, Length (C i)] {u : Ultrafilter I}

lemma std_approaches_of_tendsto
    (h : ∀ X, Tendsto (fun i => len ((F i).obj X)) u (𝓝 (len X))) :
    (std C u).Approaches F :=
  fun X => ENNReal.tendsto_ofReal (h X)

lemma std_approaches (h : ∀ᶠ i in u, (F i).LenPres) : (std C u).Approaches F :=
  std_approaches_of_tendsto fun X =>
    tendsto_const_nhds.congr' (h.mono fun _ hi => (hi X).symm)

lemma scaled_approaches {w : I → ℝ}
    (h : ∀ X, Tendsto (fun i => w i * len ((F i).obj X)) u (𝓝 (len X))) :
    (scaled C u w).Approaches F := by
  simp only [Approaches, scaled_L, scaled_u]
  exact fun X => ENNReal.tendsto_ofReal (h X)

end PreservesLength

section Constant

variable (A) [Abelian A] [Length A] (u : Ultrafilter I)

/-- Common category input. -/
abbrev const : Ultra (fun _ : I => A) := std _ u

lemma const_approaches : (const A u).Approaches (fun _ => 𝟭 A) :=
  std_approaches (.of_forall fun _ => .id)

/-- Constant-family functor to rank ultrapower. -/
abbrev diagonal : A ⥤ (const A u).UL :=
  (const A u).into (fun _ => 𝟭 A) (const_approaches A u).lands

lemma diagonal_lenPres : (diagonal A u).LenPres := (const_approaches A u).lenPres

variable {A} {X Y : A}

@[simp] lemma diagonal_obj_rep (X : A) :
    ((diagonal A u).obj X).rep = fun _ => X := rfl

lemma diagonal_map (f : X ⟶ Y) :
    (diagonal A u).map f = (const A u).arrow _ _ (fun _ => f) := rfl

lemma fmap_diagonal (S : Subobject X) :
    S.fmap (diagonal A u) = (const A u).cut _ (fun _ => S) := by
  unfold diagonal
  rw [fmap_into]
  simp

end Constant
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
