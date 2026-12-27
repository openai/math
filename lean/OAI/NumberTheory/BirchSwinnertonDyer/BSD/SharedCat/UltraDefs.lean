module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Serre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Model


@[expose] public section

noncomputable section

universe w v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

variable {I : Type w} (C : I → Type u)
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]

/-- Data for a rank ultralimit. -/
structure Ultra where
  /-- The ultrafilter. -/
  u : Ultrafilter I
  /-- Lengths (possibly infinite, possibly non-faithful). -/
  L : ∀ i : I, Len (C i) ℝ≥0∞

variable {C}

namespace Ultra

variable (U : Ultra C)

lemma exists_piLen : ∃ L' : Len (∀ i, C i) ℝ≥0∞,
    ∀ X, Tendsto (fun i => U.L i (X i)) U.u (𝓝 (L' X)) := by
  let g (X : ∀ i, C i) := (U.u.map (fun i => U.L i (X i))).lim
  have h (X) : Tendsto (fun i => U.L i (X i)) U.u (𝓝 (g X)) :=
    (U.u.map _).le_nhds_lim
  refine ⟨⟨g, ?_, fun _ => bot_le, ?_, ?_⟩, h⟩
  · intro X hX
    exact tendsto_nhds_unique (h X) (tendsto_const_nhds.congr fun i =>
      ((U.L i).len_of_isZero (Pi.isZero_iff.mp hX i)).symm)
  · intro X Y e
    exact tendsto_nhds_unique (h X) ((h Y).congr fun i =>
      ((U.L i).len_iso (Pi.isoApp e i)).symm)
  · intro S hS
    exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i =>
      ((U.L i).len_shortExact ((Pi.shortExact_iff _).mp hS i)).symm)

/-- Limiting length on families. -/
def piLen : Len (∀ i, C i) ℝ≥0∞ := (exists_piLen U).choose

lemma tendsto_piLen (X : ∀ i, C i) : Tendsto (fun i => U.L i (X i)) U.u (𝓝 (U.piLen X)) :=
  (exists_piLen U).choose_spec X

/-- Families whose lengths are bounded on some set in the ultrafilter. -/
def Bounded : ObjectProperty (∀ i, C i) := U.piLen.finite

instance : U.Bounded.IsSerreClass := inferInstanceAs (U.piLen.finite.IsSerreClass)

lemma bounded_iff (X) : U.Bounded X ↔ U.piLen X ≠ ∞ := Iff.rfl

/-- The category of bounded families. -/
abbrev Bdd := U.Bounded.FullSubcategory

/-- Limiting length restricted to bounded families (real-valued). -/
def bddLen : Len U.Bdd ℝ := U.piLen.finLen

lemma ofReal_bddLen (X : U.Bdd) : ENNReal.ofReal (U.bddLen X) = U.piLen X.obj :=
  U.piLen.ofReal_finLen _

/-- Rank ultralimit on all families, with faithful extended length. -/
structure Raw (U : Ultra C) where
  /-- Family representative. -/
  rep : ∀ i, C i

/-- Rank ultralimit on bounded families, with faithful real length. -/
structure UL (U : Ultra C) where
  /-- Family representative. -/
  rep : ∀ i, C i
  /-- The family is bounded (on some set in the ultrafilter). -/
  bounded : U.Bounded rep

/-- The bounded family. -/
@[instance_reducible]
def UL.family {U : Ultra C} (X : U.UL) : U.Bdd :=
  ⟨X.rep, X.bounded⟩

@[simp] lemma UL.family_obj {U : Ultra C} (X : U.UL) : X.family.obj = X.rep := rfl

/-- Object bijection. -/
def rawObjEquiv : (∀ i, C i) ≃ U.Raw where
  toFun := Raw.mk
  invFun := Raw.rep

/-- Object bijection. -/
def objEquiv : U.Bdd ≃ U.UL where
  toFun X := ⟨X.obj, X.property⟩
  invFun := UL.family

open ObjectProperty.SerreClassLocalization

section Raw

instance : Category.{max u v w} U.Raw :=
  (Serre.model U.piLen.null U.rawObjEquiv).cat

instance : Abelian U.Raw :=
  (Serre.model U.piLen.null U.rawObjEquiv).ab

/-- The quotient functor (all families). -/
@[instance_reducible]
def rawQ : (∀ i, C i) ⥤ U.Raw where
  obj := Raw.mk
  map := (Serre.model U.piLen.null U.rawObjEquiv).maps.map
  map_id := (Serre.model U.piLen.null U.rawObjEquiv).maps.map_id
  map_comp := (Serre.model U.piLen.null U.rawObjEquiv).maps.map_comp

instance : U.rawQ.IsLocalization U.piLen.null.isoModSerre :=
  (Serre.model U.piLen.null U.rawObjEquiv).isLocalization

instance : U.rawQ.Additive :=
  (Serre.model U.piLen.null U.rawObjEquiv).additive

instance : PreservesFiniteLimits U.rawQ := preservesFiniteLimits _ U.piLen.null

instance : PreservesFiniteColimits U.rawQ := preservesFiniteColimits _ U.piLen.null

lemma rawQ_obj_bijective : Function.Bijective U.rawQ.obj := U.rawObjEquiv.bijective

@[simp] lemma rawQ_obj_rep (X) : (U.rawQ.obj X).rep = X := rfl

instance : U.rawQ.EssSurj := Localization.essSurj _ U.piLen.null.isoModSerre

lemma rawQ_subobjectSurjective : U.rawQ.SubobjectSurjective :=
  .of_isLocalization U.piLen.null.isoModSerre

lemma exists_length_raw :
    ∃ l : LengthInf U.Raw, ∀ X, l.chosen (U.rawQ.obj X) = U.piLen X := by
  have h (X) : IsZero (U.rawQ.obj X) ↔ U.piLen X = 0 := isZero_obj_iff _ U.piLen.null X
  exact ⟨⟨U.piLen.descend U.rawQ U.rawQ_subobjectSurjective (fun X => (h X).mp),
    U.piLen.descend_faithful _ _ _ fun X => (h X).mpr⟩, U.piLen.descend_obj _ _ _⟩

instance : LengthInf U.Raw := U.exists_length_raw.choose

lemma elen_rawQ (X) : elen (U.rawQ.obj X) = U.piLen X :=
  U.exists_length_raw.choose_spec X

lemma tendsto_raw (X : U.Raw) : Tendsto (fun i => U.L i (X.rep i)) U.u (𝓝 (elen X)) :=
  (U.elen_rawQ X.rep).symm ▸ U.tendsto_piLen _

end Raw

section UL

instance : Category.{max u v w} U.UL :=
  (Serre.model U.bddLen.null U.objEquiv).cat

instance : Abelian U.UL :=
  (Serre.model U.bddLen.null U.objEquiv).ab

/-- The quotient functor (bounded families). -/
@[instance_reducible]
def Q : U.Bdd ⥤ U.UL where
  obj X := ⟨X.obj, X.property⟩
  map := (Serre.model U.bddLen.null U.objEquiv).maps.map
  map_id := (Serre.model U.bddLen.null U.objEquiv).maps.map_id
  map_comp := (Serre.model U.bddLen.null U.objEquiv).maps.map_comp

instance : U.Q.IsLocalization U.bddLen.null.isoModSerre :=
  (Serre.model U.bddLen.null U.objEquiv).isLocalization

instance : U.Q.Additive :=
  (Serre.model U.bddLen.null U.objEquiv).additive

instance : PreservesFiniteLimits U.Q := preservesFiniteLimits _ U.bddLen.null

instance : PreservesFiniteColimits U.Q := preservesFiniteColimits _ U.bddLen.null

lemma Q_obj_bijective : Function.Bijective U.Q.obj := U.objEquiv.bijective

@[simp] lemma Q_obj_rep (X) : (U.Q.obj X).rep = X.obj := rfl

instance : U.Q.EssSurj := Localization.essSurj _ U.bddLen.null.isoModSerre

lemma Q_subobjectSurjective : U.Q.SubobjectSurjective :=
  .of_isLocalization U.bddLen.null.isoModSerre

lemma exists_length :
    ∃ l : Length U.UL, ∀ X, l.chosen (U.Q.obj X) = U.bddLen X := by
  have h (X) : IsZero (U.Q.obj X) ↔ U.bddLen X = 0 := isZero_obj_iff _ U.bddLen.null X
  exact ⟨.ofLen (U.bddLen.descend U.Q U.Q_subobjectSurjective (fun X => (h X).mp))
    (U.bddLen.descend_faithful _ _ _ fun X => (h X).mpr), U.bddLen.descend_obj _ _ _⟩

instance : Length U.UL := U.exists_length.choose

lemma len_Q (X) : len (U.Q.obj X) = U.bddLen X :=
  U.exists_length.choose_spec X

@[simp] lemma Q_obj_family (X) : (U.Q.obj X).family = X := rfl

lemma ofReal_len (X : U.UL) : ENNReal.ofReal (len X) = U.piLen X.rep :=
  (congrArg ENNReal.ofReal (U.len_Q X.family)).trans (U.ofReal_bddLen _)

lemma tendsto_len (X : U.UL) : Tendsto (fun i => U.L i (X.rep i)) U.u
    (𝓝 (ENNReal.ofReal (len X))) := by
  rw [U.ofReal_len]
  exact U.tendsto_piLen _

end UL

/-- Arrow induced by a family of arrows. -/
def rawArrow (X Y : U.Raw) (f : ∀ i, X.rep i ⟶ Y.rep i) : X ⟶ Y :=
  U.rawQ.map f

/-- Arrow induced by a family of arrows. -/
def arrow (X Y : U.UL) (f : ∀ i, X.rep i ⟶ Y.rep i) : X ⟶ Y :=
  U.Q.map (show X.family ⟶ Y.family from ⟨f⟩)

-- Seal to avoid defeq unfolding subobject operations through several categories.
opaque rawCutPacket :
    { c : (X : U.Raw) → (∀ i, Subobject (X.rep i)) → Subobject X //
      ∀ X S, c X S = (Subobject.pi S).fmap U.rawQ } :=
  ⟨fun _ S => (Subobject.pi S).fmap U.rawQ, fun _ _ => rfl⟩

/-- Cut induced by a family of cuts. -/
def rawCut (X : U.Raw) (S : ∀ i, Subobject (X.rep i)) : Subobject X :=
  U.rawCutPacket.1 X S

lemma rawCut_def (X : U.Raw) (S : ∀ i, Subobject (X.rep i)) :
    U.rawCut X S = (Subobject.pi S).fmap U.rawQ :=
  U.rawCutPacket.2 X S

opaque cutPacket :
    { c : (X : U.UL) → (∀ i, Subobject (X.rep i)) → Subobject X //
      ∀ X S, c X S =
        ((Subobject.ambientOrderIso X.family).symm (Subobject.pi S)).fmap U.Q } :=
  ⟨fun X S => ((Subobject.ambientOrderIso X.family).symm (Subobject.pi S)).fmap U.Q,
    fun _ _ => rfl⟩

/-- Cut induced by a family of cuts. -/
def cut (X : U.UL) (S : ∀ i, Subobject (X.rep i)) : Subobject X :=
  U.cutPacket.1 X S

lemma cut_def (X : U.UL) (S : ∀ i, Subobject (X.rep i)) :
    U.cut X S = ((Subobject.ambientOrderIso X.family).symm (Subobject.pi S)).fmap U.Q :=
  U.cutPacket.2 X S

/-- Change of weights (extended scaling). -/
def scaleLen {D : Type*} [Category* D] [Abelian D]
    (L : Len D ℝ≥0∞) (x : ℝ≥0∞) : Len D ℝ≥0∞ :=
  L.map (x * ·) (mul_zero _) (fun _ => bot_le) (fun _ _ => mul_add ..)

/-- Change of weights. -/
@[instance_reducible]
def scale (w : I → ℝ≥0∞) : Ultra C :=
  ⟨U.u, fun i => scaleLen (U.L i) (w i)⟩

lemma scale_L (w : I → ℝ≥0∞) (i : I) (X : C i) :
    (U.scale w).L i X = w i * U.L i X := rfl

@[simp] lemma scale_u (w : I → ℝ≥0∞) : (U.scale w).u = U.u := rfl

variable (C)

/-- Standard extended lengths as input. -/
@[instance_reducible]
def stdInf [∀ i, LengthInf (C i)] (u : Ultrafilter I) : Ultra C :=
  ⟨u, fun i => LengthInf.std (C i)⟩

lemma stdInf_L [∀ i, LengthInf (C i)] (u : Ultrafilter I) (i : I) (X : C i) :
    (stdInf C u).L i X = elen X := rfl

@[simp] lemma stdInf_u [∀ i, LengthInf (C i)] (u : Ultrafilter I) :
    (stdInf C u).u = u := rfl

variable [∀ i, Length (C i)] (u : Ultrafilter I)

/-- Standard length inputs. -/
@[instance_reducible]
def std : Ultra C :=
  ⟨u, fun i => (Length.std (C i)).ofReal⟩

lemma std_L (i : I) (X : C i) : (std C u).L i X = ENNReal.ofReal (len X) := rfl

@[simp] lemma std_u : (std C u).u = u := rfl

/-- Standard length inputs with weights (intended nonnegative, truncated to
zero if negative). -/
@[instance_reducible]
def scaled (w : I → ℝ) : Ultra C :=
  (std C u).scale (fun i => ENNReal.ofReal (w i))

lemma scaled_L (w : I → ℝ) (i : I) (X : C i) :
    (scaled C u w).L i X = ENNReal.ofReal (w i * len X) := by
  rw [ENNReal.ofReal_mul' (len_nonneg _)]
  rfl

@[simp] lemma scaled_u (w : I → ℝ) : (scaled C u w).u = u := rfl

end Ultra

/-- Countable incompleteness: a natural number tending to infinity along the
ultrafilter. Used for completeness of rank ultralimits. -/
class CountablyIncomplete (u : Ultrafilter I) : Prop where
  exists_tendsto : ∃ n : I → ℕ, Tendsto n u atTop

instance (U : Ultra C) [CountablyIncomplete U.u] (w : I → ℝ≥0∞) :
    CountablyIncomplete (U.scale w).u :=
  inferInstanceAs (CountablyIncomplete U.u)

variable (u : Ultrafilter I) [CountablyIncomplete u]

instance [∀ i, LengthInf (C i)] : CountablyIncomplete (Ultra.stdInf C u).u :=
  inferInstanceAs (CountablyIncomplete u)

instance [∀ i, Length (C i)] : CountablyIncomplete (Ultra.std C u).u :=
  inferInstanceAs (CountablyIncomplete u)

instance [∀ i, Length (C i)] (w : I → ℝ) : CountablyIncomplete (Ultra.scaled C u w).u :=
  inferInstanceAs (CountablyIncomplete u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
