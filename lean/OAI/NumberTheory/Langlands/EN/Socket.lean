module

public import OAI.NumberTheory.Langlands.EN.Scene
public import OAI.NumberTheory.Langlands.LabelKit.HasReps.FullPlan
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.HorizontalCategory

/-!
# Defaults for horizontal categories of label kits

Use a `Socket` (full plan compatible with geometry) when we want
all labels in a single horizontal category. Especially
`Geo.socket` for finite labels.

`S.box w` for a wire; `S.obj A` for a label (using `S.wire`);
`S.cell T` for a finite abelian group (using `S.wireFor`).
The three levels are defeq. Using the first on product wires
is convenient for products of predicates.

For instance, at width h write `S.W.eval h (S.box w)` or
`S.W.dual h w.row`. How to read its subobjects on the label:
use `readWire` on `S.W.lens 0 h`. See WireLens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab
open scoped Ac

/-- Bundle two shared theorems needed for realization. -/
class Env : Prop extends EmSceneTheorem, Arrows.Scene.WindowTheorem

variable {K : LabelKit}

/-- Defaults for horizontal boxes. -/
structure Socket (G : Geo K) where
  plan : Plan K
  full : plan.Full
  rates : RatesOK G plan.N

namespace Socket

variable {G : Geo K} (S : Socket G)

@[implicit_reducible] def wire (A) : S.plan.Wire A := S.full.wire A

variable [Env] [Control G] [Split G]
variable {A B C : ALab K} (a : S.plan.Wire A) (b : S.plan.Wire B) (c : S.plan.Wire C)

@[implicit_reducible] def W := (emScene G S.plan S.rates).windows

/-- Horizontal object of a wire. -/
@[implicit_reducible] def box (a : S.plan.Wire A) : S.W.HC := S.W.inc a.row

/-- Using the default wire. -/
@[implicit_reducible] def obj (A : ALab K) := S.box (S.wire A)

opaque dualData : { d : Approx S.plan.N A B →+ Mor (S.box b) (S.box a) //
    ∀ f, d f = S.W.inc.map (a.dual b f) } :=
  ⟨{ toFun f := S.W.inc.map (a.dual b f)
     map_zero' := by rw [map_zero, AF.map_zero]
     map_add' _ _ := by rw [map_add, AF.map_add] }, fun _ => rfl⟩

/-- Map on boxes. See `boxDual_def`; definition opaque to save defeq costs. -/
def boxDual : Approx S.plan.N A B →+ Mor (S.box b) (S.box a) := (S.dualData a b).1

def boxExact : Hom A B →+ Mor (S.box b) (S.box a) :=
  (S.boxDual a b).comp ⟨⟨Approx.exact _, rfl⟩, fun _ _ => rfl⟩

@[implicit_reducible] def dual : Approx S.plan.N A B →+ Mor (S.obj B) (S.obj A) :=
  S.boxDual _ _

@[implicit_reducible] def exact : Hom A B →+ Mor (S.obj B) (S.obj A) :=
  S.boxExact _ _

theorem boxDual_def (f) : S.boxDual a b f = S.W.inc.map (a.dual b f) :=
  (S.dualData a b).2 f

theorem boxExact_def (f) : S.boxExact a b f = S.W.inc.map (a.exact b f) :=
  S.boxDual_def a b (.exact _ f)

theorem boxDual_id : S.boxDual a a (.id _ A) = aid _ := by
  rw [boxDual_def, a.dual_id, AF.map_aid]
  rfl

theorem boxDual_comp (g) (f) : S.boxDual a c (Approx.comp g f) =
    S.boxDual b c g ≫ₐ S.boxDual a b f := by
  rw [boxDual_def, a.dual_comp b, AF.map_seq, boxDual_def, boxDual_def]

theorem boxExact_id : S.boxExact a a (.id A) = aid _ := S.boxDual_id a

theorem boxExact_comp (g) (f) : S.boxExact a c (Hom.comp g f) =
    S.boxExact b c g ≫ₐ S.boxExact a b f :=
  S.boxDual_comp a b c (.exact _ g) (.exact _ f)

/-- Lens on a box. -/
def view (h : ℝ) (a : S.plan.Wire A) (u : Sb (S.W.eval h (S.box a))) : Em G A :=
  Em.act S.rates (.exact _ a.gate (map_add a.equiv)) (S.W.read h u)

/-- Lens using the default wire. -/
@[implicit_reducible] def see (h : ℝ) (A : ALab K) : Sb (S.W.eval h (S.obj A)) → Em G A :=
  S.view h (S.wire A)

/-- Inverse lens on a box. Use only in range. -/
def capture (h : ℝ) (a : S.plan.Wire A) : Em G A → Sb (S.W.eval h (S.box a)) :=
  Function.invFun (S.view h a)

@[implicit_reducible] def record (h : ℝ) (A : ALab K) : Em G A → Sb (S.W.eval h (S.obj A)) :=
  S.capture h (S.wire A)

theorem dual_def (f : Approx S.plan.N A B) :
    S.dual f = S.W.inc.map ((S.wire A).dual (S.wire B) f) :=
  S.boxDual_def ..

theorem exact_def (f : Hom A B) :
    S.exact f = S.W.inc.map ((S.wire A).exact (S.wire B) f) :=
  S.boxExact_def ..

theorem dual_id (A) : S.dual (.id _ A) = aid _ := S.boxDual_id _
theorem exact_id (A) : S.exact (.id A) = aid _ := S.boxExact_id _

theorem dual_comp (g : Approx S.plan.N B C) (f : Approx S.plan.N A B) :
    S.dual (g.comp f) = S.dual g ≫ₐ S.dual f :=
  S.boxDual_comp ..

theorem exact_comp (g : Hom B C) (f : Hom A B) :
    S.exact (g.comp f) = S.exact g ≫ₐ S.exact f :=
  S.boxExact_comp ..

end Socket

namespace Socket

variable {G : Geo finiteKit} (S : Socket G)

@[implicit_reducible] def wireFor (T : Type) [Finite T] [AddCommGroup T] :=
  S.wire (.ofFinite T)

variable [Env] [Control G] [Split G]

/-- Horizontal object of a finite abelian group. -/
@[implicit_reducible] def cell (T : Type) [Finite T] [AddCommGroup T] :=
  S.obj (.ofFinite T)

/-- Lens on a cell. -/
@[implicit_reducible] def scan (h : ℝ) (T : Type) [Finite T] [AddCommGroup T] :
    Sb (S.W.eval h (S.cell T)) → Em G (.ofFinite T) :=
  S.see h (.ofFinite T)

/-- Inverse lens on a cell. Use only in range. -/
@[implicit_reducible] def load (h : ℝ) (T : Type) [Finite T] [AddCommGroup T] :
    Em G (.ofFinite T) → Sb (S.W.eval h (S.cell T)) :=
  S.record h (.ofFinite T)

variable {T U V : Type} [Finite T] [Finite U] [Finite V]
variable [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]

def castMap : (T →+ U) →+ Mor (S.cell U) (S.cell T) :=
  S.exact.comp ⟨⟨fun f => ⟨f, trivial⟩, rfl⟩, fun _ _ => rfl⟩

theorem castMap_def (f : T →+ U) :
    S.castMap f = S.W.inc.map ((S.wireFor T).exact (S.wireFor U) ⟨f, trivial⟩) :=
  S.boxExact_def ..

theorem castMap_id (T : Type) [Finite T] [AddCommGroup T] :
    S.castMap (.id T) = aid _ := S.exact_id _

theorem castMap_comp (g : U →+ V) (f : T →+ U) :
    S.castMap (g.comp f) = S.castMap g ≫ₐ S.castMap f :=
  S.exact_comp (A := .ofFinite T) (B := .ofFinite U) (C := .ofFinite V) ⟨g, trivial⟩ ⟨f, trivial⟩

abbrev castAt (h : ℝ) (f : T →+ U) := (S.W.eval h).map (S.castMap f)

theorem castAt_comp (h : ℝ) (g : U →+ V) (f : T →+ U) :
    S.castAt h (g.comp f) = S.castAt h g ≫ₐ S.castAt h f := by
  rw [castAt, castMap_comp, AF.map_seq]

theorem castAt_id (h : ℝ) (T : Type) [Finite T] [AddCommGroup T] :
    S.castAt h (.id T) = aid _ := by
  rw [castAt, castMap_id, AF.map_aid]

def castIso (e : T ≃+ U) : IsoA (S.cell U) (S.cell T) where
  hom := S.castMap e
  inv := S.castMap e.symm
  hom_inv := by
    rw [← castMap_comp, ← castMap_id]
    exact congrArg _ (AddMonoidHom.ext fun _ => e.apply_symm_apply _)
  inv_hom := by
    rw [← castMap_comp, ← castMap_id]
    exact congrArg _ (AddMonoidHom.ext fun _ => e.symm_apply_apply _)

end Socket

def finiteNulls : Nulls finiteKit where
  null A := Subsingleton A
  unit := inferInstanceAs (Subsingleton Unit)
  prod {A B} _ _ := inferInstanceAs (Subsingleton (A × B))

theorem finite_ratesOK (G : Geo finiteKit) : RatesOK G finiteNulls := by
  intro A h
  have : Subsingleton A := h
  rw [← rate_unit G]
  exact rate_gate G ⟨⟨fun _ => (), fun _ => (0 : A), fun _ => Subsingleton.elim (α := A) _ _, fun _ => rfl⟩,
    trivial⟩

@[implicit_reducible] def Geo.socket (G : Geo finiteKit) : Socket G where
  plan := finiteKit_hasReps.plan finiteNulls
  full := finiteKit_hasReps.full_plan finiteNulls
  rates := finite_ratesOK G

end OAI.NumberTheory.Langlands.EN
