module

public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.GP

/-!
# Map on predicates inducing a map on arrows

A homomorphism of predicates on a family of wires induces a functorial
operation on morphisms. See `OAI.NumberTheory.Langlands.GP` for the underlying trick.
We need this in a direct form compatible with writing the input and
output arrows in existing `Abel`s.
-/

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac} {I : Type*} {B : I → Ac.{u}} {D : Ac.{u}}
variable [∀ i, Abel (B i)] [Abel D]

/-- A transfer map on predicates. -/
public structure GPMap (F : ∀ i, AF C (B i)) (G : AF C D) where
  sub : ∀ {X : C}, (∀ i, Sb (F i X)) → Sb (G X)
  bot (X : C) : sub (X := X) (fun _ => ⊥) = ⊥
  top (X : C) : sub (X := X) (fun _ => ⊤) = ⊤
  inf {X : C} (S T : ∀ i, Sb (F i X)) :
    sub (fun i => S i ⊓ T i) = sub S ⊓ sub T
  sup {X : C} (S T : ∀ i, Sb (F i X)) :
    sub (fun i => S i ⊔ T i) = sub S ⊔ sub T
  prod {X Y : C} (S : ∀ i, Sb (F i X)) (T : ∀ i, Sb (F i Y)) :
    sub (fun i => (F i).prodSb (S i) (T i)) = G.prodSb (sub S) (sub T)
  graph {X Y : C} (f : Mor X Y) :
    sub (fun i => (F i).graphSb ((F i).map f)) = G.graphSb (G.map f)

namespace GPMap

variable {F : ∀ i, AF C (B i)} {G : AF C D} (P : GPMap F G) {X Y Z : C}

public theorem exists_map (f : ∀ i, Mor (F i X) (F i Y)) :
    ∃ g : Mor (G X) (G Y), P.sub (fun i => (F i).graphSb (f i)) = G.graphSb g := by
  simp_rw [eq_comm (a := P.sub _)]
  apply G.of_complement
  · rw [← P.bot X, ← P.top Y, ← P.prod, ← P.inf]
    simp only [AF.graphSb_inf, P.bot]
  · rw [← P.bot X, ← P.top Y, ← P.prod, ← P.sup]
    simp only [AF.graphSb_sup, P.top]

/-- The induced operation on arrows, specified by `sub_graph`. -/
public def map (f : ∀ i, Mor (F i X) (F i Y)) : Mor (G X) (G Y) :=
  (P.exists_map f).choose

public theorem sub_graph (f : ∀ i, Mor (F i X) (F i Y)) :
    P.sub (fun i => (F i).graphSb (f i)) = G.graphSb (P.map f) :=
  (P.exists_map f).choose_spec

public theorem map_gen (f : Mor X Y) :
    P.map (fun i => (F i).map f) = G.map f := by
  rw [← G.graphSb_inj, ← P.sub_graph, P.graph]

public theorem map_aid (X : C) : P.map (fun i => aid (F i X)) = aid (G X) := by
  simpa only [AF.map_aid] using P.map_gen (aid X)

/- Package the graph of the subobject operation as a GP indexed by
the input family plus the target. -/

abbrev bunch (B : I → Ac.{u}) (D : Ac.{u}) : Option I → Ac.{u} := Option.rec D B

local instance bunAbel : ∀ i, Abel (bunch B D i) :=
  Option.rec (inferInstance : Abel D) (fun i => (inferInstance : Abel (B i)))

abbrev pack (F : ∀ i, AF C (B i)) (G : AF C D) : ∀ i, AF C (bunch B D i) :=
  Option.rec G F

def gp : GP (pack F G) where
  Good S := P.sub (fun i => S (.some i)) = S none
  bot := P.bot
  top := P.top
  inf hs ht := (P.inf _ _).trans (congrArg₂ (· ⊓ ·) hs ht)
  sup hs ht := (P.sup _ _).trans (congrArg₂ (· ⊔ ·) hs ht)
  prod_iff S T :=
    let s := fun i => S (.some i)
    let t := fun i => T (.some i)
    show P.sub (fun i => (F i).prodSb (s i) (t i)) =
      G.prodSb (S none) (T none) ↔ _ from
    (P.prod s t).symm ▸ G.prodSb_inj
  graph := P.graph

def packSub (S : ∀ i, Sb (F i X)) : ∀ i, Sb (pack F G i X) :=
  Option.rec (P.sub S) S

def packMor (f : ∀ i, Mor (F i X) (F i Y)) : ∀ i, Mor (pack F G i X) (pack F G i Y) :=
  Option.rec (P.map f) f

theorem good (S : ∀ i, Sb (F i X)) : P.gp.Good (P.packSub S) := rfl

theorem arrow (f : ∀ i, Mor (F i X) (F i Y)) : P.gp.Arrow (P.packMor f) :=
  P.sub_graph f

public theorem push (f : ∀ i, Mor (F i X) (F i Y)) (S : ∀ i, Sb (F i X)) :
    P.sub (fun i => (f i).push (S i)) = (P.map f).push (P.sub S) :=
  P.gp.push (P.arrow f) (P.good S)

public theorem pull (f : ∀ i, Mor (F i X) (F i Y)) (T : ∀ i, Sb (F i Y)) :
    P.sub (fun i => (f i).pull (T i)) = (P.map f).pull (P.sub T) :=
  P.gp.pull (P.arrow f) (P.good T)

public theorem range (f : ∀ i, Mor (F i X) (F i Y)) :
    P.sub (fun i => (f i).range) = (P.map f).range :=
  P.gp.range (P.arrow f)

public theorem ker (f : ∀ i, Mor (F i X) (F i Y)) :
    P.sub (fun i => (f i).ker) = (P.map f).ker :=
  P.gp.ker (P.arrow f)

public theorem map_seq (f : ∀ i, Mor (F i X) (F i Y)) (g : ∀ i, Mor (F i Y) (F i Z)) :
    P.map (fun i => f i ≫ₐ g i) = P.map f ≫ₐ P.map g := by
  rw [← G.graphSb_inj, ← P.sub_graph]
  exact P.gp.seq (P.arrow f) (P.arrow g)

public theorem map_add (f g : ∀ i, Mor (F i X) (F i Y)) :
    P.map (fun i => f i + g i) = P.map f + P.map g := by
  rw [← G.graphSb_inj, ← P.sub_graph]
  exact P.gp.add (P.arrow f) (P.arrow g)

end GPMap

end OAI.CategoryTheory.Langlands
