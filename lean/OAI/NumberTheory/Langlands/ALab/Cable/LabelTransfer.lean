module

public import OAI.NumberTheory.Langlands.Cable
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.CategoryTheory.Langlands.GPMap

/-!
# Transfer of maps by transfer of predicates

Variant of `GPMap` suited to ultraproducts, phrased on batches of
wires in given plans. In particular, in the API, sums use the
product chosen on the nose in the original category of rows.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ALab.Cable

open scoped Ac

variable {I : Type} (F : LabelFamily I)
  {P : ∀ i, Plan (F.K i)} {Q : Plan F.kit}
  {D : I → Ac.{0}} {C : Ac.{0}} [∀ i, Abel (D i)] [Abel C]
  (A : ∀ i, AF (P i).rows (D i)) (B : AF Q.rows C)

/-- A map on predicate families, preserving lattice operations,
products, and graphs of the additive generators. -/
public structure Transfer where
  sub (X : Cable F P Q) :
    (∀ i, Sb (A i (X.src i).row)) → Sb (B X.tgt.row)
  bot (X) : sub X (fun _ => ⊥) = ⊥
  top (X) : sub X (fun _ => ⊤) = ⊤
  inf (X u v) : sub X (fun i => u i ⊓ v i) = sub X u ⊓ sub X v
  sup (X u v) : sub X (fun i => u i ⊔ v i) = sub X u ⊔ sub X v
  prod (X Y : Cable F P Q) (u v) :
    sub (X.prod Y) (fun i => (A i).prodSb (u i) (v i)) =
      B.prodSb (sub X u) (sub Y v)
  graph (X Y : Cable F P Q) (f : ∀ i, Hom (Y.rep.seq i) (X.rep.seq i)) :
    sub (X.prod Y) (fun i => (A i).graphSb
      ((A i).map ((Y.src i).exact (X.src i) (f i)))) =
      B.graphSb (B.map (Y.tgt.exact X.tgt (Y.rep.limitHom X.rep f)))

-- Transport to the common signature.

@[instance_reducible] def micro (Q : Plan F.kit) (i : I) :=
  (first F P Q i).seq (A i)

@[instance_reducible] def macroAF (P : ∀ i, Plan (F.K i)) :=
  (last F P Q).seq B

variable {F} (x y : cat F P Q)

theorem micro_prod (i : I) (u : Sb (micro F A Q i x)) (v : Sb (micro F A Q i y)) :
    (micro F A Q i).prodSb u v = (A i).prodSb u v := by
  change ((A i).map ((first F P Q i).map bip.fst)).pull u ⊓
      ((A i).map ((first F P Q i).map bip.snd)).pull v = _
  rw [first_map_fst, first_map_snd]
  rfl

theorem micro_graph (i : I) (f : Mor (micro F A Q i x) (micro F A Q i y)) :
    (micro F A Q i).graphSb f = (A i).graphSb f := by
  ext v
  rw [AF.mem_graphSb, AF.mem_graphSb]
  change f ((A i).map ((first F P Q i).map bip.fst) v) =
    (A i).map ((first F P Q i).map bip.snd) v ↔ _
  rw [first_map_fst, first_map_snd]

theorem macro_prod (u : Sb (macroAF F B P x)) (v : Sb (macroAF F B P y)) :
    (macroAF F B P).prodSb u v = B.prodSb u v := by
  change (B.map ((last F P Q).map bip.fst)).pull u ⊓
      (B.map ((last F P Q).map bip.snd)).pull v = _
  rw [last_map_fst, last_map_snd]
  rfl

theorem macro_graph (f : Mor (macroAF F B P x) (macroAF F B P y)) :
    (macroAF F B P).graphSb f = B.graphSb f := by
  ext v
  rw [AF.mem_graphSb, AF.mem_graphSb]
  change f (B.map ((last F P Q).map bip.fst) v) =
    B.map ((last F P Q).map bip.snd) v ↔ _
  rw [last_map_fst, last_map_snd]

namespace Transfer

open CategoryTheory.Langlands

variable {A B} (T : Transfer F A B)

def toGPMap : GPMap (micro F A Q) (macroAF F B P) where
  sub {x} := T.sub (val x)
  bot x := T.bot (val x)
  top x := T.top (val x)
  inf {x} := T.inf (val x)
  sup {x} := T.sup (val x)
  prod {x y} u v := by
    simp only [micro_prod, macro_prod]
    exact T.prod (val x) (val y) u v
  graph {x y} f := by
    simp only [micro_graph, macro_graph]
    exact T.graph (val x) (val y) (down f)

variable (X Y Z : Cable F P Q)

/-- Induced map on arrows. -/
public def map (f : ∀ i, Mor (A i (X.src i).row) (A i (Y.src i).row)) :
    Mor (B X.tgt.row) (B Y.tgt.row) :=
  T.toGPMap.map (X := X.obj) (Y := Y.obj) f

public section

variable (f : ∀ i, Mor (A i (X.src i).row) (A i (Y.src i).row))

theorem graph_map :
    T.sub (X.prod Y) (fun i => (A i).graphSb (f i)) =
      B.graphSb (T.map X Y f) := by
  have h := T.toGPMap.sub_graph (X := X.obj) (Y := Y.obj) f
  simp only [micro_graph, macro_graph] at h
  exact h

theorem push (u) :
    T.sub Y (fun i => (f i).push (u i)) = (T.map X Y f).push (T.sub X u) :=
  T.toGPMap.push (X := X.obj) (Y := Y.obj) f u

theorem pull (u) :
    T.sub X (fun i => (f i).pull (u i)) = (T.map X Y f).pull (T.sub Y u) :=
  T.toGPMap.pull (X := X.obj) (Y := Y.obj) f u

theorem range : T.sub Y (fun i => (f i).range) = (T.map X Y f).range :=
  T.toGPMap.range (X := X.obj) (Y := Y.obj) f

theorem ker : T.sub X (fun i => (f i).ker) = (T.map X Y f).ker :=
  T.toGPMap.ker (X := X.obj) (Y := Y.obj) f

theorem map_aid : T.map X X (fun _ => aid _) = aid _ :=
  T.toGPMap.map_aid X.obj

theorem map_seq (g) :
    T.map X Z (fun i => f i ≫ₐ g i) = T.map X Y f ≫ₐ T.map Y Z g :=
  T.toGPMap.map_seq (X := X.obj) (Y := Y.obj) (Z := Z.obj) f g

theorem map_add (g) : T.map X Y (fun i => f i + g i) = T.map X Y f + T.map X Y g :=
  T.toGPMap.map_add (X := X.obj) (Y := Y.obj) f g

theorem map_exact (g : ∀ i, Hom (Y.rep.seq i) (X.rep.seq i)) :
    T.map X Y (fun i => (A i).map ((Y.src i).exact (X.src i) (g i))) =
      B.map (Y.tgt.exact X.tgt (Y.rep.limitHom X.rep g)) :=
  T.toGPMap.map_gen (X := X.obj) (Y := Y.obj) ⟨g⟩

end
end Transfer
end OAI.NumberTheory.Langlands.ALab.Cable
