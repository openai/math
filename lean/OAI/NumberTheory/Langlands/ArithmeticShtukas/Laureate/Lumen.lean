module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Beacon
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-!
# Spectating a pixel with a tag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false
variable [Db.Law] [W.Sound]

abbrev lumen (X Y) (u : Brand (Db W.C).Obj) :=
  band W e X Y * push (beacon W e X) u

attribute [local irreducible] DGCat.instCategoryObj

variable {W} {P Q : (Db W.C).Obj} {u v : Brand (Db W.C).Obj}

lemma lumen_fits (X) (h : Fits u (W.wearing Y) P) :
    Fits (lumen W e X Y u) (W.wearing (X ⊗ₒ Y)) ((beacon W e X).ob P) :=
  (band_fits W e X Y).trans (h.push _)

lemma lumen_across (X) {g : W.arr Y Z} {k : P ⟶ Q}
    (h : Across u v (printWire W g) k) :
    Across (lumen W e X Y u) (lumen W e X Z v)
      (printWire W (W.join e (aid (W.F X)) g)) ((beacon W e X).h.map k) :=
  (band_across W e X g).trans (h.push _)

variable {e}

lemma Gleam.lumen_at {f : W.arr V X} {α} (r : Gleam W e f α) (h : Fits u (W.wearing Y) P) :
    Across (lumen W e V Y u) (lumen W e X Y u)
      (printWire W (W.join e f (aid (W.F Y)))) (atV α P) :=
  (r Y).trans (natural_vertex α h)


abbrev both {A B : DGCat.{0}} {F G : Enh A B} (α : F ⟶ G) {x y} (g : x ⟶ y) :
    F.ob x ⟶ G.ob y :=
  atV α x ≫ G.h.map g

lemma Gleam.lumen_both {f : W.arr V X} {α} (r : Gleam W e f α)
    {g : W.arr Y Z} {k : P ⟶ Q} (h : Across u v (printWire W g) k) :
    Across (lumen W e V Y u) (lumen W e X Z v)
      (printWire W (W.join e f g)) (both α k) := by
  have a := (r.lumen_at h.left).comp (lumen_across e X h)
  rwa [← print_seq, ← W.join_seq, Mor.seq_aid, Mor.aid_seq] at a

omit [Db.Law] in
lemma atV_both {A B : DGCat.{0}} {F G : Enh A B} (α : F ⟶ G)
    {D : Shape} {x y : Diag D A} (k : x ⟶ y) (i) :
    atV (both (post2 D α) k) i = both α (atV k i) := by
  unfold both
  rw [atV_comp,atV_post2,atV_preMap,atV_post_enh]


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
