module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume.Fitting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take.Casting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fiat

/-!
# Entering with a palette wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Camera Replay DG.Brand ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {L' : Layout S} {b : Dock z F L'} {ap : Aperture z F d}
variable {p}

variable {c : Crown p r d}

namespace Costume

variable {t : Take c b} {s : Snapshot G b ap} (q : Costume t s)
variable (m : S.Move) (k : Stroke S)

variable {B : Stand c.cup.C.triCat} {A : RatSlot}
  {E : Edge G A B.slot 0} {left : A.Coef ⥤ (Db p.Z.C).Obj}
  (i : E.L ≅ left ⋙ t.actor)
local notation "reel" => c.reel k
local notation "tint" => c.tint k
local notation "wear" => Stock.wearing (rainbow p)
local notation:max "eye" u:max => c.see m (s.pixel u)

/-- Walk from tinted stage to pairing. -/
def walk (n : DyeIndex) (W : A.Coef) (X : x.Spool) (root : Brand (Db p.Z.C).Obj) :
    Brand c.cup.C.Obj :=
  map (tint n) (sig (i.app W) * map t.actor root) * q.entrance k n X

lemma walk_eq (n W X root) : q.walk k i n W X root =
    map (tint n) (t.path i W X root) * q.spin n (s.source X) * (q.tie X)⁻¹ := by
  simp only [walk,entrance,Take.path,map_mul,mul_assoc]
  rfl

namespace Tailored
variable {q m k} (h : q.Tailored m k)
include h

variable (n : DyeIndex)
variable {W W' : A.Coef} {X X' : x.Spool} {u v : Brand (Db p.Z.C).Obj}

lemma walkFits (r : Fits u (left.obj W) (wear X)) :
    Fits (q.walk k i n W X u) ((tint n).obj (E.L.obj W)) (reel (q.pack X) t.center) :=
  (((Brand.fits _).trans (r.map _)).map _).trans (h.entrance _ _)

lemma walking (r : Fits u (left.obj W) (wear X))
    (r' : Fits v (left.obj W') (wear X')) (f : W ⟶ W') :
    ∃ a : Mor (q.pack X) (q.pack X'),
      Across (q.walk k i n W X u) (q.walk k i n W' X' v)
        ((tint n).map (E.L.map f)) ((reel).map a (𝟙 t.center)) := by
  obtain ⟨g,cg⟩ := wire_across (rainbow p) r r' (left.map f)
  obtain ⟨a,e⟩ := h.color n g
  have z := (across (i.app W) (i.app W')).mpr (i.hom.naturality f)
  exact ⟨a,((z.trans (cg.map t.actor)).map _).trans e⟩

end Tailored

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
