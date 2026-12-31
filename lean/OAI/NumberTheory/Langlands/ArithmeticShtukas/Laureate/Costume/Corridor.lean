module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume.Negative

/-!
# Walking from replay mask to costume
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
variable {q m k} {N : Negative t k E}
variable {T : A.Act} {M : Type} {tap : M → (E.S ⟶ E.S)} {X : x.Spool}
  {D : b.D.Obj} {cash : M → (s.source X ⟶ D)}
  (pos : Cooled G A T) (n : DyeIndex)

local notation "W" => (Subtype.mk _ pos : Coals₀ A)


def Negative.image (N : Negative t k E) (h : E.S ⟶ E.S) :=
  (N.fly n W).hom ≫ (tint n).map (E.β.app T ≫ h.app T)

lemma Tailored.corridor (h : q.Tailored m k) (r : q.Repeats k i N)
    (agr : t.Agrees s i T tap X D cash) :
    ∃ (l : Mor (N.set W) (q.pack X)) (j δ : Brand c.cup.C.Obj),
      Plot j ((reel).map l (𝟙 t.center)) ∧
      Fits δ ((tint n).obj (E.S.obj T)) (t.drape.obj D) ∧
      ∀ a, Across (j * q.tie X) δ (N.image pos n (tap a)) (t.drape.map (cash a)) := by
  obtain ⟨u,w,hu,hw,e⟩ := agr
  obtain ⟨l,p⟩ := r n W X u hu
  refine ⟨l,_,_,p,(hw.map (tint n)).trans (h.spin n D), fun a => ?_⟩
  rw [mul_assoc,walk_eq, inv_mul_cancel_right]
  exact (Plot.iso (N.fly n W)).pull
    (((e a).map (tint n)).trans (h.spin_nat n (cash a)))

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
