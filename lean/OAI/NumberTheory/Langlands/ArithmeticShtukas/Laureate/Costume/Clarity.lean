module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume.Corridor

/-!
# Pixel ink from the wardrobe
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


namespace Tailored

variable (h : q.Tailored m k) (u : Pixel G)
include h

lemma clarity {l : Mor (N.set W) (q.pack X)} {j δ : Brand c.cup.C.Obj}
    (pl : Plot j ((reel).map l (𝟙 t.center)))
    (fw : Fits δ ((tint n).obj (E.S.obj T)) (t.drape.obj D))
    (co : ∀ a, Across (j * q.tie X) δ (N.image pos n (tap a)) (t.drape.map (cash a)))
    (note : (s.receipt X D cash).Note u) :
    Paint q.ink (q.label m u X * map (eye u) j⁻¹) note.cash
      (fun a => (eye u).map (N.image pos n (tap a))) := by
  rw [label,mul_assoc, ← map_mul,← mul_inv_rev]
  exact (h.paint u X cash _ note.show_cash).change
    ((pl.fits.trans (h.tie X)).symm.map _) (fw.symm.map _) (fun a => (co a).symm.map _)


lemma glint {A' : (rainbow p).wired} {l : Mor A' (q.pack X)} {j}
    (pl : Plot j ((reel).map l (𝟙 t.center)))
    {D' : b.D.Obj} (f : s.meter ⟶ D')
    {Z} (a : x.Ws.arr (s.page u) Z)
    (tag : (feeTint x).Reads (s.lettering u) a ((s.fee u).map f))
    {Y} (g : x.Ws.arr X Y) :
    Dot q.ink (q.label m u X * map (eye u) j⁻¹)
      (x.Ws.join q.tandem g a)
      ((eye u).map ((reel).map (l ≫ₐ q.left g) (q.right f))) := by
  rw [← Category.id_comp (q.right f), (reel).map_comp]
  exact (h.read u f a g tag).change ((pl.start _).symm.map _)

end Tailored

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
