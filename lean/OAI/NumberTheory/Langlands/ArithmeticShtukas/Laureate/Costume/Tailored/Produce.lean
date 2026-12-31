module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take.Theater
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume.Clarity

/-!
# Costume produces plays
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

variable {f : ℝ} (fee : (B.P UpperHalfPlane.I).Ioc f (f+1) t.center)
  (ready : c.lyre.Ready B k)
variable {q m k} {N : Negative t k E}



lemma Tailored.develops (h : q.Tailored m k) (r : q.Repeats k i N) :
    t.Develops s m k i (N.film fee ready) := by
  intro T M tap X D cash agr pos v
  refine ⟨q.cost, fun a => q.out a.1, fun a => q.right a.2,
    h.positive, fun u a _ g => h.bound u a.2 g, fun n => ?_⟩
  obtain ⟨l,j,δ,pl,fw,co⟩ := h.corridor i pos n r agr
  refine ⟨q.tandem,q.pack,fun _ g => l ≫ₐ q.left g,h.packed, fun u => ?_⟩
  have show_row := h.clarity pos n u pl fw co (v u)
  obtain ⟨e,hw⟩ := show_row.left
  rw [← hw] at show_row
  refine ⟨q.ink,e,h.rates,(Laureate.paint e).mp show_row, ?_⟩
  intro a _ _ g tag _ f
  have z := h.glint u pl a.2 g tag f
  rw [← hw] at z
  exact (dot e).mp z


lemma Tailored.plays (h : q.Tailored m k) : t.Plays s m k where
  fits := h.fits
  cued := h.cued
  develops pure i _ fee ready := by
    obtain ⟨N,n,r⟩ := h.negative i fee ready pure
    exact ⟨_,n,h.develops i fee ready r⟩

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
