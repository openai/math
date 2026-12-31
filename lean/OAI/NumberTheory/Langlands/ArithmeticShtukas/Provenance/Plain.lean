module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Path
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

/-!
The authenticated common-desk criterion agrees with ordinary travel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {I : Type} {S : Theme I} {U : UFrame I}
variable {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {A : S.Patch} {F g : Face} {i j : S.Pad U}

lemma Board.fits (a : Board (docket A β F) i) (u : g ⊆ i.pal) :
    A.Fits β g F i :=
  let h := Finset.mem_singleton_self i.card
  Theme.Patch.fits ⟨u,a.1.sub _ h⟩ (a.1.all _ h) a.2

open Filter in
private lemma agree (a : Board (docket A β F) i) {m}
    (u : Theme.Records.Augment U g i.data g m 1) :
    ((A.sector U g F).zone β).agree {i.card} i.data m := by
  change ∀ᶠ _ in U.f, _
  filter_upwards [a.2.tray,u.enlarges] with z hz h
  rw [← hz]
  exact fun w s => (h.agrees w s).symm

variable [Serre.Available.{0}] {D : Depot K}
variable [Theme.GrowLaw] (l : D.BasicLaw) (h : x.Ground β p s A g F)
include h l

lemma Link.eq_walk {f} (a : Link D x (docket A β F) g i j f) :
    f = D.walk x A g F i j := by
  let b : ((A.sector U g F).zone β).Link i j :=
    ⟨a.src.fits a.inside,a.dst.fits (a.inside.trans a.sub),a.step,a.sub,a.fresh⟩
  obtain ⟨m,o,u,v,w,e⟩ := a.through
  have t : ((A.sector U g F).zone β).Tile i j m :=
    ⟨b,⟨(h.tracks l).valid.valid.pair_layout b,o.2⟩,agree a.src u,agree a.dst v⟩
  exact (cancel_mono (D.incl U x g j.data m)).mp (e.trans (h.step l t).eq.symm)

lemma Via.eq_walk {f} (a : Via D x (docket A β F) g i j f) :
    f = D.walk x A g F i j := by
  obtain ⟨_,_,_,_,_,a,b,rfl⟩ := a
  rw [a.eq_walk l h,b.eq_walk l h]
  exact (h.tracks l).comp (a.src.fits a.inside) (b.src.fits b.inside)
    (b.dst.fits (b.inside.trans b.sub)) a.step.1 b.step.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
