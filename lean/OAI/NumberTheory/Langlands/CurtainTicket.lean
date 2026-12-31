module

public import OAI.NumberTheory.Langlands.LatticeModifications.CurtainSampleLaw.CurtainSample
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.Calibration.Color
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Curtain samples and tickets -/

public section
namespace OAI.NumberTheory.Langlands

open DG LatticeModifications Lab Calibration _root_.CategoryTheory Filter

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

lemma DG.DMap.Shows.admits {C D : DGCat.{0}} [Stable C] [Stable D]
    [TensorMeasured N] [Law.Calc]
    {P : Price C.triCat} {Q : Price D.triCat}
    {s : ActionA C.triCat.ac N} {t : ActionA D.triCat.ac N}
    {r} {F : C ⟶ D} (d : F.Shows P Q r) (m : s.DSlide t F)
    {q} (a : Admits t Q q) :
    Admits s P (q ∘ F.obj) :=
  ⟨dir_sharp F.exact m d.low d.high (fun X => (d.mass X).le) a.1,
   dir_sharp F.exact m d.low d.high (fun X => (d.mass X).le) a.2⟩

namespace LatticeModifications.Lab.Venue.Festive

variable [BookLaw] [CurtainSampleLaw N]
    {ι κ : Type} [Finite ι] {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m : Seal.Mode} {W : M.Venue} {t : Performance W.C N}
    {p : Route ι κ}
    (h : W.Festive t) (l : W.License L p)

include h l

lemma deferSample :
    L.Clear m (W.defer L p).P.price ∧
    ∃ e, (W.defer L p).Festive e ∧ t.action.DSlide e.action (W.delay L p) ∧
      ∀ q, W.Through (p L.base) q → q ∈ W.curtain t →
        W.late L p q ∈ (W.defer L p).curtain e := by
  let := l.finite
  have stock := (stock_deferCat l.toStaffed.bench l.safe).inPrint
  let := stock.valid.pre_stable
  obtain ⟨e,f,⟨s⟩,a⟩ := CurtainSampleLaw.sample (B := W.deferCat L p)
    (fun _ => t) stock (.of_forall (fun _ => rfl)) (.of_forall (fun _ => h))
  exact ⟨fun _ hz => m.complete (stock.complete hz),e,f,
    s.exec (W.exec_delay L p) (fun _ => .id _),
    fun _ b g => a _ b.defer (.of_forall fun _ => g)⟩

lemma ticket [SealLaw] [TensorMeasured N] [Law.Calc]
    {r : A.seed.Carriage N} {e : Performance (A.sec m).C N}
    {g : A.seed.Rep W.C.Obj} {q y}
    (c : A.Carnival m r e) (k : r.Rides g.trace t.action)
    (b : A.Tender m W p g q y) (x : W.Through (p L.base) q) (a : q ∈ W.curtain t) :
    y ∈ (A.sec m).curtain e := by
  obtain ⟨s,F,w,rfl⟩ := b
  obtain ⟨u,e',f,d,j⟩ := h.deferSample (m := m) l
  have n := c.slide (g := g.post (W.delay L p).h) u f.access (k.post (d.on_rep.some)) w
  have r : W.late L p q ∘ F.obj ∈ (A.sec m).curtain e :=
    fun _ hz => (w.shows hz).admits n (j _ x a _ hz)
  exact Submodule.smul_of_tower_mem _ s⁻¹ r

end LatticeModifications.Lab.Venue.Festive
end OAI.NumberTheory.Langlands
