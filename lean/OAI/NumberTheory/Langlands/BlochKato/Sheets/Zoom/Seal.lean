module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom.Sepia
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Statement
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Clip.Potential

/-!
# Activating width convergence and density laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Zoom
open Transverse Survey

private lemma total_mean {J : Gap F} (T : Total J) : MeanGap J :=
  ⟨T.cut,T.limit⟩

private lemma stamp_laws {L U : F} {J : Gap F} (T : Total J)
    {r u c} (s : Stamp U L r u c)
    (h : Crossed U) (hk : ∃ g, Hooks (Fragment.cost U L) g)
    (le : L ≤ U) (fix : ∀ d, F.cut d L = L) : Laws J U r := by
  refine Raw.laws (L := L) {
    le := le
    floor := fix
    finite := fun w => lt_top_iff_ne_top.mpr (s.finite w)
    hooks := hk
    kos := ?_
    kos' := ?_
    area := ?_
    free := ?_
  } (total_mean T)
  · intro i a b ha hb
    have := T.limit (s.rectangle le ((B.ax_nonneg _).mpr ha) ((B.ax_nonneg _).mpr hb)
      (fix _) (h.pair i ha hb).swap).tendsto
    cases i <;> simpa [box,sl,polar,wp,mul_assoc] using this
  · intro i a d ha hd e
    have := T.limit (s.rectangle le ((B.ax_nonneg _).mpr ha) ((B.ax_nonneg _).mpr hd)
      (fix _) (h.same i e)).tendsto
    cases i <;> simpa [polar,wp] using this
  · intro i a b ha hb
    unfold sl; rw [← F.cut_add]
    exact h.pair i ha hb
  · intro i a d _ _ e
    unfold sl; rw [← F.cut_add]
    exact h.same i e

variable {p : Nat.Primes}

private lemma rect_inc (k : Corner F p) (a b) (x : F) :
    k.inc.hom (F.rect p a b x) = k.world.rect p a b (k.inc.hom x) := by
  rw [Fam.rect_pole,Fam.rect_pole,SupHomClass.map_sup,k.inc.cut,k.inc.cut,B.pushP_pole,B.pushP_pole]

private lemma inc_fix (k : Corner F p) {X : F} (h : ∀ d, F.cut d X = X)
    (d : (B.corner p).D.pr) :
    k.world.cut d (k.inc.hom X) = k.inc.hom X := by
  obtain ⟨e,l⟩ := B.pushP_exists_le p d
  obtain ⟨f,u⟩ := B.pushP_exists_le p (-d)
  have r : d ≤ B.pushP p (-f) := by simpa using neg_le_neg u
  have key (e) : k.world.cut (B.pushP p e) (k.inc.hom X) = k.inc.hom X := by
    rw [← k.inc.cut,h]
  exact ((k.world.cut_anti l _).trans_eq (key _)).antisymm
    ((key _).symm.trans_le (k.world.cut_anti r _))

open Fam
public theorem sealedJets [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
    {R : Radar F} {c : Corners F}
    (s : R.Surveyed c) (l : Joint.Laws F) : Seal R c := by
  have hooks {M : F.Model} (hm : M.FiniteChi) {x y} (h : F.Cell x y) :
      ∃ g, Hooks (Fragment.cost (M.sect x y) (F.rep x)) g := by
    let P : Joint.Page x y := ⟨M,h.le,F.rr.regular_good h.left,F.rr.regular_good h.right⟩
    exact ⟨_,Clip.hooks (l.regular P h hm).2.2⟩
  refine ⟨crossed,kernel,fun hm _ _ h => ?_,fun p => ?_⟩
  · exact stamp_laws s.total (stamp_section hm h) (crossed ..) (hooks hm h)
      (Fam.Model.sect_lower _ h.le) (fun d => F.basic.cut_rep ..)
  · intro k
    obtain ⟨J,j,n,e⟩ := s.corner p
    refine ⟨koszul _,J,j,n,e,?_⟩
    intro M hm x y h
    refine Laws.print n ?_ (section_pane k n.total hm h) ?_
    · exact stamp_laws n.total ((stamp_section hm h).transfer (fun _ => (k.inc.ell ..).symm))
        ((koszul _).axis M x y)
        (by
          have eq : Fragment.cost (up k M x y) (k.inc.hom (F.rep x)) =
              Fragment.cost (M.sect x y) (F.rep x) := by
            ext; rw [Fragment.cost,Fragment.cost,up,k.inc.ell]
          rw [eq]
          exact hooks hm h)
        (k.inc.le_iff.mpr (M.sect_lower h.le)) (inc_fix k (fun _ => F.basic.cut_rep ..))
    · intro w z
      rw [full,up, ← rect_inc,e]
      exact s.rect hm h p.property z (w.nonneg _) (w.nonneg _)

end Zoom

end OAI.NumberTheory.Langlands.BlochKato.Sheets
