module

public import OAI.NumberTheory.EllipticRank.IPC.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

open Stage
namespace Cut
variable {C : D.Cut} {T : D.Stage}

lemma larger (C : D.Cut) (T : D.Stage) (s) :
    (C.foyer T).enlarge s = (T.τ.enlarge s).enlarge C.prop := enlarge_comm ..

namespace Feasible

variable {s : Finset E.Root}

lemma larger_dis (h : C.Feasible T) (d : Disjoint (C.foyer T).roots s) :
    Disjoint (T.τ.enlarge s).roots C.prop := by
  rw [roots_enlarge]
  exact Disjoint.sup_left h.dis (d.symm.mono_right (right_sub ..))

/-- Main peel bound at secant index zero. -/
lemma through_more (h : C.Feasible T) (g : T.Safe) (d : Disjoint (C.foyer T).roots s)
    {X Y} (v : (T.τ.enlarge s).Good X) (w : ((C.post T).τ.enlarge s).Good Y)
    (l : tray C.take ≤ X) (r : Y ≤ X + tray C.give) :
    ((C.post T).τ.enlarge s).p Y ≤ (T.τ.enlarge s).p X := by
  have b : ((C.foyer T).enlarge s).Bid none (X + rootsTest C.prop 0) ((T.τ.enlarge s).p X) := by
    rw [C.larger]
    have j := good_roots C.prop 0
    simpa [v.enlarge_p j (h.larger_dis d),(by simpa using j.zero :
      (start C.prop).p (rootsTest C.prop 0) = 0)] using (v.enlarge j (h.larger_dis d)).bid

  have k := (h.out.persist (extends_left _ s)).may 0
  simp at k
  have u := b.free k (add_le_add l le_rfl)

  have u' : ((C.foyer T).enlarge s).Bid none (C.freeze.dil 0 + Y) ((T.τ.enlarge s).p X) := by
    refine u.down (Test.add_le.mpr ⟨?_,r.trans (add_le_add Test.fst_le Test.snd_le)⟩)
    simpa using (Test.fst_le.trans Test.snd_le :
      C.freeze.stamp 0 ≤ (X + rootsTest C.prop 0) + (C.freeze.stamp 0 + tray C.give))

  have e : _ = (C.post T).τ.enlarge s :=
    (h.ready g).step_enlarge (good_roots _ 0) d
  rw [← e] at w ⊢
  simpa using u'.peel_cold w

lemma through (h : C.Feasible T) (g : T.Safe)
    {X Y} (v : T.τ.Good X) (w : (C.post T).τ.Good Y)
    (l : tray C.take ≤ X) (r : Y ≤ X + tray C.give) :
    (C.post T).τ.p Y ≤ T.τ.p X := by
  simpa using h.through_more g (s := ∅) (by simp) (by simpa) (by simpa) l r

lemma stress (h : C.Feasible T) (g : T.Safe) :
    (C.post T).τ.p (C.post T).stress ≤ T.τ.p T.stress := by
  refine h.through g g.stress ((h.safe g).stress) ((tray_mono h.take 0).trans Test.snd_le) ?_
  simp only [Stage.stress,post,tray_union h.give_dis,← add_assoc]
  exact add_le_add (add_le_add le_rfl (tray_mono (C.sub T) 0)) le_rfl

/-- Through on a sublot. -/
lemma replace (h : C.Feasible T) (g : T.Safe) {a} (m : a ⊆ C.keep T) {Z : Exact E.Ω}
    (v : T.τ.Good (T.base a + Z))
    (w : (C.post T).τ.Good ((C.post T).base a + Z)) :
    (C.post T).τ.p ((C.post T).base a + Z) ≤ T.τ.p (T.base a + Z) := by
  refine h.through g v w ?_ ?_
  · rw [← T.base_union h.take ((C.take_dis T).mono_left m)]
    exact Test.snd_le.trans Test.fst_le
  rw [← (C.post T).base_union (C.mint T) (h.give_dis.mono_left m),
    add_right_comm _ Z]
  refine add_le_add (add_le_add (add_le_add le_rfl (tray_mono ?_ 0)) le_rfl) le_rfl
  intro x p
  obtain ⟨b,n⟩ := Finset.mem_sdiff.mp p
  rw [Finset.mem_union,not_or] at n
  exact Finset.mem_sdiff.mpr ⟨C.sub T ((Finset.mem_union.mp b).resolve_right n.2),n.1⟩

lemma linear (h : C.Feasible T) (g : T.Sound)
    {x} (m : x ∈ C.keep T) : (C.post T).Linear x := by
  intro t s
  exact (h.replace g.toSafe (Finset.singleton_subset_iff.mpr m)
    (g.slide (C.sub T m) t) ((h.safe g.toSafe).slide (C.save T m) t)).trans (g.linear _ (C.sub T m) t s)

lemma burn (h : C.Feasible T) (g : T.Safe)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ (C.post T).τ.roots)
    {F : Type} {x : E.Ω → F} (l : (T.Fueled f).Live (T.burner f) x)
    (r : ((C.post T).Fueled f).Live ((C.post T).burner f) x) :
    ((C.post T).Fueled f).H ((C.post T).burner f) x ≤
      (T.Fueled f).H (T.burner f) x := by
  rw [H,H,burner_stamp,burner_stamp]
  have n : f.root ∉ T.τ.roots := fun p => m (C.roots T p)
  refine h.through_more g (Finset.disjoint_singleton_right.mpr m)
    ((g.burn n).tap l 1) (((h.safe g).burn m).tap r 1)
    (((tray_mono h.take _).trans Test.snd_le).trans (Test.fst_le.trans Test.fst_le)) ?_
  rw [burner,burner,h.foot,add_right_comm _ _ (tray _),add_right_comm _ _ (tray _)]
  exact add_le_add (add_le_add (add_le_add (T.base_le _) le_rfl) le_rfl) le_rfl

lemma absorb (R : D.Ready) (h : C.Feasible T) (g : T.Safe)
    {t : P.Port} {x y : D.Tag (.key t)} (mx : x.ticket ∈ C.keep T) (my : y.ticket ∈ C.keep T)
    (a : T.Absorbs x y) : (C.post T).Absorbs x y := fun _ m =>
  (h.burn g m (g.burn_ticket R (C.sub T mx) (C.sub T my))
    ((h.safe g).burn_ticket R (C.save T mx) (C.save T my))).trans
    (a _ (fun p => m (C.roots T p)))

end Feasible
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
