module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim.Cash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Track
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Climb

/-!
# Seal criteria for retrieval

`refuel`: extend charges from a direct seal to a full upgrade.
`repeatable`: if a display-covered map into a full seal lifts the
seed diagram, witnesses to charge values can be played back upstairs
with simultaneous control of mass and phase band.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim

open _root_.CategoryTheory DG LatticeModifications Carousel

universe u

variable [BUP.Law] {B : SealBase}

set_option backward.isDefEq.lazyProjDelta false

lemma refuel {o p : Seal B} {d : Enh o.S p.S} (h : Upgrade o p d)
    (close : ∀ i j, ∃ k, (p.price i).Close (p.price j) k) (i) :
    Recharge.{u} (o.price i) (p.price i) d.h := by
  obtain ⟨-,_,_,⟨_⟩,K,_,r,e,-,v⟩ := h.via_return close
  obtain ⟨-,m,sh⟩ := v i
  have dr := DMap.shows_one.mp sh
  intro V _ _ x
  refine recharge m (Q := p.price i) d.h r.h dr.exact (fun a => ?_) dr.mass x
  have q := m.flat_iso a
  rw [← e] at q
  exact ⟨_,⟨q.some.symm ≪≫ DMap.objComp _ _ _ ≪≫ r.h.mapIso ((DMap.hMk d).app a)⟩⟩

variable {C D : DGCat.{0}} [Stable C] [Stable D]

open Filter

private lemma playback_square {ι : Type} {U : UFrame ι} [U.CI]
    {P : Price C.triCat} {Q : Price D.triCat} {f : C ⟶ D}
    {K : BUP U (fun _ => C)} {L : BUP U (fun _ => D)}
    (m : K.Mirror P) (n : L.Mirror Q) (h : f.Shows P Q 1)
    (R : D ⟶ K.cat) (sq : R ≫ beam K L f = L.diagonal) :
    Playback Q P f.h := by
  refine playback n (DMap.shows_one.mp h) (fun y => ?_)
  -- As in BUP.Mirror.pervades, lift the diagonal to representatives.
  obtain ⟨x,⟨e⟩⟩ := m.valid.exists_rep (R.obj y)
  obtain ⟨_,hk⟩ := (DSeries.times_of_shows_const (U := U)
    (Eventually.of_forall fun _ => h)).moves
  let z : L.pre.Obj :=
    ⟨fun i => f.obj (x.1 i), n.bulk.mpr (hk.bulk (m.bulk.mp x.2))⟩
  have g := (m.via n h).obj x z (fun _ => ⟨Iso.refl _⟩)
  have a := n.flat_iso y
  rw [← sq] at a
  refine ⟨x.1,z.2,(n.flat y).2,?_⟩
  exact ⟨g.some.symm ≪≫ (beam K L f).h.mapIso e ≪≫ (R.objComp _ y).symm ≪≫ a.some⟩

/-- Playback by lifting across ultrapowers.

It suffices that the chosen map displays towards *all* seal prices and
the seed diagram lifts through it; no completeness assumption on `C`.
-/
lemma repeatable {s : Seal B} (hs : s.Spec .full)
    (close : ∀ i j, ∃ k, (s.price i).Close (s.price j) k)
    (F : Enh C s.S)
    (cover : ∀ i, ∃ P : Price C.triCat, P.Display (s.price i) F.h)
    (lift : ∃ x : Diag B.K C, Nonempty (F.comp x ≅ s.gen))
    (i) {P : Price C.triCat} (d : P.Display (s.price i) F.h) :
    Playback (s.price i) P F.h := by
  let f := DMap.mk F
  obtain ⟨x,hx⟩ := lift
  have a : Shade f x s.gen := shade hx
  have sh : f.Shows P (s.price i) 1 := show_mk d
  choose Q q using cover
  have shows j : f.Shows (Q j) (s.price j) 1 := show_mk (q j)
  have cl j : ∃ k, P.Close (Q j) k := by
    obtain ⟨k,c⟩ := close i j
    exact ⟨k,d.close (q j) c⟩
  have rg j := (full_complete (hs.complete j)).regular

  obtain ⟨K,m⟩ := has_mirror UFrame.omega P
  obtain ⟨L,n⟩ := has_mirror UFrame.omega (s.price i)
  have M j := mirror_close m (cl j)
  have N j := mirror_close n (close i j)

  -- The two seed diagrams agree over L.
  have b : Shade L.diagonal s.gen (L.diagonal.rep.comp s.gen) := ⟨Iso.refl _⟩
  have c : Shade (beam K L f) (K.diagonal.rep.comp x) (L.diagonal.rep.comp s.gen) := by
    have v : Shade K.diagonal x (K.diagonal.rep.comp x) := ⟨Iso.refl _⟩
    rw [← v.comp, beam_diagonal m n sh.bounded]
    exact a.comp.mpr b

  -- Seal lifts the diagonal across the beam.
  obtain ⟨R,-,sq,-⟩ := shade_lift hs ⟨i⟩
    (Q := fun j => (M j).fare) (R := fun j => (N j).fare)
    (fun j => ⟨fun _ => (M j).complete.direct, fun _ => (M j).complete.inverse⟩)
    (fun j => ⟨fun _ => (N j).complete.direct, fun _ => (N j).complete.inverse⟩)
    (fun j => beam_shows (M j) (N j) (shows j))
    (fun j => (N j).diagonal_shows (rg j)) c b

  intro w k hw h X a₁ l b₁ c₁ ε band al bc pos
  obtain ⟨Y,hy,u,z⟩ := playback_square m n sh R sq
    w k hw h X a₁ l b₁ c₁ ε band al bc pos
  refine ⟨Y,hy,?_,z⟩
  rw [← hw.iso ((DMap.hMk F).app Y)]
  exact u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim
