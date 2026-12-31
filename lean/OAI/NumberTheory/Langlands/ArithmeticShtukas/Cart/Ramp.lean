module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Part

/-! # The crop arrow is an iso when dense -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications _root_.CategoryTheory DG

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : Lab ι} {A B : Scene L}

lemma Direct.isIso [SealLaw] {u f} (p : Direct A B u f)
    (a : Trim A) (b : Trim B) (d : B.Dense .direct u) : IsIso f := by
  obtain ⟨_,hb⟩ := b.bounded
  have w := Fare.runs p.toPassport a hb
  have z : B.Part .direct u (center B).P.price ((gens A).post f.h) (1*1) (𝟙 _) := by
    rw [one_mul]
    exact ⟨(Scene.At.refl B .direct).shows, ⟨Graph.Rep.isoPre (Scene.At.refl B _).gen.some u ≪≫
      p.gen.some.symm⟩⟩
  obtain ⟨q,r⟩ := d.lift b.ready (a.ready.seated _) (b.ready.seated _) w z
  have s : A.At .direct (center B).P.price ((gens B).pre u) 1 f := ⟨p.gen,w⟩
  exact ⟨⟨_, a.ready.unique (a.ready.seated _) ((s.post q.1).of_iso q.2.some) (.refl ..),r⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

/-! # Direct inclusion of a cropped playbill -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {P : Playbill M D ι} {L : Lab ι} {m : ℕ}

@[instance_reducible]
def inlay (A B : Scene L) (u : A.seed.Map B.seed) : Away A B :=
  A.go .direct (center B).P.price ((gens B).pre u)

abbrev Cut.ramp (P : Playbill M D ι) (L : Lab ι) (c : Cut P.grove) :=
  inlay ((c.bill P).scene L) (P.scene L) (c.widen P)

variable [CastLaw] [CanvasLaw]

lemma trim (h : P.Production L m) : Trim (P.scene L) :=
  ⟨h.valid.ready,_,h.valid.bench _⟩

lemma Cut.direct (c : Cut P.grove) (h : P.Production L m) :
    Direct ((c.bill P).scene L) (P.scene L) (c.widen P) (c.ramp P L) := by
  have p := (c.production P h).valid
  have := h.rich.finite
  apply (Scene.Points.iff_at (p.bench _) (h.valid.bench _) (Lab.Route.enters_id _)).mpr
  obtain ⟨_,_,_,_,S,covers,high⟩ := h.plank
  refine p.works.transfer .direct S covers ?_ (h.valid.ready.seated _)
    (Y := P.reader.heart.mint) (a := 1) (by
      rw [one_mul]
      exact P.reader.heart.master.toGood) ?_
  · exact fun x => high ((c.widen P).obj x)
  · have film : (c.bill P).studio.film S = (P.studio.film S).pre (c.widen P) := by
      change ((c.bill P).roll).via _ = _
      rw [c.roll]
      rfl
    rw [film]
    exact (h.valid.works.beam .direct S).pre (c.widen P)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
