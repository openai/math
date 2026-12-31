module

public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.Wing.Mitt
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.QC.DenseTest

/-! # Matching candidate actions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Space.prod (fst snd)

variable {k : Type} [CommRing k] {X Y Z G H : Space k} {L : Line X} {M : Line Y} {N : Line Z}

lemma Glove.injective (i : Glove L M) (hi : DenseRange (ptMap i.point))
    (hr : Reduced Y) (hs : Separated (toPt Z)) :
    Function.Injective (i.comp (N := N)) := by
  rintro ⟨p, a⟩ ⟨q, b⟩ e
  obtain rfl : p = q :=
    hs.ext_dense hr rfl _ hi (congrArg Glove.point e)
  have t : (pull i.point).map a.hom = (pull i.point).map b.hom :=
    (cancel_mono i.fit.hom).mp (congrArg Iso.hom (eq_of_heq (Glove.mk.inj e).2))
  have : a = b := by
    refine Iso.ext (QC.hom_ext_dense hr M.isLine.isBundle (hi.mono ?_))
    rintro _ ⟨x, rfl⟩
    induction x using Pt.inductionOn with
    | point _ z P =>
      exact ⟨_, i.point.app z, P, (ptMap_point ..).symm,
        fun m => congrFun (congrArg (fun f => QC.Hom.app f z) t) m⟩
  rw [this]

namespace Mitt
variable {m : Mitt G L} {n : Mitt H M}

/-- Intertwining the gloved action along a change of acting group. -/
def Match (m : Mitt G L) (n : Mitt H M) (φ : G ⟶ H) (i : Glove L M) : Prop :=
  m.universal.comp i = n.play (fst ≫ φ) ((Glove.pullback snd L).comp i)

namespace Match
variable {φ : G ⟶ H} {i : Glove L M}

lemma play (mch : m.Match n φ i) (g : Z ⟶ G) (x : Glove N L) :
    (m.play g x).comp i = n.play (g ≫ φ) (x.comp i) :=
  congrArg (pair g x).comp mch

lemma point (mch : m.Match n φ i) {A} (g : G A) (x : X A) :
    i.point.app (m.universal.point.app (g, x)) =
      n.universal.point.app (φ.app g, i.point.app x) :=
  congrArg (fun b => b.point.app (g, x)) mch

variable [Gr G] [Gr H] {p : ℕ} [Fact p.Prime] [ZeroCast k p]

lemma law (hm : m.Law) (mch : m.Match n φ i)
    (hi : PerfectEquiv p i.point) (hf : PerfectEquiv p φ) (hp : Gr.IsHom φ)
    (hs : Separated (toPt Y)) (hr : Reduced Y) (hr' : Reduced (H ×ₛ (H ×ₛ Y))) :
    n.Law := by
  constructor
  · apply i.injective hi.isHomeomorph.surjective.denseRange hr hs
    have e := mch.play (gid X G) (.id L)
    have one : gid X G ≫ φ = gid X H := Space.hom_ext fun _ _ => hp.one _
    rw [hm.one, one] at e
    exact e.symm
  · let j := pair (fst ≫ φ) (pair (snd ≫ fst ≫ φ) ((start G L).comp i))
    have hj : PerfectEquiv p j.point := by
      intro A _
      exact (hf A).prodMap ((hf A).prodMap (hi A))
    apply j.injective hj.isHomeomorph.surjective.denseRange hr' hs
    have e := congrArg (fun x => Glove.comp x i) hm.mul
    have mul : times fst (snd ≫ fst : G ×ₛ (G ×ₛ X) ⟶ G) ≫ φ =
        times (fst ≫ φ) ((snd ≫ fst) ≫ φ) :=
      Space.hom_ext fun _ _ => hp.mul ..
    rw [mch.play, mch.play, mch.play, mul] at e
    exact e

end Match
end Mitt
end OAI.NumberTheory.Langlands.AG.Wing
