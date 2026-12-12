import OAI.CategoryTheory.BigradedDG.Morita.PositiveGenerators
import OAI.Geometry.ExoticSphere.Annulus.DisjointFamilies

/-!
A full family of disjoint placements takes positive generators on its inputs
to positive generators on the output.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function

namespace Geometry.ExoticSphere.Annulus.BandDuality.DisjointPlacements
open Decomposition Skein.EnhancedSewing Skein.PhasedTangle

variable {F : Skein.TangleOperad} {P : F.OperadLaws}
variable {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

lemma generates (g : P.Full) (h : PhaseMode) (v : DisjointPlacements M N) (cover : v.Full) :
    (F.nil h N).Generates (v.on F h) :=
  g.gen (fun i => .empty h (M i)) (.empty h N) (v.op h)
    (fun _ => ⟨decoratedTangle emptyTangle⟩) cover

lemma generates_bi {L : Bool → Manifold.Collars.CollaredPiece 2}
    (g : P.Full) (h : PhaseMode) (v : DisjointPlacements L N) (cover : v.Full) :
    (F.nil h N).Generates (v.bi P h).obj :=
  (v.generates g h cover).substituteIsomorphic _ fun x =>
    ⟨(x false, x true), by rw [← v.ap_bi P h x]; exact Morita.BundledCategory.Isomorphic.refl _ _⟩

omit [Finite I] in
private lemma bijective_split {K : Bool → Type} {r : ∀ b, K b → I} (hr : InputPartition r)
    (A : I → Type) :
    Bijective (fun a : ∀ i, A i =>
      (fun t => a (r false t), fun t => a (r true t))) where
  left _ _ e := funext fun i => by
    obtain ⟨_|_,t,rfl⟩ := hr.cover i
    · exact congrFun (congrArg Prod.fst e) t
    · exact congrFun (congrArg Prod.snd e) t
  right w := ⟨hr.assembleFamily A (both w.1 w.2),
    Prod.ext (funext (hr.pack_apply _ _ false)) (funext (hr.pack_apply _ _ true))⟩

lemma lines (g : P.Full) (h : PhaseMode) :
    ∀ {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
      {N : Manifold.Collars.CollaredPiece 2}
      (v : DisjointPlacements M N), v.Full →
      ∀ {A : I → Type} (x : ∀ i, A i → F.nil h (M i)),
      (∀ i, (F.nil h (M i)).PositiveGenerators (x i)) →
      (F.nil h N).PositiveGenerators (fun a : ∀ i, A i => v.on F h (fun i => x i (a i))) := by
  apply full_induction (fun {I} _ {M N} v => ∀ {A : I → Type} (x : ∀ i, A i → F.nil h (M i)),
    (∀ i, (F.nil h (M i)).PositiveGenerators (x i)) →
    (F.nil h N).PositiveGenerators (fun a : ∀ i, A i => v.on F h (fun i => x i (a i))))
  · intro I _ _ M N v e A x _
    let rays :=
      Morita.BundledCategory.PositiveFamily.point (∀ i, A i) ((F.objectOfBasedTangle emptyTangle) :
          F.nil h N)
      (g.scalar (.empty h N) (decoratedTangle emptyTangle) e)
    refine (rays.of_isomorphic (fun _ => (v.on_empty P _).symm)).positiveGenerators
      (F.closedUnderConesAndRetracts _) ?_
    exact (v.generates g h (fun u => (e.false u).elim)).substituteIsomorphic _ fun _ =>
      ⟨fun i => isEmptyElim i, v.preserves_equivalence P (fun i => isEmptyElim i)⟩
  · intro X A x sx
    refine (sx ()).relabel (fun a => a ()) ⟨fun _ _ e => funext (fun _ => e),
      fun a => ⟨fun _ => a, rfl⟩⟩ ?_
    exact fun a => (on_unit P (M := fun _ => X) () (single (.refl _)) rfl (fun i => x i (a i))).symm
  · intro I _ K _ M L N v cover r hr w _ ih A x sx
    let y (b) (a : ∀ t, A (r b t)) := (w b).on F h (fun t => x _ (a t))
    have sy (b) : (F.nil h (L b)).PositiveGenerators (y b) :=
      ih b (fun t => x (r b t)) (fun t => sx (r b t))
    have z := (sy false).bi (sy true) (v.bi P h)
      (g.ff_two (fun b => .empty h (L b)) (.empty h N) (v.op h) cover) (v.generates_bi g h cover) (F.closedUnderConesAndRetracts _)
    refine z.relabel _ (bijective_split hr A) ?_
    intro a
    let u (b) := y b (fun t => a (r b t))
    change (F.nil h N).Isomorphic ((v.bi P h).obj₂ (u false) (u true)) _
    rw [v.ap_bi P h u]
    exact (v.on_subst hr w P (fun i => x i (a i))).symm

end Geometry.ExoticSphere.Annulus.BandDuality.DisjointPlacements

end

end OAI
