import OAI.CategoryTheory.BigradedDG.Morita.CounitCriterion
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.CategoryTheory.DG.MarkedDG.TensorArrows

/-!
Equivalences of quasi-functors, cancellation by fully faithful functors and compatibility with
tensor products.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T U V W : BundledCategory}

def Equivalent (F G : S ⥤ₕ T) : Prop :=
  Nonempty (DerivedEquivalence F.underlying.bimodule G.underlying.bimodule)

structure MoritaEquivalence (F : S ⥤ₕ T) : Prop where
  fullyFaithful : F.underlying.FullyFaithful
  generates : T.Generates F.obj

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology
local infixr:78 " ≫ₛ " => fun F G => QuasiFunctor.after G F

variable {F G H : S ⥤ₕ T}

namespace Equivalent

theorem symm : Equivalent F G → Equivalent G F :=
  fun ⟨p⟩ => ⟨p.symm⟩

theorem trans : Equivalent F G → Equivalent G H → Equivalent F H :=
  fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩

theorem pre (s : Equivalent F G) (h : U ⥤ₕ S) :
    Equivalent (h ≫ₛ F) (h ≫ₛ G) := by
  obtain ⟨p⟩ := s; exact ⟨p.prepend _⟩

theorem post (s : Equivalent F G) (h : T ⥤ₕ U) :
    Equivalent (F ≫ₛ h) (G ≫ₛ h) := by
  obtain ⟨p⟩ := s; exact ⟨p.append _⟩

lemma assoc (F : S ⥤ₕ T) (G : T ⥤ₕ U) (H : U ⥤ₕ V) :
    Equivalent ((F ≫ₛ G) ≫ₛ H) (F ≫ₛ G ≫ₛ H) :=
  ⟨(barAssociator ..).symm⟩

theorem tensor {P Q : U ⥤ₕ V} (s : Equivalent F G) (t : Equivalent P Q) :
    Equivalent (F.tensor P) (G.tensor Q) := by
  obtain ⟨p⟩ := s; obtain ⟨q⟩ := t
  exact ⟨p.tensor q⟩

def cohomologyNatIso (s : Equivalent F G) : CohomologyNatIso F G :=
  CohomologyNatIso.ofDerivedIso F G s.some

theorem isomorphic (s : Equivalent F G) (x) : T.Isomorphic (F.obj x) (G.obj x) :=
  s.cohomologyNatIso.isomorphic x

theorem fullyFaithful (s : Equivalent F G) (p : F.underlying.FullyFaithful) :
    G.underlying.FullyFaithful :=
  fun x y => ((s.cohomologyNatIso.app x).square_bijective (s.cohomologyNatIso.app y)
      s.cohomologyNatIso.nat).mp (p x y)

open DG DG.MarkedDG in
lemma sequence_tensor {S' T' U' : BundledCategory}
    (i : S ⥤ₕ T) (j : T ⥤ₕ U) (p : S' ⥤ₕ T') (q : T' ⥤ₕ U') :
    Equivalent ((i.tensor p) ≫ₛ (j.tensor q)) ((i ≫ₛ j).tensor (p ≫ₛ q)) := by
  have h :
      ((i.underlying.tensor p.underlying).compose (j.underlying.tensor q.underlying)).markedMap =
      ((i.underlying.compose j.underlying).tensor (p.underlying.compose q.underlying)).markedMap := by
    rw [marked_comp, marked_box, marked_box, marked_box, marked_comp, marked_comp]
    exact tensor_comp ..
  obtain ⟨a⟩ := marked_eq.mp h
  exact ⟨a.eqv⟩

end Equivalent

namespace MoritaEquivalence

open DG DG.MarkedDG in
private lemma tensor_fullyFaithful {G : U ⥤ₕ V} (p : F.underlying.FullyFaithful)
    (q : G.underlying.FullyFaithful) :
    (F.tensor G).underlying.FullyFaithful := by
  change QuasiFullyFaithful (F.underlying.tensor G.underlying).markedMap
  rw [marked_box]
  exact QuasiFullyFaithful.tensor p q

theorem tensor {G : U ⥤ₕ V} (p : MoritaEquivalence F) (q : MoritaEquivalence G) :
    MoritaEquivalence (F.tensor G) where
  fullyFaithful := tensor_fullyFaithful p.fullyFaithful q.fullyFaithful

  generates := by
    rw [generates_iff]
    rintro ⟨x, y⟩
    let l : T ⥤ₕ T.tensorProduct V := ⟨_, toQuasiFunctor (T.underlying.leftFactor V.underlying y)⟩
    refine (p.generates.builtFrom x).map l ?_
    rintro _ ⟨i, rfl⟩
    let r : V ⥤ₕ T.tensorProduct V :=
      ⟨_, toQuasiFunctor (T.underlying.rightFactor V.underlying (F.obj i))⟩
    refine (q.generates.builtFrom y).map r ?_
    rintro _ ⟨j, rfl⟩
    exact .of ⟨(i, j), rfl⟩

variable {i : U ⥤ₕ S}

private def retractExtension (p : MoritaEquivalence i) (G : S ⥤ₕ T) :
    DerivedEquivalence (i.underlying.rightAdjointData.bimodule ⊚ (i ≫ₛ G).underlying.bimodule)
      G.underlying.bimodule :=
  let r := i.underlying.rightAdjointData
  let e := r.counit.upgrade (r.counit_bij p.fullyFaithful p.generates)
  (barAssociator ..).trans ((e.append _).trans G.underlying.bimodule.leftUnit)

theorem precancel (p : MoritaEquivalence i) (e : Equivalent (i ≫ₛ F) (i ≫ₛ G)) : Equivalent F G :=
  ⟨(p.retractExtension F).symm.trans ((e.some.prepend _).trans (p.retractExtension G))⟩

def extend (p : MoritaEquivalence i) (f : U ⥤ₕ T) (d : T.IsComplete) :
    BundledCategory.Extension i f :=
  i.underlying.rightAdjointData.extend f p.fullyFaithful p.generates d

theorem extend_fullyFaithful (p : MoritaEquivalence i) {f : U ⥤ₕ T} (s : Equivalent f (i ≫ₛ F))
    (ff : f.underlying.FullyFaithful) : F.underlying.FullyFaithful := by
  apply p.generates.fullyFaithful
  intro x y
  apply (Function.Bijective.of_comp_iff _ (p.fullyFaithful x y)).mp
  rw [show _ ∘ _ = _ from (funext (F.after_h i (x := x) (x' := y))).symm]
  exact s.fullyFaithful ff x y

/-- Compare two extensions of a square. -/
theorem extend_square
    {j : W ⥤ₕ V} {d : S ⥤ₕ V}
    {T' : BundledCategory} {G : V ⥤ₕ T'} {e : T ⥤ₕ T'}
    {f : U ⥤ₕ T} {g : W ⥤ₕ T'} {c : U ⥤ₕ W}
    (p : MoritaEquivalence i)
    (h : Equivalent f (i ≫ₛ F))
    (k : Equivalent g (j ≫ₛ G))
    (l : Equivalent (c ≫ₛ j) (i ≫ₛ d))
    (r : Equivalent (c ≫ₛ g) (f ≫ₛ e)) :
    Equivalent (d ≫ₛ G) (F ≫ₛ e) := by
  apply p.precancel
  apply (Equivalent.assoc ..).symm.trans
  apply (l.symm.post G).trans
  apply (Equivalent.assoc ..).trans
  apply (k.symm.pre c).trans
  apply r.trans
  exact (h.post e).trans (Equivalent.assoc ..)

end MoritaEquivalence

theorem Equivalent.tensor_square {G : U ⥤ₕ V}
    {i : W ⥤ₕ S} {f : W ⥤ₕ T} {W' : BundledCategory} {j : W' ⥤ₕ U} {g : W' ⥤ₕ V}
    (h : Equivalent f (i ≫ₛ F))
    (k : Equivalent g (j ≫ₛ G)) :
    Equivalent (f.tensor g) (i.tensor j ≫ₛ F.tensor G) :=
  (h.tensor k).trans (Equivalent.sequence_tensor ..).symm

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
