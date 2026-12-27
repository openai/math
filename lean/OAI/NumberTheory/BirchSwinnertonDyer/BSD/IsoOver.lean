module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.Lifts

/-!
# Lifting isomorphisms

An isomorphism of captured section spaces gives an isomorphism of
virtual projectives, hence isomorphisms of pointwise projectives,
both directions over the window. When it is the identity pointwise,
it transfers strictness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log
open _root_.CategoryTheory CategoryTheory P4

variable {R : Type*} [Ring R] {X Y Z : Raw R}

/-- An isomorphism both of whose components are over a given subring. -/
structure IsoOver (S : Subring R) (f : X ⟶ Y) : Prop where
  isIso : IsIso f
  hom : f.over S
  backwards : letI := isIso; (inv f).over S

namespace IsoOver
variable {S T : Subring R} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma comp (hf : IsoOver S f) (hg : IsoOver S g) : IsoOver S (f ≫ g) := by
  have := hf.isIso
  have := hg.isIso
  refine ⟨inferInstance,hf.hom.comp hg.hom,?_⟩
  rw [IsIso.inv_comp]
  exact hg.backwards.comp hf.backwards

lemma id (h : X.over S) : IsoOver S (𝟙 X) :=
  ⟨inferInstance,h.id,by simpa using h.id⟩

lemma mono (hf : IsoOver S f) (e : S ≤ T) : IsoOver T f :=
  ⟨hf.isIso,fun _ _ => e (hf.hom ..),fun _ _ => e (hf.backwards ..)⟩

lemma symm (hf : IsoOver S f) [IsIso f] : IsoOver S (inv f) :=
  ⟨inferInstance,hf.backwards,by simpa using hf.hom⟩

noncomputable abbrev gauge (hf : IsoOver S f) : Gauge X :=
  have := hf.isIso
  .ofIso _ (asIso f)

lemma over_gauge (hf : IsoOver S f) : hf.gauge.Over S :=
  ⟨Gauge.valid_ofIso ..,hf.hom,hf.backwards⟩

end IsoOver
end BSD.Log

namespace BSD.P4.WX.Box.CapturesG.Lifts
open _root_.CategoryTheory CategoryTheory Log P2

variable {C : Context} {W : WX C} {g : Glass C.R} {x y z : W.Box}
  {X Y Z : W.α → Dress C} {hx : x.CapturesG g X} {hy : y.CapturesG g Y} {hz : z.CapturesG g Z}
  {f : x.secG g ⟶ y.secG g} {a : ∀ i, (X i).rawG g ⟶ (Y i).rawG g}

lemma functional (h : hx.Lifts hy f a) {b} (k : hx.Lifts hy f b) (i) : a i = b i :=
  (h i).symm.trans (k i)

lemma vpIsIso (h : hx.Lifts hy f a) [IsIso f] : IsIso h.hom := by
  have := h.mono.mp inferInstance
  have := h.epi.mp inferInstance
  exact isIso_of_mono_of_isSplitEpi _

lemma isoOver (h : hx.Lifts hy f a) [IsIso f] (i) :
    IsoOver (g.live (W.support i)) (a i) := by
  have := h.vpIsIso
  change IsoOver _ ((VP.eval i).map h.hom)
  refine ⟨inferInstance,h.over i,?_⟩
  rw [← Functor.map_inv]
  exact (inv h.hom).over i

lemma inverse (h : hx.Lifts hy f a) [IsIso f] [∀ i, IsIso (a i)] :
    hy.Lifts hx (inv f) (fun i => inv (a i)) := by
  intro i
  rw [← cancel_epi (a i), IsIso.hom_inv_id, ← h i,
    ← SeesG.send_comp,IsIso.hom_inv_id,SeesG.send_id]

lemma exactStrict (h : hx.Lifts hy f a) [IsIso f]
    (e : ∀ i, (X i).rawG g = (Y i).rawG g)
    (ha : ∀ i, a i = eqToHom (e i))
    (s : hx.Strict) : hy.Strict :=
  have := h.vpIsIso
  VP.Saturated.concrete hy.saturated (VP.relaxedStrict_of_copy (asIso h.hom) s e ha)

lemma viaStrict {f' a' g' b} (h : hx.Lifts hz f' a') [IsIso f']
    (k : hy.Lifts hz g' b) [IsIso g']
    (e : ∀ i, (X i).rawG g = (Y i).rawG g)
    (ha : ∀ i, a' i = eqToHom (e i) ≫ b i)
    (s : hx.Strict) : hy.Strict := by
  have I (i) := (k.isoOver i).isIso
  exact (h.comp k.inverse).exactStrict e (fun i => by simp [ha]) s

end BSD.P4.WX.Box.CapturesG.Lifts

end OAI.NumberTheory.BirchSwinnertonDyer
