module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Transport paths under local isometries
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

public section

open Set
open scoped ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable [PathCalc] {M N : Mfd 4} {g : Lor M} {h : Lor N} {k : ℕ∞ω}
  {f : M → N} {U U' : Set M} {W W' : Set N} {x y : M}
  {p : ℝ → M} {I : Set ℝ}

namespace LocalIso

lemma pull_temporalAt {τ : N → ℝ} (hf : g.LocalIso h k U W f)
    (hx : x ∈ U) (ht : h.TemporalAt τ (f x)) :
    g.TemporalAt (τ ∘ f) x :=
  ht.pull (hf.cdAt_one hx) fun _ hv hn => ⟨(hf.causal_iff hx).mpr hv,
    mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (hf.det x hx)) hn⟩

lemma map_causalOn (hf : g.LocalIso h k U W f) (m : MapsTo p I U) (hp : g.CausalOn p I) :
    h.CausalOn (f ∘ p) I :=
  hp.map (fun _ ht => hf.cdAt_one (m ht)) (fun _ ht _ => (hf.causal_iff (m ht)).mpr)

lemma map_timelikeOn (hf : g.LocalIso h k U W f) (m : MapsTo p I U) (hp : g.TimelikeOn p I) :
    h.TimelikeOn (f ∘ p) I :=
  hp.map (fun _ ht => hf.cdAt_one (m ht)) (fun _ ht _ => (hf.time_iff (m ht)).mpr)

lemma map_causal' (hf : g.LocalIso h k U W f) (s : U' ⊆ U)
    (m : MapsTo f U' W') (hxy : g.Causal U' x y) :
    h.Causal W' (f x) (f y) :=
  hxy.map m (fun _ hx => hf.cdAt_one (s hx)) (fun _ hx _ => (hf.causal_iff (s hx)).mpr)

lemma map_causal (hf : g.LocalIso h k U W f) (hxy : g.Causal U x y) :
    h.Causal W (f x) (f y) :=
  hf.map_causal' Subset.rfl hf.mapsTo hxy

lemma map_chron' (hf : g.LocalIso h k U W f) (s : U' ⊆ U)
    (m : MapsTo f U' W') (hxy : g.Chron U' x y) :
    h.Chron W' (f x) (f y) :=
  hxy.map m (fun _ hx => hf.cdAt_one (s hx)) (fun _ hx _ => (hf.time_iff (s hx)).mpr)

lemma map_chron (hf : g.LocalIso h k U W f) (hxy : g.Chron U x y) :
    h.Chron W (f x) (f y) :=
  hf.map_chron' Subset.rfl hf.mapsTo hxy

end LocalIso

variable {e : OpenPartialHomeomorph M (V 4)} {S : Set (V 4)} {z w : V 4}

lemma Causal.inChart (hxy : g.Causal U x y)
    (he : IsChart M 1 e) (s : U ⊆ e.source) (m : MapsTo e U S) :
    (g.inChart e).Causal S (e x) (e y) :=
  (g.isoEmb_chart₁ he).map_causal' s m hxy

lemma Causal.of_inChart (h : (g.inChart e).Causal S z w)
    (he : IsChart M 1 e) (s : S ⊆ e.target) (m : MapsTo e.symm S U) :
    g.Causal U (e.symm z) (e.symm w) :=
  (g.isoEmb_chart_symm₁ he).map_causal' s m h

lemma Chron.inChart (hxy : g.Chron U x y)
    (he : IsChart M 1 e) (s : U ⊆ e.source) (m : MapsTo e U S) :
    (g.inChart e).Chron S (e x) (e y) :=
  (g.isoEmb_chart₁ he).map_chron' s m hxy

lemma Chron.of_inChart (h : (g.inChart e).Chron S z w)
    (he : IsChart M 1 e) (s : S ⊆ e.target) (m : MapsTo e.symm S U) :
    g.Chron U (e.symm z) (e.symm w) :=
  (g.isoEmb_chart_symm₁ he).map_chron' s m h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
