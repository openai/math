module

public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Literal
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Signal
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Adjust
import OAI.NumberTheory.Langlands.BlochKato.GCC.Eligible
import OAI.NumberTheory.Langlands.GM.Query
import OAI.NumberTheory.Langlands.WD.WDEuler

/-! # The signal criterion locks the proposal onto normalized tensor coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module GM LAG LocalWD WeilDegree

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : Type} [Fintype n] [DecidableEq n]
  {U : FRep (QpBar p) (AbsGal F)} {b : Basis n (QpBar p) U} {l : ClosureHom F K}
  {S : Type} [CommRing S] [Algebra (QpBar p) S]
  {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}

omit [LocalWDData] [LocalFld K] [IsUltrametricDist K] in
private theorem query (h : U.Geometric) :
    Query U b l ((gal U b).comp l.galMap.toMonoidHom) :=
  ⟨h,le_rfl,idComp_le,fun _ => rfl⟩

variable (b l) in
/-- Lift to a locally degree-one extension with tight monodromy.
Variant of GM.Query.realize. -/
private theorem reduceTight (v : Valid C) (hu : U.Geometric) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (f : ClosureHom F E) (m : ClosureHom E K), m.comp f = l ∧
      image (U.galRes f) b ≤ image U b ∧
      Tight C ((gal (U.galRes f) b).comp m.galMap.toMonoidHom) := by
  obtain ⟨J,q,h,ht,_⟩ := (query (l := l) (b := b) hu).tighten v
  let A : OpenSubgroup (AbsGal F) := ⟨J.comap (action U b),
    open_preimage (closed_image U b) h.comp (action U b)
      (continuous_action U b hu.isContinuous) (mem_image U b)⟩
  obtain ⟨E,_,f,hf,hA⟩ := ClosureHom.exists_range A
  let := f.base.toAlgebra
  have : Module.Finite F E := hf
  have hl : l.range ≤ f.range := by
    rw [hA]
    rintro _ ⟨g,rfl⟩
    show action U b (l.galMap g) ∈ J
    rw [← h.eq]
    exact (q g).property
  obtain ⟨m,hm⟩ := ClosureHom.exists_factor f hf l hl
  let := NumberField.of_module_finite F E
  let I := image (U.galRes f) b
  have ig : I ∈ Set.Icc (idComp (QpBar p) (image U b)) (image U b) :=
    image_comp U b f.galMap.toMonoidHom inferInstance
  refine ⟨E,_,inferInstance,f,m,hm,ig.2, ?_⟩
  have ij : I ≤ J := by
    show zClosure (QpBar p)
      ((action (U.galRes f) b).range : Set (Gl n (QpBar p))) ⊆ J
    refine zClosure_minimal ?_ h.closed
    rintro _ ⟨g,rfl⟩
    change action (U.comp _) b g ∈ J
    rw [action_comp]
    show f.galMap g ∈ (A : Subgroup (AbsGal F))
    rw [← hA]
    exact ⟨g,rfl⟩
  intro Z hz hw
  rw [idComp_eq ig.2 ig.1, ← idComp_eq h.le h.comp] at hz
  refine ij.trans (ht Z hz (fun w => ?_))
  rw [h.eq, ← hm, ClosureHom.comp_galMap_apply]
  change action U b (f.galMap.toMonoidHom _) ∈ Z
  rw [← action_comp]
  exact hw w

variable [GeoAPI]

omit [LocalWDData] in
private theorem elig (hu : Eligible U) {X : FRep (QpBar p) (image U b)} (hx : X.Algebraic) :
    Eligible (X.comp (gal U b)) :=
  hu.generated ((label_iff U b).mpr ⟨X,hx,.refl _⟩)

variable [LocalWDTheory] [CompactAPI] {φ : LocalWeil K}
  {t : ∀ X : FRep (QpBar p) (AbsGal F), End (QpBar p) X}

private theorem tight_case (i : QpBar p ≃+* ℂ) (v : Valid C) (hf : deg φ = 1)
    (hu : Eligible U) (hun : (U.galRes l).localWD.Unramified)
    (sig : Signal l φ t) (ht : Tight C ((gal U b).comp l.galMap.toMonoidHom)) :
    Reads C ((gal U b).comp l.galMap.toMonoidHom) φ (fun X _ => t (X.comp (gal U b))) := by
  have h := query (l := l) (b := b) hu.1
  have w := h.taut_geo
  have r := (good hu.1 l).localWD_iso w h.iso
  refine adjust_tight (h.works v) (v.frame w) (r.unramified_iff.mp hun) i ht
    (fun _ hx => (hx.semisimple_comp_iff (dense_gal U b)).mp (elig hu hx).2) hf ?_ ?_
  · exact {
      natural := fun hx hy f => sig.natural (elig hu hx) (elig hu hy) (f.restrict _)
      tensor := fun hx hy => sig.tensor (elig hu hx) (elig hu hy)
      one := sig.one }
  · intro X hx hs
    exact ⟨_,⟨v.frame (h.geometric X hx)⟩,sig.match_simple (elig hu hx)
      ((hx.simple_comp_iff (dense_gal U b)).mpr hs)⟩

variable (b) in
theorem lock (i : QpBar p ≃+* ℂ) (v : Valid C) (hf : deg φ = 1)
    (hu : Eligible U) (hun : (U.galRes l).localWD.Unramified)
    (ext : Extends l φ t) :
    Literal b l C φ t := by
  refine ⟨fun X hx => ⟨elig hu hx, good (elig hu hx).1 l⟩, ?_⟩
  obtain ⟨E,_,_,f,m,hm,le,ht⟩ := reduceTight b l v hu.1
  obtain ⟨s,sig,eq⟩ := ext f m hm
  obtain ⟨c,hc⟩ := tight_case i v hf (hu.galRes f) (by rwa [U.galRes_galRes, hm]) sig ht
  have e : (Subgroup.inclusion le).comp (gal (U.galRes f) b) =
      (gal U b).comp f.galMap.toMonoidHom :=
    MonoidHom.ext fun _ => Subtype.ext (action_comp ..)
  have el : (gal U b).comp l.galMap.toMonoidHom =
      (Subgroup.inclusion le).comp ((gal (U.galRes f) b).comp m.galMap.toMonoidHom) := by
    rw [← hm, ← MonoidHom.comp_assoc,e]
    ext g
    simp [ClosureHom.comp_galMap_apply]
  rw [el]
  refine ⟨c.up le, fun X hx D A => ?_⟩
  let Y := X.comp (Subgroup.inclusion le)
  have he : s (Y.comp (gal (U.galRes f) b)) = t (X.comp (gal U b)) := by
    change s (X.comp ((Subgroup.inclusion le).comp _)) = _
    rw [e]
    exact eq _ (elig hu hx)
  dsimp only
  rw [← he]
  exact hc Y (restrict_alg le hx) D A

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
