module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Fullness on a normal land

General-scheme version of normal fullness.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land BSDSpec.Moon

variable {K : Type} [Field K] [Countable K] {X Y : Land}
  {η : spec K ⟶ X}

theorem Op.jet_surj {f : Y ⟶ X} (h : Op f) {a b}
    (t : Jet (f a) (f b)) : ∃ s : Jet a b, s.map f = t := by
  have h' := h.et.jet_ind a
    (fun _ t => ∃ c, ∃ s : Jet a c, (s.map f).Same t) (fun c s => ⟨c, s, .refl _⟩)
  obtain ⟨c, s, e⟩ := h' _ t
  cases h.injective e.tgt
  exact ⟨s, e.to_eq⟩

theorem normal_focus (n : NormalGeneric η.scm) (x : (spec K).Pt) : Focus (η x) := by
  intro y
  apply Jet.exists
  rw [apply_top]
  exact (n.generic x.top).specializes trivial

theorem normal_chart (n : NormalGeneric η.scm)
    (R : Type) [CommRing R] [Countable R] [IsNoetherianRing R]
    (i : spec R ⟶ X) (hi : Op i) (ne : (spec R).Pt) :
    ∃ _ : Algebra R K, IsIntegrallyClosed R ∧ IsFractionRing R K ∧ germPt R K ≫ i = η := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨ne.top⟩
  have : IsOpenImmersion i.scm := hi
  obtain ⟨a, e, -, c, f⟩ := n.chart R i.scm
  exact ⟨a, c, f, arrow_ext (by rw [comp_scm, germPt, specMap_scm]; exact e)⟩

theorem normal_local_chart (n : NormalGeneric η.scm) (x : X.Pt) :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (_ : Algebra R K) (_ : IsIntegrallyClosed R) (_ : IsFractionRing R K)
      (i : spec R ⟶ X), Op i ∧ germPt R K ≫ i = η ∧ x ∈ Set.range i := by
  obtain ⟨U, xu, hu, ct⟩ := X.modest x.top
  let R := Γ(X.scm, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  let i : spec R ⟶ X := arrow hu.fromSpec
  have hi : Op i := by unfold Op i; rw [arrow_scm]; infer_instance
  have xi : x ∈ Set.range i := by
    rw [hi.ft.mem_range]
    unfold i
    erw [arrow_scm, hu.range_fromSpec]
    exact xu
  obtain ⟨a, c, f, e⟩ := normal_chart n R i hi xi.choose
  exact ⟨R, _, ct, inferInstance, a, c, f, i, hi, e, xi⟩

theorem normal_iso_chart [IsAffine X.scm] (n : NormalGeneric η.scm) :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (_ : Algebra R K) (_ : IsIntegrallyClosed R) (_ : IsFractionRing R K)
      (i : spec R ⟶ X), IsIso i ∧ germPt R K ≫ i = η := by
  let R := Γ(X.scm, ⊤)
  have : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let i : spec R ⟶ X := arrow X.scm.isoSpec.inv
  obtain ⟨a, c, f, e⟩ := normal_chart n R i (.of_iso _) (inv i (η (Pin.std K).pt))
  exact ⟨R, _, inferInstance, inferInstance, a, c, f, i, inferInstance, e⟩

namespace Box

open Plate

theorem normal_full' (n : NormalGeneric η.scm)
    {A B : Box X}
    (p : Pin K) (b : B.Lives)
    (u : homAt A B (η p.pt))
    (h : ∀ σ α, (pull η B).gal p σ (u α) =
      u ((pull η A).gal p σ α)) :
    ∃ v : A.raw B, v (η p.pt) = u := by
  obtain ⟨t⟩ : Nonempty (∀ x, Jet x (η p.pt)) := ⟨fun x => (normal_focus n p.pt x).some⟩
  obtain ⟨z, hz⟩ : ∃ z : ∀ x, homAt A B x,
      ∀ x α, B.fly (t x) (z x α) = u (A.fly (t x) α) :=
    ⟨fun x => DG.iHom.comp (DG.iHom.ofHom ((B.fly (t x)).inverse (b _)))
      (DG.iHom.comp u (DG.iHom.ofHom (A.fly (t x)))),
      fun x α => (B.fly (t x)).apply_inverse (b _) _⟩
  have hz' (x : X.Pt) : z (η p.pt) = u ∧
      ∀ y (s : Jet x y) α, B.fly s (z x α) = z y (A.fly s α) := by
    obtain ⟨R, _, _, _, _, _, _, i, hi, rfl, a, rfl⟩ := normal_local_chart n x
    obtain ⟨v, hv⟩ := normal_full (A := pull i A) p (b.pull i) u h
    have zv (r : (spec R).Pt) : z (i r) = v r := by
      obtain ⟨k, e⟩ := hi.jet_surj (b := germPt R K p.pt) (t (i r))
      ext α
      apply (b (t (i r))).1
      rw [hz, ← e, A.fly_map, B.fly_map]
      exact ((v.fly k α).trans (congrArg (· ((pull i A).fly k α)) hv)).symm
    refine ⟨(zv _).trans hv, ?_⟩
    refine hi.et.jet_ind a _ (fun r s α => ?_)
    rw [zv, zv, A.fly_map, B.fly_map]
    exact v.fly s α
  have gl := b.glMap (fun x => (hz' x).2)
  refine ⟨raw.mk z gl ((normal_focus n p.pt).joint b gl), ?_⟩
  rw [raw.mk_apply]
  exact (hz' (η p.pt)).1

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
