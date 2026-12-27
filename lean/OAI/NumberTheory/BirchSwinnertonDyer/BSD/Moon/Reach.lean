module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count

/-!
# Paths exist for specializations
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon

section Rings

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  {A : Type} [CommRing A]

private theorem reach_domain [IsDomain A] (a : A →+* K) (b : A →+* L)
    (hb : Function.Injective b) :
    ∃ (c : Capsule) (i : A →+* c.R) (l : c.R →+* K) (r : c.R →+* L),
      l.comp i = a ∧ r.comp i = b ∧ IsLocalHom l := by
  let F := FractionRing A
  obtain ⟨u, hu⟩ := Plus.lift F a
  let := (IsFractionRing.lift hb : F →+* L).toAlgebra
  let j : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  refine ⟨{ R := Hub u, splits := Plus.hub_splits u },
    (Hub.i u).comp (algebraMap A _), Hub.out u,
    j.toRingHom.comp (Plus.gen u), ?_, ?_, inferInstanceAs (IsLocalHom (Hub.out u))⟩
  · rw [← RingHom.comp_assoc, Hub.out_i, hu]
  · rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ _ (Plus.gen u), Plus.gen_i]
    exact RingHom.ext fun x =>
      (j.commutes (algebraMap A F x)).trans (IsFractionRing.lift_algebraMap hb x)

private theorem reach_ring (a : A →+* K) [IsLocalHom a] (b : A →+* L) :
    ∃ (c : Capsule) (i : A →+* c.R) (l : c.R →+* K) (r : c.R →+* L),
      l.comp i = a ∧ r.comp i = b ∧ IsLocalHom l := by
  let p := RingHom.ker b
  have : p.IsPrime := RingHom.ker_isPrime b
  have ha x (h : x ∈ p) : a x = 0 := by
    by_contra k
    exact (((isUnit_map_iff a x).mp (isUnit_iff_ne_zero.mpr k)).map b).ne_zero h
  obtain ⟨c, i, l, r, h₁, h₂, h₃⟩ :=
    reach_domain (Ideal.Quotient.lift p a ha) b.kerLift b.kerLift_injective
  exact ⟨c, i.comp (Ideal.Quotient.mk p), l, r,
    by rw [← RingHom.comp_assoc, h₁]; rfl, by rw [← RingHom.comp_assoc, h₂]; rfl, h₃⟩

end Rings

variable {X : Land} {x y : X.Pt}

/-- Path lifting a given specialization. -/
theorem Jet.exists (h : y.top ⤳ x.top) : Nonempty (Jet x y) := by
  obtain ⟨c, i, l, r, hl, hr, ha⟩ := reach_ring (Scheme.stalkClosedPointTo x.scm).hom
    (X.scm.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo y.scm).hom
  refine ⟨⟨c, Spec.map (CommRingCat.ofHom i) ≫ X.scm.fromSpecStalk x.top,
    l, r, ?_, ?_, ha⟩⟩
  · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hl]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk x.scm
  · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hr]
    change Spec.map (X.scm.presheaf.stalkSpecializes h ≫
      Scheme.stalkClosedPointTo y.scm) ≫ X.scm.fromSpecStalk x.top = _
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk y.scm

theorem Jet.nonempty_iff : Nonempty (Jet x y) ↔ y.top ⤳ x.top :=
  ⟨fun ⟨t⟩ => t.specializes, Jet.exists⟩

open TopologicalSpace

theorem finite_reach (X : Land) :
    ∃ S : Set X.Pt, S.Finite ∧ ∀ x : X.Pt, ∃ y ∈ S, Nonempty (Jet x y) := by
  have g (Z : irreducibleComponents X.scm) : ∃ y : X.Pt, IsGenericPoint y.top Z.val := by
    obtain ⟨y, hy⟩ := QuasiSober.sober Z.property.1
      (isClosed_of_mem_irreducibleComponents _ Z.property)
    obtain ⟨y, rfl⟩ := X.top_surjective y
    exact ⟨y, hy⟩
  choose y hy using g
  have : Finite (irreducibleComponents X.scm) :=
    NoetherianSpace.finite_irreducibleComponents
  refine ⟨_, Set.finite_range y, fun x => ?_⟩
  obtain ⟨Z, hZ, m⟩ : x.top ∈ ⋃₀ irreducibleComponents X.scm := by
    rw [sUnion_irreducibleComponents]; trivial
  exact ⟨_, ⟨_, rfl⟩, Jet.exists ((hy ⟨Z, hZ⟩).specializes m)⟩

private theorem jet_closed (P : X.Pt → Prop)
    (h : ∀ ⦃x y⦄, Jet x y → (P x ↔ P y)) :
    ∃ Z : Set X.scm, IsClosed Z ∧ ∀ x : X.Pt, P x ↔ x.top ∈ Z := by
  obtain ⟨S, hs, e⟩ := finite_reach X
  refine ⟨⋃ y ∈ {y ∈ S | P y}, closure {y.top},
    (hs.sep P).isClosed_biUnion (fun _ _ => isClosed_closure), fun x => ?_⟩
  rw [Set.mem_iUnion₂]
  constructor
  · intro p
    obtain ⟨y, m, t⟩ := e x
    exact ⟨y, ⟨m, (h t.some).mp p⟩, specializes_iff_mem_closure.mp t.some.specializes⟩
  · rintro ⟨y, ⟨-, p⟩, m⟩
    exact (h (Jet.exists (specializes_iff_mem_closure.mpr m)).some).mpr p

/-- Any path-invariant predicate cuts out an open (likewise its complement). -/
theorem jet_open (P : X.Pt → Prop)
    (h : ∀ ⦃x y⦄, Jet x y → (P x ↔ P y)) :
    ∃ U : X.scm.Opens, ∀ x : X.Pt, P x ↔ x.top ∈ U := by
  obtain ⟨Z, hZ, a⟩ := jet_closed (fun x => ¬ P x) (fun _ _ t => not_congr (h t))
  exact ⟨⟨_, hZ.isOpen_compl⟩, fun x => not_not.symm.trans (not_congr (a x))⟩

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
