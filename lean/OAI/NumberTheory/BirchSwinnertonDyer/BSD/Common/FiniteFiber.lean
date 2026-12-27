module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors

/-!
# Field extension and finite fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry

namespace BSD.Common.Sch

variable {K L : Type} [Field K] [Field L] {X Y : Sch K}

lemma eq_of_support_rational (i : K →+* L)
    {x : X.pt (.id K)} {y : X.pt i} (h : X.support x = X.support y) :
    X.map i rfl x = y := by
  obtain ⟨p,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := X.probe x) (g := X.probe y) _ _ h
  let P := pullback (X.probe x) (X.probe y)
  let s := P.fromSpecResidueField p
  let a := s ≫ pullback.fst _ _
  let b := s ≫ pullback.snd _ _
  have e : a ≫ X.probe x = b ≫ X.probe y := by
    simp only [a,b,Category.assoc,pullback.condition]
  have ei : b ≫ spMap i = a := by
    rw [← probe_over y, ← Category.assoc, ← e, Category.assoc,
      probe_over, spMap_id, Category.comp_id]
  apply X.map_injective (spPreimage b) rfl
  apply X.probe_injective
  rw [probe_map, probe_map, probe_map, spMap_spPreimage,
    ← Category.assoc]
  rw [← ei] at e
  exact e

variable [IsAlgClosed K] [LocallyOfFiniteType X.scheme.hom]

lemma isClosed_support_ac (x : X.pt (.id K)) :
    IsClosed {X.support x} := by
  change X.support x ∈ closedPoints _
  rw [← range_support]
  exact Set.mem_range_self x

variable [LocallyOfFiniteType Y.scheme.hom]

lemma fiber_support_ac (u : X ⟶ Y) (y : Y.pt (.id K))
    (h : (u.app (.id K) ⁻¹' {y}).Finite) :
    u.scheme.left ⁻¹' {Y.support y} ⊆ X.support '' (u.app (.id K) ⁻¹' {y}) := by
  have hc : IsClosed (X.support '' (u.app (.id K) ⁻¹' {y})) := by
    rw [Set.image_eq_iUnion]
    exact h.isClosed_biUnion (fun x _ => isClosed_support_ac x)
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  rw [← closure_inter_closedPoints
    ((isClosed_support_ac y).preimage u.scheme.left.continuous)]
  apply closure_minimal _ hc
  rw [← range_support]
  rintro _ ⟨hp,x,rfl⟩
  exact ⟨x,support_injective ((support_app u x).trans hp),rfl⟩

lemma descends_finite_fiber (u : X ⟶ Y) (y : Y.pt (.id K))
    (h : (u.app (.id K) ⁻¹' {y}).Finite)
    (i : K →+* L) (x : X.pt i) (hx : u.app i x = Y.map i rfl y) :
    ∃ z : X.pt (.id K), u.app (.id K) z = y ∧ X.map i rfl z = x := by
  have p : u.scheme.left (X.support x) = Y.support y := by
    rw [← support_app, hx, support_map]
  obtain ⟨z,hz,e⟩ := fiber_support_ac u y h (show X.support x ∈ _ from p)
  exact ⟨z,hz,eq_of_support_rational i e⟩

end BSD.Common.Sch

namespace BSD.Common.GS

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K]
  (G : GS K) [G.LocallyFiniteType]

lemma descends_division (i : K →+* L) (n : ℕ) [Finite (ntors (G.pt (.id K)) n)]
    (x : G.pt i) (h : n • x ∈ (G.map (f := .id K) i rfl).range) :
    x ∈ (G.map (f := .id K) i rfl).range := by
  obtain ⟨y,hy⟩ := h
  let u : G ⟶ G := n • (𝟙 G : G ⟶ G)
  have : LocallyOfFiniteType G.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType G.scheme.hom)
  have hx : u.app i x = G.map (f := .id K) i rfl y := by simp [u,hy]
  have fin : ((u.app (.id K)) ⁻¹' {y}).Finite := by
    by_cases e : ((u.app (.id K)) ⁻¹' {y}).Nonempty
    · obtain ⟨a, ha : u.app (.id K) _ = _⟩ := e
      apply (Set.finite_range (fun z : ntors (G.pt (.id K)) n => z.val + a)).subset
      intro b (hb : u.app (.id K) b = y)
      have h0 : u.app (.id K) (b-a) = 0 := by rw [map_sub,ha,hb,sub_self]
      exact ⟨⟨b-a, ntors.mem_iff.mpr (by simpa [u] using h0)⟩, sub_add_cancel _ _⟩
    · simp [Set.not_nonempty_iff_eq_empty.mp e]
  obtain ⟨z,-,hz⟩ := Sch.descends_finite_fiber u.space y fin i x hx
  exact ⟨z,hz⟩

lemma mem_range_map_division {R : Type} [CommRing R] {f : R →+* K} {g : R →+* L}
    (G : GS R) [G.LocallyFiniteType]
    (i : K →+* L) (e : i.comp f = g)
    (n : ℕ) [Finite (ntors (G.pt f) n)]
    (x : G.pt g) (h : n • x ∈ (G.map i e).range) :
    x ∈ (G.map i e).range := by
  subst g
  have : Finite (ntors ((G.bc f).pt (.id K)) n) := ‹Finite (ntors (G.pt f) n)›
  exact (G.bc f).descends_division i n x h

lemma surjective_ntors_map_finite {R : Type} [CommRing R] {f : R →+* K} {g : R →+* L}
    (G : GS R) [G.LocallyFiniteType]
    (i : K →+* L) (e : i.comp f = g)
    (n : ℕ) [Finite (ntors (G.pt f) n)] :
    Function.Surjective (ntors.map n (G.map i e)) := by
  intro x
  obtain ⟨z,hz⟩ := G.mem_range_map_division i e n x (by rw [ntors.smul_val]; exact zero_mem _)
  refine ⟨⟨z, ntors.mem_iff.mpr (G.map_injective i e ?_)⟩, Subtype.ext hz⟩
  rw [map_nsmul, hz, ntors.smul_val, map_zero]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
