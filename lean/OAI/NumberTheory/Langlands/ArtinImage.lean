module

public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.FinPlace.Prime
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.LocPrime
import OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc.LocArch

/-! Finite Galois components of a stabilizer, by local Weil projection. -/

namespace OAI.NumberTheory.Langlands

open _root_.NumberField GalCompact FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- The stabilized time-Galois pairs seen at finite Galois E. -/
@[expose] public def PlacePt.SeesArtin (x : PlacePt K) (E : GField) (t : Multiplicative ℝ)
    (σ : E.G) : Prop :=
  ∃ z ∈ x.D, z.1 = t ∧ artin K E z.2 = σ

namespace Prolong

open LocalWeil

local notation "ι" => ClosureHom.id ℚ

variable {p : Place ℚ} (P : Prolong K ι p) (E : GField)

theorem placePt : P.pt.place E.base = RatLoc.place P.loc E := by
  refine Place.ext fun x => ?_
  rw [← P.pt.abv_emb, LField.base_emb, P.abv, RatLoc.place, Place.abv_ofEmb]
  rfl

theorem gal (u : P.D) :
    TimeGroup.gal K (ZF.subtype K ι u) = P.loc.galMap (P.toGal u) := by
  rw [galMap_toGal, ← ZF.galMap_gal, ClosureHom.id_galMap_apply]

/-- The full Galois version. -/
public theorem seesGal [StabProjection K] (t σ) :
    (∃ z ∈ P.pt.D, z.1 = t ∧ TimeGroup.gal K z = σ) ↔
    ∃ w, ntime _ w = t ∧ P.loc.galMap (toGalois _ w) = σ := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    obtain ⟨u,rfl⟩ := ZF.subtype_surjective K ι z
    let x : P.D := ⟨u,hz⟩
    have hx : (P.toGal x, P.time x) ∈ Set.range (P.toGal.prod P.time) := ⟨x,rfl⟩
    rw [StabProjection.range_eq] at hx
    obtain ⟨w,hw⟩ := hx
    have e := Prod.mk.inj hw
    refine ⟨w,e.2,?_⟩
    erw [e.1]
    exact (P.gal x).symm
  · rintro ⟨w,rfl,rfl⟩
    obtain ⟨x,h,g⟩ := P.exists_toGal_time w
    rw [← h]
    exact ⟨ZF.subtype K ι x, x.property, g, P.gal x⟩

theorem seesArtin [StabProjection K] (t σ) :
    P.pt.SeesArtin E t σ ↔
    ∃ w, ntime _ w = t ∧ E.proj (P.loc.galMap (toGalois _ w)) = σ := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    obtain ⟨w,hw,e⟩ := (P.seesGal ..).mp ⟨z,hz,rfl,rfl⟩
    exact ⟨w,hw,congrArg E.proj e⟩
  · rintro ⟨w,rfl,rfl⟩
    obtain ⟨z,hz,t,e⟩ := (P.seesGal ..).mpr ⟨w,rfl,rfl⟩
    exact ⟨z,hz,t,congrArg E.proj e⟩

end Prolong

namespace PlacePt

open Langlands

open Langlands.LocalWeil

variable [StabProjection K] {x : PlacePt K} {E : GField}

public theorem seesArtin_finite {v : FinPlace E} (h : x.place E.base = v) (t σ) :
    x.SeesArtin E t σ ↔ ∃ i : ℤ, t.toAdd = i * logPrime v.p ∧ v.IsFrobPow σ i := by
  have e := x.restrict_rational E.base
  rw [h, Place.restrict_finite] at e
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) _ x e.symm
  rw [P.placePt] at h
  rw [P.seesArtin, ← RatLoc.prime_support _ _ E v h, Set.mem_insert_iff, v.mem_support_primeLambda]
  constructor
  · rintro (a|⟨⟨i,_,hi,a⟩,-⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨0, by simp, by simp [FinPlace.isFrobPow_iff]⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨i,rfl,hi⟩
  · rintro ⟨i,f,g⟩
    exact or_iff_not_imp_left.mpr fun hn => ⟨⟨i,_,g,Prod.ext (Multiplicative.toAdd.injective f) rfl⟩,hn⟩

public theorem seesArtin_infinite {v : InfinitePlace E} (h : x.place E.base = v) :
    ∃ c : E.G, ComplexEmbedding.IsConj v.embedding c ∧
      ∀ t σ, x.SeesArtin E t σ ↔ σ = 1 ∨ σ = c := by
  have e := x.restrict_rational E.base
  rw [h, Place.restrict_infinite] at e
  generalize v.comap (algebraMap ℚ E) = p at e
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) _ x e.symm
  rw [P.placePt] at h
  obtain ⟨w,g,c⟩ := RatLoc.conj P.loc E
  obtain rfl := Place.infinite.inj (g.symm.trans h)
  refine ⟨_, c, ?_⟩
  intro t σ
  rw [P.seesArtin]
  constructor
  · rintro ⟨z,-,rfl⟩
    rcases AbsGal.eq_one_or_archConj (toGalois _ z) with a|a
    · left; rw [a,map_one,map_one]
    · right; rw [a]; rfl
  · rintro (rfl|rfl)
    · obtain ⟨z,g,h⟩ := exists_toGalois_ntime_arch (1 : AbsGal p.Comp) t
      exact ⟨z,h, by rw [g,map_one,map_one]⟩
    · obtain ⟨z,g,h⟩ := exists_toGalois_ntime_arch (AbsGal.archConj p.Comp) t
      exact ⟨z,h, by rw [g]; rfl⟩

end PlacePt
end OAI.NumberTheory.Langlands
