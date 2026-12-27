module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections.ZeroSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Divisorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientCharts
public import Mathlib.RingTheory.Radical.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections

open CategoryTheory AlgebraicGeometry Filter
open scoped Topology
open BSD.Common Sch

set_option autoImplicit false

variable {K : Type} [Field K] {X : Sch K}
variable {S T : Type} [CommRing S] [CommRing T] {a : K →+* S} {b : K →+* T}

lemma radical_span [IsDomain S] [UniqueFactorizationMonoid S] (x : S) :
    (Ideal.span {x}).radical.IsPrincipal := by
  by_cases hx : x = 0
  · rw [hx, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.isRadical_bot.radical]
    exact inferInstance
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := S)
  refine ⟨UniqueFactorizationMonoid.radical x, ?_⟩
  ext y
  rw [Ideal.mem_radical_iff, show Submodule.span S _ = Ideal.span _ from rfl]
  simp_rw [Ideal.mem_span_singleton]
  exact UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd hx

/-- Lift local points satisfying `P` to points, still satisfying `P`,
over *reduced* local rings. -/
def ReducedLift (P : X.PtPred) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] {a : K →+* S}
    (x : X.pt a), P x →
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : _root_.IsReduced R)
      (b : K →+* R) (y : X.pt b) (i : R →+* S) (_ : IsLocalHom i)
      (e : i.comp b = a), X.map i e y = x ∧ P y

variable {P : X.PtPred} (h : ClosedCondition P)

lemma radical_stalk (l : ReducedLift P) (p : X.scheme.left) :
    (ideal h (X.localPt p)).IsRadical := by
  let I := ideal h (X.localPt p)
  change I.IsRadical
  by_cases ht : I = ⊤
  · rw [ht]
    exact le_top
  have := local_quot ht
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨R, _, _, _, b, y, i, _, e, hy, hP⟩ :=
    l _ ((test_quot h (X.localPt p) I).mpr le_rfl)
  have hp : X.support y = p := by
    rw [← support_map i e y, hy, support_map, support_localPt]
  obtain ⟨j,w,rfl,-⟩ := exists_map_localPt_of_eq hp
  rw [X.map_map] at hy
  have hi := X.localPt_inj p hy
  have : I = RingHom.ker j := by
    refine le_antisymm ((test h _ j w).mp hP) ?_
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hi, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  rw [this]
  exact Ideal.isRadical_bot.comap j

lemma exists_condition (c : X.AffChart) :
    ∃ P : X.PtPred, ClosedCondition P ∧ ReducedLift P ∧
      ∀ {F : Type} [Field F] {a : K →+* F} (x : X.pt a), P x ↔ ¬ c.contains x := by
  obtain ⟨Y,j,_,_,e⟩ := exists_reduced_closed _ c.opens.isOpen.isClosed_compl
  refine ⟨fun x => x ∈ Set.range (j.app _), ?_, ?_, ?_⟩
  · intro S _ a x
    obtain ⟨I,h⟩ := closed_ideal j x
    exact ⟨I, fun i => h i rfl⟩
  · rintro S _ _ a x ⟨y,rfl⟩
    obtain ⟨q,hq⟩ : ∃ q, Y.support y = q := ⟨_, rfl⟩
    obtain ⟨i,w,rfl,hi⟩ := exists_map_localPt_of_eq hq
    have : _root_.IsReduced (Y.stalk q) :=
      inferInstanceAs (_root_.IsReduced (Y.scheme.left.presheaf.stalk q))
    exact ⟨_, _, inferInstance, inferInstance, _, _, i, hi, w, (j.naturality i w _).symm,
      Set.mem_range_self _⟩
  · intro F _ a x
    beta_reduce
    rw [range_app_field, e, c.contains_iff]
    rfl

structure Boundary (c : X.AffChart) {L : LineBundle X} (s : L.Section) : Prop where
  field : ∀ {F : Type} [Field F] {a : K →+* F} (x : X.pt a), s.app x = 0 ↔ ¬ c.contains x
  lift : ReducedLift (fun x => s.app x = 0)

theorem exists_boundary [AlgebraicGeometry.IsIntegral X.scheme.left]
    [Smooth X.scheme.hom] [IsSeparated X.scheme.hom]
    (c : X.AffChart) [Nontrivial c.S] :
    ∃ (L : LineBundle X) (s : L.Section), Boundary c s := by
  obtain ⟨Q,h,l,k⟩ := exists_condition c
  have hn := mt (k X.eta).mp (not_not_intro c.contains_eta)
  suffices pr : ∀ p, (ideal h (X.localPt p)).IsPrincipal by
    obtain ⟨L,s,w⟩ := exists_line h hn pr
    refine ⟨L,s,fun x => (w x).trans (k x), ?_⟩
    intro S _ _ a x hx
    obtain ⟨R,r,u,v,b,y,i,d,e,ex,ey⟩ := l x ((w x).mp hx)
    exact ⟨R,r,u,v,b,y,i,d,e,ex,(w y).mpr ey⟩
  obtain ⟨M,t,ht⟩ := c.exists_basicOpen
  intro p
  have : IsRegularRing (X.stalk p) := Regular.stalk K X.scheme.hom p
  have := Regular.factorial (X.stalk p)
  let x := X.localPt p
  obtain ⟨e⟩ : Nonempty (M.fiber x).Frame := inferInstance
  let I := Ideal.span {e.coord (t.app x)}
  have hI : (ideal h x).radical = I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
    congr 1
    ext J
    refine and_congr_left fun hJ => ?_
    rw [← J.ker_algebraMap_residueField, ← test h x _ rfl,
      ← frame_test t e _ rfl, k, c.contains_iff, ← ht,
      ← OpenSub.contains_local, t.mem_basicOpen_field, not_ne_iff]
  rw [← (radical_stalk h l p).radical, hI]
  exact radical_span _

lemma ac_test [_root_.IsReduced S] {x : S}
    (h : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : S →+* Ω), i x = 0) :
    x = 0 := by
  change x ∈ (⊥ : Ideal S)
  rw [← Ideal.isRadical_bot.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro I ⟨-,_⟩
  rw [← I.ker_algebraMap_residueField, RingHom.mem_ker]
  apply (algebraMap _ (AlgebraicClosure I.ResidueField)).injective
  rw [map_zero]
  exact h ((algebraMap I.ResidueField _).comp _)

lemma section_zero_map {L : LineBundle X} (s : L.Section) {x : X.pt a}
    (hx : s.app x = 0) (i : S →+* T) (w : i.comp a = b) :
    s.app (X.map i w x) = 0 := by
  rw [← s.naturality i w rfl, hx, _root_.map_zero]

variable {c : X.AffChart} {L : LineBundle X} {s : L.Section}

lemma Boundary.basic (B : Boundary c s) : s.basicOpen.opens = c.opens := by
  ext p
  change p ∈ s.basicOpen.opens ↔ p ∈ c.opens
  obtain ⟨F, _, b, x, rfl⟩ := exists_support_field p
  rw [← OpenSub.contains_local, s.mem_basicOpen_field, Ne, B.field, not_not, c.contains_iff]

theorem Boundary.invariant [AlgebraicGeometry.IsIntegral X.scheme.left] [Nontrivial c.S]
    (B : Boundary c s) (u : X ⟶ X) (hu : u ≫ u = 𝟙 X)
    (pres : ∀ {F : Type} [Field F] [IsAlgClosed F] {a : K →+* F}
      (x : X.pt a), c.contains (u.app a x) → c.contains x) :
    (L.pull u).cl = L.cl := by
  symm
  refine cl_eq s (s.pull u) (fun h => (B.field _).mp h c.contains_eta) ?_
  intro S _ _ a
  suffices m : ∀ x : X.pt a, s.app x = 0 → s.app (u.app a x) = 0 by
    intro x
    refine ⟨m x, fun h => ?_⟩
    have e : u.app a (u.app a x) = x := congrArg (fun v => v.app a x) hu
    rw [← e]
    exact m _ h
  intro x hx
  obtain ⟨R, _, _, _, b, y, i, _, w, rfl, hy⟩ := B.lift x hx
  rw [u.naturality]
  refine section_zero_map _ ?_ _ _
  obtain ⟨e⟩ : Nonempty (L.fiber (u.app b y)).Frame := inferInstance
  rw [← e.coord.map_eq_zero_iff]
  apply ac_test
  intro Ω _ _ k
  rw [← RingHom.mem_ker, ← Ideal.span_singleton_le_iff_mem,
    ← frame_test s e k rfl, ← u.naturality, B.field]
  exact mt (pres _) ((B.field _).mp (section_zero_map s hy k rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections
