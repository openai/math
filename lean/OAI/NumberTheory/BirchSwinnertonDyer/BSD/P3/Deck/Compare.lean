module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Datum.Descent

/-!
# Deck comparison

An isomorphism on cover cohomology is known except in degree 1.
Detect the degree-one arithmetic tame character by its translation
after refining, then apply the length hypothesis. Descend using the deck
datum calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

universe v u
variable {D G W : Type} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G] [Group W]
variable (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat)
variable (F : OpenNormalSubgroup G) (w : W →* D)

open Limits _root_.HomologicalComplex HomologicalComplex
open BSD.Common

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {R : Type} [CommRing R]
variable {ι deg F w}

section
variable (M : CRep R D) (deg : D →ₜ* Multiplicative ZHat)
variable {ι : D →ₜ* G} {F : OpenNormalSubgroup G}
variable (h : Splits M ι F)

lemma const_d :
    const M ι deg F h ≫ (Cover M ι deg F).d 0 1 = 0 := by
  rw [show (Cover M ι deg F).d 0 1 = _ from CRep.ambient_d 0]
  ext m x
  change Simplex.δ (fun _ ↦ (m : M)) x = 0
  simp [Simplex.δ, Fin.sum_univ_two]

def constLift : Under M ⟶ (Cover M ι deg F).cycles 0 :=
  (Cover M ι deg F).liftCycles (const M ι deg F h) 1 (by simp) (const_d ..)

lemma constLift_i : constLift M deg h ≫ (Cover M ι deg F).iCycles 0 = const M ι deg F h :=
  liftCycles_i ..

lemma constLift_iso : IsIso (constLift M deg h) := by
  let X := Cover M ι deg F
  have e (m) : X.iCycles 0 (constLift M deg h m) = const M ι deg F h m :=
    congrArg (fun a : _ ⟶ X.X 0 ↦ a m) (constLift_i ..)
  let y₀ : Fin 1 → G := Fin.cons (1 : G) (@Fin.elim0 G)
  rw [isIso_iff_mono_and_epi, ModuleCat.mono_iff_injective, ModuleCat.epi_iff_surjective]
  constructor
  · intro m m' h'
    have eq := congrArg (fun x ↦ X.iCycles 0 x) h'
    simp only [e] at eq
    exact congrArg (fun f : X.X 0 ↦ f.1 y₀) eq
  · intro x
    let f := X.iCycles 0 x
    have dz : X.d 0 1 f = 0 := congrArg (fun a : _ ⟶ X.X 1 ↦ a x) (X.iCycles_d 0 1)
    rw [show X.d 0 1 = _ from CRep.ambient_d 0] at dz
    refine ⟨f.1 y₀, (ModuleCat.mono_iff_injective (X.iCycles 0)).mp inferInstance ?_⟩
    rw [e]
    ext y
    have d : Simplex.δ f.1 (Fin.cons 1 y) = 0 :=
      congrArg (fun g : X.X 1 ↦ g.1 (Fin.cons 1 y)) dz
    rw [Simplex.δ_cons, Simplex.δ_base] at d
    exact (sub_eq_zero.mp d).symm

end

variable [IsTopologicalGroup D] [IsTopologicalGroup G]
variable {M : BSD.Common.CRep R D}
variable {Ftr : ModuleCat.{0} R ⥤ C} [Ftr.Additive]
variable {laur : Prop} {N : ℤ} {X : CochainComplex C ℤ}
variable {eval : (wire Ftr).obj (M.ambient ι) ⟶ X} {h : Splits M ι F}
variable (L : LiftAt M ι deg w Ftr laur N eval F h)

variable [PreservesFiniteLimits Ftr] [PreservesFiniteColimits Ftr]

namespace LiftAt

/-- To test upstairs comparison when a single map to cycles presents the
source homology. -/
lemma test (n : ℤ) (z : Under M ⟶ (Cover M ι deg F).cycles n)
    (hz : IsIso (z ≫ (Cover M ι deg F).homologyπ n))
    (ht : ∀ u : Ftr.obj (Under M) ⟶ L.Y.cycles n,
      u ≫ L.Y.iCycles n =
        Ftr.map (z ≫ (Cover M ι deg F).iCycles n) ≫ L.compMap.f n →
      IsIso (u ≫ L.Y.homologyπ n)) :
    IsIso (homologyMap L.compMap n) := by
  let Z := Cover M ι deg F
  let z' := Ftr.map z ≫ (Z.mapCyclesIso Ftr n).inv
  have : IsIso (z' ≫ ((wire Ftr).obj Z).homologyπ n) := by
    unfold z'
    rw [Category.assoc, ← mapHomologyIso_inv_π, ← Category.assoc, ← Ftr.map_comp]
    infer_instance
  have : IsIso ((z' ≫ ((wire Ftr).obj Z).homologyπ n) ≫ homologyMap L.compMap n) := by
    rw [Category.assoc, homologyπ_naturality, ← Category.assoc]
    apply ht
    unfold z'
    rw [Category.assoc, cyclesMap_i, Category.assoc, mapCyclesIso_inv_iCycles_assoc,
      ← Category.assoc, ← Ftr.map_comp]
  exact IsIso.of_isIso_comp_left (z' ≫ ((wire Ftr).obj Z).homologyπ n) _

lemma iso_zero (hX : IsZero (X.X (-1))) :
    IsIso (homologyMap L.compMap 0) := by
  have prev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  apply L.test 0 (constLift M deg h)
  · have := constLift_iso M deg h
    have := (Cover M ι deg F).isIso_homologyπ _ _ prev
      ((cover_neg M ι deg F (show (-1 : ℤ) < 0 by decide)).eq_of_src ..)
    infer_instance
  · intro u hu
    obtain ⟨e, he⟩ := L.degree_zero
    rw [constLift_i, he, cancel_mono] at hu
    rw [hu]
    have := L.Y.isIso_homologyπ _ _ prev (((L.product _).zero hX).eq_of_src ..)
    infer_instance

section
omit [PreservesFiniteLimits Ftr] [PreservesFiniteColimits Ftr]

/-- Evaluate an arithmetic term in the upstairs comparison. -/
abbrev push {n : ℤ} (z : Under M ⟶ (Cover M ι deg F).X n) :
    Ftr.obj (Under M) ⟶ L.Y.X n :=
  Ftr.map z ≫ L.compMap.f n

lemma push_act {n : ℤ} (z : Under M ⟶ (Cover M ι deg F).X n) (x : W) :
    L.push z ≫ (L.ρ x).f n = L.push (z ≫ (act M ι deg F (w x)).f n) := by
  have e : Ftr.map ((act M ι deg F (w x)).f n) ≫ L.compMap.f n =
      L.compMap.f n ≫ (L.ρ x).f n := congrArg (·.f n) (L.equivariant x)
  unfold push
  rw [Ftr.map_comp, Category.assoc, Category.assoc, e]

lemma push_d {n : ℤ} (z : Under M ⟶ (Cover M ι deg F).X n) (m : ℤ) :
    L.push z ≫ L.Y.d n m = L.push (z ≫ (Cover M ι deg F).d n m) := by
  unfold push
  rw [Category.assoc, L.compMap.comm, Ftr.map_comp, Category.assoc]
  rfl

open Category Preadditive

/-- Two primitives of the class with parameter u. The first is by
evaluation, the second fixed. Thus u = 0. -/
lemma detect (y : Under M ⟶ (Cover M ι deg F).X 0) (x : W)
    (hy : (y ≫ (act M ι deg F (w x)).f 0) - y = const M ι deg F h)
    (hx : ∀ m, M.ρ (w x) m = m)
    {P : C} (u : P ⟶ Ftr.obj (Under M)) (t : P ⟶ L.Y.X 0)
    (hd : (u ≫ L.push y) ≫ L.Y.d 0 1 = t ≫ L.Y.d 0 1)
    (ht : t ≫ (L.ρ x).f 0 = t) : u = 0 := by
  obtain ⟨e, he⟩ := L.degree_zero
  let q := L.push (const M ι deg F h)
  change q = _ at he
  let b := L.Y.liftCycles ((u ≫ L.push y) - t) 1 (by simp)
    (by rw [sub_comp, hd, sub_self]) ≫ e.inv
  have hb : b ≫ q = (u ≫ L.push y) - t := by
    rw [he]; unfold b; rw [assoc, Iso.inv_hom_id_assoc, liftCycles_i]
  have fixed : (b ≫ q) ≫ (L.ρ x).f 0 = b ≫ q := by
    unfold q
    rw [assoc, push_act, act_const M ι deg F h _ hx]
  rw [hb, sub_comp, ht, sub_left_inj] at fixed
  have diff : (L.push y ≫ (L.ρ x).f 0) - L.push y = q := by
    rw [push_act]
    unfold q push
    rw [← sub_comp, ← Ftr.map_sub, hy]
  rw [← cancel_mono (e.hom ≫ L.Y.iCycles 0), zero_comp, ← he, ← diff, comp_sub,
    ← assoc, fixed, sub_self]

lemma pb_exact {A B C' M' : C} {f : A ⟶ B} {g : B ⟶ C'} (hex : ExactPair f g)
    (z : M' ⟶ B) : ExactPair (pullback.fst z f) (z ≫ g) := by
  refine ⟨by rw [pullback.condition_assoc, hex.zero, comp_zero],
    (ShortComplex.exact_iff_exact_up_to_refinements _).mpr ?_⟩
  intro T x hx
  change T ⟶ M' at x
  change x ≫ z ≫ g = 0 at hx
  obtain ⟨T',π,hπ,t,ht⟩ := hex.exact.exact_up_to_refinements (x ≫ z) ((assoc ..).trans hx)
  exact ⟨T',π,hπ,pullback.lift (π ≫ x) t ((assoc ..).trans ht), (pullback.lift_fst ..).symm⟩

end

def HasRefinements : Prop :=
  ∀ (F' : OpenNormalSubgroup G) (h' : F' ≤ F),
    ∃ (L' : LiftAt M ι deg w Ftr laur N eval F' (h.mono h'))
      (r : L.Y ⟶ L'.Y),
      (∀ x, L.ρ x ≫ r = r ≫ L'.ρ x) ∧
      L.compMap ≫ r = (wire Ftr).map (res M ι deg h') ≫ L'.compMap

open Category in
lemma iso_one (c : Choices ι deg F w)
    (good : SourceGood M ι deg laur) (hr : L.HasRefinements)
    (hl : laur) (hN : 1 ≤ N) :
    IsIso (homologyMap L.compMap 1) := by
  obtain ⟨z, hz, F', h', y, k, hk, hd, hy⟩ := good.character F h hl
  obtain ⟨x, rfl⟩ := c.fill k hk.1
  obtain ⟨L', r, actr, cmpr⟩ := hr F' h'
  apply L.test 1 z hz
  intro w₁ hw
  apply L.upgrade hl hN
  have hex := pb_exact (.of_isCokernel _ (L.Y.homologyIsCokernel 0 1 (by simp))) w₁
  let u := pullback.fst w₁ (L.Y.toCycles 0 1)
  let v := pullback.snd w₁ (L.Y.toCycles 0 1)
  have square : u ≫ w₁ = v ≫ L.Y.toCycles 0 1 := pullback.condition
  refine hex.mono_iff.mpr (L'.detect y x hy (h _ hk.2) u (v ≫ r.f 0) ?_ ?_)
  · have e : L'.push y ≫ L'.Y.d 0 1 = (w₁ ≫ L.Y.iCycles 1) ≫ r.f 1 := by
      have m : L.compMap.f 1 ≫ r.f 1 = Ftr.map ((res M ι deg h').f 1) ≫ L'.compMap.f 1 :=
        congrArg (·.f 1) cmpr
      rw [push_d, hd, hw, assoc, m, ← assoc, ← assoc, ← Ftr.map_comp]
    rw [assoc, assoc v, r.comm, e, assoc, ← assoc, square, assoc, toCycles_i_assoc]
  · have e : r ≫ L'.ρ x = r := by rw [← actr, L.trivial x hk, id_comp]
    rw [assoc, ← comp_f, e]

lemma iso (c : Choices ι deg F w)
    (good : SourceGood M ι deg laur) (hr : L.HasRefinements)
    (hX : IsZero (X.X (-1))) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ N) :
    IsIso (homologyMap L.compMap i) := by
  rcases hi.eq_or_lt with rfl | hi
  · exact L.iso_zero hX
  by_cases hne : i = 1 → ¬laur
  · apply IsZero.isIso _ (L.vanish i hi hi' hne)
    apply IsZero.of_iso _ ((Cover M ι deg F).mapHomologyIso Ftr i)
    exact Ftr.map_isZero (good.high F h i hi hne)
  · push Not at hne
    obtain ⟨rfl, hl⟩ := hne
    exact L.iso_one c good hr hl hi'

end LiftAt

theorem compare
    [CompactSpace D] [CompactSpace G] [T2Space M]
    (lift : HasLifts M ι deg w Ftr laur N eval)
    (good : SourceGood M ι deg laur)
    (surj : Function.Surjective deg)
    (range : ∀ d, d ∈ w.range ↔ ∃ n : ℤ, deg d = ZHat.gen ^ n)
    (neg : ∀ i, i < 0 → IsZero (X.X i))
    (i : ℤ) (hi : i ≤ N) : IsIso (homologyMap eval i) := by
  obtain ⟨F, h, L, hr⟩ := lift
  let : Fintype (J ι deg F) := Fintype.ofFinite _
  obtain ⟨c⟩ := choices ι deg F w surj range
  have hz (j : ℤ) (hj : j < 0) :
      IsZero (((wire Ftr).obj (Cover M ι deg F)).X j) :=
    Ftr.map_isZero (cover_neg _ _ _ _ hj)
  have hy (j) (hj : j < 0) := (L.product _).zero (neg j hj)
  have := (CochainComplex.isStrictlyGE_iff ..).mpr hz
  have := (CochainComplex.isStrictlyGE_iff ..).mpr hy
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  refine Datum.descend (c.source M Ftr) (L.target c)
    (c.source_good M Ftr good h) (L.target_good c)
    L.compMap (fun j ↦ L.equivariant (c.rep j)) (L.equivariant c.φ)
    eval L.restrict N ?_ i hi
  intro j hj
  rcases lt_or_ge j 0 with hj'|hj'
  · exact (quasiIsoAt_iff_exactAt _ _ (.of_isZero (hz _ hj'))).mpr (.of_isZero (hy _ hj'))
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    exact L.iso c good hr (neg (-1) (by decide)) j hj' hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
