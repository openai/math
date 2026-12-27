module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.DiscSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Enlarge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Euler product under enlargement

For a map injective on H⁰ and H³ with finite cohomology, the
Euler sum of log-cardinalities (degrees zero to two) satisfies

  e(source) − e(target) = −d(fiber),

with d the shifted Euler sum (degrees one to three). Apply this
to compact cochains, enlargement, and the outer-place local
comparison maps. For the latter the source has Euler sum zero.

Excision thus implies equality of compact Euler sums. Finally
transfer this and single-prime excision to more general coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex Function CRep

namespace Log

def size (A : Type*) : ℝ := Real.log (Nat.card A)

lemma via_card {A B : Type*} (h : Nat.card A = Nat.card B) :
    size A = size B := by rw [size,size,h]

lemma nonzero (A : Type*) [Finite A] [Nonempty A] : (Nat.card A : ℝ) ≠ 0 := by
  exact_mod_cast Nat.card_pos.ne'

variable {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C)

def rank := size f.hom.range

lemma card (e : Function.Exact f g) :
    Nat.card B = Nat.card f.hom.range * Nat.card g.hom.range := by
  have h : g.hom.ker = f.hom.range := SetLike.ext fun _ => e _
  rw [← h, ← Nat.card_congr g.hom.quotKerEquivRange.toEquiv]
  exact g.hom.ker.card_eq_card_quotient_mul_card

lemma finite_range [Finite A] : Finite f.hom.range :=
  Finite.of_surjective _ f.hom.surjective_rangeRestrict

variable {f g}

lemma finite [Finite A] [Finite C] (e : Function.Exact f g) : Finite B := by
  have := finite_range f
  apply Nat.finite_of_card_ne_zero
  rw [card f g e]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

lemma split [Finite B] (e : Function.Exact f g) : size B = rank f + rank g := by
  have := finite_range g
  rw [size, card f g e, Nat.cast_mul, Real.log_mul (nonzero _) (nonzero _)]
  rfl

lemma size_zero (A : ModuleCat.{0} ℤ) (h : Subsingleton A) : size A = 0 := by
  rw [size, Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩, Nat.cast_one, Real.log_one]

lemma boundary (e : Function.Exact f g) (h : Function.Injective g) : rank f = 0 := by
  have hs : Subsingleton f.hom.range := by
    constructor
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    exact Subtype.ext (h (((e x).mpr hx).trans ((e y).mpr hy).symm))
  rw [rank, size, Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩, Nat.cast_one, Real.log_one]

abbrev Cx := CochainComplex (ModuleCat.{0} ℤ) ℤ

abbrev l (X : Cx) (j : ℤ) := size (X.homology j)

def e (X : Cx) := l X 0 - l X 1 + l X 2

def d (X : Cx) := l X 1 - l X 2 + l X 3

abbrev Fin (X : Cx) := ∀ j, Finite (X.homology j)

open Octahedron

variable {X Y : Cx} (u : X ⟶ Y)

lemma fin_fib (hx : Fin X) (hy : Fin Y) : Fin (mappingFiber u) := by
  intro j
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨_, (sub_add_cancel j 1).symm⟩
  exact finite (exact₁ u i)

lemma row (hx : Fin X) (hy : Fin Y) (j : ℤ) :
    l (mappingFiber u) (j+1) =
      l Y j - l X j + rank (π u j) + rank (π u (j+1)) := by
  have := fin_fib u hx hy
  rw [l,l,l, split (exact₁ u j), split (exact₃ u j), split (exact₂ u j)]
  abel

lemma relation (hx : Fin X) (hy : Fin Y)
    (h0 : Function.Injective (homologyMap u 0)) (h3 : Function.Injective (homologyMap u 3)) :
    d (mappingFiber u) = e Y - e X := by
  have h := row u hx hy 0
  have h' := row u hx hy 1
  have h'' := row u hx hy 2
  rw [show (0:ℤ)+1 = 1 from rfl, boundary (exact₂ u _) h0] at h
  rw [show (1:ℤ)+1 = 2 from rfl] at h'
  rw [show (2:ℤ)+1 = 3 from rfl, boundary (exact₂ u _) h3] at h''
  rw [d,h,h',h'',e,e]
  abel

abbrev c (X : Cx) (j : ℤ) := Nat.card (X.homology j)

lemma cross (hx : Fin X) (hy : Fin Y) (h : d X = d Y) :
    c X 1 * c X 3 * c Y 2 = c Y 1 * c Y 3 * c X 2 := by
  have hd : l X 1 + l X 3 + l Y 2 = l Y 1 + l Y 3 + l X 2 := by
    calc
      _ = d X + l Y 2 + l X 2 := by unfold d; abel
      _ = _ := by rw [h,d]; abel
  have exp (Z : Cx) (hz : Fin Z) (j) : Real.exp (l Z j) = c Z j :=
    Real.exp_log (by exact_mod_cast Nat.card_pos)
  have h' := congrArg Real.exp hd
  simp only [Real.exp_add, exp X hx, exp Y hy] at h'
  exact_mod_cast h'

variable {I : Type} [Fintype I] (Z : I → Cx)

lemma log_prod (hz : ∀ i, Fin (Z i)) (j : ℤ) :
    Real.log (↑(∏ i, c (Z i) j) : ℝ) = ∑ i, l (Z i) j := by
  rw [Nat.cast_prod]
  exact Real.log_prod (fun i _ => nonzero _)

lemma d_prod (hz : ∀ i, Fin (Z i))
    (h : ∀ j, c X j = ∏ i, c (Z i) j) : d X = ∑ i, d (Z i) := by
  have hl (j) : l X j = ∑ i, l (Z i) j :=
    (congrArg (fun n : ℕ => Real.log n) (h j)).trans (log_prod Z hz j)
  unfold d
  rw [hl,hl,hl, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma e_prod (hy : Fin Y) (hz : ∀ i, Fin (Z i))
    (h : ∀ j, c X j = c Y j * ∏ i, c (Z i) j) : e X = e Y + ∑ i, e (Z i) := by
  have hl (j) : l X j = l Y j + ∑ i, l (Z i) j := by
    have hp : (↑(∏ i, c (Z i) j) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun _ _ => nonzero _)
    change Real.log (c X j) = _
    rw [h, Nat.cast_mul, Real.log_mul (nonzero _) hp, log_prod Z hz]
    rfl
  unfold e
  rw [hl,hl,hl, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end Log

open Log

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S T : Finset Nat.Primes}

section
variable (h : S ⊆ T) (r : Ref K) (M : CRep ℤ (GalS K S))
    [DiscreteTopology M] (hm : Admissible S M)
include hm

lemma fg : Log.Fin M.cochains := high_impl.finite_global K S M hm

lemma fl : Log.Fin (M.localCochains r) :=
  have := hm.finite
  finite_localH r M

lemma fc : Log.Fin (M.compact r) := fin_fib (M.locMap r) (fg M hm) (fl r M hm)

lemma dc : Log.d (M.compact r) = e (M.localCochains r) - e M.cochains :=
  relation (M.locMap r) (fg M hm) (fl r M hm)
    (M.injective_locH_zero r) (loc_bijective r M hm 3 (by decide)).1

variable (v : Out K S)

lemma fu : Log.Fin (M.unram r v.val).cochains :=
  have := hm.finite
  finite_H_zhat _

lemma fv : Log.Fin (M.loc r v.place).cochains :=
  have := hm.finite
  finite_place _ _ _

lemma ff : Log.Fin (mappingFiber (unr r M v)) :=
  fin_fib _ (fu r M hm v) (fv r M hm v)

lemma df : Log.d (mappingFiber (unr r M v)) = e (M.loc r v.place).cochains := by
  have := hm.finite
  let U := M.unram r v.val
  have hz : e U.cochains = 0 := by
    have h1 : l U.cochains 1 = l U.cochains 0 := via_card (card_H_zhat U)
    have h2 : l U.cochains 2 = 0 := size_zero _ (U.subsingleton_H_zhat _ (by decide))
    rw [e,h1,h2,sub_self,zero_add]
  exact (relation _ (fu r M hm v) (fv r M hm v)
      (unramH_injective r M v _) (unramH_injective r M v _)).trans
    (by rw [hz,sub_zero])

lemma equality : Log.d (M.compact r) = Log.d ((M.enlargeS h).compact r) := by
  let := Fintype.ofFinite (Added K S T)
  let N := M.enlargeS h
  have hn := enlarge_adm h M hm
  let s := ∑ w : Added K S T, e (M.loc r w.val.place).cochains
  have he : e N.cochains - e M.cochains = s := by
    rw [← relation (M.enlargeMap h) (fg M hm) (fg N hn) (M.injective_restH_zero _)
      (enlarge_bijective h M hm 3 (by decide)).1]
    exact (d_prod (fun w : Added K S T => mappingFiber (unr r M w.val))
      (fun _ => ff r M hm _) (card_excision h r M hm)).trans
        (Finset.sum_congr rfl fun _ _ => df r M hm _)
  have he' : e (N.localCochains r) = e (M.localCochains r) + s :=
    e_prod _ (fl r M hm) (fun w => fv r M hm w.val) (card_local_enlarge h r M)
  rw [dc r M hm, dc r N hn, he', ← he]
  abel

end

variable {R : Type} [CommRing R]

lemma card_ab (r : Ref K) (M : CRep R (GalS K S)) (j : ℤ) :
    Nat.card (M.Hc r j) = Nat.card (M.ab.Hc r j) :=
  (Nat.card_congr (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (M.HcAb r j).hom))).symm

public theorem card_enlarge
    (M : CRep R (GalS K S)) [DiscreteTopology M]
    (hM : Admissible S M) (r : Ref K) (h : S ⊆ T) :
    Nat.card (M.Hc r 1) * Nat.card (M.Hc r 3) * Nat.card ((M.enlargeS h).Hc r 2) =
      Nat.card ((M.enlargeS h).Hc r 1) * Nat.card ((M.enlargeS h).Hc r 3) *
        Nat.card (M.Hc r 2) := by
  rw [card_ab r M 1, card_ab r M 2, card_ab r M 3,
    card_ab r (M.enlargeS h) 1, card_ab r (M.enlargeS h) 2, card_ab r (M.enlargeS h) 3]
  exact cross (fc r M.ab hM) (fc r _ (enlarge_adm h M.ab hM)) (equality h r M.ab hM)

open SharedCat

lemma hCart_map {X Y Z W : CochainComplex (ModuleCat.{0} R) ℤ}
    {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W}
    (s : CommSq f g i j) :
    s.HCart ↔ (s.map (forgetComplex R)).HCart := by
  have : (forgetAb.{0} R).ReflectsIsomorphisms :=
    ⟨fun φ _ => (ConcreteCategory.isIso_iff_bijective φ).mpr
      (ConcreteCategory.bijective_of_isIso ((forgetAb R).map φ))⟩
  rw [CommSq.HCart, CommSq.fiberMap, ← quasiIso_map_iff_of_preservesHomology _ (forgetAb R),
    ← quasiIso_iff_comp_right _ (mappingFiber.comm (forgetAb R) j),
    mappingFiber.comm_natural, quasiIso_iff_comp_left]
  rfl

lemma disc_hCart_ab (M : CRep ℤ (GalS ℚ S)) [DiscreteTopology M]
    (hM : Admissible S M) (r : Ref ℚ) (v : FPlace ℚ) (hv : v.p ∉ S) :
    (CommSq.mk (M.discSquare r v hv (Finset.subset_insert v.p S))).HCart := by
  rw [CommSq.HCart, quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  exact disc_rat r M hM ⟨v,hv⟩ j

lemma qis {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : CRep R G) : QuasiIso M.cochainsAb := inferInstance

lemma disc_hCart_iff (M : CRep R (GalS K S)) (r : Ref K) (v : FPlace K)
    (hv : v.p ∉ S) (h : S ⊆ T) :
    (CommSq.mk (M.ab.discSquare r v hv h)).HCart ↔
      (CommSq.mk (M.discSquare r v hv h)).HCart := by
  refine Iff.trans ?_ (hCart_map _).symm
  refine CommSq.hCart_iff_of_quasiIso _ _ ?_ ?_ ?_ ?_
    (qis M) (qis (M.enlargeS h)) (qis (M.unram r v)) (qis (M.loc r (.finite v)))
  all_goals exact ⟨Nonneg.hom_ext cochains_isZero_neg (fun _ => rfl)⟩

public theorem disc_hCart (M : CRep R (GalS ℚ S)) [DiscreteTopology M]
    (hM : Admissible S M) (r : Ref ℚ) (v : FPlace ℚ) (hv : v.p ∉ S) :
    (CommSq.mk (M.discSquare r v hv (Finset.subset_insert v.p S))).HCart :=
  (disc_hCart_iff ..).mp (disc_hCart_ab M.ab hM r v hv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
