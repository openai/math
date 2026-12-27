module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Good AV models and their spectra
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian BSDSpec.Tariff
open CategoryTheory Limits AlgebraicGeometry Filter

/-! ### Point-functor versus base-change conventions -/

section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X : Points R} {Y : Points S}

open Common in
private lemma pulls (m : X.Model) (i : R →+* S) (n : (X.bc i).Model) :
    Pulls n.obj.hom (spm i) m.obj.hom := by
  let G := X.gs ⟨m⟩
  let e := Sch.modelMapIso (X := (G.bc i).space) ((X.bc i).modelEquiv n)
    ((X.modelEquiv m).bc i) (.refl _)
  exact (Pulls.pb _ _).of_iso ((Over.forget _).mapIso e) (Over.w _)

open Common in
private lemma same (m : X.Model) (n : Y.Model)
    (i : R →+* T) (j : S →+* T)
    (η : (X.bc i).Hom (Y.bc j))
    (hη : ∀ {U : Type} [CommRing U] (a : T →+* U), Function.Bijective (η.app a)) :
    SamePull m.obj.hom (spm i) n.obj.hom (spm j) := by
  let G := ((X.gs ⟨m⟩).bc i).space
  let H := ((Y.gs ⟨n⟩).bc j).space
  let f : G ⟶ H := ⟨fun a => η.app a, η.naturality⟩
  let e := Sch.modelMapIso ((X.modelEquiv m).bc i) ((Y.modelEquiv n).bc j)
    (Sch.isoOfBijective f hη)
  exact (SamePull.iff_iso (Pulls.pb ..) (Pulls.pb ..)).mpr
    ⟨(Over.forget _).mapIso e, Over.w _⟩

private lemma samples_pts (m : X.Model) (i : R →+* S) :
    Nat.card (X.pt i) = Nat.card {s // s ≫ m.obj.hom = spm i} := by
  rw [Nat.card_congr (m.equiv i)]
  exact Nat.card_congr {
    toFun s := ⟨s.left, Over.w _⟩
    invFun s := Over.homMk s.1 s.2
    left_inv _ := rfl
    right_inv _ := rfl }

end

/-! ### The good special fiber -/

variable {K : Type} [Field K] [NumberField K] [Places K]
  {A : Points K} {a : A.Model} {v : FPlace K}

abbrev avCounts (A : Points K) (v : FPlace K) (n : ℕ) : ℤ :=
  A.count v.toPrime n

open IsLocalRing in
lemma av_fiber (ha : AVModel a) (hg : A.Good v.toPrime) :
    ∃ (S : Scheme.{0}) (h : S ⟶ Spec (.of (LocalRes v.Completion))) (d : ℕ),
      Special a.obj.hom v h ∧ SmoothOfRelativeDimension d h ∧ Census h (avCounts A v) := by
  have hA : A.IsAV := ⟨_,ha⟩
  let L : FiniteLocal v.toPrime := ⟨v.Completion, v.p, v.dense, v.norm_le_one_iff⟩
  have extends' : (A.over v.Completion).Extends (LocalInt v.Completion) :=
    (extends_spec hA.av v L).mpr ((good_spec hA.av v).mp hg)
  obtain ⟨X,m,hs,hp,hav,η,hη⟩ := extends'
  obtain ⟨n,_,_,_⟩ := id hav
  have : IsIntegral n.obj.left := GeometricallyIntegral.isIntegral_of_subsingleton n.obj.hom
  obtain ⟨d, hd⟩ := exists_dimension n.obj.hom
  refine ⟨_, _, d, ⟨_, _, hs, hp, (same m a _ _ η hη).symm,
    RingEquiv.refl _, pulls m _ n⟩, hd, ?_⟩
  intro j hj
  obtain ⟨k,_,_,hc⟩ := hA.counted.extension v.toPrime L hj
  have he : Nat.card k = Nat.card (LocalRes v.Completion) ^ j := by
    rw [hc, v.card_localRes, v.q_eq]
    rfl
  refine ⟨k, inferInstance, Nat.finite_of_card_ne_zero (by rw [he]; exact pow_ne_zero _ Nat.card_pos.ne'),
    spm (algebraMap (ResidueField (integers L.F)) k), he, ?_⟩
  rw [avCounts, hA.counted.goodCount v.toPrime L X m hs hp hav η hη hj k hc, ← samples_pts n]
  rfl

abbrev avRoots (A : Points K) (v : FPlace K) : Multiset ℂ :=
  (A.euler v.toPrime).reverse.roots

private lemma q_eq : v.q = q v.toPrime := v.q_eq

open Polynomial in
lemma av_leaf (hA : A.IsAV) (hg : A.Good v.toPrime) :
    Leaf v.q A.dim (avCounts A v) (bouquet (avRoots A v)) := by
  refine Leaf.bouquet_of_formula _ v.one_lt_q ?_ (fun j hj => ?_)
  · intro x hx σ
    rw [q_eq]
    apply (hA.counted.shape.pure _ hg).2
    have fix : (A.euler v.toPrime).reverse.map σ = (A.euler v.toPrime).reverse := by
      obtain ⟨P,e⟩ := hA.counted.shape.rational v.toPrime
      ext n
      simp [e, coeff_reverse]
    rw [← fix, (IsAlgClosed.splits _).roots_map]
    exact Multiset.mem_map_of_mem _ hx
  · simpa [Points.normalized, q_eq, avCounts] using hA.counted.formula v.toPrime hj

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : ℕ → Rho (Galois K)}

theorem av_roots (ha : AVModel a) (hg : A.Good v.toPrime)
    (R : Reps a.obj.hom ℓ V) (hne : ℓ ≠ v.p) :
    Album v.q A.dim (avCounts A v) (chord V v) ∧ chord V v = bouquet (avRoots A v) := by
  obtain ⟨_, _, d, s, hd, hc⟩ := av_fiber ha hg
  have z := av_leaf (show A.IsAV from ⟨_,ha⟩) hg
  obtain ⟨_,_,_⟩ := ha
  have t := R.album hne s hc hd
  obtain ⟨rfl,e⟩ := t.leaf.unique z
  exact ⟨t,e⟩

theorem av_print (ha : AVModel a) (R : Reps a.obj.hom ℓ V) :
    ∀ᶠ v : FPlace K in cofinite,
      Printed V v A.dim (A.normalized v.toPrime 1) ∧
      (V 2).char v.arithFrob⁻¹ / v.q = Moment.term .alt A A v.toPrime := by
  have ht : Tendsto (fun v : FPlace K => v.toPrime) cofinite cofinite :=
    (standard K).index.injective.tendsto_cofinite
  have hA : A.IsAV := ⟨_,ha⟩
  filter_upwards [ht.eventually hA.counted.good, eventually_unlike ℓ] with v hg hne
  obtain ⟨t,e⟩ := av_roots ha hg R hne
  refine ⟨⟨_, t, by simp [q_eq, avCounts, Points.normalized]⟩, ?_⟩
  rw [← Rho.sum_roots, ← chord_nat, e, Nat.cast_ofNat, bouquet_two, q_eq]
  simp only [Moment.term, Moment.combine, Moment.mixed, Moment.twice, BSDSpec.Sonar.tones,
    BSDSpec.Sonar.jet, BSDSpec.Sonar.reciprocalRoots, pow_one, Multiset.map_id', avRoots]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
