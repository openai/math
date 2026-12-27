module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Audience
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Finite-coefficient derived recovery anywhere a character detects each real place
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open Filter
open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R] {J : Type 1} [LargeCategory J]
  (A : Atlas K S)

variable {χ : GalS K S →ₜ* Duplex}

/-- Adequacy hypothesis on the character. -/
def Seismic (χ : GalS K S →ₜ* Duplex) : Prop :=
  ∀ v : IPlace K, Function.Injective (χ.comp (GalS.loc S A.ref (.infinite v)))

lemma seismic_exists (h : Replay.Two S) : ∃ χ, Seismic A χ :=
  ⟨realChar K S h, realChar_arch h A.ref⟩

variable {A}

lemma high (h : Seismic A χ) (v : Place K) (M : CRep R (GalAbs v.Completion))
    [Finite M] [DiscreteTopology M] (i : ℤ) (hi : 2 < i) :
    Subsingleton ((M.table (χ.comp (GalS.loc S A.ref v))).H i) := by
  cases v with
  | finite v => exact CRep.subsingleton_H_local _ i hi
  | infinite v => exact CRep.subsingleton_H_table _ _ (h v) (by omega)

lemma high_star (h : Seismic A χ) (M : CRep R (GalS K S)) [DiscreteTopology M]
    (a : Admissible S M) (i : ℤ) (hi : 2 < i) :
    Subsingleton ((M.table χ).H i) :=
  have := a.finite
  ⟨fun _ _ => ((M.table χ).bijective_locH A.ref (CRep.admissible_table _ _ a) i hi).1
    (((M.table χ).localHEquiv A.ref i).injective (funext fun v =>
      (high h v (M.loc A.ref v) i hi).allEq ..))⟩


variable (R) in
lemma adequate (h : Seismic A χ) : Adequate R S (key A χ) where
  fin j M g i := by
    have := g.1
    have := g.2.finite
    cases j with
    | star => exact CRep.finite_H_global M g.2 i
    | place v => exact CRep.finite_H_place v.val M i
  high j M g i hi := by
    have := g.1
    have := g.2.finite
    cases j with
    | star => exact high_star h M g.2 i hi
    | place v => exact high h v.val M i hi

/-! ## Criteria -/

variable {a b : J → ℤ}

lemma tune {D : Type 1} [LargeCategory D] [Abelian D] {X Y : Bi J D}
    (h : VMatch a X Y) : InTune a X Y :=
  ⟨h.left,h.right,h.middle⟩

lemma mirror_iff {P : Plaza} {B : Wire P} {model : Bi J P.PIP} {Y : Bi J (ModCat R)} :
    Mirrors B model Y ↔ Match (through R B.W) model Y :=
  ⟨fun h => ⟨fun j i k => h.1 i k j, h.2⟩, fun h => ⟨fun i k j => h.fin j i k, h.iso⟩⟩

variable {C : P4.Context} {D : Sheet C} {I : Finset ℝ}
  (c : Conductor (A.portsF D I) (D.PWC .f)) (h : Seismic A χ)
  {z : J ⥤ Arms K S}

include c h

lemma performance_ok [FinitePast J] (approx : Replay.Approx R)
    (x : Ch (Players A z R (some S))) (band : Band a b x) :
    ∀ᶠ s : Tuner (pit A z) in atBot, ∀ᶠ t : Tuner (pit A z) in atBot,
      ∃ d : Play (Hub.diagram D A I) χ (pitch A s) (pitch A t) (sing A x),
        Recovers (through R (D.PWC .f)) a x d.model := by
  have law := c.law R z
  have : PreservesFiniteLimits (through R (D.PWC .f)) := through_lim
  have : PreservesFiniteColimits (through R (D.PWC .f)) := through_colim
  filter_upwards [
    recover (through R (D.PWC .f)) ((adequate R h).reindex z)
      ((D.measuresF.counts.through R).rigid approx _) (audience A D I law).H
      (c.compare R z law) band] with s hs
  filter_upwards [hs] with t ht
  refine ⟨performance A χ (audience A D I law) x s t, ?_⟩
  rw [performance_model]
  exact ht


theorem finite_recovery (u : Voice (winds A) z R) (approx : CloseToInt R)
    (past : HasFinitePast J) (small : u.Small) (band : u.Bounded a b) :
    FiniteRecovery (Hub.diagram D A I) χ u a := by
  have := asFinitePast past
  obtain ⟨x,rfl⟩ := represented_small A u small
  refine ⟨Loc x,⟨sounded A x⟩,deep A ?_⟩
  filter_upwards [performance_ok (a := a) (b := b) c h approx x band] with s hs
  refine deep A ?_
  filter_upwards [hs] with t ht
  obtain ⟨d,hd⟩ := ht
  obtain ⟨Z,m⟩ := hd.exists_match
  exact ⟨d,tune hd.wired,⟨Z,mirror_iff.mpr m⟩,fun Y hY => tune (hd.any_match Y (mirror_iff.mp hY))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
