module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Detection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction

/-!
# Local conditions and Kolyvagin descent

The local condition is Kummer. We show that if Kummer is unramified at an
admissible prime, a Kummer class detected at Frobenius squared generates
the whole local condition. With reciprocity in a packaged form
(`Reciprocity`) and two levels of auxiliary cocycles (`Steps`),
this gives the desired bound on the Tate-Shafarevich groups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common CRep
abbrev pl (ℓ : Nat.Primes) := Place.finite (ratPlace ℓ)

abbrev VL (E : EC ℚ) (p : Nat.Primes) (v : Place ℚ) := (V E p).res v.loc

/-- Kummer subgroup. -/
def Kummer (E : EC ℚ) (p : Nat.Primes) (v : Place ℚ) : AddSubgroup (VL E p v).H1 :=
  (E.kummerModLoc p v.prolong).range

variable {E : EC ℚ} {p ℓ : Nat.Primes} {v : Place ℚ}

/-- Localization (take the class of the localized cocycle). -/
def loc (v : Place ℚ) : (V E p).Z1 →ₗ[ℤ] (VL E p v).H1 :=
  H1.mk.comp ((V E p).restZ1 v.loc)

lemma loc_eq (v : Place ℚ) (c : (V E p).Z1) :
    loc v c = (V E p).restH1 v.loc (H1.mk c) := rfl

private lemma at_elt (hp : 2 < p.val) (z : (VL E p v).Z1)
    (g : GalAbs v.Completion) (hz : z (g ^ 2) = 0) :
    ∃ z' : (VL E p v).Z1, H1.mk z' = H1.mk z ∧ z' g = 0 := by
  rw [sq, z.mul, add_comm, ← eq_neg_iff_add_eq_zero] at hz
  let x := -(2 : ZMod p)⁻¹ • z g
  refine ⟨z - (VL E p v).coboundary x, by simp, ?_⟩
  rw [Z1.sub_apply, coboundary_apply]
  unfold x
  rw [ZMod.map_smul, hz, smul_neg, neg_smul, neg_neg, sub_neg_eq_add, ← two_smul (ZMod p),
    smul_inv_smul₀ (odd_two hp), sub_self]

lemma loc_arch (hp : 2 < p.val) (w : IPlace ℚ) (z : (V E p).Z1) :
    loc (.infinite w) z = 0 := by
  let z₀ : (VL E p (.infinite w)).Z1 := (V E p).restZ1 w.loc z
  obtain ⟨z', h₁, h₂⟩ := at_elt hp z₀ w.localConj (by rw [w.localConj_sq, z₀.one])
  have h : z' = 0 := Z1.ext fun g ↦ by
    rw [Z1.zero_apply]
    rcases w.local_eq_or g with rfl|rfl
    · exact z'.one
    · exact h₂
  exact h₁.symm.trans (by rw [h, map_zero])

lemma local_cocycle_zero {L : Type} [NontriviallyNormedField L] [LocalFld L]
    {M : CRep ℤ (GalAbs L)} [T2Space M] (z : M.Z1)
    (hi : ∀ s ∈ localInertia L, z s = 0) (hf : z (localFrob L) = 0) : z = 0 :=
  Z1.ext fun g ↦ GalAbs.local_induction (P := (z · = 0)) g hi hf
    (by intros g h hg hh; rw [z.mul, hg, hh, map_zero, add_zero])
    (isClosed_eq z.continuous continuous_const)

/-- At admissible primes every Kummer cocycle vanishes on inertia. -/
def Meek (E : EC ℚ) (p : Nat.Primes) : Prop :=
  ∀ ℓ, Admissible p ℓ → ∀ z : (VL E p (pl ℓ)).Z1,
    H1.mk z ∈ Kummer E p (pl ℓ) →
    ∀ s ∈ localInertia (ratPlace ℓ).Completion, z s = 0

namespace Meek

lemma inertia (M : Meek E p) (h : Admissible p ℓ) {c : (V E p).Z1}
    (hc : loc (pl ℓ) c ∈ Kummer E p (pl ℓ)) {s : Γ} (hs : s ∈ (ratPlace ℓ).inertia) :
    c s = 0 := by
  obtain ⟨s, hs', rfl⟩ := hs
  exact M ℓ h ((V E p).restZ1 (ratPlace ℓ).loc c) hc s hs'

private abbrev f (ℓ : Nat.Primes) := localFrob (ratPlace ℓ).Completion

private lemma of_eval (M : Meek E p) (hp : 2 < p.val) (h : Admissible p ℓ)
    (z : (VL E p (pl ℓ)).Z1) (hz : H1.mk z ∈ Kummer E p (pl ℓ))
    (he : z (f ℓ ^ 2) = 0) : H1.mk z = 0 := by
  obtain ⟨z', h₁, h₂⟩ := at_elt hp z (f ℓ) he
  rw [← h₁] at hz ⊢
  have hz' := local_cocycle_zero (L := (ratPlace ℓ).Completion) z' (M ℓ h z' hz) h₂
  rw [hz', map_zero]

private lemma fixed (D : Gauss E) (h : Admissible p ℓ) (z : (VL E p (pl ℓ)).Z1) :
    (V E p).ρ (F ℓ) (z (f ℓ ^ 2)) = (1 : ZMod p) • z (f ℓ ^ 2) := by
  have hi : (VL E p (pl ℓ)).ρ (f ℓ ^ 2) = 1 := by
    change (V E p).ρ ((ratPlace ℓ).loc _) = 1
    rw [map_pow]
    exact h.square D
  have hz := z.conjugate (f ℓ)
    (show f ℓ * f ℓ ^ 2 = f ℓ ^ 2 * f ℓ by rw [sq, mul_assoc])
  rw [hi, Module.End.one_apply, sub_self, add_zero] at hz
  rw [one_smul]
  exact hz

/-- A detected class generates. -/
lemma generates (M : Meek E p) (D : Gauss E) (hp : 2 < p.val) (h : Admissible p ℓ)
    {z : (V E p).Z1} (hz : loc (pl ℓ) z ∈ Kummer E p (pl ℓ)) (he : z (F ℓ ^ 2) ≠ 0)
    (b : (VL E p (pl ℓ)).H1) (hb : b ∈ Kummer E p (pl ℓ)) :
    ∃ i : ℤ, i • loc (pl ℓ) z = b := by
  let z' : (VL E p (pl ℓ)).Z1 := (V E p).restZ1 (ratPlace ℓ).loc z
  have he' : z' (f ℓ ^ 2) ≠ 0 := by
    change z ((ratPlace ℓ).loc _) ≠ 0
    rw [map_pow]
    exact he
  obtain ⟨y, rfl⟩ := H1.mk_surjective b
  obtain ⟨a, ha⟩ := D.line hp (by simp) h.gauss one_ne_zero he'
    (fixed D h z') (fixed D h y)
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
  rw [Int.cast_smul_eq_zsmul] at ha
  refine ⟨i, ?_⟩
  change i • H1.mk z' = _
  rw [← sub_eq_zero, ← map_zsmul, ← map_sub]
  refine of_eval M hp h _ ?_ ?_
  · rw [map_sub, map_zsmul]
    exact sub_mem (zsmul_mem hz i) hb
  · exact sub_eq_zero.mpr ha

end Meek

/-- Image in cohomology of elliptic curve points. -/
def obs : (V E p).Z1 →ₗ[ℤ] E.galPts.H1 :=
  (E.galPts.ctorsIncl p).H1.comp H1.mk

lemma ne_of_obs {c : (V E p).Z1} (h : obs c ≠ 0) : H1.mk c ≠ 0 := by
  intro hc
  exact h ((congrArg (E.galPts.ctorsIncl p).H1 hc).trans (map_zero _))

lemma exists_obs {s : E.Sha} (hs : p.val • s = 0) :
    ∃ z : (V E p).Z1, obs z = s.val := by
  obtain ⟨b, hb⟩ := (E.kummerMod_ctors_exact p s.val).mp (congrArg Subtype.val hs)
  obtain ⟨z, rfl⟩ := H1.mk_surjective b
  exact ⟨z, hb⟩

lemma kummer_of_obs {c : (V E p).Z1} (h : E.galLocH1 v (obs c) = 0) :
    loc v c ∈ Kummer E p v := by
  let L := E.toAV.toGS.bc (algebraMap ℚ v.Completion)
  obtain ⟨x, hx⟩ := (L.kummerMod_exact p
    (h1Congr (E.resCtors p v.prolong) (loc v c))).mp h
  exact ⟨x, (h1Congr _).injective ((E.kummerModLoc_res _ _ _).trans hx)⟩

lemma kummer_of_sha {c : (V E p).Z1} (h : obs c ∈ E.sha) (v : Place ℚ) :
    loc v c ∈ Kummer E p v :=
  kummer_of_obs ((E.mem_sha_iff _).mp h v)

/-- Kummer condition away from `2` and `S` (finite primes). -/
def Away (c : (V E p).Z1) (S : Set Nat.Primes) : Prop :=
  ∀ r : Nat.Primes, r.val ≠ 2 → r ∉ S → loc (pl r) c ∈ Kummer E p (pl r)

/-- The one piece of global duality needed. -/
def Reciprocity (E : EC ℚ) (p : Nat.Primes) : Prop :=
  ∀ (z c : (V E p).Z1) (w : Place ℚ),
    (∀ v, loc v z ∈ Kummer E p v) →
    (∀ v, v ≠ w → loc v z = 0 ∨ loc v c ∈ Kummer E p v) →
    (∀ b ∈ Kummer E p w, ∃ i : ℤ, i • loc w z = b) →
    loc w c ∈ Kummer E p w

/-- Hypotheses on one curve for the descent. -/
structure Shape (E : EC ℚ) (p : Nat.Primes) where
  cm : Gauss E
  meek : Meek E p
  two : ∀ x : E.pts ℚ_[2], ∃ y, p.val • y = x

private lemma Shape.loc_two (D : Shape E p) {z : (V E p).Z1} {r : Nat.Primes}
    (hr : r.val = 2) (hz : loc (pl r) z ∈ Kummer E p (pl r)) :
    loc (pl r) z = 0 := by
  obtain rfl : r = ⟨2, Nat.prime_two⟩ := Subtype.ext hr
  obtain ⟨x, hx⟩ := hz
  exact hx.symm.trans ((E.kummerModLoc_eq_zero_iff ..).mpr (D.two x))

/-- If `z` is Selmer and detected at `ℓ` but locally trivial at other
possible exceptions, reciprocity forces `c` to be Kummer at `ℓ` too. -/
private lemma force (D : Shape E p) (R : Reciprocity E p) (hp : 2 < p.val)
    (h : Admissible p ℓ) {z c : (V E p).Z1}
    (hz : obs z ∈ E.sha) (he : z (F ℓ ^ 2) ≠ 0)
    {S : Set Nat.Primes} (hc : Away c S)
    (hs : ∀ r ∈ S, r ≠ ℓ → loc (pl r) z = 0) :
    loc (pl ℓ) c ∈ Kummer E p (pl ℓ) := by
  refine R z c (pl ℓ) (kummer_of_sha hz) ?_
    (D.meek.generates D.cm hp h (kummer_of_sha hz _) he)
  intro v hv
  cases v with
  | infinite w => exact Or.inl (loc_arch hp w z)
  | finite w =>
    let r : Nat.Primes := w
    by_cases hr : r.val = 2
    · exact Or.inl (D.loc_two hr (kummer_of_sha hz _))
    by_cases hr' : r ∈ S
    · exact Or.inl (hs r hr' (fun e ↦ hv (congrArg pl e)))
    · exact Or.inr (hc r hr hr')

variable {A B : EC ℚ}

/-- Exception at one prime (typically: nontrivial on inertia). -/
def Exception (c : (V E p).Z1) (ℓ : Nat.Primes) : Prop :=
  loc (pl ℓ) c ∉ Kummer E p (pl ℓ)

private lemma Exception.ne {c : (V E p).Z1} (hc : Exception c ℓ) :
    H1.mk c ≠ 0 := by
  intro h
  apply hc
  rw [loc_eq, h, map_zero]
  exact zero_mem _

/-- Two-step Kolyvagin descent data: start with a nontrivial Kummer class on `B`.
If detected at `ℓ`, have a class on `A` then (if detected at `q`) again on `B`,
both Kummer away from 2 and primes used so far, non-Kummer at the latest prime. -/
def Steps (A B : EC ℚ) (p : Nat.Primes) : Prop :=
  ∃ c₀ : (V B p).Z1, obs c₀ = 0 ∧ H1.mk c₀ ≠ 0 ∧
  ∀ ℓ, Admissible p ℓ → c₀ (F ℓ ^ 2) ≠ 0 →
    ∃ c₁ : (V A p).Z1, Away c₁ {ℓ} ∧ Exception c₁ ℓ ∧
    ∀ q, Admissible p q → q ≠ ℓ → c₁ (F q ^ 2) ≠ 0 →
      ∃ c₂ : (V B p).Z1, Away c₂ {q, ℓ} ∧ Exception c₂ q

theorem descent (D : Shape A p) (D' : Shape B p)
    (R : Reciprocity A p) (R' : Reciprocity B p) (hp : 2 < p.val)
    (S : Steps A B p) :
    (∀ s : A.Sha, p.val • s = 0 → s = 0) ∧
    (∀ s : B.Sha, p.val • s = 0 → s = 0) := by
  obtain ⟨c₀, ho, h₀, step⟩ := S
  constructor
  · intro s hs
    obtain ⟨z, hz⟩ := exists_obs hs
    refine Subtype.ext (hz.symm.trans ?_)
    change obs z = 0
    by_contra hn
    obtain ⟨ℓ, h, he, he₀⟩ := (detect D.cm D'.cm hp (ne_of_obs hn) h₀).exists
    obtain ⟨c₁, away, exc, -⟩ := step ℓ h he₀
    exact exc (force D R hp h (hz.symm ▸ s.property) he away
      (fun r hr hne ↦ False.elim (hne hr)))
  · intro s hs
    obtain ⟨ℓ, h, he, -⟩ := (detect D'.cm D'.cm hp h₀ h₀).exists
    obtain ⟨c₁, -, exc, step2⟩ := step ℓ h he
    -- Modify the lift so it's locally trivial at ℓ.
    obtain ⟨z₀, hz₀⟩ := exists_obs hs
    obtain ⟨i, hi⟩ := D'.meek.generates D'.cm hp h
      (kummer_of_sha (by rw [ho]; exact zero_mem _) _) he _
      (kummer_of_sha (hz₀.symm ▸ s.property) _)
    let z := z₀ - i • c₀
    have hz : obs z = s.val := by
      rw [map_sub, map_zsmul, ho, show i • (0 : B.galPts.H1) = 0 from smul_zero i, sub_zero, hz₀]
    refine Subtype.ext (hz.symm.trans ?_)
    change obs z = 0
    by_contra hn
    obtain ⟨q, ⟨hq, he', he₁⟩, hne⟩ :=
      ((detect D'.cm D.cm hp (ne_of_obs hn) exc.ne).and_eventually
        (Filter.eventually_cofinite_ne ℓ)).exists
    obtain ⟨c₂, away, exc₂⟩ := step2 q hq hne he₁
    refine exc₂ (force D' R' hp hq (hz.symm ▸ s.property) he' away ?_)
    rintro r (hr|hr) hrq
    · exact (hrq hr).elim
    · obtain rfl : r = ℓ := hr
      rw [map_sub, map_zsmul, hi, sub_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
