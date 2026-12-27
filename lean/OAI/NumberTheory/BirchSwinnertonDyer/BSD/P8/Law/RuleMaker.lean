module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.SceneSpec

/-!
# Constructing the rules
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}

private theorem flip (h : Ground P p) : P.flip.linear = P.linear :=
  ((P.isAdjoint_id_iff _).mp h.symm).symm

private theorem contact (h : Ground P p) {q} (hq : q ∈ eligible A.spec p)
    (χ : Character q p.val) (c) :
    IsContact A.spec p P.spec χ c ↔
    ∀ x y, Relation A.spec p q x → Relation A.spec p q y →
      QModZ.ofZMod p.val (c x y) = χ.contact P x y := by
  have e (H : Hub A.spec χ.κ) C x y v :
      H.IsContact C P.spec x y v ↔ Relation A.spec p q x ∧ Relation A.spec p q y ∧
        χ.contact P x y = v := by
    rw [relation_iff, relation_iff]
    exact χ.isContact_iff P (prime_power_self p) h.tame (h.cruise hq).good ..
  constructor
  · intro hc x y hx hy
    let H := Wheel.hub A χ.κ (Wheel.basisEmb _)
    let C := Classical.choice (Completions.nonempty ℚ)
    exact ((e H C x y _).mp ((hc H C x y _).mpr
      ⟨hx,hy,QModZ.ofZMod_val _ _⟩)).2.2.symm
  · intro hc H C x y v
    rw [e]
    refine and_congr_right fun hx => and_congr_right fun hy => ?_
    rw [← hc x y hx hy, QModZ.ofZMod_val]
    exact eq_comm

theorem Ground.rules (h : Ground P p) :
    ∃ t : A.LiftProfile P p.val, Rules t := by
  obtain ⟨t,hr⟩ := AV.exists_liftProfile P (prime_power_self p) h.dual
    (flip h) h.scalar.noP h.tame
  refine ⟨t,h.odd,?_,?_⟩
  · intro q hq χ c
    rw [contact h hq]
    refine forall_congr' fun x => forall_congr' fun y =>
      forall_congr' fun hx => forall_congr' fun hy => ?_
    rw [(hr q (double_dvd h.odd hq) (h.cruise hq).good).contact χ
      ((rel_prime hq x).mp hx) ((rel_prime hq y).mp hy)]
    exact (QModZ.ofZMod_injective _).eq_iff
  · intro q hq
    let χ := power q p.val (double_dvd h.odd hq)
    exact (h.run hq χ).trans ((hr q (double_dvd h.odd hq) (h.cruise hq).good).wins χ).symm

theorem Ground.pass (h : Ground P p) {r} (y : Fin r → A.spec.rational)
    (hy : BasisModTorsion y) (m : ℤ) (hm : (m : ZMod p.val) = 1)
    (C : LiftChart A.spec r) (hc : C.Covers P.spec y m)
    (q : Nat.Primes) (hq : q ∈ eligible A.spec p) (hg : C.Good q) :
    C.Pass q p.val ↔ Minimal A.spec p q := by
  obtain ⟨C,rfl⟩ := LiftFile.spec_surjective C
  have he : m ≡ 1 [ZMOD p.val] := by rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]; exact hm
  let χ := power q p.val (double_dvd h.odd hq)
  rw [C.spec_pass, h.run hq χ]
  exact LiftFile.pass_iff P (prime_power_self p) h.dual (flip h) h.scalar.noP h.tame
    hy he ((C.spec_covers P y m).mp hc) q (double_dvd h.odd hq)
    ((C.spec_good q).mp hg) χ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
