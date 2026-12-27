module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Notation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Local conditions and notation
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set

variable (E : AV ℚ) (p q : Nat.Primes)

theorem extends_iff :
    (E.spec.over ℚ_[q]).Extends (integers ℚ_[q]) ↔ E.GoodAt (ratPlace q) :=
  let v := ratPlace q
  extends_spec E v ⟨v.Completion, v.p, v.dense, v.norm_le_one_iff⟩

theorem eligible_iff :
    q ∈ eligible E.spec p ↔ E.GoodAt (ratPlace q) ∧ p.val ∣ q.val - 1 :=
  and_congr_left' (extends_iff E q)

theorem fixes_iff (hq : q ≠ p) :
    FixesMu p (ratPlace q).arithFrob ↔ p.val ∣ q.val - 1 := by
  have h : ¬ (ratPlace q).p.val ∣ p.val :=
    fun h => hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp h))
  change cycMod ℚ p.val _ = 1 ↔ _
  rw [Units.ext_iff, cycMod_arithFrob _ h, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub q.prop.one_lt.le, Nat.cast_one, sub_eq_zero]
  rfl

theorem eventually_eligible :
    ∀ᶠ q in cofinite, q ∈ eligible E.spec p ↔ FixesMu p (ratPlace q).arithFrob := by
  filter_upwards [show ∀ᶠ q in cofinite, E.GoodAt (ratPlace q) from E.eventually_goodAt,
    eventually_cofinite_ne p] with q hg h
  rw [eligible_iff, fixes_iff p q h, and_iff_right hg]

theorem fixes_of_eligible (h : q ∈ eligible E.spec p) :
    FixesMu p (ratPlace q).arithFrob := by
  have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt q.prop.one_lt) h.2
  rw [fixes_iff]
  · exact h.2
  · rintro rfl; have := q.prop.pos; omega

theorem spanning_iff :
    Spanning E.spec p q ↔ Surjective (E.localizeShort p.val q) := by
  constructor
  · rintro h x
    induction x using Modn.induction_on with
    | _ x =>
      obtain ⟨y,z,hz⟩ := h x
      refine ⟨Modn.mk p.val y, Eq.symm ((Modn.mk_eq_mk ..).mpr ⟨z,?_⟩)⟩
      exact (eq_sub_iff_add_eq').mpr hz.symm
  · intro h x
    obtain ⟨u,hu⟩ := h (Modn.mk p.val x)
    obtain ⟨y,rfl⟩ := Modn.mk_surjective _ u
    change Modn.mk _ (includePts E.spec _ y) = _ at hu
    obtain ⟨z,hz⟩ := (Modn.mk_eq_mk ..).mp hu.symm
    exact ⟨y,z,(eq_sub_iff_add_eq'.mp hz).symm⟩

theorem relation_iff (x) :
    Relation E.spec p q x ↔ Modn.mk p.val x ∈ LinearMap.ker (E.localizeShort p.val q) :=
  (Modn.mk_eq_zero ..).symm

theorem rel_iff (f x) :
    Rel E.spec p f x ↔ Modn.mk p.val x ∈ E.relators p.val f :=
  (E.mk_mem_relators ..).symm

theorem linear_iff (f) :
    q ∈ linear E.spec p f ↔ q ∈ eligible E.spec p ∧
      ∃ τ, ArithFrob q τ ∧ E.ρₙ p.val τ = E.ρₙ p.val f := by
  refine and_congr_right' (exists_congr fun _ => and_congr_right' ?_)
  rw [DFunLike.ext_iff]
  exact forall_congr' fun _ => by rw [Subtype.ext_iff]; rfl

theorem fixedCount_eq (f) :
    fixedCount E.spec p f = Nat.card (E.invSpace p.val (E.ρₙ p.val f)) := by
  let h (x : E.Short p.val) :
      E.spec.act f x.val = x.val ↔ x ∈ E.invSpace p.val (E.ρₙ p.val f) :=
    by change _ ↔ E.ρₙ p.val f x - x = 0; rw [sub_eq_zero, Subtype.ext_iff]; rfl
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
