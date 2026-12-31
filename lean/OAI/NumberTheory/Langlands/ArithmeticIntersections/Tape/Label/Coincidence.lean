module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Intersections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Two
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ContactPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized

/-!
# Coincidence for two bands

Illustrates the opening of the abstract: in any phase system,
translated bands give evaluations independent generically but with
a nonzero common condition after reduction (any retained p).
No reversal needed in the statement.

Also records independence of the specialization used in `spX`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Independent evaluations generically: two epimorphisms with kernels
spanning the whole (equivalently joint map epic). After reduction,
still epic individually; but they induce the same condition after
projecting to a nonzero common quotient. Namely the quotient of
the reduced tape by the sum of their kernels, of degree (positive)
as given here. -/
def Coincidence (t : Tape P L) (p : Nat.Primes) (B C : Box L) : Prop :=
  ∃ w₀ > 0, ∃ d₀ > 0, ∀ w ≥ w₀,
    (t.evG B w).Epic ∧ (t.evG C w).Epic ∧
    (t.evG B w).ker ⊔ (t.evG C w).ker = ⊤ ∧
    ∀ a b, d₀ ≤ b-a →
      let e := t.evR p B w a b
      let g := t.evR p C w a b
      e.Epic ∧ g.Epic ∧
      R.deg (e.ker ⊔ g.ker).quot =
        t.mult * (B.age * C.age * logPrime p * B.band.moment)

variable [LengthComplete R.G] {l : t.Label G} {m : PrimeMotion P G}
variable {p : Nat.Primes}
variable [T2Space G] [SecondCountableTopology G]

lemma Phase.spX_unique (h : l.Phase m) (hp : p ∈ m.retained)
    (r : Reversal R S) {v : S.Place} (reflected : r.Reflects (P.place p) v)
    (sp : Specialization v) [sp.Good]
    {w} (hw : 0 ≤ w) (a b) (f) :
    l.spX r reflected w a b f = sp.sp a b _ (l.X r w f) := by
  have := h.motion.places.spec hp
  exact Specialization.Good.agree inferInstance inferInstance a b
    ((r.visible_cut _ _).mpr (h.separation.visible_kernel h.label h.tape hw f))

open Filter

theorem coincidenceProof [HaveTapeRank] [HaveTapeRow] (h : l.Phase m)
    (hp : p ∈ m.retained) (B C : Box L) (j : ℕ+)
    (shift : C.band = B.band.shift ((j.val : ℝ) * logPrime p)) :
    Coincidence t p B C := by
  let f : Profile G := B.profile
  let g : Profile G := C.profile
  have len : B.band.hi - B.band.lo ≤ logPrime p :=
    B.band.short.trans (h.tape.lt_logPrime p).le
  have sep : B.band.hi ≤ C.band.lo := by
    rw [shift]
    change _ ≤ B.band.lo + _
    linarith [le_mul_of_one_le_left (logPrime_pos p).le
      (show (1:ℝ) ≤ j.val by exact_mod_cast j.pos)]
  have dis : f ⊓ g = 0 := by
    ext z
    rw [inf_apply]
    unfold f g
    rw [Box.profile_apply,Box.profile_apply]
    split_ifs with hb hc
    · exact ((hb.2.trans sep).not_gt hc.1).elim
    · exact min_eq_right B.pos.le
    · exact min_eq_left C.pos.le
    · exact min_self _
  have prob : IsProbabilityMeasure (m.law p) := by
    rw [m.law_eq_map p (h.motion.measurable p).aemeasurable]
    exact (Measure.isProbabilityMeasure_map_iff (h.motion.measurable p).aemeasurable).mpr inferInstance
  have price :
      let Bp := contactLaw p (m.law p)
      Bp (f ⊔ g) + Bp (f ⊓ g) - Bp f - Bp g =
        B.age * C.age * logPrime p * B.band.moment := by
    have k := bill_two (m.law p) p _ _ B.band.lt len j
      MeasurableSet.univ MeasurableSet.univ B.pos.le C.pos.le
    dsimp only at k ⊢
    rw [match_average_eq (d := univ) _ j prob (.of_forall fun _ _ _ => trivial)] at k
    simp only [bill_eq,probReal_univ,mul_one] at k
    unfold f g Box.profile Box.bar FBand.moment FBand.upper FBand.lower
    rw [shift]
    dsimp only [FBand.shift]
    linarith only [k]
  have atp : l.ValidAt p (m.h p) :=
    ⟨h.tape,h.label,h.subset hp,h.localAt hp⟩
  obtain ⟨d,d0,ev⟩ := atp.row.broad (f ⊔ g)
  obtain ⟨w0,late⟩ := eventually_atTop.mp (((ev.and
    (eventually_ge_atTop (f ⊔ g).mass)).and (eventually_ge_atTop (B.age * logPrime p))).and
      (eventually_ge_atTop (C.age * logPrime p)))
  have pos := mul_pos B.pos (logPrime_pos p)
  refine ⟨w0,pos.trans_le (late _ le_rfl).1.2,d,d0,?_⟩
  intro w hw
  obtain ⟨⟨⟨ok,mass⟩,wide⟩,wide'⟩ := late w hw
  have n := pos.le.trans wide
  have gen := h.interpolates.kernel_inf h.label h.tape mass
  rw [dis,(h.label.kernel_laws h.tape n).zero] at gen
  unfold f g at gen
  rw [h.label.kernel_profile h.tape n,h.label.kernel_profile h.tape n] at gen
  refine ⟨h.tape.evG_epic atp.mem wide,h.tape.evG_epic atp.mem wide',gen.symm,?_⟩
  intro a b dur e k
  have ep := h.tape.evR_epic atp.mem wide a b
  have ep' := h.tape.evR_epic atp.mem wide' a b
  refine ⟨ep,ep',?_⟩
  have data := (h.primal_fee hp n
    (fun x => ok x a b (by linarith) f g le_sup_left le_sup_right (.inl dur))).2
  dsimp only at data price
  have top : l.spKernel p w a b 0 = ⊤ := by
    rw [spKernel,(h.label.kernel_laws h.tape n).zero,h.motion.places.sp_top hp]
  rw [price,dis,top, rk_sb_top] at data
  unfold f g at data
  rw [atp.sp_eq_actual n le_rfl ep, atp.sp_eq_actual n le_rfl ep',
    atp.actual_profile n, atp.actual_profile n] at data
  rw [R.deg_quot]
  exact data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
