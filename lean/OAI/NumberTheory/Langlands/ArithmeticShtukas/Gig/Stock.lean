module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Peg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Retain

/-!
# Stocking a mood

At an appointment, retain any marked ticket for purchase through
an actual record. Also calibrate the era width charge with the
actual width charge, both measured on the very same positive sticker.
Purchases and charges don't require any simulation of the journey yet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
lemma affordable {P : PIT.Station I} {b M m} (z : PIT.Mark P b M m) :
    ∀ᶠ i in P.U.f, ∃ r, TestWord P.F (P.K i) r (M i) (m i) := by
  filter_upwards [z.width.current,z.width.le,z.allowed.valid,
    z.allowed.fits,z.marked] with i sp le valid fits marked
  have nn c : 0 ≤ (M i).width c := (z.white.nonneg c).trans (le c)
  have rnn c : 0 ≤ (M i).widthR c := by unfold Tokens.widthR; exact_mod_cast nn c
  refine ⟨∑ c ∈ P.F, (M i).widthR c,
    ⟨⟨valid,fits,sp,nn,fun c => ?_⟩,marked.1,marked.2⟩⟩
  by_cases h : c ∈ P.F
  · exact Finset.single_le_sum (fun c _ => rnn c) h
  rw [Tokens.widthR,sp c h,Rat.cast_zero]
  exact Finset.sum_nonneg fun c _ => rnn c

lemma affordable' {P : PIT.Station I} {b M m} (z : PIT.OrdMark P b M m)
    (forMark : ∀ᶠ i in P.U.f, (m i).For P.F) :
    ∀ᶠ i in P.U.f, (m i).For P.F ∧ (M i).Plain ∧
      ∃ r, TestWord P.F (P.K i) r (M i) (m i) :=
  forMark.and (z.plain.and (affordable z.toMark))

variable {X : Theme I} {Y : Theme J}
variable {A : X.Patch} {B : Y.Patch} {x : X.Records}
variable {d : Deck U} {f : Face}

lemma proceed_tray (k : A.OK d x) (u : d.Valid) (b : U.Branch V) :
    ∀ᶠ j in V.f, x.tray (b.base j) = (proceed d b).tray j :=
  (b.tendsto.eventually k.tray).mono fun j e =>
    e.trans ((proceed_sync u b).tray j)

lemma retains [GrowLaw] (k : A.OK d x) (u : d.Under f) {b : U.Branch V}
    (can : Agenda.Can B.agenda (proceed d b)) :
    ∃ y, B.OK (proceed d b) y ∧ ∀ j, x.tray (b.base j) = y.tray j := by
  have t := proceed_under u b
  obtain ⟨y,g,-⟩ := GrowLaw.extend t.valid t.nonempty can ∅ (by simp) (by simp)
  exact ⟨_,retain_ok (r := b.reindex) g (proceed_tray k u.valid b),fun _ => rfl⟩

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {s : I → Schedule S.clock} {b : U.Branch V} {T : J → Terrain l y}
variable {q : Fuel} {ρ : ℝ} {g : Face}

lemma Cordial.peg [SprintKit] (c : Cordial d f s b T ρ)
    (dim : q.d = S.clock.totalDim) (pos : 0 < q.d)
    (a : A.Fueled U q s) (k : A.OK d x) (u : d.Under f)
    (i : g ⊆ f) {w M m} (μ : PIT.OrdMark (x.station U g) w M m)
    (forMark : ∀ᶠ i in U.f, (m i).For g) :
    Tendsto (fun j =>
      let r := b.base j
      Gig.peg q (x.tray r) (x.scale r) (M r) (m r) /
      ((M r).pay.unit q.gears (T j).sched Badge.chip (x.tray r).micro))
      V.f (𝓝 (ρ ^ g.slots.card)) := by
  rw [← Finset.prod_const]
  exact tendsto_peg (proceed_under u b) (c.epoch u) dim pos (c.quotients.sub i)
    a k (proceed_tray k u.valid b) M m (affordable' μ forMark)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
