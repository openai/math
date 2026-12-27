module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.UniformForms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawArithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine

/-!
# Passing the contact tests to Frobenius
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set


variable {p : Nat.Primes}

theorem even_conductor {q : Nat.Primes} (hp : Odd p.val) (h : p.val ∣ q.val-1) :
    2*p.val ∣ q.val-1 := by
  have lt := Nat.le_of_dvd (Nat.sub_pos_of_lt q.property.one_lt) h
  have ple := p.property.two_le
  have odd := q.property.odd_of_ne_two (by omega)
  exact hp.coprime_two_left.mul_dvd_of_dvd_of_dvd (by rcases odd with ⟨k,hk⟩; omega) h

variable {A : AV ℚ} {P : Biext A.toGS A.toGS}

theorem double_dvd (hp : Odd p.val) {q} (hq : q ∈ eligible A.spec p) :
    2*p.val ∣ q.val-1 :=
  even_conductor hp hq.2

theorem oriented (hp : Odd p.val) (q) (hq : q ∈ eligible A.spec p) :
    ∃! χ : Character q p.val, χ.Oriented := by
  obtain ⟨χ,hχ⟩ := Character.exists_oriented (double_dvd hp hq)
  exact ⟨χ,hχ,fun _ h => Character.Oriented.unique h hχ⟩

theorem rel_prime {q} (hq : q ∈ eligible A.spec p) (x) :
    Relation A.spec p q x ↔ Modn.mk p.val x ∈ A.relators p.val (ratPlace q).arithFrob := by
  obtain ⟨hg,h⟩ := (eligible_iff ..).mp hq
  rw [relation_iff, A.relators_arithFrob _ _ hg (residue_ne_of_dvd q h)]

theorem spanning_prime {q} (hq : q ∈ eligible A.spec p) :
    Spanning A.spec p q ↔ A.TestOnto p.val (ratPlace q).arithFrob := by
  obtain ⟨hg,h⟩ := (eligible_iff ..).mp hq
  rw [spanning_iff, A.testOnto_arithFrob _ _ hg (residue_ne_of_dvd q h)]

structure Rules (t : A.LiftProfile P p.val) : Prop where
  odd : Odd p.val
  contact : ∀ q, ∀ hq : q ∈ eligible A.spec p,
    ∀ (χ : Character q p.val) c, IsContact A.spec p P.spec χ c ↔
    ∀ x y, Relation A.spec p q x → Relation A.spec p q y →
      c x y = (χ.ratio (power q p.val (double_dvd odd hq))).val *
        t.c (ratPlace q).arithFrob (Modn.mk p.val x) (Modn.mk p.val y)
  minimal : ∀ q ∈ eligible A.spec p, Minimal A.spec p q ↔ t.Wins (ratPlace q).arithFrob

namespace Rules

variable {t : A.LiftProfile P p.val} (h : Rules t)

include h

theorem isContact (q) (hq : q ∈ eligible A.spec p) (χ : Character q p.val)
    (b : Form A.spec p (Relation A.spec p q)) :
    IsContact A.spec p P.spec χ b.value ↔ Forms.pad (rel_prime hq)
      ((χ.ratio (power q p.val (double_dvd h.odd hq))).val • profile t _ (ratPlace q).arithFrob)
        = b :=
  (h.contact q hq χ _).trans (pad_profile_iff t _ _ rfl b _).symm

theorem unique (q) (hq : q ∈ eligible A.spec p) (χ : Character q p.val) :
    ∃! b : Form A.spec p (Relation A.spec p q), IsContact A.spec p P.spec χ b.value :=
  ⟨_, (h.isContact q hq χ _).mpr rfl, fun _ hb => ((h.isContact q hq χ _).mp hb).symm⟩

theorem test (q) (hq : q ∈ eligible A.spec p) (χ : Character q p.val)
    (b : Form A.spec p (Relation A.spec p q)) (hb : IsContact A.spec p P.spec χ b.value) :
    Minimal A.spec p q ↔ Spanning A.spec p q ∧ b.Nonsingular := by
  obtain rfl := (h.isContact q hq χ b).mp hb
  rw [h.minimal q hq, spanning_prime hq, nonsingular_profile _ _ _ rfl _ (Units.ne_zero _)]
  rfl

private theorem event (n : ℕ) (σ : GalAbs ℚ)
    (b : Form A.spec p (Rel A.spec p σ))
    {q} (hp : q ∈ parts A.spec p σ) (hn : n < q.val)
    (hm : mark p n (ratPlace q).arithFrob ≠ 0) :
    (∀ χ : Character q p.val, χ.Oriented → IsContact A.spec p P.spec χ b.value) ↔
      Forms.pad (rel_iff A p σ)
        ((mark p n (ratPlace q).arithFrob)⁻¹ • profile t _ (ratPlace q).arithFrob) = b := by
  obtain ⟨hq,hs⟩ := (parts_fits σ).mp hp
  rw [pad_profile_iff _ _ _ (relators_parts hs)]
  have e' (χ : Character q p.val) (hor : χ.Oriented) :
      IsContact A.spec p P.spec χ b.value ↔ ∀ x y, Rel A.spec p σ x → Rel A.spec p σ y →
        b.value x y = (mark p n (ratPlace q).arithFrob)⁻¹ *
          t.c (ratPlace q).arithFrob (Modn.mk p.val x) (Modn.mk p.val y) := by
    rw [h.contact q hq, relation_parts hp, eq_inv_of_mul_eq_one_left
      (mark_prime p n q (double_dvd h.odd hq) χ hor hn hm)]
  obtain ⟨χ,hχ,_⟩ := oriented h.odd q hq
  exact ⟨fun h => (e' χ hχ).mp (h χ hχ), fun h χ hor => (e' χ hor).mpr h⟩

open MeasureTheory

theorem uniform (ht : Flat t) (σ : GalAbs ℚ) (hσ : FixesMu p σ) :
    (∀ q ∈ parts A.spec p σ, Relation A.spec p q = Rel A.spec p σ) ∧
    0 < Nat.card (Form A.spec p (Rel A.spec p σ)) ∧
    ∀ b : Form A.spec p (Rel A.spec p σ), HasConditionalDensity (parts A.spec p σ)
      {q | ∀ χ : Character q p.val, χ.Oriented → IsContact A.spec p P.spec χ b.value}
      (1 / (Nat.card (Form A.spec p (Rel A.spec p σ)) : ℝ)) := by
  rw [Forms.card (rel_iff A p σ)]
  refine ⟨fun _ => relation_parts, Nat.card_pos, fun b => ?_⟩
  obtain ⟨b,rfl⟩ := Forms.pad_surjective (rel_iff A p σ) b
  let K := A.relators p.val σ
  apply usingHaar
  intro _ _ μ _ _
  refine Represents.approx μ (represents_parts A p σ hσ) _ (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ Nat.card (symmetricForms p K) from Nat.card_pos)) (by positivity)) ?_
  intro ε hε
  obtain ⟨n,hn⟩ := small_tail p μ ε hε
  let o (f) := (mark p n f)⁻¹
  let U := byParts A p σ ∩ {f | mark p n f ≠ 0}
  let T := {f | o f • profile t K f = b}
  have lo : IsLocallyConstant o := (lc_mark p n).comp (·⁻¹)
  have uc : IsClopen U := (clopen_parts A p σ).inter (clopen_of_lc (lc_mark p n) (· ≠ 0))
  have tc : IsClopen T := clopen_of_lc (lo.prodMk (lc_profile t K)) (fun x => x.1 • x.2 = b)
  have ui : Invariant U := by
    intro g f
    simp only [U, mem_inter_iff, parts_conj, _root_.Set.mem_ofPred]
    exact and_congr_right fun hf => by simp [mark_conj p n f hf.1 g]
  refine ⟨U, T, inter_subset_left, uc, ui, ?_, uc.inter tc, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (measureReal_mono ?_) hn
    rintro f ⟨h₁,h₂⟩
    exact ⟨h₁.1, not_not.mp fun e => h₂ ⟨h₁,e⟩⟩
  · intro g f
    change _ ∈ U ∧ _ ∈ T ↔ _ ∈ U ∧ _ ∈ T
    rw [ui g f]
    refine and_congr_right fun hf => ?_
    simp only [T, o, _root_.Set.mem_ofPred, mark_conj p n f hf.1.1 g, profile_conj]
    rw [mul_inv_rev, mul_smul, inv_smul_smul₀ (Units.ne_zero _)]
  · refine ht.point K μ U uc (fun _ hf => hf.1.1) (fun _ hf => relators_parts hf.1)
      ?_ o lo (fun _ hf => inv_ne_zero hf.2)
      (fun a ha f _ => congrArg (·⁻¹) (mark_stable p n ha f)) b
    intro a ha f
    simp only [U, mem_inter_iff, _root_.Set.mem_ofPred, mark_stable p n ha f]
    rw [parts_congr A p σ (ha.agrees f) (ha.split_iff f)]
  · have hgt : ∀ᶠ q : Nat.Primes in cofinite, n < q.val :=
      Subtype.val_injective.tendsto_cofinite.eventually (p := fun x => n < x) (by
        rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop n)
    filter_upwards [hgt] with q hq hp hu
    rw [_root_.Set.mem_ofPred, h.event n σ _ hp hq hu.2,
      (Forms.pad_injective (rel_iff A p σ)).eq_iff]

theorem density [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {S : Set (GalAbs ℚ)} {s : Set Nat.Primes} (hs : s ⊆ eligible A.spec p) (hr : Represents S s)
    {r : ℝ} (e : μ.real (S ∩ {f | t.Wins f}) = μ.real S * r) :
    HasConditionalDensity s {q | Minimal A.spec p q} r :=
  Represents.transfer μ hr ((clopen_iff_lc _).mpr t.lc_wins) t.wins_conj
    (Eventually.of_forall fun q hq => h.minimal q (hs hq)) e

end Rules

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
