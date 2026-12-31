module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.Detection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.MapLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Analysis.Real.Cardinality

/-!
# Detection of strong maps by a small relational signature
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest

open Token
open scoped Ac

open Filter Cardinal
open scoped NNReal

section Tilt

variable {R S : Arith} {b : Prop}

private abbrev Tilts (A : R.Bundle) := List (ℝ≥0 × A.Cut)

/-- Bind a list of cuts at prescribed weights. -/
private def cuts (A : R.Bundle) : (L : List ℝ≥0) → (Tilts A → Prop) → Test R (2 * L.length)
  | [], p => last (p [])
  | r :: l, p =>
    objects .g fun X => arrows .g X A.gen fun f =>
    cuts A l (fun es => p ((r, f.range) :: es))

private abbrev imageTilt (m : Map R S) {A : R.Bundle} (l : Tilts A) : Tilts (m.bundle A) :=
  l.map fun p => (p.1, m.g.sub p.2)

private theorem cuts_iff (m : Map R S) (A : R.Bundle) (L : List ℝ≥0)
    (p : Tilts A → Prop) (q : Tilts (m.bundle A) → Prop) :
    Carries m.token b (cuts A L p) (cuts _ L q) ↔
      ∀ es, es.map Prod.fst = L →
        Transfer (b ∧ Injective m.token) (p es) (q (imageTilt m es)) := by
  induction L generalizing p q with
  | nil => simp [cuts, last_iff]
  | cons r l ih =>
    rw [cuts, cuts]
    rw [← raw_token, objects_iff]
    conv_lhs => enter [X]; erw [arrows_iff]
    simp only [raw_token, ih]

    change (∀ X (t : Mor X A.gen) (es : Tilts A), _ →
      Transfer _ (p ((r, t.range) :: es)) (q ((r, (m.g.map t).range) :: imageTilt m es))) ↔ _
    simp only [← m.exactG.sub_range]
    constructor
    · rintro h (_ | ⟨⟨r', U⟩, es⟩) he
      · contradiction
      rw [List.map_cons] at he
      obtain ⟨rfl, he1⟩ := List.cons.inj he
      specialize h _ U.incl es he1
      rw [Sb.range_incl] at h
      exact h
    · intro h X t es he
      exact h ((r, t.range) :: es) (by rw [List.map_cons, he])

private def test (R : Arith) (L : List ℝ≥0) (x : ℝ) (y : EReal) :=
  bind Bundle.token fun A : R.Bundle => cuts A L (fun es => A.tiltSup es x = y)

private theorem test_iff (m : Map R S) (L : List ℝ≥0) (x : ℝ) (y : EReal) :
    Carries m.token b (test R L x y) (test S L x y) ↔
      ∀ (A : R.Bundle) (es : Tilts A), es.map Prod.fst = L →
        Transfer (b ∧ Injective m.token) (A.tiltSup es x = y)
          ((m.bundle A).tiltSup (imageTilt m es) x = y) := by
  unfold test
  rw [bind_iff m.token m.bundle Bundle.token_injective Bundle.token_injective (fun _ => rfl)]
  · simp only [cuts_iff]
  · intro hi t B he
    obtain ⟨A, rfl⟩ := (m.bundle_mem_range_iff B).mpr ⟨t, he.symm⟩
    exact ⟨A, hi he⟩

private theorem represents (L : List ℝ≥0) (x : ℝ) (y : EReal) :
    ∀ᶠ c in rough, ∀ (m : Map c.R c.S), m.token = c.f →
      ∀ (A : c.R.Bundle) (es : Tilts A), es.map Prod.fst = L →
        A.tiltSup es x = y → (m.bundle A).tiltSup (imageTilt m es) x = y := by
  apply probeAt (fun R => test R L x y)
  constructor
  · intro R S m hm
    erw [raw_token, test_iff]
    intro A es _
    exact of_iff (eq_iff_eq_cancel_right.mpr (hm A es x).symm)
  · intro c h m e
    simp only [id_eq] at h
    rw [← e, test_iff] at h
    exact fun A es he => (h A es he).go

theorem detection :
    ∀ᶠ c in rough, ∃ m : Map c.R c.S, m.Strong ∧ m.token = c.f := by
  have h : ∀ᶠ c in rough, ∀ (L : List ℝ≥0) (x : ℝ) (y : EReal),
      ∀ (m : Map c.R c.S), m.token = c.f →
        ∀ (A : c.R.Bundle) (es : Tilts A), es.map Prod.fst = L →
          A.tiltSup es x = y → (m.bundle A).tiltSup (imageTilt m es) x = y := by
    refine combine ?_ fun _ => combine mk_real.le fun _ => combine ?_ (represents _ _)
    · rw [mk_list_eq_max]
      exact max_le aleph0_lt_continuum.le ((mk_le_of_injective NNReal.coe_injective).trans mk_real.le)
    · change #(Option (Option ℝ)) ≤ _
      simp
      exact mk_real.le
  filter_upwards [eventual_map, h]
  rintro c ⟨m, e⟩ hh
  exact ⟨m, fun A es x => hh _ x _ m e A es rfl rfl, e⟩

end Tilt

structure Language where
  sym : ℕ → Type
  rel {n} : sym n → ∀ R, Test R n

variable (D : Language) {R S : Arith}

def Language.Hom (f : R.Token → S.Token) : Prop :=
  ∀ ⦃n⦄ ⦃s : D.sym n⦄ ⦃v⦄, D.rel s R v → D.rel s S (f ∘ v)

structure Language.Good : Prop where
  small (n : ℕ) : #(D.sym n) ≤ 𝔠
  ok {R S : Arith} (m : Map R S) (hm : m.Strong) {n} (s : D.sym n) :
    Carries m.token True (D.rel s R) (D.rel s S)
  detects {R S : Arith} (f : R.Token → S.Token) (h : D.Hom f) :
    ∃ m : Map R S, m.Strong ∧ m.token = f

theorem exists_language : ∃ D : Language, D.Good := by
  obtain ⟨I, V, sz, force⟩ := detection
  refine ⟨{
    sym := fun n => {i : I // (V i).n = n}
    rel := fun s R => s.property ▸ (V s.val).T R
  }, ⟨?_, ?_, ?_⟩⟩
  · exact fun _ => (mk_le_of_injective Subtype.val_injective).trans sz
  · rintro R S m hm n ⟨i, rfl⟩
    rw [← raw_token]
    exact (V i).ok m hm
  · intro R S f h
    refine force ⟨R, S, f⟩ ?_
    exact fun i v => ⟨@h _ ⟨i, rfl⟩ v, fun he => he.1.elim⟩

/-- Lifting property for any strong map injective on tokens. -/
theorem lift (m : Map R S) (hm : m.Strong) (hi : Injective m.token)
    {T : Arith} (f : Map T S) (hf : f.Strong) (h : range f.token ⊆ range m.token) :
    ∃ g : Map T R, g.Strong ∧ ∀ t, m.token (g.token t) = f.token t := by
  choose p hp using fun t => h (mem_range_self (f := f.token) t)
  obtain ⟨D, ok⟩ := exists_language
  have : D.Hom p := by
    intro n s v hv
    apply (ok.ok _ hm s _).back ⟨trivial, hi⟩
    rw [← Function.comp_assoc, show m.token ∘ p = f.token from funext hp]
    exact (ok.ok f hf s v).go hv
  obtain ⟨g, hg, e⟩ := ok.detects p this
  exact ⟨g, hg, e.symm ▸ hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest
