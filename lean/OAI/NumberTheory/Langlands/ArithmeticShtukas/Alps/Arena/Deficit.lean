module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Launch
public import OAI.NumberTheory.Langlands.Zip
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase

/-!
# Joint deficit reduced to word tests

Biproduct split. Annual auxiliary costs carried along as weights;
packet sizes need not be annually bounded.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open CategoryTheory.Langlands
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


variable {G : I → ℝ} (w : a.Wider G) (e : Bool) (spin : x.Orbit)

section
omit [AddCommGroup D]

abbrev pmCost (i) {X : (a.Barrel i).N} (f : Mor X X) :=
  (a.pmProbe e spin i).pmBreak (X := X) (w i) f

/-- Commutation of projection deficit with spectator. -/
def PMLeft : Prop :=
  ∀ i (X : (a.Barrel i).N) {Y : (a.Barrel i).N} (f : Mor Y Y),
    a.pmCost w e spin i (X ◁ₐ f) =
      (a.Barrel i).rank X * a.pmCost w e spin i f

lemma pmCost_stack (i) (J : Fidx) (X : J → (a.Barrel i).N)
    (f : ∀ j, Mor (X j) (X j)) :
    a.pmCost w e spin i (((a.pmStore a.j.L i).sum J X).pmZip ((a.pmStore a.j.L i).sum J X) f) ≤
      ∑ j, a.pmCost w e spin i (f j) :=
  (a.pmProbe e spin i).pmBreak_zip (w i) ((a.pmStore a.j.L i).sum J X) f
    ((a.pmStore a.j.L i).incl J X) ((a.pmStore G i).incl J X)
    ((a.pmStore a.j.L i).proj J X)

abbrev pmSeed (i) (g : Grade) := a.pmCost w e spin i ((a.sleeve.coat i).rotor g)

lemma pmSeed_word (d : a.Passes G) {Y : I → Tokens} {m₀ : I → Marker}
    (h : Flake a.old.st Y m₀) :
    a.Dusted m₀ (fun i => a.pmSeed w e spin i (deg (Y i))) := by
  refine (d w Y m₀ h e spin).squeeze (.of_forall fun i => ⟨gap_nonneg .., ?_⟩)
  unfold pmScreen pmCap
  erw [← (a.sleeve.coat i).rotor_range, ← (a.sleeve.coat i).rotor_range]
  exact le_rfl

abbrev pmWheel (p : Batch a.engine.N) (i : I) :=
  a.pmCost w e spin i ((a.pmStore a.j.L i).wheel (p i))

lemma pmWheel_bound (left : a.PMLeft w e spin) (p : Batch a.engine.N) (i) :
    a.pmWheel w e spin p i ≤
      ∑ j, (a.Barrel i).rank ((p i).term j).aux *
        a.pmSeed w e spin i ((p i).term j).g := by
  unfold PMLeft at left
  simp_rw [pmSeed, ← left]
  exact a.pmCost_stack w e spin i (p i).idx _ _

/-- Dustedness is stable under bounded annual total weights,
for estimates uniform in picks (without selecting a full array). -/
lemma dust_weight (m₀ : I → Marker) {J : I → Type} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → ℝ) {g : I → ℝ}
    (r : ∀ i, J i → ℝ) (r₀ : ∀ i j, 0 ≤ r i j)
    (rB : ∃ c, ∀ᶠ i in U.f, ∑ j, r i j ≤ c)
    (h : ∀ δ > (0:ℝ), ∀ᶠ i in U.f, ∀ j, a.j.factor i * f i j / a.old.st.unit m₀ i ≤ δ)
    (le : ∀ i, 0 ≤ g i ∧ g i ≤ ∑ j, r i j * f i j) :
    a.Dusted m₀ g := by
  refine tendsto_order.mpr ⟨fun ε h => .of_forall fun i =>
    lt_of_lt_of_le h (div_nonneg (mul_nonneg (a.j.pos i).le (le i).1)
      (a.old.st.unit_pos _ _).le), ?_⟩
  obtain ⟨c,hc⟩ := rB
  obtain ⟨C,hC⟩ := exists_gt (max c 0)
  intro ε hε
  have pC := (le_max_right _ _).trans_lt hC
  have pos := div_pos hε pC
  filter_upwards [h _ pos, hc] with i hi b
  refine lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le i).2 (a.j.pos i).le)
      (a.old.st.unit_pos _ _).le) ?_
  calc
    _ ≤ (∑ j, r i j) * (ε / C) := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hi j) (r₀ _ _)
    _ < C * (ε / C) :=
      mul_lt_mul_of_pos_right (b.trans_lt ((le_max_left _ _).trans_lt hC)) pos
    _ = ε := mul_div_cancel₀ _ pC.ne'

end

lemma pmWheel_dust (left : a.PMLeft w e spin) (k : Keystone a.old a.office) (d : a.Passes G)
    {p : Sheet a.engine.N D} {m₀ : I → Marker}
    (b : MarkedFee a.old.st a.old.head p) (r : Badge a.old.st p.box m₀) :
    a.Dusted m₀ (a.pmWheel w e spin p.box) := by
  refine a.dust_weight m₀ (fun i j => a.pmSeed w e spin i ((p.box i).term j).g)
    (fun i j => (a.Barrel i).rank ((p.box i).term j).aux)
    (fun _ _ => Bench.rank_nonneg ..) b.bound ?_
    (fun i => ⟨gap_nonneg .., a.pmWheel_bound w e spin left p.box i⟩)
  intro δ pos
  have q := Picks.transfer (U := U) p.box.words
    (fun i X => a.j.factor i * a.pmSeed w e spin i (deg X) / a.old.st.unit m₀ i ≤ δ)
    (fun Y h => by
      obtain ⟨R,_,_,t⟩ := (b.toParcel.dyed r k.aboard.toAdjusted
        (k.basic.heading.bright b.live).1 h).toMark.test
      have hY : Flake a.old.st Y m₀ := ⟨R,t.mono fun _ e => e.1⟩
      exact (a.pmSeed_word w e spin d hY) (ge_mem_nhds pos))
  filter_upwards [q,b.term] with i q t
  intro j
  rw [← (t j).1]
  exact q j

omit [AddCommGroup D] in
lemma dust_sum (m₀ : I → Marker) {J : Type} (s : Finset J) (g : J → I → ℝ)
    (h : ∀ j, a.Dusted m₀ (g j)) :
    a.Dusted m₀ (fun i => ∑ j ∈ s, g j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dusted]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

namespace Regatta

variable {a} (z : a.Regatta)

lemma deficit_bound (i) :
    z.deficit w e spin i ≤
      ∑ j, a.pmWheel w e spin (z.short.crate (z.c.men j)) i :=
  a.pmCost_stack w e spin i z.c.crewIndex _ (fun j => (a.pmStore a.j.L i).wheel (z.load i j))

lemma widens (left : ∀ e spin, a.PMLeft w e spin) (k : Keystone a.old a.office)
    (d : a.Passes G) (h : z.Alert) : z.Widens w := by
  intro e spin
  have f := a.dust_sum z.mark Finset.univ
    (fun j => a.pmWheel w e spin (z.short.crate (z.c.men j)))
    (fun j => a.pmWheel_dust w e spin (left e spin) k d (z.men h j).marked (z.men h j).badge)
  exact f.squeeze (.of_forall fun i => ⟨gap_nonneg .., z.deficit_bound w e spin i⟩)

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
