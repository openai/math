module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Coin

/-!
# Credibility

A Mine nugget's credential (era-level). The use of an upper bound for the
price means we can narrow the window, retaining credibility. The currency
here is the **unstamped** nugget, and we exploit the compatibility of bills
under width transition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open CategoryTheory.Langlands

open Filter LatticeModifications Epic Shipment Mirror
open scoped Ac Topology

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LengthComplete (C i)]
  {sites : I → Type} {S : Type*} {c : Capsule C sites}

def Credible (s : Mine c S) (U : UFrame I) (W : I → ℝ)
    (a : S → ℝ) (r : ℝ) (E : Nugget c W) : Prop :=
  s.Catches U W a E ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, rk (E i) ≤ (r+ε) * c.unit i

variable {s : Mine c S} {U : UFrame I} {H K : I → ℝ}
  {a : S → ℝ} {r : ℝ}

def Narrow (U : UFrame I) (E : Nugget c H) (D : Nugget c K) : Prop :=
  ∀ᶠ i in U.f, ∃ h : K i ≤ H i, D i = (up _ h).pull (E i)


lemma catches_narrow {E : Nugget c H} {D : Nugget c K}
    (h : s.Catches U H a E) (step : Narrow U E D)
    (adm : Admits U K a) :
    s.Catches U K a D := by
  obtain ⟨-,t,-,bound,ht⟩ := adm
  intro n ε he
  filter_upwards [h n ε he, step, ht] with i hi hst ht x hx
  obtain ⟨w,hw⟩ := hst
  rw [hw, ← Mor.gap_gc, Mine.bill, genTail_up ((bound _).trans ht)]
  exact hi x hx

lemma Credible.narrow {E : Nugget c H} {D : Nugget c K}
    (h : Credible s U H a r E) (step : Narrow U E D) (adm : Admits U K a) :
    Credible s U K a r D := by
  refine ⟨catches_narrow h.1 step adm, ?_⟩
  intro ε he
  filter_upwards [h.2 ε he, step] with i hi st
  obtain ⟨w,hw⟩ := st
  apply le_trans _ hi
  rw [hw]
  apply ((len _).sb_push_monic (monic_up _ w) _).symm.le.trans
  exact (len _).sb_mono (Mor.push_le_iff.mpr le_rfl)


variable {g : I → Gear} {B : ∀ i, (g i).N}

lemma credible_coin (m : Shipment g B c)
    (econ : (m.crate s.store U).Healthy) (adm : Admits U (depth g) a)
    (val : (m.crate s.store U).value a = r)
    {E : Nugget c (depth g)} :
    Credible s U (depth g) a r E ↔ (m.crate s.store U).Full a (m.coin E) := by
  constructor
  · rintro ⟨h,k⟩
    apply econ.full ((m.room_iff s).mpr adm) ((m.pays_coin s E).mpr h)
    intro ε he
    filter_upwards [k ε he] with i hi
    rw [m.cost_coin, val]
    exact (div_le_iff₀ (c.unit_pos _)).mpr hi
  · intro h
    obtain ⟨h,k⟩ := (m.full_coin_iff s econ adm E).mp h
    refine ⟨h,?_⟩
    intro ε he
    rw [val] at k
    filter_upwards [k.eventually (ge_mem_nhds (lt_add_of_pos_right r he))] with i hi
    exact (div_le_iff₀ (c.unit_pos _)).mp hi

/-- Credibility rolls to any ultralimit of epochs (station movement). -/
lemma credible_roll {E : Nugget c H}
    {J : Type} (V : UFrame J) (u : J → UFrame I)
    (roll : ∀ {P : I → Prop}, (∀ᶠ j in V.f, ∀ᶠ i in (u j).f, P i) →
      ∀ᶠ i in U.f, P i)
    (h : ∀ᶠ j in V.f, Credible s (u j) H a r E) :
    Credible s U H a r E :=
  ⟨fun n ε he => roll (h.mono fun _ k => k.1 n ε he),
   fun ε he => roll (h.mono fun _ k => k.2 ε he)⟩

lemma Credible.congr {E E' : Nugget c H} (h : Credible s U H a r E)
    (eq : ∀ᶠ i in U.f, E i = E' i) :
    Credible s U H a r E' := by
  constructor
  · intro n ε he
    filter_upwards [h.1 n ε he, eq] with i hi e
    rwa [← e]
  · intro ε he
    filter_upwards [h.2 ε he, eq] with i hi e
    rwa [← e]


/-- Fixed countable list of probes for credibility of a year nugget. -/
def Score (s : Mine c S) (H : I → ℝ) (a : S → ℝ) (r : ℝ)
    (i : I) (E : Sb (win (H i) (c.bundle i))) (n : ℕ) : Prop :=
  let ε := 1 / (((Nat.unpair n).2 : ℝ)+1)
  (∀ x ∈ s.tier i (Nat.unpair n).1, gap (s.bill H a i x) E ≤ ε * c.mass i) ∧
    rk E ≤ (r+ε) * c.unit i

lemma credible_score {E : Nugget c H} :
    Credible s U H a r E ↔ ∀ n, ∀ᶠ i in U.f, Score s H a r i (E i) n := by
  constructor
  · intro h n
    exact (h.1 _ _ (by positivity)).and (h.2 _ (by positivity))
  · intro h
    constructor
    · intro n ε he
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
      filter_upwards [h (Nat.pair n m)] with i hi x hx
      simp only [Score,Nat.unpair_pair] at hi
      exact (hi.1 x hx).trans (mul_le_mul_of_nonneg_right hm.le (c.mass_pos i).le)
    · intro ε he
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
      filter_upwards [h (Nat.pair 0 m)] with i hi
      simp only [Score,Nat.unpair_pair] at hi
      exact hi.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right hm.le _) (c.unit_pos i).le)


/-- A holder of property P chosen in preference order (finite prefix). -/
def Best {α : Sort*} (P : α → Prop) (score : α → ℕ → Prop)
    (fuel : ℕ) (x : α) : Prop :=
  ∀ m ≤ fuel, ∀ y, P y → (∀ i < m, score y i) → P x ∧ ∀ i < m, score x i

omit [GenericKit.{0}] in
lemma exists_best {α : Sort*} (P : α → Prop) (score : α → ℕ → Prop)
    (default_ : α) (fuel : ℕ) :
    ∃ x, Best P score fuel x := by
  induction fuel with
  | zero =>
    by_cases h : ∃ y, P y
    · obtain ⟨x,hx⟩ := h
      exact ⟨x, fun _ _ _ _ _ => ⟨hx, fun _ _ => by omega⟩⟩
    · exact ⟨default_,fun _ _ y py => (h ⟨y,py⟩).elim⟩
  | succ m ih =>
    by_cases h : ∃ y, P y ∧ ∀ i < m+1, score y i
    · obtain ⟨y,py,sy⟩ := h
      exact ⟨y,fun _ hn _ _ _ => ⟨py, fun i hi => sy i (hi.trans_le hn)⟩⟩
    · obtain ⟨x,hx⟩ := ih
      refine ⟨x,fun n hn y py sy => ?_⟩
      rcases hn.eq_or_lt with e|e
      · exact (h ⟨y,py,e ▸ sy⟩).elim
      · exact hx n (Nat.le_of_lt_succ e) y py sy


omit [GenericKit.{0}] in
lemma Best.chosen {α : Sort*} {P : α → Prop} {score : α → ℕ → Prop}
    {fuel : ℕ} {x} (h : Best P score fuel x) (g : ∃ y, P y) : P x :=
  (h 0 (Nat.zero_le _) _ g.choose_spec (fun i hi => by omega)).1

/-- A year-local recipe: if best through a fuel that tends to infinity,
the recipe serves in every era in which some credible solution exists. -/
lemma credible_of_best {E F : Nugget c H} {fuel : I → ℕ}
    {P : ∀ i : I, Sb (win (H i) (c.bundle i)) → Prop}
    (enough : Tendsto fuel U.f atTop)
    (best : ∀ᶠ i in U.f, Best (P i) (Score s H a r i) (fuel i) (E i))
    (cf : Credible s U H a r F) (pf : ∀ᶠ i in U.f, P i (F i)) :
    Credible s U H a r E := by
  refine credible_score.mpr (fun n => ?_)
  have ev : ∀ᶠ i in U.f, ∀ k : Fin (n+1), Score s H a r i (F i) k :=
    eventually_all.mpr fun k => credible_score.mp cf k
  filter_upwards [best, pf, enough.eventually (eventually_ge_atTop (n+1)), ev] with i bi pi hi si
  exact (bi (n+1) hi _ pi (fun k hk => si ⟨k,hk⟩)).2 n (Nat.lt_succ_self n)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
