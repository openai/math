module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Upper ramification filtrations

The predicate `Herbrand.IsUpper` packages monotonicity, left-continuity
(in fact locally constant on the left), normalization at negative indices,
and eventual vanishing. Such a function is a step function, so integrals
against it are well behaved.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Set Topology

namespace BSD.Common.Herbrand

variable {G : Type*} [Group G]

/-- Basic properties expected of upper ramification filtrations in finite groups. -/
structure IsUpper (U : ℝ → Subgroup G) : Prop where
  anti : Antitone U
  nonpos {r} : r ≤ 0 → U r = U 0
  locally_left (r : ℝ) : ∃ t < r, ∀ s ∈ Ioc t r, U s = U r
  eventually_bot : ∀ᶠ r in atTop, U r = ⊥

/-- Last positive break or 0. -/
def breakBound (U : ℝ → Subgroup G) := sSup (insert (0 : ℝ) {r | U r ≠ ⊥})

namespace IsUpper

variable {U : ℝ → Subgroup G}

private lemma bdd (h : IsUpper U) : BddAbove (insert (0 : ℝ) {r | U r ≠ ⊥}) := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp h.eventually_bot
  exact bddAbove_insert.mpr ⟨r, fun x hx => le_of_not_gt fun h => hx (hr _ h.le)⟩

lemma zero_le_breakBound (h : IsUpper U) : 0 ≤ breakBound U :=
  le_csSup h.bdd (mem_insert ..)

lemma eq_bot_of_lt (h : IsUpper U) {r : ℝ} (hr : breakBound U < r) : U r = ⊥ := by
  by_contra hn
  exact hr.not_ge (le_csSup h.bdd (Or.inr hn))

lemma breakBound_le (h : IsUpper U) {r : ℝ} (hr : 0 ≤ r) :
    breakBound U ≤ r ↔ ∀ s > r, U s = ⊥ := by
  refine ⟨fun he s hs => h.eq_bot_of_lt (he.trans_lt hs), fun he => csSup_le ?_ ?_⟩
  · exact ⟨_, mem_insert ..⟩
  · rintro s (rfl|hs)
    · exact hr
    · exact le_of_not_gt fun hn => hs (he _ hn)

/-- Push the filtration forward. -/
theorem map (h : IsUpper U) {H : Type*} [Group H] (φ : G →* H) :
    IsUpper (fun r => (U r).map φ) where
  anti _ _ hrs := Subgroup.map_mono (h.anti hrs)
  nonpos hr := by rw [h.nonpos hr]
  locally_left r := by
    obtain ⟨t, ht, ht'⟩ := h.locally_left r
    exact ⟨t, ht, fun s hs => by rw [ht' s hs]⟩
  eventually_bot := by
    filter_upwards [h.eventually_bot] with r hr
    rw [hr, Subgroup.map_bot]

variable [Finite G]

/-- As a simple function. -/
def simpleFunc (h : IsUpper U) : SimpleFunc ℝ (Subgroup G) :=
  ⟨U, fun _ => OrdConnected.measurableSet ⟨fun _ ha _ hb _ hx =>
    ((h.anti hx.1).trans ha.le).antisymm (hb.ge.trans (h.anti hx.2))⟩, toFinite _⟩

lemma measurable (h : IsUpper U) {X : Type*} [MeasurableSpace X] (f : Subgroup G → X) :
    Measurable (fun r => f (U r)) :=
  (h.simpleFunc.map f).measurable

variable {E : Type*} [NormedAddCommGroup E]

lemma integrableOn_Ioc (h : IsUpper U) (f : Subgroup G → E) (a b : ℝ) :
    IntegrableOn (fun r => f (U r)) (Ioc a b) := by
  obtain ⟨C, hC⟩ := (finite_range (fun g => ‖f g‖)).bddAbove
  exact IntegrableOn.of_bound measure_Ioc_lt_top
    (h.simpleFunc.map f).stronglyMeasurable.aestronglyMeasurable C
    (.of_forall (fun r => hC ⟨U r, rfl⟩))

lemma integrableOn_Ioi (h : IsUpper U) (f : Subgroup G → E) (hf : f ⊥ = 0) (a : ℝ) :
    IntegrableOn (fun r => f (U r)) (Ioi a) := by
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a (breakBound U))]
  apply (h.integrableOn_Ioc ..).union
  apply (integrableOn_congr_fun (g := fun _ => 0) _ measurableSet_Ioi).mpr (by simp)
  intro r hr
  dsimp only
  rw [h.eq_bot_of_lt ((le_max_right ..).trans_lt hr), hf]

end IsUpper

/-- Basic properties expected of lower ramification filtrations. -/
structure IsLower (L : ℕ → Subgroup G) : Prop where
  anti : Antitone L
  eventually_bot : ∀ᶠ i in atTop, L i = ⊥

section

variable (L : ℕ → Subgroup G)

/-- Lower index as a function of upper index. -/
def psi (r : ℝ) := sInf {i | r ≤ phi L i}

/-- Endpoint sequence starting at −1, then 0, then first positive step, etc. -/
def endpoint : ℕ → ℝ
  | 0 => -1
  | i+1 => phi L i

@[simp] lemma endpoint_zero : endpoint L 0 = -1 := rfl
@[simp] lemma endpoint_succ (i : ℕ) : endpoint L (i+1) = phi L i := rfl

lemma upper_eq (r : ℝ) : upper L r = L (psi L r) := rfl

@[simp] lemma phi_zero : phi L 0 = 0 := by simp [phi]

lemma phi_succ (i : ℕ) : phi L (i+1) = phi L i +
    (Nat.card (L (i+1)) : ℝ) / Nat.card (L 0) :=
  Finset.sum_range_succ _ _

variable [Finite G]

lemma endpoint_sub (i : ℕ) :
    endpoint L (i+1) - endpoint L i = (Nat.card (L i) : ℝ) / Nat.card (L 0) := by
  cases i <;> simp [phi_succ, NeZero.ne]

lemma strictMono_endpoint : StrictMono (endpoint L) :=
  strictMono_nat_of_lt_succ fun i => by
    rw [← sub_pos, endpoint_sub]
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

lemma strictMono_phi : StrictMono (phi L) :=
  fun _ _ hij => strictMono_endpoint L (Nat.succ_lt_succ hij)

lemma exists_ge_phi (r : ℝ) : ∃ i, r ≤ phi L i := by
  obtain ⟨i, hi⟩ := exists_nat_gt (r * Nat.card (L 0))
  have h0 : (0 : ℝ) < Nat.card (L 0) := Nat.cast_pos.mpr Nat.card_pos
  refine ⟨i, le_trans ((le_div_iff₀ h0).mpr hi.le) ?_⟩
  rw [phi, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ h0.le
  simpa using Finset.sum_le_sum (s := Finset.range i) (fun j _ =>
    show (1 : ℝ) ≤ Nat.card (L (j+1)) from Nat.one_le_cast.mpr Nat.card_pos)

lemma gc : GaloisConnection (psi L) (phi L) := by
  intro r i
  constructor
  · intro h
    apply le_trans _ ((strictMono_phi L).monotone h)
    exact Nat.sInf_mem (show {j | r ≤ phi L j}.Nonempty from exists_ge_phi L r)
  · intro h
    exact Nat.sInf_le (show i ∈ {j | r ≤ phi L j} from h)

@[simp] lemma psi_phi (i : ℕ) : psi L (phi L i) = i := by
  refine ((gc L).l_u_le _).antisymm ?_
  exact (strictMono_phi L).le_iff_le.mp ((gc L).le_u_l _)

lemma psi_eq_zero {r : ℝ} : psi L r = 0 ↔ r ≤ 0 := by
  simpa using gc L r 0

lemma tendsto_psi : Tendsto (psi L) atTop atTop :=
  (gc L).monotone_l.tendsto_atTop_atTop fun i => ⟨_, (psi_phi L i).ge⟩

lemma psi_eq_succ {r : ℝ} {i : ℕ} :
    psi L r = i+1 ↔ phi L i < r ∧ r ≤ phi L (i+1) := by
  rw [← not_le, ← gc L _ _, ← gc L _ _]
  omega

lemma upper_nonpos {r : ℝ} (hr : r ≤ 0) : upper L r = L 0 := by
  rw [upper_eq, (psi_eq_zero L).mpr hr]

lemma upper_of_mem {r : ℝ} {i : ℕ} (hr : r ∈ Ioc (endpoint L i) (endpoint L (i+1))) :
    upper L r = L i := by
  cases i with
  | zero => apply upper_nonpos; simpa using hr.2
  | succ i => rw [upper_eq, (psi_eq_succ L).mpr hr]

variable {L}

theorem IsLower.isUpper (h : IsLower L) : IsUpper (upper L) where
  anti _ _ hrs := h.anti ((gc L).monotone_l hrs)
  nonpos hr := by rw [upper_nonpos L hr, upper_nonpos L le_rfl]
  locally_left r := by
    simp only [upper_eq]
    cases he : psi L r with
    | zero =>
      obtain ⟨t, ht⟩ := exists_lt r
      exact ⟨t, ht, fun _ hs => congrArg L ((psi_eq_zero L).mpr
        (hs.2.trans ((psi_eq_zero L).mp he)))⟩
    | succ i =>
      obtain ⟨ha, hb⟩ := (psi_eq_succ L).mp he
      exact ⟨_, ha, fun _ hs => congrArg L ((psi_eq_succ L).mpr ⟨hs.1, hs.2.trans hb⟩)⟩
  eventually_bot := (tendsto_psi L).eventually h.eventually_bot

end

/-- Change of variables between upper and lower numbering.
Only finitely many terms are nonzero. -/
theorem IsLower.integral [Finite G] {L : ℕ → Subgroup G} (h : IsLower L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Subgroup G → E) (hf : f ⊥ = 0) :
    ∫ r in Ioi (-1 : ℝ), f (upper L r) =
      ∑' i, ((Nat.card (L i) : ℝ) / Nat.card (L 0)) • f (L i) := by
  let s i := Ioc (endpoint L i) (endpoint L (i+1))
  have mem (r : ℝ) (i) : r ∈ s i ↔ -1 < r ∧ psi L r = i := by
    cases i with
    | zero => simp [s, psi_eq_zero]
    | succ i =>
      have hp : -1 ≤ phi L i := (strictMono_endpoint L (Nat.zero_lt_succ _)).le
      simpa [s, psi_eq_succ] using (fun hr : phi L i < r =>
        fun _ : r ≤ phi L (i+1) => hp.trans_lt hr)
  have e : Ioi (-1 : ℝ) = ⋃ i, s i := by ext; simp [mem]
  rw [e, integral_iUnion (fun _ => measurableSet_Ioc)]
  · refine tsum_congr (fun i => ?_)
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (L i))
          (fun r hr => congrArg f (upper_of_mem L hr)),
        setIntegral_const, Real.volume_real_Ioc, max_eq_left, endpoint_sub]
    exact sub_nonneg.mpr (strictMono_endpoint L (Nat.lt_succ_self i)).le
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (((mem _ _).mp hi).2.symm.trans ((mem _ _).mp hj).2)
  · rw [← e]; exact h.isUpper.integrableOn_Ioi _ hf _

theorem map_upper {H : Type*} [Group H]
    (L : ℕ → Subgroup G) (M : ℕ → Subgroup H)
    (φ : G →* H) (hinj : Function.Injective φ)
    (hm : ∀ i, (L i).map φ = M i) (r : ℝ) :
    (upper L r).map φ = upper M r := by
  have hc (i) : Nat.card (L i) = Nat.card (M i) := by
    rw [← hm]
    exact Nat.card_congr ((L i).equivMapOfInjective φ hinj).toEquiv
  have he : psi L r = psi M r := by simp_rw [psi, phi, hc]
  rw [upper_eq, upper_eq, hm, he]

end BSD.Common.Herbrand

end OAI.NumberTheory.BirchSwinnertonDyer
