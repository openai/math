module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Contact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawMixed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Mixed inequality from local contacts

Final calculation in `transfer:mixed`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (h : Nat.Primes → Measure G)

/-- Height corrected by local contacts on a finite set. -/
def addContacts (t : Finset Nat.Primes) (H : Profile G → ℝ≥0∞) (f : Profile G) : ℝ≥0∞ :=
  H f + ∑ p ∈ t, ENNReal.ofReal (contactLaw p (h p) f)

variable [SecondCountableTopology G] [∀ p, IsFiniteMeasure (h p)]
  (S : Set Nat.Primes) {H : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}

open Classical in
lemma eventually_addContacts (hH : HasAffineHeight H E) (f : Profile G) :
    ∀ᶠ t : Finset Nat.Primes in atTop, ∀ w > f.mass,
      (addContacts h (t.filter (· ∈ Sᶜ)) (H w) f : EReal) =
        rawDefect E S h f.signal + (w * f.moment : ℝ) := by
  have hf := finite_support_contactLaw h f
  filter_upwards [eventually_ge_atTop hf.toFinset] with t ht w hw
  have eq : (∑' p, Sᶜ.indicator (fun p => contactLaw p (h p) f) p) =
      ∑ p ∈ t.filter (· ∈ Sᶜ), contactLaw p (h p) f := by
    rw [tsum_eq_sum (s := t)]
    · simp only [Finset.sum_filter, Set.indicator_apply]
    · intro p hp
      have hz : contactLaw p (h p) f = 0 := by
        by_contra hn
        exact hp <| ht (hf.mem_toFinset.mpr hn)
      rw [Set.indicator_apply, hz, ite_self]
  rw [addContacts, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => contactLaw_nonneg ..),
    hH f w hw, energyHeight, rawDefect, rawForward_signal, eq, add_comm _ (E _),
    EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg (sub_nonneg.mpr hw.le) f.moment_nonneg),
    max_eq_left (Finset.sum_nonneg fun _ _ => contactLaw_nonneg ..), sub_eq_add_neg (G := EReal),
    add_assoc, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
  congr 2
  ring

variable {h S}

lemma HasMixed.of_contacts
    (ha : ∀ {f g}, IsSignal f → 0 ≤ f → IsSignal g → 0 ≤ g →
        f =ᵐ[kappa G] g → E f = E g)
    (hH : HasAffineHeight H E)
    (hs : ∀ (f g : Profile G) (t : Finset Nat.Primes), ↑t ⊆ Sᶜ →
      ∃ w > (f ⊔ g).mass,
        addContacts h t (H w) (f ⊔ g) + addContacts h t (H w) (f ⊓ g) ≤
          addContacts h t (H w) f + addContacts h t (H w) g) :
    HasMixed (kappa G) E (rawCross S h) := by
  classical
  apply HasMixed.of_submodular ha
  intro x y
  let f := x.profile
  let g := y.profile
  have ev := eventually_addContacts h S hH
  obtain ⟨t, hf, hg, hsup, hinf⟩ :=
    ((ev f).and <| (ev g).and <| (ev (f ⊔ g)).and (ev (f ⊓ g))).exists
  obtain ⟨w, hw, hm⟩ := hs f g (t.filter (· ∈ Sᶜ)) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have bound {z : Profile G} (hz : z ≤ f ⊔ g) : w > z.mass :=
    lt_of_le_of_lt (Profile.mass_le_mass hz) hw
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    hsup w hw, hinf w (bound inf_le_sup), hf w (bound le_sup_left), hg w (bound le_sup_right),
    add_add_add_comm, add_add_add_comm (rawDefect E S h f.signal), ← EReal.coe_add,
    ← EReal.coe_add, ← mul_add, ← mul_add, Profile.moment_sup_add_moment_inf,
    (EReal.addLECancellable_coe _).add_le_add_iff_right] at hm
  simpa only [Profile.signal_sup, Profile.signal_inf, f, g, Profile.signal_profile] using hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
