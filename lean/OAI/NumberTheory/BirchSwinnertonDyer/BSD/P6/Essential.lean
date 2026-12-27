module

public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Filter

variable {X : Type*} [CompleteLattice X] {ρ : X → ℝ}
variable {A : Type*} {l : Filter A} {F : A → X}

/-- Essential join: infimum of the eventual upper bounds, which in
the settings of interest is itself such a bound. -/
def essentialSup (l : Filter A) (F : A → X) : X :=
  sInf {x | ∀ᶠ a in l, F a ≤ x}

theorem essentialSup_le {x : X} (h : ∀ᶠ a in l, F a ≤ x) : essentialSup l F ≤ x :=
  sInf_le h


theorem eventually_le_essentialSup [CountableInterFilter l] (hρ : StrictMono ρ) :
    ∀ᶠ a in l, F a ≤ essentialSup l F := by
  let s := {x | ∀ᶠ a in l, F a ≤ x}
  let J := {q : ℚ // ∃ x ∈ s, ρ x < ↑q}
  choose x hx hx' using (fun j : J => j.2)
  let y := ⨅ j, x j
  have hy : y ∈ s :=
    (eventually_countable_forall.mpr hx).mono fun _ ha => le_iInf ha
  have hy' : y ≤ sInf s := by
    apply le_sInf
    intro z hz
    by_contra h
    have hz' : y ⊓ z ∈ s := by
      change ∀ᶠ a in l, F a ≤ y at hy
      change ∀ᶠ a in l, F a ≤ z at hz
      exact (hy.and hz).mono fun _ ha => le_inf ha.1 ha.2
    have lt : y ⊓ z < y := lt_of_le_of_ne inf_le_left (fun e => h (inf_eq_left.mp e))
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (hρ lt)
    let j : J := ⟨q, _, hz', h₁⟩
    exact not_lt_of_ge (hρ.monotone (show y ≤ x j from iInf_le x j)) ((hx' j).trans h₂)
  change ∀ᶠ a in l, F a ≤ y at hy
  exact hy.mono fun _ ha => ha.trans hy'

theorem essentialSup_le_iff [CountableInterFilter l] (hρ : StrictMono ρ) {x : X} :
    essentialSup l F ≤ x ↔ ∀ᶠ a in l, F a ≤ x :=
  ⟨fun h => (eventually_le_essentialSup hρ).mono fun _ ha => ha.trans h, essentialSup_le⟩

theorem essentialSup_mono [CountableInterFilter l] (hρ : StrictMono ρ)
    {G : A → X} (h : F ≤ᶠ[l] G) :
    essentialSup l F ≤ essentialSup l G :=
  essentialSup_le (h.trans (eventually_le_essentialSup hρ))

/-- The essential join is the join of family members already lying below it.
Moreover one can discard further null sets freely. -/
theorem essentialSup_eq [CountableInterFilter l] (hρ : StrictMono ρ)
    {p : A → Prop} (hp : ∀ᶠ a in l, p a) :
    essentialSup l F = ⨆ a, ⨆ (_ : p a), ⨆ (_ : F a ≤ essentialSup l F), F a := by
  refine le_antisymm (essentialSup_le ?_) (iSup_le fun _ => iSup_le fun _ => iSup_le fun h => h)
  filter_upwards [hp, eventually_le_essentialSup (l := l) (F := F) hρ] with a ha ha'
  exact le_iSup_of_le a <| le_iSup_of_le ha <| le_iSup_of_le ha' le_rfl

/-- A predicate closed under joins transfers to essential joins. -/
theorem essentialSup_induct [CountableInterFilter l] (hρ : StrictMono ρ)
    {P : X → Prop} (hP : ∀ s : Set X, (∀ x ∈ s, P x) → P (sSup s)) (h : ∀ᶠ a in l, P (F a)) :
    P (essentialSup l F) := by
  let s := {x | P x ∧ x ≤ essentialSup l F}
  have e : sSup s = essentialSup l F :=
    le_antisymm (sSup_le fun _ hx => hx.2)
      (essentialSup_le ((h.and (eventually_le_essentialSup hρ)).mono fun _ hx => le_sSup hx))
  rw [← e]
  exact hP _ fun _ hx => hx.1

variable {B : A → Type*}

/-- "For almost all families, for almost all parameters in that family." -/
def fiberFilter (l : Filter A) (m : ∀ a, Filter (B a)) : Filter (Σ a, B a) :=
  l.bind fun a => (m a).map (Sigma.mk a)

variable {m : ∀ a, Filter (B a)}

theorem eventually_fiberFilter {p : (Σ a, B a) → Prop} :
    (∀ᶠ x in fiberFilter l m, p x) ↔ ∀ᶠ a in l, ∀ᶠ b in m a, p ⟨a,b⟩ :=
  eventually_bind

instance [NeBot l] [∀ a, NeBot (m a)] : NeBot (fiberFilter l m) := by
  constructor
  intro h
  have v : ∀ᶠ _ in fiberFilter l m, False := by simp [h]
  obtain ⟨_, h'⟩ := (eventually_fiberFilter.mp v).exists
  obtain ⟨_, h''⟩ := h'.exists
  exact h''

instance [CountableInterFilter l] [∀ a, CountableInterFilter (m a)] :
    CountableInterFilter (fiberFilter l m) where
  countable_sInter_mem S hc h := by
    change ∀ᶠ a in l, ∀ᶠ b in m a, ∀ s ∈ S, (⟨a,b⟩ : Σ a, B a) ∈ s
    simp only [eventually_countable_ball hc]
    exact h

theorem essentialSup_fiberFilter [CountableInterFilter l] [∀ a, CountableInterFilter (m a)]
    (hρ : StrictMono ρ) {G : (Σ a, B a) → X} :
    essentialSup (fiberFilter l m) G =
      essentialSup l (fun a => essentialSup (m a) (fun b => G ⟨a,b⟩)) := by
  apply eq_of_forall_ge_iff
  intro x
  simp only [essentialSup_le_iff hρ, eventually_fiberFilter]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
