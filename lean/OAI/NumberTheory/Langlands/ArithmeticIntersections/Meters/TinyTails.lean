module

public import OAI.NumberTheory.Langlands.UFrame.Saturation
public import OAI.NumberTheory.Langlands.UFrame.Germ
public import OAI.NumberTheory.Langlands.BT.LimitDefs

/-!
# No escape at every sample is the same as uniformly over samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Filter

variable {I : Type*} (U : UFrame I) [U.CI]
variable {Ω : I → Type*} [∀ i, Nonempty (Ω i)]

private theorem uniformize (P : ∀ i, Ω i → ℝ → Prop)
    (h : ∀ i x, Monotone (P i x))
    (k : ∀ g : U.Germ Ω, ∃ t, ∀ᶠ i in U.f, P i (g.rep i) t) :
    ∃ t, 0 ≤ t ∧ ∀ᶠ i in U.f, ∀ x, P i x t := by
  by_contra! no
  obtain ⟨x, hx⟩ := U.saturation_nat (P := fun i (n : ℕ) x => ¬P i x n) (fun n => by
    filter_upwards [no (n : ℝ) (by positivity)] with i hi
    obtain ⟨x,bad⟩ := hi
    exact ⟨x,fun m lt hm => bad (h i x (by exact_mod_cast lt.le) hm)⟩)
  obtain ⟨t,ht⟩ := k (U.cls x)
  obtain ⟨n,hn⟩ := exists_nat_ge t
  refine (show ∀ᶠ _ in U.f, False from ?_).exists.choose_spec
  filter_upwards [U.cls_eq.mp (U.cls x).cls_rep, ht, hx n] with i eq good bad
  exact bad (h i _ hn (eq ▸ good))


variable (X : ∀ i, Ω i → BT.Space)

theorem tame_uniformly (x : ∀ i ω, X i ω) :
    (∀ g : U.Germ Ω, BT.Tame U.ultra (fun i => x i (g.rep i))) ↔
    (∃ C : ℝ, ∀ᶠ i in U.f, ∀ ω, dist (x i ω) 0 ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧ ∀ᶠ i in U.f, ∀ ω, tail₂ (x i ω) 0 t < ε) := by
  constructor
  · intro h
    constructor
    · obtain ⟨C,-,hC⟩ := uniformize U (fun i ω t => dist (x i ω) 0 ≤ t)
        (fun _ _ _ _ le ht => ht.trans le) (fun g => (h g).bounded)
      exact ⟨C,hC⟩
    · intro ε hε
      exact uniformize U (fun i ω t => tail₂ (x i ω) 0 t < ε)
        (fun _ _ _ _ le ht => (tail₂_antitone _ _ le).trans_lt ht)
        (fun g => let ⟨t,_,ht⟩ := (h g).tails ε hε; ⟨t,ht⟩)
  · rintro ⟨⟨C,hC⟩,tail⟩ g
    refine ⟨⟨C,hC.mono (fun _ hi => hi _)⟩, fun ε hε => ?_⟩
    obtain ⟨t,ht,he⟩ := tail ε hε
    exact ⟨t,ht,he.mono (fun _ hi => hi _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
