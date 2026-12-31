module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Stage
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic

/-!
# Launch pressure at a fixed width

Select the hidden state and bound horizontal proximal cost. Uses
reserve on the actual plan, not on a swapped plan.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open EN Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {Y Z : Lab finiteKit} {ι : Type} [Fintype ι]

variable {E : Engine B} {P : Plan E.remote (Y.prod Z)}

/-- A slope allowance after transfer between positive combinations.
Explicit but we only need that this is uniform in word width. -/
def allowance (ε s R C χ : ℝ) :=
  let b := 2 * mixB ε C C + mixB ε 1 1 + s * √R + 1
  let d := √(b ^ 2 + 2 * (max 0 (-χ / 4) * ((1 + ε ^ 2) + ε) ^ 2))
  ε * (d / (1 + ε ^ 2)) + 1 * (d / ε)

private lemma horizontal {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    (D : DegreePair X) {ε τ} (hp : 0 < ε) (ht : 0 < τ)
    {x} (hx : x ∈ D.dom) :
    let p := (D.mix ε 1).prox τ x
    D.h p - D.h x ≤ D.mix (1+ε^2) ε p - D.mix (1+ε^2) ε x := by
  intro p
  have hu : D.mix ε 1 x ≤ D.mix ε 1 p := by
    refine ((D.mix ε 1).le_M_self ht hx).trans ?_
    rw [Concave.M_eq _ ht]
    exact sub_le_self _ (by positivity)
  rw [D.mix_apply hp zero_lt_one, D.mix_apply hp zero_lt_one] at hu
  rw [D.mix_apply (posB ε) hp, D.mix_apply (posB ε) hp]
  linear_combination ε * hu

def fee (ε : ℝ) (Γ : ι → Bool → ℝ) (σ : ℝ) :=
  ∑ i, mixB ε (Γ i false) (Γ i true) *
    (mixA ε (Γ i false) (Γ i true) / 2 + mixA ε σ σ)

namespace Ready

variable {m : State E.X Z} {ε s R C χ : ℝ} {mass : Bool → ℝ}
  {Γ : ι → Bool → ℝ} (h : Ready E P m ε s R C χ mass Γ)

variable (hp : 0 < ε) {σ : ℝ}
  (hm : ((E.free Z).mix 1 1).SlopeLe m σ)

include h hm

private lemma free {u v} (hu : 0 < u) (hv : 0 < v) :
    ((E.free Z).mix u v).SlopeLe m (u * σ + v * σ) ∧
    -((E.free Z).mix u v m) ≤ (u * σ + v * σ) * dist m 0 := by
  have res := DegreePair.reserve_zero (D := E.free Z)
  have slopes := (res.mp (h.sound.free.reserve Z)).slopeLe zero_lt_one zero_lt_one hm
  simp only [zero_mul, mul_zero, add_zero, Real.sqrt_sq hm.nonneg, div_one] at slopes
  have ht := DegreePair.mix_slopeLe hu hv slopes.1 slopes.2
  have law := Family.Law.mix h.sound.free.h h.sound.free.v hu hv
  refine ⟨ht, ?_⟩
  have he := ht.le (y := 0) (law.zero_mem Z)
  have hz : ((E.free Z).mix u v) 0 = 0 := law.zero Z
  rwa [hz, zero_sub] at he

include hp

lemma launch (hs : 0 ≤ s) (hσ : σ ≤ 1) {δ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ y, Pressed ((E.obj P).mix (1 + ε^2) ε) s δ m y ∧
      ((E.obj P).mix ε 1).SlopeLe (y ⊗ₑ m) (allowance ε s R C χ) := by
  obtain ⟨L,hl⟩ := h.valid.exists_log
  have hz := (h.free (hm.mono hσ) (posB ε) hp).1
  have hh := (h.arms_works hl (posB ε) hp).press hs
    (by rw [h.arms_obj hl (posB ε) hp]; exact h.coerce)
    (h.arms_buffer hl (posB ε) hp) hz hδ
  rw [h.arms_obj hl (posB ε) hp, h.rate] at hh
  obtain ⟨y,hp',hb⟩ := hh
  have hb' := hb.mono (add_le_add le_rfl hδ')
  have hr := (h.sound.energy.ordinary P h.valid).reserve
  have he := (hr.mono h.pay).error
  have slopes := he.slopeLe (posB ε) hp hb'
  exact ⟨_, hp', DegreePair.mix_slopeLe hp zero_lt_one slopes.1 slopes.2⟩
lemma move {δ S} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    {y} (hy : Pressed ((E.obj P).mix (1 + ε^2) ε) s δ m y)
    (hx : ((E.obj P).mix ε 1).SlopeLe (y ⊗ₑ m) S)
    {τ v} (ht : 0 < τ) (hv : 0 < v) :
    let A := (E.obj P).mix ε 1
    let x := y ⊗ₑ m
    let q := warm y (τ * -v) ⊗ₑ m
    ((E.obj P).h (A.prox τ x) - (E.obj P).h x) / τ ≤
      s / v * (S^2 - (A q - A x) / τ) + δ * S + fee ε Γ σ +
        (1 + ε^2 + ε) * (σ * dist m 0) / τ := by
  intro A x q
  refine (div_le_div_of_nonneg_right
    (horizontal (E.obj P) hp ht hx.mem) ht.le).trans ?_
  obtain ⟨L,hl⟩ := h.valid.exists_log
  obtain ⟨e,he,hcost⟩ := h.swaps L hl
  have := h.split
  have hfeeA i : ((arms E P L ε 1).ghost (Z.prod Z)).cost (e {i})
      ≤ mixA ε (Γ i false) (Γ i true) := by
    rw [arms_cost, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcost _ _) hp.le) (hcost _ _)
  have hfeeB i : ((arms E P L (1 + ε^2) ε).ghost (Z.prod Z)).cost (e {i})
      ≤ mixB ε (Γ i false) (Γ i true) := by
    rw [arms_cost]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcost _ _) (posB ε).le)
      (mul_le_mul_of_nonneg_left (hcost _ _) hp.le)
  have ha := (h.free hm hp zero_lt_one).1
  rw [one_mul] at ha
  have p := he.pressure (h.arms_works hl hp zero_lt_one)
    (h.arms_works hl (posB ε) hp)
    (Set.Subset.refl _) hfeeA hfeeB ha hs hδ (y := y) (S := S) (τ := τ) (v := v)
  rw [h.arms_obj hl (posB ε) hp, h.arms_obj hl hp zero_lt_one] at p
  refine (p hy hx ht hv (h.warm_hidden hx.mem _).1).trans ?_
  rw [sub_eq_add_neg _ (_ / τ), ← neg_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ ht.le)
  exact (h.free hm (posB ε) hp).2.trans_eq (by ring)

end Ready

end OAI.NumberTheory.Langlands.BlochKato.SW
