module

public import OAI.NumberTheory.Langlands.BlochKato.Grades
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.BlochKato.Earn
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.BlochKato.Both
import OAI.NumberTheory.Langlands.Concave.MoreauLimit
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Tactic.LinearCombination

/-!
# Additivity criteria

With passive envelope invariance one can recover finiteness
on factors from a proximal gap estimate (no averaging).
Both free replica degrees are consequently additive on the **joint**
domain. For the axes separately one can pass through envelopes
at split inputs; reserve ensures a joint-domain core.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

namespace Family.Law

open Langlands

variable {f : Family G} (h : f.Law)

include h

theorem factor (hp : f.PadM) (x : State G A) (y : State G B)
    (hx : x ⊗ₑ y ∈ (f (A.prod B)).dom) : x ∈ (f A).dom := by
  refine ((f A).recover (a := f _ (x ⊗ₑ y)) (fun t ht => ?_)).1
  obtain ⟨hm, hv⟩ := h.pad B ((f A).prox_mem ht x)
  have e := hp B x ht

  have k : (f (A.prod B)).prox t (x ⊗ₑ 0) = (f A).prox t x ⊗ₑ 0 := by
    apply (f _).prox_eq ht _ hm
    rw [e, dist_tens_sq, dist_self, (f A).M_eq ht]
    simpa using hv
  have g := (f _).gap ht (x ⊗ₑ 0) hx
  rw [e, k, dist_tens_sq, dist_tens_sq, dist_self] at g
  have s : 0 ≤ dist ((f A).prox t x) x ^ 2 / (2*t) := by positivity
  linear_combination g + s

public theorem adds [IsCone G] (hp : f.PadM) (ha : f.RegularAdds) : f.Adds where
  dom x y := by
    constructor
    · intro hx
      have k := (h.map_push (.swap _ _) hx).1
      rw [push_swap] at k
      exact ⟨h.factor hp _ _ hx, h.factor hp _ _ k⟩
    · rintro ⟨hx, hy⟩
      exact (h.superadd hx hy).1
  value := by
    intro A B x y hx hy
    obtain ⟨hm, hv⟩ := h.superadd hx hy
    obtain ⟨C, hC, hr⟩ := ha
    have lim := (((f A).tendsto_val_prox_zero hx).add ((f B).tendsto_val_prox_zero hy)).add
      ((((f A).tendsto_displacement_sq_div_zero hx).add
        ((f B).tendsto_displacement_sq_div_zero hy)).const_mul (C*2))
    simp only [add_zero, mul_zero] at lim

    refine le_antisymm (ge_of_tendsto lim ?_) hv
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    obtain ⟨hs, he⟩ := hr ((f A).slopeLe_prox ht x) ((f B).slopeLe_prox ht y)
    have k := hs.le hm
    rw [he, dist_comm (_ ⊗ₑ _)] at k
    refine sub_le_iff_le_add'.mp (k.trans ((mul_le_mul_of_nonneg_left
      (dist_tens_le ..) hs.nonneg).trans ?_))
    have w : 0 ≤ C * ((dist x ((f A).prox t x) - dist y ((f B).prox t y))^2 / t) := by positivity
    linear_combination w

/-- Extension to pure domains. -/
theorem adds_of_split [IsCone G] (p : Family G) (hp : p.Adds) (hd : ∀ A, Dense (p A).dom)
    (hadd : ∀ {A B}, ∀ x ∈ (p A).dom, ∀ y ∈ (p B).dom,
      f _ (x ⊗ₑ y) = f A x + f B y)
    (hsub : ∀ A, (p A).dom ⊆ (f A).dom)
    (hm : ∀ {A}, ∀ x ∈ (p A).dom, ∀ t, 0 < t → (f A).prox t x ∈ (p A).dom)
    (hs : ∀ {A B} (x : State G A) (y : State G B), ∀ t, 0 < t →
      IsSplit ((f _).prox t (x ⊗ₑ y))) : f.Adds := by

  have upper {A B} (x : State G A) (y : State G B) t (ht : 0 < t) :
      (f _).M t (x ⊗ₑ y) ≤ (f A).M t x + (f B).M t y := by
    have hc : IsClosed {q : State G A × State G B |
        (f _).M t (q.1 ⊗ₑ q.2) ≤ (f A).M t q.1 + (f B).M t q.2} :=
      isClosed_le (((f _).continuous_M ht).comp (continuous_fst.tens continuous_snd))
        ((((f A).continuous_M ht).comp continuous_fst).add (((f B).continuous_M ht).comp continuous_snd))
    have hh : (p A).dom ×ˢ (p B).dom ⊆ {q : State G A × State G B |
        (f _).M t (q.1 ⊗ₑ q.2) ≤ (f A).M t q.1 + (f B).M t q.2} →
        (f _).M t (x ⊗ₑ y) ≤ (f A).M t x + (f B).M t y := by
      intro k
      have q := closure_minimal k hc ((Dense.prod (hd A) (hd B)) (x,y))
      exact q
    apply hh
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    simp only [Set.mem_ofPred_eq]
    obtain ⟨a, b, e⟩ := hs u v t ht
    have k := hm _ ((hp.dom u v).mpr ⟨hu, hv⟩) t ht
    rw [e, hp.dom] at k
    rw [(f _).M_eq ht, e, hadd a k.1 b k.2, dist_tens_sq, add_div, add_sub_add_comm]
    exact add_le_add ((f A).le_M ht u (hsub A k.1)) ((f B).le_M ht v (hsub B k.2))
  constructor
  · intro A B x y
    constructor
    · intro hx
      have b t (ht : 0 < t) := ((f _).le_M_self ht hx).trans (upper x y t ht)
      exact ⟨((f A).recover (fun t ht => (b t ht).trans (add_le_of_nonpos_right (h.M_nonpos ht _)))).1,
        ((f B).recover (fun t ht => (b t ht).trans (add_le_of_nonpos_left (h.M_nonpos ht _)))).1⟩

    · exact fun he => (h.superadd he.1 he.2).1
  · intro A B x y hx hy
    obtain ⟨m, v⟩ := h.superadd hx hy
    refine le_antisymm (le_of_tendsto_of_tendsto ((f _).tendsto_M_zero m)
      (((f A).tendsto_M_zero hx).add ((f B).tendsto_M_zero hy)) ?_) v
    filter_upwards [self_mem_nhdsWithin] with t ht using upper x y t ht

end Family.Law

@[expose] public def Family.SplitProx (f : Family G) : Prop :=
  ∀ {A B} (x : State G A) (y : State G B), ∀ t, 0 < t →
    IsSplit ((f _).prox t (x ⊗ₑ y))

public theorem Grades.Law.adds_of_split [IsCone G] {D : Grades G}
    (h : D.Law) (hh : D.h.SplitProx) (hv : D.v.SplitProx) :
    D.h.Adds ∧ D.v.Adds := by
  have a : (D.mix 1 1).Adds :=
    (h.h.mix h.v zero_lt_one zero_lt_one).adds h.pad h.regular
  have eq {A B} (x) (hx : x ∈ (D.mix 1 1 A).dom) (y) (hy : y ∈ (D.mix 1 1 B).dom) :
      D.h _ (x ⊗ₑ y) = D.h A x + D.h B y ∧ D.v _ (x ⊗ₑ y) = D.v A x + D.v B y := by
    have l := (h.h.superadd hx.1 hy.1).2
    have r := (h.v.superadd hx.2 hy.2).2
    have e := a.value hx hy
    simp only [D.mix_value zero_lt_one zero_lt_one] at e
    constructor <;> linarith
  constructor
  · refine h.h.adds_of_split _ a h.dense (fun x hx y hy => (eq x hx y hy).1)
      (fun _ _ hx => hx.1) ?_ hh
    exact fun {A} x hx t ht => ⟨(D.h A).prox_mem ht x, ((h.reserve A).v_gain ht hx.2).1⟩

  · refine h.v.adds_of_split _ a h.dense (fun x hx y hy => (eq x hx y hy).2)
      (fun _ _ hx => hx.2) ?_ hv
    exact fun {A} x hx t ht => ⟨((h.reserve A).h_gain ht hx.1).1, (D.v A).prox_mem ht x⟩

end OAI.NumberTheory.Langlands.BlochKato
