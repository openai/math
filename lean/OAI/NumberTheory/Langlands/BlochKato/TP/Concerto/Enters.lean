module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Defs

/-!
# Release to prefix

A small lemma for ensuring we can hit *every* voice prefix from
the tune (vertex solutions without any edge conditions).
This is to authenticate the claimed comparison as really an
isomorphism between **whole prefix modules**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Concerto

open scoped NNReal ENNReal

variable {E : Point} {w : ℕ → ℝ≥0} {C : Concerto E w} {x : ℕ}

def sing (C : Concerto E w) (x k : ℕ) :
    (C.tune x).tame →ₗ[E.R] (C.voice x k).tame where
  toFun u := ⟨_, C.tune_eval u.property k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : ℕ} {rise : ∀ j : ℕ, k ≤ j → C.X x k →ₗ[E.R] C.X x j}

/-- We can ascend from a fixed level. -/
structure Enters (C : Concerto E w) (x k : ℕ)
    (rise : ∀ j, k ≤ j → C.X x k →ₗ[E.R] C.X x j) : Prop where
  weight : ∀ j, 1 ≤ w j
  down : ∀ i j l (a : i ≤ j) (b : j ≤ l) u,
    C.lower x a (C.lower x b u) = C.lower x (a.trans b) u
  tame : ∀ i (a : i ≤ k) u, u ∈ (C.voice x k).tame →
    C.lower x a u ∈ (C.voice x i).tame
  here : rise k le_rfl = .id
  agrees : ∀ i j (a : k ≤ i) (b : i ≤ j) u,
    C.lower x b (rise j (a.trans b) u) = rise i a u
  bounded : ∀ r : ℝ≥0, ∃ s : ℝ≥0, ∀ u, u ∈ (C.voice x k).ball r →
    ∀ j (p : k ≤ j), rise j p u ∈ (C.voice x j).ball s

theorem Enters.enters (h : C.Enters x k rise) :
    ∃ f, C.sing x k ∘ₗ f = .id := by
  let g : C.X x k →ₗ[E.R] C.Stream x := LinearMap.pi fun i ↦
    if p : k ≤ i then rise i p else C.lower x (le_of_not_ge p)
  have tail (u) (i) (p : k ≤ i) : g u i = rise i p u := by simp [g, p]
  have here u : g u k = u := by rw [tail _ _ le_rfl, h.here]; rfl
  have head (u) (i) (p : i < k) : g u i = C.lower x p.le u := by simp [g, p.not_ge]
  have compat u : C.Compatible (g u) := by
    intro i j p
    rcases lt_or_ge j k with lt | ge
    · rw [head _ _ lt, head _ _ (p.trans_lt lt), h.down]
    rw [tail _ _ ge]
    rcases lt_or_ge i k with lt | gt
    · rw [head _ _ lt, ← h.down _ k _ lt.le ge, h.agrees _ _ le_rfl ge, h.here]
      rfl
    · rw [tail _ _ gt, h.agrees _ _ gt p]
  have maps (u) (hu : u ∈ (C.voice x k).tame) : g u ∈ (C.tune x).tame := by
    refine C.mem_tune.mpr ⟨?_, compat u⟩
    intro c hc
    obtain ⟨r,a⟩ := hu _ (ENNReal.half_pos hc.ne')
    obtain ⟨s,b⟩ := h.bounded r
    obtain ⟨t,d⟩ := ACloud.pi_few (C.voice x) (.range k) (g u) (fun i hi ↦ by
        rw [head _ _ (Finset.mem_range.mp hi)]
        exact h.tame _ _ _ hu)
      _ (ENNReal.half_pos hc.ne')
    refine ⟨max t s, le_trans (E.payBoth a d ?_) (ENNReal.add_halves _).le⟩
    intro m hm hd i
    change m • g u i ∈ (C.voice x i).ball (w i * _)
    refine (C.voice x i).mono (le_mul_of_one_le_left zero_le (h.weight i)) ?_
    rcases lt_or_ge i k with lt | ge
    · exact (C.voice x i).mono (le_max_left ..) (hd _ (Finset.mem_range.mpr lt))
    · refine (C.voice x i).mono (le_max_right ..) ?_
      rw [tail _ _ ge]
      have : (E.of m) • rise i ge u = _ := ((rise i ge).map_smul (E.of m) u).symm
      change (E.of m) • rise i ge u ∈ _
      rw [this]
      exact b _ hm _ _
  refine ⟨g.restrict (fun _ hu ↦ maps _ hu), LinearMap.ext fun u ↦ Subtype.ext (here _)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Concerto
