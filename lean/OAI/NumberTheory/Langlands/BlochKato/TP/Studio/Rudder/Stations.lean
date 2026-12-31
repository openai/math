module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Flywheel

/-!
# Assigning spokes to probe stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Rudder

variable {J : Type}

def token (q : Nat.Primes) (g : ℝ) : Pin := g • Pin.base (pv q)

lemma token_nonneg (q : Nat.Primes) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ token q g :=
  smul_nonneg hg (Pin.base_nonneg _)

structure Stations (S : Finset (Place ℚ)) (t : Finset J) (d k : ℝ)
    (q : J → Nat.Primes) (g : J → ℝ) : Prop where
  nn : 0 ≤ k
  ok (i : J) : i ∈ t → q i ∈ wheel S d
  step (i : J) : i ∈ t → g i = 0 ∨ g i = k
  diff {i j : J} : i ∈ t → j ∈ t → g i ≠ 0 → g j ≠ 0 → q i = q j → i = j
  total : ∑ i ∈ t, token (q i) (g i) = fares (spokes S d) k

namespace Stations

variable {S : Finset (Place ℚ)} {t : Finset J} {d k : ℝ}
variable {q : J → Nat.Primes} {g : J → ℝ}

lemma congr (h : Stations S t d k q g)
    {q' : J → Nat.Primes} {g' : J → ℝ}
    (hq : ∀ i ∈ t, q' i = q i) (hg : ∀ i ∈ t, g' i = g i) :
    Stations S t d k q' g' where
  nn := h.nn
  ok i hi := by rw [hq i hi]; exact h.ok i hi
  step i hi := by rw [hg i hi]; exact h.step i hi
  diff hi hj := by rw [hq _ hi, hq _ hj, hg _ hi, hg _ hj]; exact h.diff hi hj
  total := by
    rw [← h.total]
    exact Finset.sum_congr rfl (fun i hi => by rw [hq i hi, hg i hi])

lemma range (h : Stations S t d k q g) {i : J} (hi : i ∈ t) :
    g i ∈ Set.Icc 0 k := by
  rcases h.step i hi with u | u <;> simp [u, h.nn]

lemma le (h : Stations S t d k q g) {i : J} (hi : i ∈ t) :
    token (q i) (g i) ≤ fares (spokes S d) k := by
  rw [← h.total]
  exact Finset.single_le_sum (f := fun i => token (q i) (g i))
    (fun _ hi => token_nonneg _ (h.range hi).1) hi

lemma apart (h : Stations S t d k q g) {i : J} (hi : i ∈ t) :
    token (q i) (g i) ⊓ (fares (spokes S d) k - token (q i) (g i)) = 0 := by
  apply le_antisymm _ (le_inf (token_nonneg _ (h.range hi).1) (sub_nonneg.mpr (h.le hi)))
  intro x
  by_cases hx : x.rational = pv (q i)
  · have hw : x.rational ∈ spokes S d := mem_spokes.mpr ⟨_, h.ok i hi, hx.symm⟩
    rw [hx] at hw
    rcases h.step i hi with u | u <;> simp [token, fares_apply, hx, hw, u]
  · simp [token, hx]

lemma split (h : Stations S t d k q g) {i j : J} (hi : i ∈ t) (hj : j ∈ t)
    (hij : i ≠ j) : token (q i) (g i) ⊓ token (q j) (g j) = 0 := by
  apply le_antisymm _ (le_inf (token_nonneg _ (h.range hi).1) (token_nonneg _ (h.range hj).1))
  intro x
  by_cases hx : x.rational = pv (q i)
  · by_cases hy : x.rational = pv (q j)
    · have : g i = 0 ∨ g j = 0 := by
        by_contra! hn
        exact hij (h.diff hi hj hn.1 hn.2 (pv_injective (hx.symm.trans hy)))
      rcases this with u | u <;> simp [token, u]
    · simp [token, hy]
  · simp [token, hx]

lemma make (hk : 0 ≤ k) (hne : (wheel S d).Nonempty) (hcard : (wheel S d).card ≤ t.card) :
    ∃ q g, Stations S t d k q g := by
  classical
  obtain ⟨e⟩ := (Function.Embedding.nonempty_of_card_le
    (by simpa : Fintype.card ↥(wheel S d) ≤ Fintype.card ↥t))
  let f := e.trans (Function.Embedding.subtype _)
  let : Nonempty ↥(wheel S d) := hne.to_subtype
  let p := Function.invFun f
  have hp : Function.LeftInverse p f := Function.leftInverse_invFun f.injective
  let u := Finset.univ.map f
  have hu : u ⊆ t := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hi
    exact (e z).2
  let g (i) := if i ∈ u then k else 0
  have hf (i) (hi : g i ≠ 0) : f (p i) = i := by
    have hiu : i ∈ u := by_contra fun h => hi (ite_eq_right h)
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hiu
    rw [hp]
  refine ⟨fun i => (p i).val, g, hk, fun i _ => (p i).property,
    fun i _ => by unfold g; split <;> simp, ?_, ?_⟩
  · intro i j _ _ hi hj he
    exact (hf i hi).symm.trans ((congrArg f (Subtype.ext he)).trans (hf j hj))
  · rw [← Finset.sum_subset hu, fares_spokes, Finset.sum_map]
    · rw [← Finset.sum_attach (wheel S d)]
      exact Finset.sum_congr rfl fun z _ => by simp [token, hp z, g, u]
    · intro i _ hi
      simp [token, g, hi]

end Stations

variable [Fintype J] [DecidableEq J]

def fiber (p : J → J) (i : J) : Finset J := Finset.univ.filter fun j => p j = p i

@[simp] lemma mem_fiber {p : J → J} {i j} : j ∈ fiber p i ↔ p j = p i := by simp [fiber]

lemma layout (S : Finset (Place ℚ)) (p : J → J) (hp : ∀ i, p (p i) = p i)
    (d k : J → ℝ) (hd : ∀ i, d (p i) = d i) (hk : ∀ i, k (p i) = k i)
    (hn : ∀ i, 0 ≤ k i)
    (hne : ∀ i, (wheel S (d i)).Nonempty)
    (hcard : ∀ i, (wheel S (d i)).card ≤ (fiber p i).card) :
    ∃ q g, ∀ i, Stations S (fiber p i) (d i) (k i) q g := by
  choose q g h using fun i => Stations.make (hn i) (hne i) (hcard i)
  refine ⟨fun i => q (p i) i, fun i => g (p i) i, fun i => ?_⟩
  specialize h (p i)
  rw [hd, hk, show fiber p (p i) = fiber p i by ext; simp [hp i]] at h
  exact h.congr (fun j hj => by rw [mem_fiber.mp hj]) (fun j hj => by rw [mem_fiber.mp hj])

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
