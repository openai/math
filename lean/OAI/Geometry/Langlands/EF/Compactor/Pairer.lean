module

public import OAI.Geometry.Langlands.EF.Compactor.Peel
public import OAI.Geometry.Langlands.EF.Compactor

/-!
# Pairing masked vectors

We pair marked sites on the left with marked sites on the right, for two
input masks of equal weight. To state a TC bound and correctness together,
the pairing is packaged as a map also taking two payload vectors and
swapping payloads between paired sites. Correctness for each marked left
site: there is a marked right site such that the outputs there are the
respective opposite inputs, uniformly in payload. This implies injectivity
by testing with two-valued payloads.

Here we prove the greedy reduction: given a pairer good when both masks
are sparse, get one good for all masks, using a graph hitting dense sets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Compactor

open Finset

abbrev Vectors (n : ℕ) (α : Type) := (Fin n → α) × (Fin n → α)

structure Pairer (n : ℕ) where
  act {α : Type} [Bits α] : Mask n → Mask n → Vectors n α → Vectors n α

namespace Pairer

variable {n : ℕ} (Q : Pairer n)

def Good (x y : Mask n) : Prop :=
  ∀ i ∈ marked x, ∃ j ∈ marked y, ∀ {α : Type} [Bits α] (p : Vectors n α),
    (Q.act x y p).1 i = p.2 j ∧ (Q.act x y p).2 j = p.1 i

def Cost (α : Type) [Bits α] (c : ℕ) : Prop :=
  TC c (fun p : Mask n × Mask n × Vectors n α => Q.act p.1 p.2.1 p.2.2)

def Full : Prop :=
  ∀ x y, (marked x).card = (marked y).card → Q.Good x y

def Sparse : Prop :=
  ∀ x y, (marked x).card = (marked y).card → D * (marked x).card ≤ n → Q.Good x y

variable {α : Type} [Bits α] {c : ℕ}

lemma cost_mono {Q : Pairer n} (h : Q.Cost α c) {c' : ℕ} (hc : c ≤ c') :
    Q.Cost α c' := TC.mono h hc

def empty (n : ℕ) : Pairer n where
  act _ _ p := p

lemma empty_sparse (h : n < D) : (empty n).Sparse := by
  intro x y _ hx i hi
  have hcard : 1 ≤ (marked x).card := card_pos.mpr ⟨i, hi⟩
  exact False.elim (h.not_ge ((Nat.le_mul_of_pos_right D hcard).trans hx))

lemma empty_cost : (empty n).Cost α 0 := by
  unfold Cost; dsimp only [empty]; tvolume; decide

/-- Change at one site when branch is true. -/
def setAt {β : Type} (i : Fin n) (b : Bool) (x : Fin n → β) (z : β) : Fin n → β :=
  Function.update x i (bif b then z else x i)

@[simp] lemma setAt_false {β : Type} (i : Fin n) (x : Fin n → β) (z : β) :
    setAt i false x z = x := by simp [setAt]

@[tv_rule] lemma tc_setAt (i : Fin n) :
    TC (3 * width α)
      (fun p : Bool × (Fin n → α) × α => setAt i p.1 p.2.1 p.2.2) := by
  have h : TC 0 (fun p : (Fin n → α) × α => Function.update p.1 i p.2) := by
    apply TC.rewire
    apply Rewire.pi
    intro j
    by_cases e : j = i
    · subst j
      simpa using (Rewire.snd (α := Fin n → α) (β := α))
    · simp only [Function.update_of_ne e]
      exact (Rewire.eval j).comp .fst
  unfold setAt
  tvolume [h]
  omega

lemma setAt_marked (i : Fin n) (x : Mask n) :
    marked (setAt i true x false) = (marked x).erase i := by
  ext k
  by_cases h : k = i <;> simp [h, setAt]

/-- Try one site pair before the existing pairer. -/
def step (i j : Fin n) : Pairer n where
  act x y p :=
    let b := x i && y j
    let w := Q.act (setAt i b x false) (setAt j b y false) p
    (setAt i b w.1 (p.2 j), setAt j b w.2 (p.1 i))

lemma cost_step (i j : Fin n) (h : Q.Cost α c) :
    (Q.step i j).Cost α (c + 8 + 6 * width α) := by
  unfold Cost at h ⊢
  dsimp -zeta only [step]
  tvolume [h]
  simp only [width_bool]
  omega

lemma good_step (i j : Fin n) (x y : Mask n) (hxy : (marked x).card = (marked y).card)
    (h : ∀ x' y', marked x' ⊆ marked x → marked y' ⊆ marked y →
      (marked x').card = (marked y').card →
      (i ∈ marked x' → j ∉ marked y') → Q.Good x' y') :
    (Q.step i j).Good x y := by
  intro a ha
  cases eq : x i && y j
  · have hn : i ∈ marked x → j ∉ marked y := by
      simp only [mem_marked]; intro hx hy; simp [hx, hy] at eq
    simpa [step, eq] using h x y (Subset.refl _) (Subset.refl _) hxy hn a ha
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp eq
  have hi := (mem_marked ..).mpr hx
  have hj := (mem_marked ..).mpr hy
  by_cases e : a = i
  · subst a
    exact ⟨j, hj, by simp [step, setAt, hx, hy]⟩
  have h' : Q.Good (setAt i true x false) (setAt j true y false) := by
    apply h
    · rw [setAt_marked]; exact erase_subset ..
    · rw [setAt_marked]; exact erase_subset ..
    · rw [setAt_marked, setAt_marked, card_erase_of_mem hi, card_erase_of_mem hj, hxy]
    · rw [setAt_marked]
      exact fun h₁ => ((notMem_erase _ _) h₁).elim
  obtain ⟨b, hb, hp⟩ := h' a (by rw [setAt_marked]; exact mem_erase.mpr ⟨e, ha⟩)
  rw [setAt_marked] at hb
  obtain ⟨eb, hb⟩ := mem_erase.mp hb
  exact ⟨b, hb, fun p => by simpa [step, hx, hy, setAt, e, eb] using hp p⟩

def greedy : List (Fin n × Fin n) → Pairer n
  | [] => Q
  | e::es => (greedy es).step e.1 e.2

lemma cost_greedy (l : List (Fin n × Fin n)) (h : Q.Cost α c) :
    (Q.greedy l).Cost α (c + l.length * (8 + 6 * width α)) := by
  induction l with
  | nil => simpa [greedy] using h
  | cons e l ih =>
      rw [greedy, List.length_cons, Nat.succ_mul]
      exact cost_mono (cost_step _ _ _ ih) (by omega)

lemma good_greedy (l : List (Fin n × Fin n))
    (x y : Mask n) (hxy : (marked x).card = (marked y).card)
    (h : ∀ x' y', marked x' ⊆ marked x → marked y' ⊆ marked y →
      (marked x').card = (marked y').card →
      (∀ e ∈ l, e.1 ∈ marked x' → e.2 ∉ marked y') → Q.Good x' y') :
    (Q.greedy l).Good x y := by
  induction l generalizing x y with
  | nil => exact h x y (Subset.refl _) (Subset.refl _) hxy (by simp)
  | cons e l ih =>
      apply good_step _ _ _ x y hxy
      intro x' y' hx hy hxy' he
      apply ih x' y' hxy'
      intro x'' y'' hx' hy' hxy'' hl
      apply h x'' y'' (hx'.trans hx) (hy'.trans hy) hxy''
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact fun a b => he (hx' a) (hy' b)
      exact hl f hf

/-- Greedy reduction with linear overhead. -/
lemma reduction : ∃ d : ℕ, ∀ n, ∃ f : Pairer n → Pairer n,
    (∀ Q, Q.Sparse → (f Q).Full) ∧
    ∀ Q α [Bits α] c, Q.Cost α c → (f Q).Cost α (c + n*d*(8 + 6 * width α)) := by
  obtain ⟨d, hd⟩ := hit_graph
  refine ⟨d, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨id, fun _ _ _ _ _ i => Fin.elim0 i, fun _ _ _ _ h => by simpa using h⟩
  obtain ⟨g, hg⟩ := hd n hn
  let l := univ.toList.map (fun e => (e.1, g e))
  refine ⟨fun Q => Q.greedy l, ?_, ?_⟩
  · intro Q hQ x y hxy
    apply good_greedy Q l x y hxy
    intro x' y' _ _ hxy' he
    apply hQ x' y' hxy'
    apply hg _ _ hxy'
    intro i hi j
    exact he (i, g (i,j)) (List.mem_map.mpr ⟨(i,j), by simp, rfl⟩) hi
  · intro Q α _ c h
    rw [show n*d = l.length by simp [l]]
    exact cost_greedy Q l h

end Pairer
end OAI.Geometry.Langlands.EF.Compactor
