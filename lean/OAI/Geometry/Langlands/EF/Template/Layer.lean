module

public import OAI.Geometry.Langlands.EF.Template.Pack

/-!
Assemble packets from layers at each exponent.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

variable {V D S : Type} {p : D → Bool → V} {q : S → Bool → V} {x : D → ℕ} {y : S → ℕ}

variable (p q) in
def Shapes (y : S → ℕ) (t : Pegs x → ℤ) : Prop :=
  ∃ g : Gates p q x y, ∀ a, g.value a = t a

theorem Shapes.scale [Finite V] [Finite S] [Nonempty V] {t : Pegs x → ℤ}
    (h : Shapes p q y t) (c : ℤ) (hc : |c| ≤ 1) :
    Shapes p q y (fun a => c * t a) := by
  classical
  inhabit V
  let f := fun v : V => if v = default then c else 1
  rcases h with ⟨g, hg⟩
  refine ⟨⟨fun v a b => f v * g.table v a b, ?_, ?_⟩, ?_⟩
  · intro v a b
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (g.bound ..)
    dsimp [f]; split; exact hc; simp
  · intro v a a' b b' ha hb
    rw [g.agree ha hb]
  · intro a
    let := Fintype.ofFinite V
    let := Fintype.ofFinite (Strings y)
    simp only [← hg, Gates.value, finsum_eq_sum_of_fintype,
      finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.mul_sum]
    simp [f]

variable (p q) in
def Layer (good : (S → ℕ) → Prop) (t : Pegs x → ℤ) : Prop :=
  ∃ (s : Finset (S → ℕ)) (f : (S → ℕ) → Pegs x → ℤ),
    (∀ y ∈ s, good y ∧ Shapes p q y (f y)) ∧ (∀ a, ∑ y ∈ s, f y a = t a)

theorem Shapes.single {good : (S → ℕ) → Prop} {t : Pegs x → ℤ}
    (h : Shapes p q y t) (hy : good y) : Layer p q good t :=
  ⟨{y}, fun _ => t, by simpa using And.intro hy h, by simp⟩

theorem layer_sum [Finite V] [Finite S] {I : Type} [Fintype I]
    {L : Set S} (ne : L.Nonempty) (link : Linked q L) (good : (S → ℕ) → Prop)
    (y : I → S → ℕ) (t : I → Pegs x → ℤ) (h : ∀ i, Shapes p q (y i) (t i))
    (k : ℕ) (hk : Nat.card I ≤ 2 ^ k)
    (hg : ∀ i z, (∀ e ∈ L, z e = k + y i e) → (∀ e ∉ L, z e = y i e) → good z) :
    Layer p q good (fun a => ∑ i, t i a) := by
  classical
  let bump (z : S → ℕ) (e : S) := if e ∈ L then k + z e else z e
  have bi : Function.Injective bump := by
    intro u v eq
    funext e
    by_cases he : e ∈ L <;> simpa [bump, he] using congrFun eq e
  let m (i : I) := bump (y i)
  refine ⟨Finset.univ.image m, fun z a => ∑ i, if m i = z then t i a else 0, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    refine ⟨hg i _ (by intro e he; simp [m, bump, he]) (by intro e he; simp [m, bump, he]), ?_⟩
    have s (j) : Shapes p q (y i) (fun a => if m j = m i then t j a else 0) := by
      by_cases e : m j = m i
      · simpa [e, bi e] using h j
      · have : Nonempty V := ⟨q ne.choose false⟩
        simpa [e] using (h i).scale 0 (by simp)
    choose g hg' using s
    obtain ⟨g', hg''⟩ := pack (z := m i) ne link g k hk
      (by intro e; dsimp [m, bump]; split <;> omega)
      (by intro e he; simp [m, bump, he])
    refine ⟨g', fun a => ?_⟩
    rw [hg'', finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => hg' j a
  · intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp

theorem assemble (good : ℤ → (S → ℕ) → Prop)
    (r : Finset ℤ) (t : ℤ → Pegs x → ℤ) (h : ∀ k ∈ r, Layer p q (good k) (t k))
    (he : ∀ a, (wireId a : ℚ) = ∑ k ∈ r, (2 : ℚ) ^ k * (t k a : ℚ)) :
    ∃ u : Packet p q x, ∀ i ∈ u.records, good i.1 i.2 := by
  classical
  have h' (k) : ∃ (s : Finset (S → ℕ)) (f : (S → ℕ) → Pegs x → ℤ), k ∈ r →
      (∀ y ∈ s, good k y ∧ Shapes p q y (f y)) ∧ (∀ a, ∑ y ∈ s, f y a = t k a) := by
    by_cases hk : k ∈ r
    · simpa [Layer, hk] using h k hk
    · exact ⟨∅, fun _ _ => 0, fun hr => (hk hr).elim⟩
  choose s f hf using h'
  let e : (Σ _ : ℤ, S → ℕ) ↪ (ℤ × (S → ℕ)) :=
    ⟨fun k => (k.1, k.2), by rintro ⟨a, b⟩ ⟨c, d⟩ eq; cases eq; rfl⟩
  let rs := (r.sigma s).map e
  have hh (i) (hi : i ∈ rs) :
      good i.1 i.2 ∧ Shapes p q i.2 (f i.1 i.2) := by
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    rcases Finset.mem_sigma.mp hj with ⟨hk, hy⟩
    exact (hf _ hk).1 _ hy
  choose g hg using fun i : rs => (hh i.1 i.2).2
  refine ⟨⟨rs, g, ?_⟩, fun i hi => (hh i hi).1⟩
  intro a
  rw [he, finsum_eq_sum_of_fintype]
  simp_rw [hg]
  rw [← Finset.attach_eq_univ, Finset.sum_attach rs
    (fun i => (2 : ℚ) ^ i.1 * (f i.1 i.2 a : ℚ))]
  rw [Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← (hf _ hk).2, Int.cast_sum, Finset.mul_sum]
  rfl

end OAI.Geometry.Langlands.EF.Template
