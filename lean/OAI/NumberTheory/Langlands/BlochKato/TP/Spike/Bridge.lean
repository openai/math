module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Carpet
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# PP rank comparison interface

Relations respected by the finitary PP operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

variable {K : Type} [CommRing K] {X Y Z : Type}
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- A relation respecting finite PP operations, with length cost scaled by f. -/
structure Bridge (c : Carpet K X) (d : Carpet K Y) (f : ℝ) where
  Rel {I : Type} [Finite I] (s : Set (I → X)) (t : Set (I → Y)) : Prop
  valid {I : Type} [Finite I] {s : Set (I → X)} {t : Set (I → Y)} :
    Rel s t → c.Good s ∧ d.Good t ∧ d.rank t = c.rank s * f
  bund {A : Type} [Finite A] {T : A → Type} [∀ i, Finite (T i)]
      {s : (i : A) → Set (T i → X)} {t : (i : A) → Set (T i → Y)} :
    (∀ i, Rel (s i) (t i)) → Rel (bundleSet s) (bundleSet t)
  pen {I J : Type} [Finite I] [Finite J] {s : Set (I → X)} {t : Set (I → Y)} :
    Rel s t → ∀ p : Pen K I J, Rel (p.write '' s) (p.write '' t) ∧ Rel (p.kernel s) (p.kernel t)

namespace Bridge

variable {c : Carpet K X} {d : Carpet K Y} {e : Carpet K Z} {f g : ℝ}
variable {b : Bridge c d f} {I J : Type} [Finite I] [Finite J]
variable {s s' : Set (I → X)} {t t' : Set (I → Y)}

open scoped Pointwise

theorem Rel.left (h : b.Rel s t) : c.Good s := (b.valid h).1
theorem Rel.right (h : b.Rel s t) : d.Good t := (b.valid h).2.1
theorem Rel.rank (h : b.Rel s t) : d.rank t = c.rank s * f := (b.valid h).2.2

theorem Rel.image (h : b.Rel s t) (p : Pen K I J) :
    b.Rel (p.write '' s) (p.write '' t) := (b.pen h p).1

theorem Rel.kernel (h : b.Rel s t) (p : Pen K I J) :
    b.Rel (p.kernel s) (p.kernel t) := (b.pen h p).2

theorem Rel.pair (h : b.Rel s t) (h' : b.Rel s' t') :
    b.Rel (duo s s') (duo t t') := by
  apply b.bund
  intro i; cases i; exact h; exact h'

theorem Rel.add (h : b.Rel s t) (h' : b.Rel s' t') :
    b.Rel (s+s') (t+t') := by
  rw [← h'.left.sub_add, ← h'.right.sub_add, ← duo_sub (K := K), ← duo_sub (K := K)]
  exact (h.pair h').image _

theorem Rel.inter (h : b.Rel s t) (h' : b.Rel s' t') :
    b.Rel (s ∩ s') (t ∩ t') := by
  rw [← duo_inter (K := K), ← duo_inter (K := K)]
  exact ((h.pair h').kernel _).image _

theorem Rel.mono (h : b.Rel s t) (h' : b.Rel s' t') (hs : s ⊆ s') : t ⊆ t' := by
  rw [← Set.inter_eq_left]
  apply (h.inter h').right.eq_of_rank h.right Set.inter_subset_left
  rw [h.rank, (h.inter h').rank, Set.inter_eq_self_of_subset_left hs]

theorem Rel.congr (h : b.Rel s t) (h' : b.Rel s' t') (hs : s = s') : t = t' :=
  (h.mono h' hs.subset).antisymm (h'.mono h hs.symm.subset)

theorem zero (b : Bridge c d f) : b.Rel ({0} : Set (I → X)) {0} := by
  let s : (i : Empty) → Set (Unit → X) := fun _ => ∅
  let t : (i : Empty) → Set (Unit → Y) := fun _ => ∅
  have h : b.Rel (bundleSet s) (bundleSet t) := b.bund fun i => i.elim
  let p := Pen.matrix (fun _ : I => fun _ : Σ _ : Empty, Unit => (0 : K))
  have h₁ : p.write '' bundleSet s = {0} := by
    ext x
    constructor
    · rintro ⟨a, -, rfl⟩
      simp [p, Pen.matrix, funext_iff]
    · rintro rfl
      exact ⟨_, h.left.zero_mem, p.write_zero⟩
  have h₂ : p.write '' bundleSet t = {0} := by
    ext x
    constructor
    · rintro ⟨a, -, rfl⟩
      simp [p, Pen.matrix, funext_iff]
    · rintro rfl
      exact ⟨_, h.right.zero_mem, p.write_zero⟩
  simpa only [h₁, h₂] using h.image p

abbrev Pair (b : Bridge c d f) (A : AddSubgroup X) (B : AddSubgroup Y) :=
  b.Rel (solo (A : Set X)) (solo (B : Set Y))

variable {A A' : AddSubgroup X} {B B' : AddSubgroup Y}

theorem Pair.size (h : b.Pair A B) : d.size B = c.size A * f := Rel.rank h

theorem Pair.inf (h : b.Pair A B) (h' : b.Pair A' B') : b.Pair (A ⊓ A') (B ⊓ B') :=
  Rel.inter h h'

theorem Pair.sup (h : b.Pair A B) (h' : b.Pair A' B') : b.Pair (A ⊔ A') (B ⊔ B') := by
  rw [Pair, Carpet.solo_sup, Carpet.solo_sup]
  exact Rel.add h h'

theorem Pair.le (h : b.Pair A B) (h' : b.Pair A' B') (ha : A ≤ A') : B ≤ B' :=
  solo_le.1 (Rel.mono h h' (solo_le.2 ha))

theorem Pair.eq (h : b.Pair A B) (h' : b.Pair A' B') (ha : A = A') : B = B' :=
  le_antisymm (h.le h' ha.le) (h'.le h ha.ge)

theorem bot (b : Bridge c d f) : b.Pair ⊥ ⊥ := by
  simp only [Pair, AddSubgroup.coe_bot, solo_bot]
  exact b.zero

def flip (b : Bridge c d f) (h : f ≠ 0) : Bridge d c f⁻¹ where
  Rel s t := b.Rel t s
  valid r := ⟨r.right, r.left, by rw [r.rank, mul_inv_cancel_right₀ h]⟩
  bund := fun h => b.bund h
  pen := fun h => b.pen h

def trans (b : Bridge c d f) (b' : Bridge d e g) : Bridge c e (f*g) where
  Rel s t := ∃ u, b.Rel s u ∧ b'.Rel u t
  valid := by
    rintro I _ s t ⟨u, h₁, h₂⟩
    exact ⟨h₁.left, h₂.right, by rw [h₂.rank, h₁.rank, mul_assoc]⟩
  bund := by
    intro A _ T _ s t h
    choose u h₁ h₂ using h
    exact ⟨_, b.bund h₁, b'.bund h₂⟩
  pen := by
    rintro I J _ _ s t ⟨u, h₁, h₂⟩ p
    exact ⟨⟨_, h₁.image _, h₂.image _⟩, _, h₁.kernel _, h₂.kernel _⟩

def unity (c : Carpet K X) : Bridge c c 1 where
  Rel s t := c.Good s ∧ s = t
  valid := by rintro I _ s t ⟨h, rfl⟩; exact ⟨h, h, by simp⟩
  bund := fun h => ⟨c.bundle fun i => (h i).1, congrArg _ (funext fun i => (h i).2)⟩
  pen := by
    rintro I J _ _ s t ⟨h, rfl⟩ p
    exact ⟨⟨h.image _, rfl⟩, h.kernel _, rfl⟩

def adjust (b : Bridge c d f) (h : f = g) : Bridge c d g where
  Rel := b.Rel
  valid r := h ▸ b.valid r
  bund := b.bund
  pen := b.pen

end Bridge

open Filter Topology

namespace Carpet

variable {N : Type} {U : Filter N} {c : Carpet K X} {I J : Type} [Finite I] [Finite J]

/-- A net of approximations from above, not necessarily monotone. -/
structure Over (c : Carpet K X) (U : Filter N) (a : Set (I → X)) (s : N → Set (I → X)) : Prop where
  good : c.Good a
  valid : ∀ n, c.Good (s n)
  le : ∀ n, a ⊆ s n
  tendsto : Tendsto (fun n => c.rank (s n)) U (𝓝 (c.rank a))

lemma over_bundle {T : I → Type} [∀ i, Finite (T i)]
    {a : (i : I) → Set (T i → X)} {s : N → (i : I) → Set (T i → X)}
    (h : ∀ i, c.Over U (a i) (s · i)) :
    c.Over U (bundleSet a) (fun n => bundleSet (s n)) where
  good := c.bundle fun i => (h i).good
  valid n := c.bundle fun i => (h i).valid n
  le n _ hx i := (h i).le n (hx i)
  tendsto := by
    let := Fintype.ofFinite I
    rw [c.bundle_rank (fun i => (h i).good)]
    have hh : ∀ n, c.rank (bundleSet (s n)) = ∑ i, c.rank (s n i) :=
      fun n => c.bundle_rank (fun i => (h i).valid n)
    simp_rw [hh]
    exact tendsto_finsetSum _ (fun i _ => (h i).tendsto)

variable {a : Set (I → X)} {s : N → Set (I → X)}

lemma Over.bound (h : c.Over U a s) {a' : Set (J → X)} {s' : N → Set (J → X)}
    (ga : c.Good a') (gs : ∀ n, c.Good (s' n)) (hl : ∀ n, a' ⊆ s' n)
    (hi : ∀ n, c.rank (s' n) - c.rank a' ≤ c.rank (s n) - c.rank a) :
    c.Over U a' s' := by
  refine ⟨ga, gs, hl, ?_⟩
  have h0 : Tendsto (fun n => c.rank (s n) - c.rank a) U (𝓝 0) := by
    simpa using h.tendsto.sub_const (c.rank a)
  have h1 := squeeze_zero (fun n => sub_nonneg.mpr (ga.mono (gs n) (hl n))) hi h0
  simpa using h1.add_const (c.rank a')

lemma Over.image (h : c.Over U a s) (p : Pen K I J) :
    c.Over U (p.write '' a) (fun n => p.write '' s n) :=
  h.bound (h.good.image _) (fun n => (h.valid n).image _) (fun n => Set.image_mono (h.le n))
    (fun n => h.good.delta_image (h.valid n) (h.le n) _)

lemma Over.kernel (h : c.Over U a s) (p : Pen K I J) :
    c.Over U (p.kernel a) (fun n => p.kernel (s n)) :=
  h.bound (h.good.kernel _) (fun n => (h.valid n).kernel _) (fun n _ hx => ⟨h.le n hx.1, hx.2⟩)
    (fun n => h.good.delta_kernel (h.valid n) (h.le n) _)

lemma Good.over (h : c.Good a) : c.Over U a (fun _ => a) :=
  ⟨h, fun _ => h, fun _ => le_rfl, tendsto_const_nhds⟩

end Carpet

namespace Bridge

variable {N : Type} {c : Carpet K X} {d : Carpet K Y} {f : ℝ}

/-- Extend a PP comparison to specified limits of approximations from above. -/
def close (b : Bridge c d f) (U : Filter N) [U.NeBot] : Bridge c d f where
  Rel a a' := ∃ s s', (∀ n, b.Rel (s n) (s' n)) ∧ c.Over U a s ∧ d.Over U a' s'
  valid := by
    rintro I _ a a' ⟨s, s', h, g, g'⟩
    refine ⟨g.good, g'.good, tendsto_nhds_unique g'.tendsto ?_⟩
    simp_rw [fun n => (h n).rank]
    exact g.tendsto.mul_const _
  bund := by
    intro I _ T _ a a' h
    choose s s' hs g g' using h
    exact ⟨fun n => bundleSet (s · n), fun n => bundleSet (s' · n),
      fun n => b.bund (hs · n), Carpet.over_bundle g, Carpet.over_bundle g'⟩
  pen := by
    rintro I J _ _ a a' ⟨s, s', h, g, g'⟩ p
    exact ⟨⟨_, _, fun n => (h n).image p, g.image p, g'.image p⟩,
      _, _, fun n => (h n).kernel p, g.kernel p, g'.kernel p⟩

theorem Rel.close {b : Bridge c d f} {I : Type} [Finite I] {a : Set (I → X)} {a' : Set (I → Y)}
    (h : b.Rel a a') (U : Filter N) [U.NeBot] : (b.close U).Rel a a' :=
  ⟨_, _, fun _ => h, h.left.over, h.right.over⟩

end Bridge
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
