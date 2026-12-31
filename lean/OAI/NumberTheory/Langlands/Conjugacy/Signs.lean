module

public import OAI.NumberTheory.Langlands.Conjugacy.Free
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Two-orbit argument at finite level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Conjugacy

variable {G : Type*} [Group G]

/-- Two indicators and their translates synchronize conjugation at a quotient. -/
private lemma sync {X D : Type*} [Group X] [Group D] (r : X →* D)
    (moves : X → Bool → D → Prop)
    (left : ∀ a b i d, ¬ moves b i d → (moves (a * b) i d ↔ moves a i d))
    (right : ∀ a b i d, ¬ moves a i d → (moves (a * b) i d ↔ moves b i d))
    (conj : ∀ a b i d, moves (a * b * a⁻¹) i d ↔ moves b i ((r a)⁻¹ * d))
    (δ : ∀ i, ∃ b, ∀ j d, moves b j d ↔ j = i ∧ d = 1)
    (moves_inv : ∀ x i d, moves x⁻¹ i d ↔ moves x i d)
    (f g : G →* X) (hf : Function.Surjective f)
    (h : ∀ z, IsConj (f z) (g z) ∨ IsConj (f z)⁻¹ (g z)) :
    ∃ a, ∀ z, r (g z) = r (a * f z * a⁻¹) := by
  have matchMoves (z) : ∃ a, ∀ i d, moves (a * f z * a⁻¹) i d ↔ moves (g z) i d := by
    rcases h z with h|h
    · obtain ⟨a, ha⟩ := isConj_iff.mp h
      exact ⟨a, fun _ _ => by rw [ha]⟩
    · obtain ⟨a, ha⟩ := isConj_iff.mp h
      exact ⟨a, fun _ _ => by rw [← ha, conj, conj, moves_inv]⟩
  let mark (i : Bool) (x : X) (d : D) := ∀ j c, moves x j c ↔ j = i ∧ c = d
  have cm {i x d} (hx : mark i x d) (a : X) : mark i (a * x * a⁻¹) (r a * d) := by
    intro j c
    rw [conj, hx, inv_mul_eq_iff_eq_mul]
  have get (i : Bool) : ∃ x a, mark i (f x) 1 ∧ mark i (g x) (r a) := by
    obtain ⟨b, hb⟩ := δ i
    obtain ⟨x, rfl⟩ := hf b
    obtain ⟨a, ha⟩ := matchMoves x
    exact ⟨x, a, hb, fun j d => by simpa only [ha, mul_one] using cm hb a j d⟩
  obtain ⟨x, a, fx, gx⟩ := get false
  obtain ⟨y, b, fy, gy⟩ := get true
  have pair {p : G →* X} {d e : D} (hx : mark false (p x) d) (hy : mark true (p y) e)
      (z : G) (i : Bool) (c : D) :
      moves (p (x * (z * y * z⁻¹))) i c ↔ c = if i then r (p z) * e else d := by
    rw [map_mul, map_mul, map_mul, map_inv]
    cases i
    · rw [left, hx]; simp
      rw [cm hy]; simp
    · rw [right, cm hy]; simp
      rw [hx]; simp
  have eq (z : G) : r (g z) * r b = r a * r (f z) := by
    obtain ⟨w, hw⟩ := matchMoves (x * (z * y * z⁻¹))
    have eq' (i : Bool) :
        (if i then r (g z) * r b else r a) =
          r w * (if i then r (f z) * 1 else 1) := by
      rw [← inv_mul_eq_iff_eq_mul, ← pair fx fy, ← conj, hw, pair gx gy]
    have e : r a = r w := by simpa using eq' false
    simpa [← e] using eq' true
  have e : r b = r a := by simpa using eq 1
  exact ⟨a, fun z => by rw [map_mul, map_mul, map_inv, ← eq z, e, mul_inv_cancel_right]⟩

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

/-- With independent square classes the signs vary independently. To enlarge the
fixed set by one root, use motions moving a product and its multiple by that root. -/
private lemma move {ι : Type*} (x : ι → F) (r : ι → Ω)
    (hx : ∀ s : Finset ι, s.Nonempty → ∀ a : F, a ^ 2 ≠ ∏ i ∈ s, x i)
    (hr : ∀ i, r i ^ 2 = algebraMap F Ω (x i))
    (t s : Finset ι) (hs : s.Nonempty) (hd : Disjoint t s) :
    ∃ g : Gal(Ω/F), (∀ i ∈ t, g (r i) = r i) ∧ g (∏ i ∈ s, r i) ≠ ∏ i ∈ s, r i := by
  classical
  have sq (s : Finset ι) : (∏ i ∈ s, r i) ^ 2 = algebraMap F Ω (∏ i ∈ s, x i) := by
    simp only [← Finset.prod_pow, hr, map_prod]
  have sign (g : Gal(Ω/F)) (a : Ω) {b : F} (ha : a ^ 2 = algebraMap F Ω b) :
      g a ≠ a → g a = -a :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (show g a ^ 2 = a ^ 2 by
      rw [← map_pow, ha, g.commutes])).resolve_left
  induction t using Finset.induction_on generalizing s with
  | empty =>
      by_contra! h
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
        (fun g => h g (by simp))
      apply hx s hs a (algebraMap F Ω |>.injective _)
      rw [map_pow, ha, sq]
  | @insert i t hit ih =>
      obtain ⟨his, hd⟩ := Finset.disjoint_insert_left.mp hd
      simp only [Finset.forall_mem_insert]
      obtain ⟨g, hg, gs⟩ := ih s hs hd
      by_cases gi : g (r i) = r i
      · exact ⟨g, ⟨gi, hg⟩, gs⟩
      obtain ⟨h, hh, hm⟩ := ih (insert i s) (Finset.insert_nonempty ..)
        (Finset.disjoint_insert_right.mpr ⟨hit, hd⟩)
      rw [Finset.prod_insert his, map_mul] at hm
      by_cases hi : h (r i) = r i
      · exact ⟨h, ⟨hi, hh⟩, fun he => hm (by rw [he, hi])⟩
      have hi := sign h _ (hr i) hi
      have hs : h (∏ j ∈ s, r j) = ∏ j ∈ s, r j := by
        by_contra hn
        exact hm (by rw [hi, sign h _ (sq s) hn, neg_mul_neg])
      refine ⟨g * h, ⟨?_, fun j hj => ?_⟩, ?_⟩
      · rw [AlgEquiv.mul_apply, hi, map_neg, sign g _ (hr i) gi, neg_neg]
      · rw [AlgEquiv.mul_apply, hh j hj, hg j hj]
      · rwa [AlgEquiv.mul_apply, hs]

variable (F) [NumberField F] [IsAlgClosed Ω]
variable {k : Type*} [Field k] [NumberField k]
  [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] [Normal k F]

lemma level_pm (f g : G →* Gal(Ω/k)) (hf : Function.Surjective f)
    (h : ∀ z, IsConj (f z) (g z) ∨ IsConj (f z)⁻¹ (g z)) :
    ∃ a, ∀ z, (g z).restrictNormal F = (a * f z * a⁻¹).restrictNormal F := by
  classical
  let := AlgEquiv.fintype k F
  obtain ⟨x, hx⟩ := independent_pair (F := F) k
  let y : Bool × Gal(F/k) → F := fun i => i.2 (x i.1)
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (y i)) two_pos
  let p := AlgEquiv.restrictNormalHom (F := k) (K₁ := Ω) F
  refine sync p (fun g i d => g (r (i, d)) ≠ r (i, d)) ?_ ?_ ?_ ?_ ?_ f g hf h
  · intro a b i d hb
    rw [AlgEquiv.mul_apply, not_ne_iff.mp hb]
  · intro a b i d ha
    rw [AlgEquiv.mul_apply]
    rw [ne_eq, ne_eq, ← a.injective.eq_iff (a := b (r (i, d))), not_ne_iff.mp ha]
  · intro a b i d
    have e : (a⁻¹ (r (i, d))) ^ 2 = r (i, (p a)⁻¹ * d) ^ 2 := by
      rw [← map_pow, hr, hr, ← map_inv, ← AlgEquiv.restrictNormal_commutes]
      rfl
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ne_eq, ← a⁻¹.injective.eq_iff,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
    · rw [h]
    · rw [h, map_neg, neg_inj]
  · intro i
    obtain ⟨a, ha, hi⟩ := move y r hx hr (Finset.univ.erase (i, 1)) {(i, 1)}
      (Finset.singleton_nonempty _) (by simp)
    rw [Finset.prod_singleton] at hi
    refine ⟨a.restrictScalars k, fun j d => ⟨fun h => ?_, ?_⟩⟩
    · apply Prod.mk.inj
      by_contra hn
      exact h (ha _ (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩))
    · rintro ⟨rfl, rfl⟩
      exact hi
  · intro a i d
    rw [ne_eq, ← a.injective.eq_iff, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    exact not_congr eq_comm

lemma level (f g : G →* Gal(Ω/k)) (hf : Function.Surjective f)
    (h : ∀ z, IsConj (f z) (g z)) :
    ∃ a, ∀ z, (g z).restrictNormal F = (a * f z * a⁻¹).restrictNormal F :=
  level_pm F f g hf fun z => Or.inl (h z)

end OAI.NumberTheory.Langlands.Conjugacy
