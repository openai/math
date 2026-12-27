module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs

/-!
# Working with the slot congruence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] {X : C} {I : Type}

lemma eq_of_absorb {M P : LM I (End X)} (h : M * P = M) {x y : Series I X}
    (k : P.act x = P.act y) : M.act x = M.act y := by
  rw [← h, LM.act_mul, LM.act_mul, k]

namespace Net

variable [Length C] [Fintype I] {N : Net I X} {e f g : Edge I} {r s t : ℝ} {x y z u : Series I X}

lemma same_iff (a : ℝ) :
    N.Same e r x y ↔ (N.wr e r a).act x = (N.wr e r a).act y :=
  ⟨eq_of_absorb (N.common ..), eq_of_absorb (N.common ..)⟩

namespace Same

lemma refl (x) : N.Same e r x x := rfl

lemma symm (h : N.Same e r x y) : N.Same e r y x := Eq.symm h

lemma trans (h : N.Same e r x y) (k : N.Same e r y z) : N.Same e r x z := Eq.trans h k

lemma add (h : N.Same e r x y) (k : N.Same e r z u) : N.Same e r (x + z) (y + u) := by
  rw [Same, map_add, map_add, h, k]

lemma neg (h : N.Same e r x y) : N.Same e r (-x) (-y) := by rw [Same, map_neg, map_neg, h]

lemma sub (h : N.Same e r x y) (k : N.Same e r z u) : N.Same e r (x - z) (y - u) := by
  rw [Same, map_sub, map_sub, h, k]

lemma add_zero (h : N.Same e r x 0) (k : N.Same e r y 0) : N.Same e r (x + y) 0 := by
  simpa using h.add k

lemma sub_zero (h : N.Same e r x 0) (k : N.Same e r y 0) : N.Same e r (x - y) 0 := by
  simpa using h.sub k

lemma down (h : N.Same e r x y) (le : s ≤ r) : N.Same e s x y :=
  eq_of_absorb (N.shrink le ..) h

lemma rev (h : N.Same e r x y) : N.Same e.rev r x y :=
  eq_of_absorb (N.rev ..) h

lemma eq_wr (h : N.Same e r x y) (a) :
    (N.wr e r a).act x = (N.wr e r a).act y :=
  (same_iff a).mp h

lemma eq_wr_zero (h : N.Same e r x 0) (a) : (N.wr e r a).act x = 0 := by
  rw [h.eq_wr, map_zero]

lemma wr (h : N.Same f s x y) (away : f.Away e.i) (r a) :
    N.Same f s ((N.wr e r a).act x) ((N.wr e r a).act y) := by
  rw [Same, ← LM.act_mul, ← LM.act_mul]
  exact eq_of_absorb (N.leaf away ..) h

lemma wr_zero (h : N.Same f s x 0) (away : f.Away e.i) (r a) :
    N.Same f s ((N.wr e r a).act x) 0 := by
  simpa using h.wr away r a

end Same

lemma same_iff_sub : N.Same e r x y ↔ N.Same e r (x - y) 0 := by
  simp [Same, sub_eq_zero]

lemma same_wr (N : Net I X) (e r a x) : N.Same e r ((N.wr e r a).act x) x := by
  rw [Same, ← LM.act_mul, N.common]

namespace Transport

/-- Move a restriction relation to the other edge by rewriting. -/
lemma pivot (k : N.Transport e f g r s t) (h : N.Same g t x y) (a) :
    N.Same f s ((N.wr e r a).act x) ((N.wr e r a).act y) := by
  rw [Same, ← LM.act_mul, ← LM.act_mul]
  exact eq_of_absorb (k _ _ _) h

lemma pivot_zero (k : N.Transport e f g r s t) (h : N.Same g t x 0) (a) :
    N.Same f s ((N.wr e r a).act x) 0 := by
  simpa using k.pivot h a

end Transport

lemma transport_iff_pivot :
    N.Transport e f g r s t ↔ ∀ ⦃x y⦄, N.Same g t x y → ∀ a,
      N.Same f s ((N.wr e r a).act x) ((N.wr e r a).act y) := by
  refine ⟨fun k _ _ => k.pivot, ?_⟩
  intro h a b c
  apply LM.act_ext
  intro x
  simp only [LM.act_mul]
  exact (h (N.same_wr _ _ _ x) a).eq_wr _

/-- Two-edge projection respects restriction on both edges. -/
lemma two_absorb {r₁ s₁} (away : f.Away e.i) (hr : r₁ ≤ r) (hs : s₁ ≤ s) (a b c d) :
    N.wr f s₁ b * N.wr e r₁ a * (N.wr f s d * N.wr e r c) =
      N.wr f s₁ b * N.wr e r₁ a :=
  absorb_mul (absorb (N.leaf away ..) (N.shrink hs ..)) (absorb_left _ (N.shrink hr ..))

lemma transport_iff (away : f.Away e.i) (a b c) :
    N.Transport e f g r s t ↔
      N.wr f s b * N.wr e r a * N.wr g t c = N.wr f s b * N.wr e r a :=
  ⟨fun h => h _ _ _, fun h _ _ _ =>
    absorb (absorb (two_absorb away le_rfl le_rfl ..) h) (N.common ..)⟩

lemma Transport.mono {r₁ s₁ t₂} (h : N.Transport e f g r s t)
    (away : f.Away e.i) (hr : r₁ ≤ r) (hs : s₁ ≤ s) (ht : t ≤ t₂) :
    N.Transport e f g r₁ s₁ t₂ :=
  fun _ _ _ =>
    absorb (absorb (two_absorb away hr hs _ _ 0 0) (h 0 0 0)) (N.shrink ht ..)

lemma Transport.rev (h : N.Transport e f g r s t) (away : e.rev.Away f.j) :
    N.Transport f.rev e.rev g.rev s r t := by
  intro a b c
  have H : N.wr e.rev r b * N.wr f.rev s a * (N.wr f s 0 * N.wr e r 0)
      = N.wr e.rev r b * N.wr f.rev s a :=
    absorb_mul
      (absorb_left _ (N.rev f.rev s a 0))
      (absorb (N.leaf (e := f.rev) away ..) (N.rev ..))
  exact absorb (absorb H (h 0 0 0)) (N.rev ..)

namespace Preserves

variable {M P : LM I (End X)}

lemma map_zero (h : N.Preserves M) (k : N.Same e r x 0) :
    N.Same e r (M.act x) 0 := by
  simpa using h k

lemma zero : N.Preserves 0 := by
  intro e r x y _
  simp [Same]

lemma one : N.Preserves 1 := by
  intro e r x y h
  simpa using h

lemma add (h : N.Preserves M) (k : N.Preserves P) : N.Preserves (M + P) := by
  intro e r x y l
  simpa using (h l).add (k l)

lemma sub (h : N.Preserves M) (k : N.Preserves P) : N.Preserves (M - P) := by
  intro e r x y l
  simpa using (h l).sub (k l)

lemma mul (h : N.Preserves M) (k : N.Preserves P) : N.Preserves (M * P) := by
  intro e r x y l
  simpa using h (k l)

lemma pow (h : N.Preserves M) (n : ℕ) : N.Preserves (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma eq (h : N.Preserves M) (e r a b) :
    N.wr e r a * M * N.wr e r b = N.wr e r a * M := by
  apply LM.act_ext
  intro x
  simp only [LM.act_mul]
  exact (h (N.same_wr _ _ _ x)).eq_wr _

end Preserves

lemma preserves_iff (M) :
    N.Preserves M ↔ ∀ e r, N.wr e r 0 * M * N.wr e r 0 = N.wr e r 0 * M := by
  refine ⟨fun h e r => h.eq .., ?_⟩
  intro h e r x y k
  rw [Same, ← LM.act_mul, ← LM.act_mul]
  exact eq_of_absorb (h e r) k

/-! ### Representatives supported in a band -/

open Filter

lemma out (N : Net I X) (e r a x) :
    ∀ᶠ v in N.supp ((N.wr e r a).act x), v e.i ∈ Set.Ico a (a + r) := by
  have : ∀ᶠ v in N.supp ((N.wr e r a).act x), v ∈ slab (ax e.i) a (a + r) := by
    rw [N.zone, ← LM.act_mul, N.range]
  simpa using this

lemma fix_wr {a} (hx : ∀ᶠ v in N.supp x, v e.i ∈ Set.Ico a (a + r)) :
    (N.wr e r a).act x = x := by
  have : (N.cut (slab (ax e.i) a (a + r))).act x = x := N.zone.mp (by simpa using hx)
  rw [← this, ← LM.act_mul, N.fix]

lemma Same.rewrite {a} (h : N.Same e r x y)
    (hy : ∀ᶠ v in N.supp y, v e.i ∈ Set.Ico a (a + r)) :
    (N.wr e r a).act x = y := by
  rw [h.eq_wr, fix_wr hy]

lemma Same.eq {a} (h : N.Same e r x y)
    (hx : ∀ᶠ v in N.supp x, v e.i ∈ Set.Ico a (a + r))
    (hy : ∀ᶠ v in N.supp y, v e.i ∈ Set.Ico a (a + r)) :
    x = y :=
  (fix_wr hx).symm.trans (h.rewrite hy)

lemma Same.eq_zero {a} (h : N.Same e r x 0)
    (hx : ∀ᶠ v in N.supp x, v e.i ∈ Set.Ico a (a + r)) : x = 0 :=
  (fix_wr hx).symm.trans (h.eq_wr_zero _)

lemma Same.map {M : LM I (End X)} {a} (h : N.Same e r x y) (hc : Commute (N.wr e r a) M) :
    N.Same e r (M.act x) (M.act y) := by
  rw [same_iff a, ← LM.act_mul, ← LM.act_mul, hc.eq, LM.act_mul, LM.act_mul, h.eq_wr]

lemma wr_nonpos (N : Net I X) (e a) (h : r ≤ 0) : N.wr e r a = 0 := by
  have : slab (ax e.i) a (a + r) = ⊥ := by
    ext; simp [Set.Ico_eq_empty_of_le (show a + r ≤ a from add_le_of_nonpos_right h)]
  rw [← N.range, this, N.cut_bot, zero_mul]

lemma same_nonpos (N : Net I X) (e x y) (h : r ≤ 0) : N.Same e r x y := by
  simp [Same, N.wr_nonpos e _ h]

/-- Upgrade a kernel-preservation identity to commutation,
when the rewrite output band is invariant. -/
lemma commute_wr {M : LM I (End X)} (level : N.Level M (ax e.i)) {a}
    (h : N.wr e r a * M * N.wr e r a = N.wr e r a * M) :
    Commute M (N.wr e r a) := by
  have comm : Commute M (N.cut (slab (ax e.i) a (a + r))) := by
    rw [slab, sdiff_eq, N.cut_inf, N.cut_compl]
    exact (level _).mul_right ((Commute.one_right _).sub_right (level _))
  generalize hp : N.wr e r a = P at *
  have hp1 : N.cut (slab (ax e.i) a (a + r)) * P = P := hp ▸ N.range ..
  calc
    M * P = M * (N.cut (slab (ax e.i) a (a + r)) * P) := by rw [hp1]
    _ = P * (M * (N.cut (slab (ax e.i) a (a + r)) * P)) := by
      rw [← mul_assoc M, comm.eq, ← mul_assoc, ← mul_assoc P, ← hp, N.fix]
    _ = P * M := by rw [hp1, ← mul_assoc, h]

lemma Preserves.commute_wr {M : LM I (End X)} (h : N.Preserves M)
    (level : N.Level M (ax e.i)) (r a) : Commute M (N.wr e r a) :=
  Net.commute_wr level (h.eq ..)

lemma commute_leaf (N : Net I X) (h : f.Away e.i) (k : e.Away f.i) (r s a b) :
    Commute (N.wr e r a) (N.wr f s b) :=
  commute_wr (N.spec k _ _) (N.leaf h ..)

end Net

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
