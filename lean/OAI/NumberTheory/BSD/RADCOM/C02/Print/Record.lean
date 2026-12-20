module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bare

/-!
# Record points and controlled permutations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil.T Stamp Layout Filter
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {K : Type} [Field K] {I : Type 1} {u : Ultrafilter I}

theorem record_rel {R : Type} [Finite R] (v : Plane) (s : ℝ) (p : Plane) (x y : R) :
    (record K R v s).view.rel p x y ↔ (p = 0 ∨ p = v → x = y) :=
  or_imp.symm

theorem record_T {R : Type} [Finite R] [d : DecidableEq R] (v : Plane) (s : ℝ) (x y : R) :
    (record K R v s).T x y = if x = y then 1 else 0 := by
  cases Subsingleton.elim d (Classical.typeDecidableEq R)
  exact Matrix.one_apply

theorem Near.record {A : I → Type} [∀ i, Finite (A i)]
    {v : I → Plane} (hv : Tendsto v u (𝓝 0)) (s : I → ℝ) :
    Near u (fun i => Print.record K (A i) (v i) (s i)) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with i hi p ⟨x, y, h⟩
  rw [record_rel] at h
  rcases (Classical.not_imp.mp h).1 with rfl | rfl
  · simpa using hε.le
  · simpa using hi.le

theorem record_shows {R : Type} [Finite R] (v : Plane) (s : ℝ) :
    Shows (record K R v s) := by
  intro a b x y hx hy h
  rw [record_rel] at h
  simp only [record_T, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx hy
  exact hx.trans ((h (.inl rfl)).trans hy.symm)

/-- If the row is visible at zero, adjoining a wire at zero and controlling
its value doesn't change the represented tensor up to a relabeling on support. -/
theorem Shows.copy_wire {R B : Type} [Finite B] {x : Gen K R}
    (hx : Shows x) (f : R → (B ≃ B)) :
    Copy ((x.prod (Gen.wire K B 0)).rows (fun (a, b) => (a, (f a).symm b)))
      (x.prod (Gen.wire K B 0)) := by
  refine ⟨{z : R × x.X // x.T z.1 z.2 ≠ 0} × B,
      fun (z,b) => (z.1.2,b), fun (z,b) => (z.1.2, f z.1.1 b), ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro p ⟨⟨⟨r, u⟩, h⟩, b⟩ ⟨⟨⟨r', u'⟩, h'⟩, b'⟩
    change x.view.rel p u u' ∧ (p = 0 → b = b') ↔
      x.view.rel p u u' ∧ (p = 0 → f r b = f r' b')
    refine and_congr_right fun hrel => imp_congr_right ?_
    rintro rfl
    rw [hx r r' _ _ h h' hrel, EmbeddingLike.apply_eq_iff_eq]
  · rintro ⟨r, b⟩ ⟨⟨⟨r', u⟩, h'⟩, b'⟩
    change x.T r u * (1 : Matrix B B K) ((f r).symm b) b' =
      x.T r u * (1 : Matrix B B K) b (f r' b')
    by_cases h : x.T r u = 0
    · simp [h]
    · rw [hx r r' _ _ h h' (x.view.refl ..)]
      simp only [Matrix.one_apply, Equiv.symm_apply_eq]
  · rintro ⟨r, b⟩ ⟨u, b'⟩ h
    change x.T r u * _ ≠ 0 at h
    exact ⟨(⟨(r, u), left_ne_zero_of_mul h⟩, b'), rfl⟩
  · rintro ⟨r, b⟩ ⟨u, b'⟩ h
    change x.T r u * _ ≠ 0 at h
    exact ⟨(⟨(r, u), left_ne_zero_of_mul h⟩, (f r).symm b'),
      Prod.ext rfl ((f r).apply_symm_apply b')⟩


namespace Printer

variable [Nonempty I] {τ : Type} [CharZero K] {S : Setup K I} {D : Decor τ}
variable (F : Printer S D) [F.Ink] {A B : Rows I}

theorem perm_ctrl_o (p : ∀ i, A i → (B i ≃ B i))
    {x : Slip K A} (hx : Near S.u x) (h : ∀ᶠ i in S.u, Shows (x i)) :
    F.perm (ctrl (A := A) (B := B) p) (F.prod (F.deck A x) (F.X B).o) =
      F.prod (F.deck A x) (F.X B).o := by
  rw [← Ink.deck_wire, ← Ink.deck_prod hx .wire,
    ← Ink.deck_perm _ (hx.prod .wire)]
  exact F.deck_copy ((hx.prod .wire).rows _) (hx.prod .wire)
    (h.mono fun _ hi => hi.copy_wire _)

variable {v : I → Plane}

theorem perm_tape (hv : Tendsto v S.u (𝓝 0)) (s) (g : A.Gate B) :
    F.perm g (F.tape A v s) = F.tape B v s := by
  unfold tape
  rw [← Ink.deck_perm _ (.record hv _)]
  symm
  refine F.deck_iso (.record hv _) (.of_forall fun i =>
    ⟨(g i).symm, ?_, fun _ => rfl, ?_⟩)
  · intro z x y
    change _ ↔ (record K (A i) (v i) (s i)).view.rel _ _ _
    rw [record_rel, record_rel]
    exact imp_congr_right fun _ => (g i).symm.injective.eq_iff.symm
  · intro x y
    change _ = (record K (A i) _ _).T _ _
    simp only [record_T]
    exact if_congr (g i).symm.injective.eq_iff.symm rfl rfl


theorem prod_tape (hv : Tendsto v S.u (𝓝 0)) (s t) :
    F.prod (F.tape A v s) (F.tape B v t) = F.tape (A.prod B) v (s + t) := by
  unfold tape
  rw [← Ink.deck_prod (.record hv _) (.record hv _)]
  symm
  refine F.deck_iso (.record hv _) (.of_forall fun i =>
    ⟨Equiv.refl _, ?_, fun _ => ?_, ?_⟩)
  · rintro p ⟨a, b⟩ ⟨c, d⟩
    change _ ↔ (record K _ (v i) (s i)).view.rel p a c ∧
      (record K _ (v i) (t i)).view.rel p b d
    rw [record_rel, record_rel, record_rel, Prod.mk.injEq, imp_and]
  · change 0 + (s i + t i) = (0 + s i) + (0 + t i)
    simp
  · rintro ⟨a, b⟩ ⟨c, d⟩
    change _ = (record K _ _ _).T a c * (record K _ _ _).T b d
    simp [record_T, ite_and]
    split_ifs <;> rfl

theorem tape_zero (A : Rows I) : F.tape A 0 0 = (F.X A).o := by
  unfold tape
  rw [← Ink.deck_wire]
  symm
  refine F.deck_iso .wire (.of_forall fun i =>
    ⟨Equiv.refl _, ?_, fun _ => (add_zero _).symm, fun _ _ => rfl⟩)
  intro p x y
  rw [record_rel]
  exact imp_congr (or_self _).symm.to_iff .rfl


open OAI.NumberTheory.HeckeWeil.G
variable [F.Core]

theorem act_ctrl_zero (p : ∀ i, A i → (B i ≃ B i)) {x : Slip K A}
    (hx : Near S.u x) (h : ∀ᶠ i in S.u, Shows (x i)) (lit : F.Lit (F.deck A x)) :
    (Mark.base F.W).act (ctrl (A := A) (B := B) p) (F.point (F.deck A x) ⊗ᵍ 0) =
      F.point (F.deck A x) ⊗ᵍ 0 := by
  have he := (F.point_perm _ (F.lit_prod lit (F.lit_o B))).symm.trans
    (congrArg F.point (F.perm_ctrl_o p hx h))
  rwa [F.point_prod lit (F.lit_o B), F.point_o] at he

theorem act_tapes (hv : Tendsto v S.u (𝓝 0)) {s t} (hx : F.Lit (F.tape A v s))
    (hy : F.Lit (F.tape B v t)) (g : (A.prod B).Gate (A.prod B)) :
    (Mark.base F.W).act g (F.point (F.tape A v s) ⊗ᵍ F.point (F.tape B v t)) =
      F.point (F.tape A v s) ⊗ᵍ F.point (F.tape B v t) := by
  rw [← F.point_prod hx hy, ← F.point_perm g (F.lit_prod hx hy),
    F.prod_tape hv, F.perm_tape hv]

end Printer
end OAI.NumberTheory.BSD.RADCOM.Print
