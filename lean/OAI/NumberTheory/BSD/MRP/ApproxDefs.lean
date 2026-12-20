module

public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.MRP
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] [C.Full]
variable {I J I' J' : Type*}

def Approximates (A : I → C.Obj) (B : J → C.Obj)
    (X : ∀ i j, (A i ⊗ₒ B j).Cut) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (U : Fin m → ∀ i, (A i).Cut) (V : Fin m → ∀ j, (B j).Cut),
    ∀ i j, dist (X i j) (⨅ k, (U k i).cross (V k j)) ≤ ε * (A i ⊗ₒ B j).vol

def Approximable (A : I → C.Obj) (B : J → C.Obj)
    (X : ∀ i j, (A i ⊗ₒ B j).Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m, Approximates A B X m ε

-- Elementary top identities locally to make this file independent of
-- the rest of Tensor cut API.
omit [C.Full] in
private theorem top_tensor_top (X Y : C.Obj) :
    (⊤ : X.Cut).tens (⊤ : Y.Cut) = ⊤ := by
  let e (Z : C.Obj) : (⊤ : Z.Cut).sub ≅ₒ Z := ⟨(⊤ : Z.Cut).incl,
    (⊤ : Z.Cut).incl_injective, Hom.range_eq_top.mp (Cut.range_incl _)⟩
  exact Hom.range_eq_top.mpr ((e X).tens (e Y)).bijective.2

omit [C.Full] in
private theorem top_cross (X : C.Obj) {Y : C.Obj} (V : Y.Cut) :
    (⊤ : X.Cut).cross V = ⊤ := by rw [Cut.cross, top_tensor_top, top_sup_eq]

omit [C.Full] in
private theorem cross_top {X : C.Obj} (U : X.Cut) (Y : C.Obj) :
    U.cross (⊤ : Y.Cut) = ⊤ := by rw [Cut.cross, top_tensor_top, sup_top_eq]

variable {A : I → C.Obj} {B : J → C.Obj}
variable {X Y : ∀ i j, (A i ⊗ₒ B j).Cut}
variable {m n : ℕ} {ε δ : ℝ}

namespace Approximates

theorem of_finite {K : Type*} [Finite K] (hm : Nat.card K = m)
    (U : K → ∀ i, (A i).Cut) (V : K → ∀ j, (B j).Cut)
    (h : ∀ i j, dist (X i j) (⨅ k, (U k i).cross (V k j)) ≤ ε * (A i ⊗ₒ B j).vol) :
    Approximates A B X m ε := by
  subst m
  let e := (Finite.equivFin K).symm
  refine ⟨fun k => U (e k), fun k => V (e k), fun i j => ?_⟩
  rw [e.iInf_comp (g := fun k => (U k i).cross (V k j))]
  exact h i j

theorem cross (U : ∀ i, (A i).Cut) (V : ∀ j, (B j).Cut) :
    Approximates A B (fun i j => (U i).cross (V j)) 1 0 := by
  refine ⟨fun _ => U, fun _ => V, fun i j => ?_⟩
  rw [iInf_const, dist_self, zero_mul]

theorem top (hε : 0 ≤ ε) :
    Approximates A B (fun _ _ => ⊤) m ε := by
  refine ⟨fun _ _ => ⊤, fun _ _ => ⊤, fun i j => ?_⟩
  simp only [top_cross, iInf_top, dist_self]
  exact mul_nonneg hε (Obj.vol_nonneg _)

theorem mono_error (h : Approximates A B X m ε) (hε : ε ≤ δ) :
    Approximates A B X m δ := by
  obtain ⟨U, V, h⟩ := h
  exact ⟨U, V, fun i j => (h i j).trans (mul_le_mul_of_nonneg_right hε (Obj.vol_nonneg _))⟩

theorem inf (h : Approximates A B X m ε) (g : Approximates A B Y n δ) :
    Approximates A B (fun i j => X i j ⊓ Y i j) (m + n) (ε + δ) := by
  obtain ⟨U, V, h⟩ := h
  obtain ⟨U', V', g⟩ := g
  refine of_finite (by simp) (Sum.elim U U') (Sum.elim V V') (fun i j => ?_)
  rw [add_mul, iInf_sum]
  refine le_trans ?_ (add_le_add (h i j) (g i j))
  rw [dist_eq_d1, dist_eq_d1, dist_eq_d1]
  exact d1_inf_le ..

theorem mono_size (h : Approximates A B X m ε) (hm : m ≤ n) :
    Approximates A B X n ε := by
  simpa only [inf_top_eq, Nat.add_sub_of_le hm, add_zero] using
    h.inf (top (m := n - m) le_rfl)

theorem mono (h : Approximates A B X m ε) (hm : m ≤ n) (hε : ε ≤ δ) :
    Approximates A B X n δ :=
  (h.mono_size hm).mono_error hε

theorem reindex (h : Approximates A B X m ε) (s : I' → I) (t : J' → J) :
    Approximates (fun i => A (s i)) (fun j => B (t j)) (fun i j => X (s i) (t j)) m ε := by
  obtain ⟨U, V, h⟩ := h
  exact ⟨fun k i => U k (s i), fun k j => V k (t j), fun i j => h (s i) (t j)⟩

theorem approximable (h : Approximates A B X m 0) :
    Approximable A B X :=
  fun _ hε => ⟨m, h.mono_error hε.le⟩

/-- Combine approximations in a finite collection of slots. Mismatched slots
receive the top cut (and in the applications, do not actually interact). -/
theorem of_slots_top {σ : Type*} [Finite σ]
    {A : σ × I → C.Obj} {B : σ × J → C.Obj}
    {X : ∀ i j, (A i ⊗ₒ B j).Cut} (hε : 0 ≤ ε)
    (same : ∀ s, Approximates (fun i => A (s, i)) (fun j => B (s, j))
      (fun i j => X (s, i) (s, j)) m ε)
    (other : ∀ i j, i.1 ≠ j.1 → X i j = ⊤) :
    Approximates A B X (Nat.card σ * m) ε := by
  classical
  choose U V h using same
  -- Index all cuts from slots at once; unrelated factors receive top.
  let L (k : σ × Fin m) (i : σ × I) : (A i).Cut :=
    if k.1 = i.1 then U i.1 k.2 i.2 else ⊤
  let R (k : σ × Fin m) (j : σ × J) : (B j).Cut :=
    if k.1 = j.1 then V j.1 k.2 j.2 else ⊤
  refine of_finite (by rw [Nat.card_prod, Nat.card_fin]) L R ?_
  rintro ⟨s, i⟩ ⟨t, j⟩
  by_cases e : s = t
  · subst t
    have eq : (⨅ k, (L k (s, i)).cross (R k (s, j))) =
        (⨅ k, (U s k i).cross (V s k j)) := by
      apply le_antisymm
      · refine le_iInf (fun k => iInf_le_of_le (s, k) ?_)
        simp only [L, R, ↓reduceIte, le_refl]
      · refine le_iInf (fun k => iInf_le_of_le k.2 ?_)
        by_cases e : k.1 = s <;>
          simp only [L, R, e, ↓reduceIte, top_cross, le_refl, le_top]
    rw [eq]
    exact h s i j
  · have eq (k) : (L k (s, i)).cross (R k (t, j)) = ⊤ := by
      by_cases a : k.1 = s
      · have b : k.1 ≠ t := a ▸ e
        simp only [R, ite_eq_right b, cross_top]
      · simp only [L, ite_eq_right a, top_cross]
    rw [other _ _ e]
    simp only [eq, iInf_top, dist_self]
    exact mul_nonneg hε (Obj.vol_nonneg _)

end Approximates

namespace Approximable

theorem cross (U : ∀ i, (A i).Cut) (V : ∀ j, (B j).Cut) :
    Approximable A B (fun i j => (U i).cross (V j)) :=
  (Approximates.cross U V).approximable

theorem top : Approximable A B (fun _ _ => ⊤) :=
  (Approximates.top (m := 0) le_rfl).approximable

theorem inf (h : Approximable A B X) (g : Approximable A B Y) :
    Approximable A B (fun i j => X i j ⊓ Y i j) := by
  intro ε hε
  obtain ⟨m, hm⟩ := h _ (half_pos hε)
  obtain ⟨n, hn⟩ := g _ (half_pos hε)
  exact ⟨_, (hm.inf hn).mono_error (add_halves ε).le⟩

theorem reindex (h : Approximable A B X) (s : I' → I) (t : J' → J) :
    Approximable (fun i => A (s i)) (fun j => B (t j)) (fun i j => X (s i) (t j)) := by
  intro ε hε
  obtain ⟨m, hm⟩ := h _ hε
  exact ⟨m, hm.reindex s t⟩

/-- Common complexity over finitely many cuts on the same pairs. -/
theorem exists_forall {Ω : Type*} [Finite Ω]
    {X : Ω → ∀ i j, (A i ⊗ₒ B j).Cut}
    (h : ∀ r, Approximable A B (X r)) (hε : 0 < ε) :
    ∃ m, ∀ r, Approximates A B (X r) m ε := by
  choose m hm using fun r => h r _ hε
  obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
  exact ⟨n, fun r => (hm r).mono_size (hn ⟨r, rfl⟩)⟩

end Approximable

end OAI.NumberTheory.BSD.MRP
