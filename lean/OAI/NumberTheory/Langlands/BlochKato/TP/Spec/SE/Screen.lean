module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cut

/-!
# Projection to finite plots

Sandwich rule: projecting z*x to an upper region, we can first restrict x to the
appropriate larger region using lower bounds on z.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι : Type} {X Y : Sky ι} {p : Page ι} {u : Ray ι} {b : ℝ} {x : X.R}

namespace Sky

def screen (X : Sky ι) (p : Page ι) : Cuts ι → (X.R →+ X.R)
  | [] => AddMonoidHom.id _
  | (u,b)::L => (X.slice p u b).comp (screen X p L)

variable (X) in
theorem screen_nil (p : Page ι) (x : X.R) : X.screen p [] x = x := rfl

variable (X) in
theorem screen_cons (p : Page ι) (u : Ray ι) (b : ℝ) (L : Cuts ι) (x : X.R) :
    X.screen p ((u,b)::L) x = X.slice p u b (X.screen p L x) := rfl

theorem Moves.screen {f : X.R →+* Y.R} (hf : Moves f)
    (p : Page ι) (L : Cuts ι) (x : X.R) :
    f (X.screen p L x) = Y.screen p L (f x) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [screen_cons, screen_cons, hf.slice, ih]

theorem Edge.screen (h : X.Edge p u b x) (L : Cuts ι) :
    X.Edge p u b (X.screen p L x) := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih.slice ..

theorem screen_slice (X : Sky ι) (p : Page ι) (L : Cuts ι) (u : Ray ι) (b : ℝ)
    (x : X.R) :
    X.screen p L (X.slice p u b x) = X.slice p u b (X.screen p L x) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [screen_cons, ih, slice_comm, screen_cons]

theorem screen_comm (X : Sky ι) (p : Page ι) (L L' : Cuts ι) (x : X.R) :
    X.screen p L (X.screen p L' x) = X.screen p L' (X.screen p L x) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [screen_cons, ih, screen_cons, screen_slice]

theorem screen_mem (X : Sky ι) (p : Page ι) {L : Cuts ι}
    (h : (u,b) ∈ L) (x : X.R) :
    X.Edge p u b (X.screen p L x) := by
  induction L with
  | nil => cases h
  | cons _ _ ih =>
    rcases List.mem_cons.mp h with rfl|hl
    · exact X.slice_lo ..
    · exact (ih hl).slice ..

theorem screen_has (X : Sky ι) (p : Page ι) (L : Cuts ι) (x : X.R) :
    X.has (plot p L) (X.screen p L x) :=
  (has_plot ..).mpr fun _ _ h => X.screen_mem p h x

theorem screen_kill {L : Cuts ι} (h : (u,b) ∈ L)
    (hx : X.Edge p (-u) (-b) x) :
    X.screen p L x = 0 :=
  (X.screen_mem p h x).conflict (hx.screen L)

theorem screen_fixed {L : Cuts ι} (h : ∀ v d, (v,d) ∈ L → X.Edge p v d x) :
    X.screen p L x = x := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    rw [screen_cons, ih (fun _ _ hm => h _ _ (List.mem_cons_of_mem _ hm))]
    exact (h _ _ (by simp)).fixed

/-- To replace x by its screening modulo an additive subgroup, it suffices
to absorb each exterior cut, including after other cuts. -/
theorem screen_absorb {L : Cuts ι} {H : AddSubgroup X.R}
    (h : ∀ v d, (v,d) ∈ L → ∀ L',
        X.screen p L' (X.slice p (-v) (-d) x) ∈ H) :
    x - X.screen p L x ∈ H := by
  induction L with
  | nil => rw [screen_nil, sub_self]; exact H.zero_mem
  | cons head L ih =>
    rcases head with ⟨v,d⟩
    rw [screen_cons, ← sub_add_sub_cancel x (X.screen p L x)]
    apply H.add_mem (ih (fun _ _ hm => h _ _ (List.mem_cons_of_mem _ hm)))
    rw [← slice_flip, ← screen_slice]
    exact h _ _ (by simp) _

/-- Sandwich: projecting z*x, we can first replace x by its projection to
a large enough box depending on lower bounds for z. -/
theorem screen_mul {L L' : Cuts ι} {z : X.R}
    (h : ∀ v d, (v,d) ∈ L' →
      ∃ b, (v,b) ∈ L ∧ X.Edge p (-v) (d-b) z)
    (x : X.R) :
    X.screen p L (z * x) = X.screen p L (z * X.screen p L' x) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  let H : AddSubgroup X.R := ((X.screen p L).comp (AddMonoidHom.mulLeft z)).ker
  change x - X.screen p L' x ∈ H
  apply screen_absorb
  intro v d hd M
  obtain ⟨b,hb,hz⟩ := h _ _ hd
  change X.screen p L (z * _) = 0
  exact screen_kill hb ((hz.mul ((X.slice_lo ..).screen M)).mono (by linarith))

end Sky

variable {a : ℝ} {c : ℝ≥0}

namespace Gauge.Cap

theorem screened (h : X.Bound p u b x) (L : Cuts ι) :
    X.Bound p u b (X.screen p L x) :=
  fun _ hd => (h.edge hd).screen L

theorem screen (h : X.Tick c a x) (p : Page ι) (L : Cuts ι) :
    X.Tick c a (X.screen p L x) := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih.slice ..

end Gauge.Cap

namespace Sky

theorem tick_gap {L : Cuts ι}
    (h : ∀ v d, (v,d) ∈ L → X.Tick c a (X.slice p (-v) (-d) x)) :
    X.Tick c a (x - X.screen p L x) :=
  screen_absorb (H := (X.time c).cell a)
    (fun _ _ hm M => (h _ _ hm).screen p M)

/-! Finite indexed tests -/

variable {J : Type*} [Fintype J]

theorem tests_mem (u : J → Ray ι) (b : J → ℝ) (j : J) :
    (u j, b j) ∈ tests u b :=
  List.mem_map.mpr ⟨j, by simp, rfl⟩

abbrev select (X : Sky ι) (p : Page ι) (u : J → Ray ι) (b : J → ℝ) :=
  X.screen p (tests u b)

theorem has_tests (u : J → Ray ι) (b : J → ℝ) :
    X.has (plot p (tests u b)) x ↔ ∀ j, X.Edge p (u j) (b j) x :=
  (has_plot ..).trans (tests_iff u b _)

theorem select_mem (X : Sky ι) (p : Page ι) (u : J → Ray ι) (b : J → ℝ)
    (x : X.R) (j : J) :
    X.Edge p (u j) (b j) (X.select p u b x) :=
  X.screen_mem p (tests_mem u b j) x

section

variable {w : J → Ray ι} {r s : J → ℝ}

theorem select_fixed (h : ∀ j, X.Edge p (w j) (r j) x) :
    X.select p w r x = x :=
  screen_fixed ((tests_iff ..).mpr h)

theorem select_nested (X : Sky ι) (p : Page ι) (w : J → Ray ι) (h : r ≤ s) (x : X.R) :
    X.select p w r (X.select p w s x) = X.select p w r x := by
  rw [screen_comm]
  exact select_fixed (fun j => (X.select_mem p w r x j).mono (h j))

theorem select_mul {z : X.R} (h : ∀ j, X.Edge p (-(w j)) (s j - r j) z) (x : X.R) :
    X.select p w r (z * x) = X.select p w r (z * X.select p w s x) :=
  screen_mul ((tests_iff ..).mpr fun j => ⟨_, tests_mem _ _ _, h j⟩) x

theorem tick_outside (h : ∀ j, X.Tick c a (X.slice p (-(w j)) (-(r j)) x)) :
    X.Tick c a (x - X.select p w r x) :=
  tick_gap ((tests_iff ..).mpr h)

theorem tick_shell (hrs : r ≤ s)
    (h : ∀ j, X.Tick c a (X.slice p (-(w j)) (-(r j)) (X.slice p (w j) (s j) x))) :
    X.Tick c a (X.select p w s x - X.select p w r x) := by
  rw [← X.select_nested p w hrs x]
  apply tick_outside
  intro j
  rw [← (X.select_mem p w s x j).fixed]
  rw [← screen_slice, ← screen_slice]
  exact (h j).screen ..

end
end Sky
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
