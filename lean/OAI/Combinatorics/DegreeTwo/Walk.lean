module
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Int.ModEq

/-!
# Walking in an unoriented two-regular graph

Bi-infinite non-backtracking walks, their existence with prescribed first edge,
reversal and translation, and criterion for equality of vertices in terms of period
(zero for an infinite walk).
-/

@[expose] public section

noncomputable section
namespace OAI.Combinatorics.DegreeTwo

variable {α : Type*}

class TwoRegular (Adj : α → α → Prop) : Prop where
  ne {x y} : Adj x y → x ≠ y
  symm {x y} : Adj x y → Adj y x
  exists_neighbors (x) : ∃ y z, y ≠ z ∧ ∀ t, Adj x t ↔ t = y ∨ t = z

structure Walk (Adj : α → α → Prop) where
  f : ℤ → α
  adj (i) : Adj (f i) (f (i + 1))
  nonbacktracking (i) : f (i - 1) ≠ f (i + 1)

namespace Walk

variable {Adj : α → α → Prop} (w v : Walk Adj)

instance : CoeFun (Walk Adj) (fun _ => ℤ → α) := ⟨f⟩

theorem ext_fun (h : ∀ i, w i = v i) : w = v := by
  cases w; cases v
  exact Walk.mk.injEq .. |>.mpr (funext h)

def shift (k : ℤ) : Walk Adj where
  f i := w (k + i)
  adj i := by simpa only [← add_assoc] using w.adj (k + i)
  nonbacktracking i := by simpa only [← add_assoc, ← add_sub_assoc] using w.nonbacktracking (k + i)

@[simp] lemma shift_apply (k i) : w.shift k i = w (k + i) := rfl

@[simp] lemma shift_zero : w.shift 0 = w := by apply ext_fun; simp

@[simp] lemma shift_shift (k l) : (w.shift k).shift l = w.shift (k + l) := by
  apply ext_fun; simp [add_assoc]

@[implicit_reducible] private def shiftAction : AddAction ℤ (Walk Adj) where
  vadd i w := w.shift i
  zero_vadd w := shift_zero w
  add_vadd i j w := by
    change w.shift _ = (w.shift _).shift _
    rw [shift_shift, add_comm]

attribute [local instance] shiftAction

/-- Length of the walk's primitive period (zero when infinite). -/
@[no_expose] def period : ℕ := AddAction.period (1 : ℤ) w

lemma shift_eq_iff_dvd (i : ℤ) : w.shift i = w ↔ (w.period : ℤ) ∣ i := by
  change i +ᵥ w = w ↔ _
  simpa [period] using (AddAction.zsmul_vadd_eq_iff_period_dvd (j := i) (g := (1 : ℤ)) (a := w))

variable [TwoRegular Adj]

lemma adj_prev (i) : Adj (w i) (w (i - 1)) := by
  apply TwoRegular.symm
  simpa using w.adj (i - 1)

lemma ne (i) : w i ≠ w (i + 1) := TwoRegular.ne (w.adj i)

def rev : Walk Adj where
  f i := w (-i)
  adj i := by simpa only [show -(i + 1) = -i - 1 by omega] using w.adj_prev (-i)
  nonbacktracking i := by
    simpa only [show -(i + 1) = -i - 1 by omega, show -(i - 1) = -i + 1 by omega] using
      (w.nonbacktracking (-i)).symm

@[simp] lemma rev_apply (i) : w.rev i = w (-i) := rfl

@[simp] lemma rev_rev : w.rev.rev = w := by apply ext_fun; simp

lemma adj_iff (i) (x) : Adj (w i) x ↔ x = w (i + 1) ∨ x = w (i - 1) := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, z, _, h⟩ := TwoRegular.exists_neighbors (Adj := Adj) (w i)
    have h1 := (h _).mp hx
    have h2 := (h _).mp (w.adj i)
    have h3 := (h _).mp (w.adj_prev i)
    have hn := w.nonbacktracking i
    grind
  · rintro (rfl|rfl)
    · exact w.adj i
    · exact w.adj_prev i

lemma ext (h0 : w 0 = v 0) (h1 : w 1 = v 1) : w = v := by
  suffices ∀ i, w i = v i ∧ w (i + 1) = v (i + 1) from ext_fun _ _ (fun i => (this i).1)
  intro i
  induction i using Int.induction_on with
  | zero => exact ⟨h0, h1⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have hi := w.adj (i + 1)
    rw [ih.2, v.adj_iff] at hi
    exact hi.resolve_right (by simpa only [add_sub_cancel_right, ← ih.1] using (w.nonbacktracking (i + 1)).symm)
  | pred i ih =>
    refine ⟨?_, by simpa using ih.1⟩
    have hi := w.adj_prev (-i)
    rw [ih.1, v.adj_iff] at hi
    exact hi.resolve_left (by rw [← ih.2]; exact w.nonbacktracking (-i))

lemma eq_or_rev (h : w 0 = v 0) : w = v ∨ w = v.rev := by
  have ha := w.adj 0
  rw [h, v.adj_iff] at ha
  rcases ha with ha | ha
  · exact .inl (ext _ _ h ha)
  · exact .inr (ext _ _ (by simpa using h) ha)

lemma eq_iff_dvd (i j : ℤ) : w i = w j ↔ (w.period : ℤ) ∣ i - j := by
  rw [← shift_eq_iff_dvd]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases (w.shift i).eq_or_rev (w.shift j) (by simpa using h) with e|e
    · simpa [sub_eq_add_neg] using congrArg (·.shift (-j)) e
    have ref (k) : w k = w (i + j - k) := by
      simpa only [shift_apply, rev_apply, show i + (k - i)=k by omega,
        show j+ -(k - i) = i + j - k by omega] using congrArg (fun s : Walk Adj => s (k - i)) e
    exfalso
    let k := (i + j)/2
    by_cases h : i + j - k = k + 1
    · exact w.ne k (by simpa only [h] using ref k)
    · exact w.nonbacktracking k (by simpa only [show i + j - (k - 1)=k + 1 by dsimp [k]; omega] using ref (k - 1))
  · simpa using congrArg (fun s : Walk Adj => s j) h

lemma eq_iff_modEq (i j : ℤ) : w i = w j ↔ i ≡ j [ZMOD w.period] := by
  rw [eq_comm, eq_iff_dvd, Int.modEq_iff_dvd]

lemma periodic (i : ℤ) : w (i + w.period) = w i := by rw [w.eq_iff_dvd]; simp

lemma injective_of_period_zero (h : w.period = 0) : Function.Injective w := by
  intro i j he
  simpa [w.eq_iff_dvd, h, sub_eq_zero] using he

lemma period_dvd (n : ℕ) : w.period ∣ n ↔ w n = w 0 := by simp [w.eq_iff_dvd, Int.natCast_dvd_natCast]

lemma period_eq_of_meet_zero (h : w 0 = v 0) : w.period = v.period := by
  rcases w.eq_or_rev v h with rfl|rfl
  · rfl
  · have e (n) : v.rev.period ∣ n ↔ v.period ∣ n := by
      rw [v.rev.period_dvd]; simp [v.eq_iff_dvd, Int.natCast_dvd_natCast]
    exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

@[simp] lemma rev_period : w.rev.period = w.period := by apply period_eq_of_meet_zero; simp

@[simp] lemma shift_period (k) : (w.shift k).period = w.period := by
  have e (n) : (w.shift k).period ∣ n ↔ w.period ∣ n := by
    rw [(w.shift k).period_dvd]; simp [w.eq_iff_dvd, Int.natCast_dvd_natCast]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

lemma period_eq_of_meet {i j} (h : w i = v j) : w.period = v.period := by
  simpa using (w.shift i).period_eq_of_meet_zero (v.shift j) (by simpa using h)

lemma exists_step {x y} (h : Adj x y) : ∃ w : Walk Adj, w 0 = x ∧ w 1 = y := by
  have u (a b) (h : Adj a b) : ∃ c, c ≠ b ∧ ∀ t, Adj a t ↔ t = c ∨ t = b := by
    obtain ⟨p, q, hpq, hpq'⟩ := TwoRegular.exists_neighbors (Adj := Adj) a
    rcases (hpq' _).mp h with rfl|rfl
    · exact ⟨q, hpq.symm, fun t => (hpq' t).trans or_comm⟩
    · exact ⟨p, hpq, hpq'⟩
  let Dart := {p : α × α // Adj p.1 p.2}
  let g (d : Dart) := u _ _ d.2
  let flip (d : Dart) : Dart := ⟨(d.1.1, (g d).choose), ((g d).choose_spec.2 _).mpr (.inl rfl)⟩
  let reverse (d : Dart) : Dart := ⟨(d.1.2, d.1.1), TwoRegular.symm d.2⟩
  have inv : Function.Involutive flip := by
    intro d
    refine Subtype.ext (Prod.ext rfl ?_)
    exact ((g (flip d)).choose_spec.2 _ |>.mp d.2 |>.resolve_right (g d).choose_spec.1.symm).symm
  let perm := inv.toPerm _ * Function.Involutive.toPerm reverse (fun _ => rfl)
  let d (i : ℤ) : Dart := (perm ^ i) ⟨(x, y), h⟩
  have ds i : d (i + 1) = flip (reverse (d i)) := by
    dsimp only [d]
    rw [add_comm, zpow_add, zpow_one]; rfl

  let f i := (d i).1.1
  have fs i : f (i + 1) = (d i).1.2 := by dsimp only [f]; rw [ds]
  have adj i : Adj (f i) (f (i + 1)) := by rw [fs]; exact (d i).2
  have nonbacktracking i : f (i - 1) ≠ f (i + 1) := by
    have step : d i = flip (reverse (d (i - 1))) := by simpa using ds (i - 1)
    rw [fs, step]
    exact (g (reverse _)).choose_spec.1.symm
  refine ⟨⟨f, adj, nonbacktracking⟩, ?_, ?_⟩
  · change f 0 = x
    simp [f, d]
  · change f (0 + 1) = y
    rw [fs]; simp [d]

lemma exists_zero (x) : ∃ w : Walk Adj, w 0 = x := by
  obtain ⟨y, z, _, h⟩ := TwoRegular.exists_neighbors (Adj := Adj) x
  obtain ⟨w, e, _⟩ := exists_step ((h y).mpr (.inl rfl))
  exact ⟨w, e⟩

end Walk
end OAI.Combinatorics.DegreeTwo
