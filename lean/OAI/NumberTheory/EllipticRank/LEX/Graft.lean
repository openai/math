module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Roll

/-! Blocking clock ticks. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

namespace Clock

def drop : ℕ → Clock → Clock
  | 0 => id
  | n+1 => fun s => drop n s.rest

def graft : ℕ → Clock → Clock → Clock
  | 0 => fun _ t => t
  | n+1 => fun s t => cons s.now (graft n s.rest t)

def Short {A : Type*} (n : ℕ) (f : Clock → A) : Prop :=
  ∀ s t, (∀ i, i < n → s i = t i) → f s = f t

variable (n : ℕ) (s t : Clock)

lemma drop_apply (i) : drop n s i = s (i+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih s.rest

@[simp] lemma drop_add : drop n (s+t) = drop n s + drop n t := by ext; simp [drop_apply]
@[simp] lemma drop_sub : drop n (s-t) = drop n s - drop n t := by ext; simp [drop_apply]
@[simp] lemma drop_smul (r : ℝ) : drop n (r • s) = r • drop n s := by ext; simp [drop_apply]

lemma drop_nonneg {s} (h : 0 ≤ s) : 0 ≤ drop n s := by simpa [Pi.le_def,drop_apply] using (show ∀ i, _ from fun i => h (i+n))

@[simp] lemma drop_graft : drop n (graft n s t) = t := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih s.rest

lemma graft_lt {i} (h : i < n) : graft n s t i = s i := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih s.rest (Nat.lt_of_succ_lt_succ h)

lemma graft_nonneg {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ graft n s t := by
  induction n generalizing s with
  | zero => exact ht
  | succ n ih =>
    have h := (parts_nonneg s).mp hs
    exact (parts_nonneg _).mpr ⟨h.1,ih h.2⟩

variable {n} {A : Type*} {f : Clock → A}

lemma Short.graft_eq (h : Short n f) : f (graft n s t) = f s :=
  h _ _ fun _ l => graft_lt n s t l

lemma Short.light (h : Short n f) : Light f := by
  induction n generalizing f with
  | zero =>
    have e : f = fun _ => f 0 := funext fun _ => h _ _ (fun i l => by omega)
    rw [e]
    exact .const _
  | succ n ih =>
    refine .step fun t => ih fun s u a => h _ _ ?_
    rintro (_|i) l
    · rfl
    · exact a _ (Nat.lt_of_succ_lt_succ l)

lemma Light.drop (h : Light f) (n) : Light (fun s => f (Clock.drop n s)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail

lemma horizon_graft (n) {p : Clock → Prop} :
    (∀ᶠ s in horizon, p s) ↔ ∀ᶠ s in horizon, ∀ᶠ t in horizon, p (graft n s t) := by
  induction n generalizing p with
  | zero => simp [graft]
  | succ n ih =>
    rw [horizon_cons, horizon_cons (p := fun s => ∀ᶠ t in _, p (graft (n+1) s t))]
    exact eventually_congr (.of_forall fun _ => ih)

lemma tendsto_graft [TopologicalSpace A] {g : Clock → A} {a : A}
    (h : ∀ᶠ s in horizon, Tendsto (fun t => f (graft n s t)) horizon (𝓝 (g s)))
    (ha : Tendsto g horizon (𝓝 a)) :
    Tendsto f horizon (𝓝 a) := by
  apply tendsto_nhds.mpr
  intro U hou m
  exact (horizon_graft n).mpr ((h.and (ha.eventually (hou.mem_nhds m))).mono fun _ k =>
    k.1.eventually (hou.mem_nhds k.2))

end Clock
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
