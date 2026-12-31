module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower

/-!
Exact coefficient towers. `Tower.Step` axiomatizes the left-exact case;
`Tower.Budget` iff such data exist. `Tower.Flat` if additionally transitions epi.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

namespace Tower
variable {R : Type} [Ring R] {S T U : Tower R} {p : ℕ}

def Epi (T : Tower R) : Prop := ∀ ⦃m n⦄ (h : m ≤ n), Surjective (T.down h)

def Killed (T : Tower R) (p : ℕ) : Prop := ∀ n (x : T.X n), p ^ n • x = 0

structure Step (T : Tower R) (p : ℕ) where
  u (n : ℕ) : T.X n →ₗ[R] T.X (n+1)
  inj (n : ℕ) : Injective (u n)
  exact (n : ℕ) : Exact (u n) (T.down (Nat.succ_pos n))
  u_down (n : ℕ) (x : T.X (n+1)) : u n (T.down (Nat.le_succ n) x) = p • x

def Budget (T : Tower R) (p : ℕ) : Prop := Nonempty (T.Step p)

structure Flat (T : Tower R) (p : ℕ) : Prop where
  budget : T.Budget p
  epi : T.Epi

lemma epi_of_succ (h : ∀ n, Surjective (T.down (Nat.le_succ n))) : T.Epi := by
  intro m n le
  induction n, le using Nat.le_induction with
  | base => exact fun x => ⟨x, by simp⟩
  | succ n le ih =>
    intro x
    obtain ⟨y, rfl⟩ := ih x
    obtain ⟨z, rfl⟩ := h n y
    exact ⟨z, by simp⟩

lemma exists_thread_of_lift (T : Tower R) (P : ∀ n, T.X n → Prop)
    (hb : ∃ x, P 0 x)
    (hl : ∀ n x, P n x → ∃ y, P (n+1) y ∧ T.down (Nat.le_succ n) y = x) :
    ∃ x : T.lim, ∀ n, P n (T.π n x) := by
  choose y hy e using hl
  obtain ⟨a, ha⟩ := hb
  let x : ∀ n, {t // P n t} := Nat.rec ⟨a, ha⟩ fun n t => ⟨y n t.1 t.2, hy ..⟩
  exact ⟨T.thread (fun n => (x n).1) (fun _ _ le => T.compat_of_succ (fun n => (x n).1)
    (fun n => e n (x n).1 (x n).2) le), fun n => (x n).2⟩

lemma Epi.π_surjective (h : T.Epi) (n : ℕ) : Surjective (T.π n) := by
  intro x
  let P m y := ∀ le : m ≤ n, T.down le x = y
  obtain ⟨y, hy⟩ := T.exists_thread_of_lift P ⟨T.down (Nat.zero_le _) x, fun _ => rfl⟩ <| by
    intro m y py
    by_cases hm : m+1 ≤ n
    · exact ⟨T.down hm x, fun _ => rfl, (T.down_down _ hm x).trans (py _)⟩
    · obtain ⟨z, rfl⟩ := h (Nat.le_succ m) y
      exact ⟨z, fun le => (hm le).elim, rfl⟩
  exact ⟨y, by simpa using (hy _ le_rfl).symm⟩

lemma lim_exact_of_epi (f : S ⟶t T) (g : T ⟶t U)
    (h : S.Epi) (he : ∀ n, Exact (f.f n) (g.f n)) (x : U.lim)
    (hx : ∀ n, U.π n x ∈ LinearMap.range (g.f n)) :
    x ∈ LinearMap.range g.lim := by
  obtain ⟨y, hy⟩ := T.exists_thread_of_lift (fun n y => g.f n y = U.π n x) (hx 0) <| by
    intro n y hy
    obtain ⟨z, hz⟩ := hx (n+1)
    have hz' : g.f n (y - T.down (Nat.le_succ n) z) = 0 := by
      rw [map_sub, hy, ← g.down_f, hz, down_π, sub_self]
    obtain ⟨a, ha⟩ := (he n _).mp hz'
    obtain ⟨b, rfl⟩ := h (Nat.le_succ n) a
    refine ⟨f.f (n+1) b + z, ?_, ?_⟩
    · rw [map_add, (he _).apply_apply_eq_zero, zero_add, hz]
    · rw [map_add, f.down_f, ha, sub_add_cancel]
  exact ⟨y, U.ext hy⟩

lemma lim_SES_of_epi (f : S ⟶t T) (g : T ⟶t U)
    (h : S.Epi) (he : ∀ n, SES (f.f n) (g.f n)) :
    SES f.lim g.lim :=
  ⟨f.lim_injective (fun n => (he n).inj),
   f.lim_left_exact g (fun n => (he n).inj) (fun n => (he n).ex),
   fun x => lim_exact_of_epi f g h (fun n => (he n).ex) x (fun n => (he n).surj _)⟩

namespace Step

variable (s : T.Step p)

include s

lemma budget : T.Budget p := ⟨s⟩

lemma down_u (n : ℕ) (x : T.X n) :
    T.down (Nat.le_succ n) (s.u n x) = p • x := by
  apply s.inj
  rw [u_down, map_nsmul]

lemma down_u_comm {m n : ℕ} (h : m ≤ n) (x : T.X n) :
    T.down (Nat.succ_le_succ h) (s.u n x) = s.u m (T.down h x) := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  rw [← T.down_down hlt (Nat.le_succ n), down_u,
      ← T.down_down (Nat.le_succ m) hlt x, u_down, map_nsmul]

lemma subsingleton_zero : Subsingleton (T.X 0) := by
  have h (x) : s.u 0 x = 0 := by
    simpa using (s.exact 0).apply_apply_eq_zero x
  exact ⟨fun x y => s.inj 0 ((h x).trans (h y).symm)⟩

lemma mul_eq_zero_iff (n : ℕ) (x : T.X (n+1)) :
    p • x = 0 ↔ T.down (Nat.le_succ n) x = 0 := by
  rw [← s.u_down]
  exact ⟨fun h => s.inj n (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩

def up (m : ℕ) : ∀ k : ℕ, T.X m →ₗ[R] T.X (m+k)
  | 0 => .id
  | k+1 => (s.u _).comp (up m k)

@[simp] lemma up_zero (m) (x) : s.up m 0 x = x := rfl

lemma up_succ (m k) (x) : s.up m (k+1) x = s.u _ (s.up m k x) := rfl

lemma up_inj (m k) : Injective (s.up m k) := by
  induction k with
  | zero => exact injective_id
  | succ k ih => exact (s.inj (m+k)).comp ih

lemma up_down (m k) (x : T.X (m+k)) :
    s.up m k (T.down (Nat.le_add_right m k) x) = p ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    change s.u _ (s.up m k (T.down (show m ≤ m+k+1 by omega) x)) = _
    rw [← T.down_down (Nat.le_add_right m k) (Nat.le_succ _), ih, map_nsmul, u_down,
        pow_succ, mul_smul]

lemma down_up (m k) (x : T.X m) :
    T.down (Nat.le_add_right m k) (s.up m k x) = p ^ k • x := by
  apply s.up_inj m k
  rw [up_down, map_nsmul]

lemma down_up_comm {m n : ℕ} (h : m ≤ n) (k) (x : T.X n) :
    T.down (Nat.add_le_add_right h k) (s.up n k x) = s.up m k (T.down h x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T.down (Nat.succ_le_succ <| Nat.add_le_add_right h k) (s.u _ _) = s.u _ _
    rw [s.down_u_comm (Nat.add_le_add_right h k), ih]

lemma up_exact (m k : ℕ) : Exact (s.up m k) (T.down (Nat.le_add_left k m)) := by
  induction k with
  | zero =>
    intro x
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => s.subsingleton_zero.elim ..⟩
  | succ k ih =>
    have hk : k ≤ m+k := by omega
    intro x
    change T.down (Nat.succ_le_succ hk) x = 0 ↔ ∃ a, s.u _ (s.up m k a) = x
    constructor
    · intro e
      have e₁ : T.down (Nat.succ_pos (m+k)) x = 0 := by
        rw [← T.down_down (Nat.succ_pos k) (Nat.succ_le_succ hk), e, map_zero]
      obtain ⟨y, rfl⟩ := (s.exact _ _).mp e₁
      rw [s.down_u_comm hk] at e
      obtain ⟨z, rfl⟩ := (ih y).mp (s.inj k (by rwa [map_zero]))
      exact ⟨z, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [s.down_u_comm hk, ih.apply_apply_eq_zero, map_zero]

lemma pow_eq_zero_iff (m k : ℕ) (x : T.X (m+k)) :
    p ^ k • x = 0 ↔ T.down (Nat.le_add_right m k) x = 0 := by
  rw [← s.up_down]
  exact ⟨fun h => s.up_inj m k (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩

lemma killed : T.Killed p := by
  intro n x
  revert x
  rw [← Nat.zero_add n]
  intro x
  have h := (s.pow_eq_zero_iff 0 n x).mpr (s.subsingleton_zero.elim ..)
  rwa [show p ^ (0+n) = p ^ n by simp]

end Step

namespace Budget

variable (h : T.Budget p)
include h

def step : T.Step p := Classical.choice h

lemma killed : T.Killed p := h.step.killed

lemma lim_mul_injective : Injective (fun x : T.lim => p • x) := by
  intro x y e
  change p • x = p • y at e
  refine T.ext fun n => h.step.inj n ?_
  rw [← T.down_π (Nat.le_succ n), ← T.down_π (Nat.le_succ n) y, Step.u_down, Step.u_down,
      ← map_nsmul, ← map_nsmul, e]

lemma inc_injective : Injective (T.lim.inc p) :=
  (T.lim.localizes p).injective h.lim_mul_injective

/-- The kernel of each projection is exactly the corresponding depth. -/
lemma π_eq_zero_iff (n : ℕ) (x : T.lim) :
    T.π n x = 0 ↔ ∃ y : T.lim, p ^ n • y = x := by
  constructor
  · intro hx
    choose y hy using fun m =>
      (h.step.up_exact m n (T.π (m+n) x)).mp (by rwa [down_π])
    refine ⟨T.thread y ?_, ?_⟩
    · intro a b le
      apply h.step.up_inj a n
      rw [← Step.down_up_comm, hy, hy, down_π]
    · refine T.ext fun m => ?_
      rw [map_nsmul, π_thread, ← h.step.down_up, hy, down_π]
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, h.killed]

end Budget

namespace Flat

variable (h : T.Flat p)
include h

def step : T.Step p := h.budget.step

lemma killed : T.Killed p := h.budget.killed

lemma lim_mul_injective : Injective (fun x : T.lim => p • x) :=
  h.budget.lim_mul_injective

lemma inc_injective : Injective (T.lim.inc p) := h.budget.inc_injective

lemma π_eq_zero_iff (n : ℕ) (x : T.lim) :
    T.π n x = 0 ↔ ∃ y : T.lim, p ^ n • y = x :=
  h.budget.π_eq_zero_iff n x

lemma π_surjective (n : ℕ) : Surjective (T.π n) := h.epi.π_surjective n

lemma down_eq_zero_iff {m n : ℕ} (le : m ≤ n) (x : T.X n) :
    T.down le x = 0 ↔ ∃ y : T.X n, p ^ m • y = x := by
  constructor
  · intro e
    obtain ⟨x', rfl⟩ := h.π_surjective n x
    rw [down_π, h.π_eq_zero_iff] at e
    obtain ⟨y, rfl⟩ := e
    exact ⟨_, (map_nsmul ..).symm⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, h.killed]

lemma up_SES (m k : ℕ) :
    SES (h.step.up m k) (T.down (Nat.le_add_left k m)) :=
  ⟨h.step.up_inj m k, h.step.up_exact m k, h.epi _⟩

end Flat

namespace Hom

variable (f : S ⟶t T)

/-- Compatibility with the step-up maps (automatic for flat source). -/
def Respects (s : S.Step p) (t : T.Step p) :=
  ∀ (n : ℕ) x, f.f (n+1) (s.u n x) = t.u n (f.f n x)

lemma respects_of_epi (hs : S.Epi) (s : S.Step p) (t : T.Step p) :
    f.Respects s t := by
  intro n x
  obtain ⟨a, rfl⟩ := hs (Nat.le_succ n) x
  rw [← down_f, Step.u_down, Step.u_down, map_nsmul]

lemma respects (hs : S.Flat p) (ht : T.Flat p) : f.Respects hs.step ht.step :=
  f.respects_of_epi hs.epi _ _

namespace Respects

variable {f} {s : S.Step p} {t : T.Step p} (h : f.Respects s t)
include h

lemma up (m k : ℕ) (x) :
    f.f (m+k) (s.up m k x) = t.up m k (f.f m x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f.f (m+k+1) (s.u _ _) = t.u _ _
    rw [h, ih]

def kerStep : f.ker.obj.Step p where
  u n := (s.u n).restrict (fun x hx => by
    change f.f (n+1) (s.u n x) = 0
    change f.f n x = 0 at hx
    rw [h, hx, map_zero])
  inj n _ _ e := Subtype.ext (s.inj n (congrArg Subtype.val e))
  u_down n x := Subtype.ext (s.u_down n x.1)
  exact n := by
    intro x
    constructor
    · intro e
      obtain ⟨y, hy⟩ := (s.exact n x.1).mp (congrArg Subtype.val e)
      have fy : f.f n y = 0 := by
        apply t.inj
        rw [← h, hy, map_zero]
        exact x.2
      exact ⟨⟨y, fy⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((s.exact n).apply_apply_eq_zero y.1)

lemma ker_respects : f.ker.incl.Respects h.kerStep s := fun _ _ => rfl

lemma injective (hf : Injective (f.f 1)) (n : ℕ) : Injective (f.f n) := by
  induction n with
  | zero => exact fun _ _ _ => s.subsingleton_zero.elim ..
  | succ n ih =>
    refine (injective_iff_map_eq_zero _).mpr fun x e => ?_
    obtain ⟨y, rfl⟩ := (s.exact n x).mp (hf (by rw [← down_f, e, map_zero, map_zero]))
    have ey : y = 0 := ih (t.inj n (by rw [← h, e, map_zero, map_zero]))
    rw [ey, map_zero]

end Respects

lemma ker_budget (hs : S.Flat p) (ht : T.Budget p) : f.ker.obj.Budget p :=
  (f.respects_of_epi hs.epi hs.step ht.step).kerStep.budget

lemma injective_of_one (hs : S.Flat p) (ht : T.Budget p)
    (hf : Injective (f.f 1)) (n : ℕ) : Injective (f.f n) :=
  (f.respects_of_epi hs.epi hs.step ht.step).injective hf n

/-- If the source tower is pro-surjective (not necessarily flat), any lift mod n
can be extended one step under a mod-one surjectivity hypothesis. -/
lemma lift_succ (hs : S.Epi) (hk : S.Killed p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) (n : ℕ)
    (x : S.X n) (y : T.X (n+1)) (he : f.f n x = T.down (Nat.le_succ n) y) :
    ∃ z, f.f (n+1) z = y ∧ S.down (Nat.le_succ n) z = x := by
  obtain ⟨x', rfl⟩ := hs (Nat.le_succ n) x
  suffices aux : ∀ (a b : ℕ) (le : a ≤ b) (_ : b = 1+a) (y : T.X b),
      T.down le y = 0 → ∃ c, f.f b (p ^ a • c) = y by
    obtain ⟨c, hc⟩ := aux n (n+1) (Nat.le_succ _) (by omega) (y - f.f _ x')
      (by rw [map_sub, down_f, he, sub_self])
    exact ⟨p ^ n • c + x', by rw [map_add, hc, sub_add_cancel],
      by rw [map_add, map_nsmul, hk, zero_add]⟩
  rintro a b le rfl z e
  obtain ⟨t, rfl⟩ := (ht.step.up_exact 1 a z).mp e
  obtain ⟨s, rfl⟩ := hf t
  obtain ⟨c, rfl⟩ := hs (Nat.le_add_right 1 a) s
  exact ⟨c, by rw [map_nsmul, ← down_f, Step.up_down]⟩

lemma surjective_of_one' (hs : S.Epi) (hk : S.Killed p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) (n : ℕ) : Surjective (f.f n) := by
  induction n with
  | zero => exact fun _ => ⟨0, ht.step.subsingleton_zero.elim ..⟩
  | succ n ih =>
    intro y
    obtain ⟨x, hx⟩ := ih (T.down (Nat.le_succ n) y)
    obtain ⟨z, hz, _⟩ := f.lift_succ hs hk ht hf n x y hx
    exact ⟨z, hz⟩

lemma ker_epi (hs : S.Epi) (hk : S.Killed p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) : f.ker.obj.Epi := by
  refine epi_of_succ fun n x => ?_
  obtain ⟨z, hz, e⟩ := f.lift_succ hs hk ht hf n x.1 0 (by rw [map_zero]; exact x.2)
  exact ⟨⟨z, hz⟩, Subtype.ext e⟩

lemma lim_surjective_of_one' (hs : S.Epi) (hk : S.Killed p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) : Surjective f.lim := by
  have ses n : SES (f.ker.incl.f n) (f.f n) :=
    ⟨f.ker.incl_injective n, f.ker_exact n, f.surjective_of_one' hs hk ht hf n⟩
  exact (lim_SES_of_epi _ _ (f.ker_epi hs hk ht hf) ses).surj

lemma surjective_of_one (hs : S.Flat p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) : ∀ n, Surjective (f.f n) :=
  f.surjective_of_one' hs.epi hs.killed ht hf

lemma lim_surjective_of_one (hs : S.Flat p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) : Surjective f.lim :=
  f.lim_surjective_of_one' hs.epi hs.killed ht hf

lemma ker_flat (hs : S.Flat p) (ht : T.Budget p)
    (hf : Surjective (f.f 1)) : f.ker.obj.Flat p :=
  ⟨f.ker_budget hs ht, f.ker_epi hs.epi hs.killed ht hf⟩

end Hom

lemma Epi.prod (hs : S.Epi) (ht : T.Epi) : (S.prod T).Epi :=
  fun _ _ h => (hs h).prodMap (ht h)

lemma Budget.prod (hs : S.Budget p) (ht : T.Budget p) : (S.prod T).Budget p := by
  let s := hs.step
  let t := ht.step
  exact ⟨{
    u := fun n => (s.u n).prodMap (t.u n)
    inj := fun n => (s.inj n).prodMap (t.inj n)
    u_down := fun n x => Prod.ext (s.u_down n x.1) (t.u_down n x.2)
    exact := by
      intro n x
      constructor
      · intro h
        obtain ⟨a, ha⟩ := (s.exact n x.1).mp (congrArg Prod.fst h)
        obtain ⟨b, hb⟩ := (t.exact n x.2).mp (congrArg Prod.snd h)
        exact ⟨(a,b), Prod.ext ha hb⟩
      · rintro ⟨y, rfl⟩
        exact Prod.ext ((s.exact n).apply_apply_eq_zero y.1)
          ((t.exact n).apply_apply_eq_zero y.2)
  }⟩

lemma Flat.prod (hs : S.Flat p) (ht : T.Flat p) : (S.prod T).Flat p :=
  ⟨hs.budget.prod ht.budget, hs.epi.prod ht.epi⟩

variable {ι : Type} {D : ι → Tower R}

lemma Epi.pi (h : ∀ i, (D i).Epi) : (pi D).Epi := by
  intro m n le x
  choose y hy using fun i => h i le (x i)
  exact ⟨y, funext hy⟩

lemma Budget.pi (h : ∀ i, (D i).Budget p) : (pi D).Budget p := by
  let s i := (h i).step
  exact ⟨{
    u := fun n => LinearMap.piMap (fun i => (s i).u n)
    inj := fun n _ _ e => funext fun i => (s i).inj n (congrFun e i)
    u_down := fun n x => funext fun i => (s i).u_down n (x i)
    exact := by
      intro n x
      constructor
      · intro hx
        choose y hy using fun i => ((s i).exact n (x i)).mp (congrFun hx i)
        exact ⟨y, funext hy⟩
      · rintro ⟨y, rfl⟩
        exact funext fun i => ((s i).exact n).apply_apply_eq_zero (y i)
  }⟩

lemma Flat.pi (h : ∀ i, (D i).Flat p) : (pi D).Flat p :=
  ⟨.pi (fun i => (h i).budget), .pi (fun i => (h i).epi)⟩

end Tower
end OAI.NumberTheory.Langlands.BlochKato.TP
