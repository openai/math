module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeSplice
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbePull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

@[no_expose]
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  if h : J ≤ I then (surgery P (tap a) h).choose else tap a

theorem res_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).res J = P := by
  rw [focus, dite_eq_left h]
  exact (surgery P _ h).choose_spec.1

theorem res_focus_apart (P : Probe L J X) (a : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (P.focus I a).res K = tap a := by
  rw [focus, dite_eq_left h]
  exact ((surgery P _ h).choose_spec.2 K k hk).trans (res_tap _ k)

@[simp] theorem focus_self (P : Probe L I X) (a : Plane) :
    P.focus I a = P :=
  (res_self _).symm.trans (res_focus _ _ le_rfl)

theorem eq_focus {P : Probe L J X} (h : J ≤ I)
    (hj : Q.res J = P) (hk : ∀ K ≤ I, J.Apart K → Q.res K = tap a) :
    Q = P.focus I a :=
  eq_of_res h (hj.trans (res_focus _ _ h).symm) (fun K k ha =>
    (hk K k ha).trans (res_focus_apart _ _ h k ha).symm)

theorem res_focus_mid (P : Probe L J X) (a : Plane) (k : K ≤ I)
    (h : J ≤ K) :
    (P.focus I a).res K = P.focus K a :=
  eq_focus h ((res_res _ k h).trans (res_focus _ _ (h.trans k))) (fun _ l ha =>
    (res_res _ k l).trans (res_focus_apart _ _ (h.trans k) (l.trans k) ha))

theorem focus_focus (P : Probe L K X) (a : Plane) (k : K ≤ J)
    (h : J ≤ I) :
    (P.focus J a).focus I a = P.focus I a :=
  (eq_focus h (res_focus_mid _ _ h k) (fun _ l ha =>
    res_focus_apart _ _ (k.trans h) l (ha.mono k le_rfl))).symm

theorem defect_focus (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).defect (Q.focus I a) = P.defect Q := by
  rw [defect_local h, res_focus _ _ h, res_focus _ _ h]
  intro K k ha
  rw [res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha]

theorem focus_mono {P Q : Probe L J X} (h : J ≤ I) (hle : P ≤ Q) :
    P.focus I a ≤ Q.focus I a := by
  rwa [← defect_eq_zero, defect_focus _ _ _ h, defect_eq_zero]

theorem focus_le_iff {P : Probe L J X} (h : J ≤ I) (hq : tap a ≤ Q) :
    P.focus I a ≤ Q ↔ P ≤ Q.res J :=
  ⟨fun hp => (res_focus _ _ h).ge.trans (res_mono h hp),
    fun hp => le_of_res h ((res_focus _ _ h).le.trans hp) (fun _ k ha => by
      rw [res_focus_apart _ _ h k ha, ← res_tap _ k]
      exact res_mono k hq)⟩

theorem focus_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L J X).focus I a = tap a :=
  (eq_focus h (res_tap _ h) (fun _ k _ => res_tap _ k)).symm

theorem cap_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).cap a = P.cap a := by
  rw [cap, ← focus_tap _ h, ← defect_sub_defect, defect_focus _ _ _ h,
    defect_focus _ _ _ h, defect_sub_defect]
  rfl

theorem focus_sup (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊔ Q).focus I a = P.focus I a ⊔ Q.focus I a := by
  symm
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha, sup_idem]

theorem focus_inf (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊓ Q).focus I a = P.focus I a ⊓ Q.focus I a := by
  symm
  apply eq_focus h
  · rw [res_inf _ _ h, res_focus _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_inf _ _ k, res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha, inf_idem]

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) := by
  apply eq_focus h
  · rw [res_shift _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_shift _ _ k, res_focus_apart _ _ h k ha, shift_tap]

theorem pull_focus (Q : Probe L J Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.focus I a).pull a f = (Q.pull a f).focus I a := by
  apply eq_focus h
  · rw [res_pull _ _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_pull _ _ _ k, res_focus_apart _ _ h k ha, pull_tap]

theorem focus_raise (P : Probe L J X) (h : J ≤ I)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.focus I a ⊔ tap b = (P ⊔ tap b).focus I b := by
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_tap _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_tap _ k]
    exact sup_eq_right.mpr (tap_mono fun r hr => hab r (k hr))

/-! ## Masks -/

def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a

@[simp] theorem mask_self (a b : Plane) : (mask I a b : Probe L I X) = tap b :=
  focus_self _ _

theorem res_mask (a b : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).res J = tap b := res_focus _ _ h

theorem res_mask_apart (a b : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (mask J a b : Probe L I X).res K = tap a :=
  res_focus_apart _ _ h k hk

theorem mask_mono (h : J ≤ I) (hbc : ∀ r ∈ J, temp r b ≤ temp r c) :
    (mask J a b : Probe L I X) ≤ mask J a c :=
  focus_mono h (tap_mono hbc)

theorem tap_le_mask (h : J ≤ I) (hab : ∀ r ∈ J, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ mask J a b :=
  (focus_tap _ h).ge.trans (focus_mono h (tap_mono hab))

theorem mask_le_tap (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    (mask J a b : Probe L I X) ≤ tap b :=
  (focus_le_iff h (tap_mono hab)).mpr (res_tap _ h).ge

theorem shift_mask (a b c : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).shift c = mask J (a+c) (b+c) := by
  rw [mask, mask, shift_focus _ _ _ h, shift_tap]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
