module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2 BSD.SharedCat
open Subobject

/-! ## Increment lemma -/

private theorem increments_aux {f : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) {x b M : ℝ}
    (h : ∀ y ≥ x, b ≤ f (y + d) - f y)
    (hM : ∀ y ≥ x, f y ≤ M) : b ≤ 0 := by
  by_contra! hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - f x)/b)
  have : ∀ i : ℕ, ∃ y ≥ x, f x + i*b ≤ f y := by
    intro i; induction i with
    | zero => exact ⟨x,le_rfl,by simp⟩
    | succ i hi =>
      obtain ⟨y, hy, hi⟩ := hi
      exact ⟨y+d, by linarith, by push_cast; linarith [h y hy]⟩
  obtain ⟨y,hy,hle⟩ := this n
  linarith [(div_lt_iff₀ hb).mp hn, hM y hy]

/-- Monotone increments of a function of known asymptotic slope. -/
theorem increments {f : ℝ → ℝ} {d q M : ℝ} (hd : 0 ≤ d)
    (mono : Monotone (fun x => f x - f (x-d)))
    (bound : ∀ x, 0 ≤ x → |f x - q*x| ≤ M) :
    IsLUB (Set.range (fun x => f x - f (x-d))) (q*d) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    apply sub_nonpos.mp
    refine increments_aux (f := fun x => f x - q*x) hd (x := max x 0) (M := M) ?_ ?_
    · intro y hy
      have e : x ≤ y+d := (le_max_left ..).trans (hy.trans (le_add_of_nonneg_right hd))
      have z := mono e
      dsimp only at z
      rw [add_sub_cancel_right] at z
      linarith
    · exact fun y hy => (abs_le.mp (bound y ((le_max_right ..).trans hy))).2
  · intro b hb
    apply sub_nonpos.mp
    refine increments_aux (f := fun x => q*x - f x) hd (x := 0) (M := M) ?_ ?_
    · intro y _
      have : f (y+d) - f y ≤ b := hb ⟨y+d, by simp⟩
      linarith
    · intro y hy; linarith [(abs_le.mp (bound y hy)).1]

namespace Sector

variable (S : Sector)

/-- Move a pole to any given width, adding at the auxiliary place. -/
@[expose]
def widen (p : Pole) (w : ℝ) : Pole :=
  p + (w - p.width) • Pole.atBase (Pane.aux S.v)

@[simp] theorem widen_width (p w) : (S.widen p w).width = w := by simp [widen]

@[simp] theorem widen_self (p) : S.widen p p.width = p := by simp [widen]

theorem widen_mono (p) : Monotone (S.widen p) :=
  fun _ _ le => add_le_add le_rfl (smul_le_smul_of_nonneg_right
    (sub_le_sub_right le _) (Pole.atBase_nonneg _))

theorem At.widen {S} {p h} (a : At S p h) (w) : S.At (S.widen p w) h := by
  intro x hx
  simp [Sector.widen, a x hx, x.atBase_lab_of_ne (Pane.ne_aux S.v)]

end Sector

namespace Theatre

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable {P : ProCompletion C} (T : Theatre P)

/-- A jet whose sizes are width-invariant, with a known asymptotic. -/
structure Regular (j : JetIndex) : Prop where
  invariant {p q : Pole} (e : p.width = q.width) (s) :
    size (T.jet p j s) = size (T.jet q j s)
  bound (s : ℝ) : ∃ M, ∀ p,
    |size (T.jet p j s) - max 0 (1 - max s 0 / j.1.a) * len (T.W.obj p)| ≤ M

variable {S : Sector} {p q : Pole} {h h' : ℝ}

theorem push_jet (le : p ≤ q) (j s) :
    (T.jet p j s).push (T.W.incl le) = T.W.cut le ⊓ T.jet q j s := by
  rw [← T.pull_jet le, push_pull]; rfl

@[expose]
def view (S : Sector) (h : ℝ) {p} (X : Subobject (T.W.obj p)) :
    Subobject ((T.run S).L h) :=
  (X.fmap P.i).push (T.eval S h p)

theorem view_mono (S : Sector) (h : ℝ) {p} : Monotone (T.view S h (p := p)) :=
  fun _ _ le => push_mono _ (fmap_mono _ le)

theorem image_view (a : S.Below p h) (X) (d) :
    (T.run S).image d (T.view S h X) = X.push (T.read S h d p) := by
  apply fmap_injective P.i
  rw [Run.fmap_image, view, ← push_comp, T.eval_π a, fmap_push]

theorem size_image_view_jet (a : S.At p h) (j s d) :
    size ((T.run S).image d (T.view S h (T.jet p j s))) =
      size (T.jet p j s) - size (T.jet (p - d⁺ • S.pole) j s) := by
  rw [T.image_view a.below, eq_sub_iff_add_eq, add_comm,
    ← size_push_of_mono (T.W.incl (S.lower p d)), push_jet,
    ← T.kernel_read a, inf_comm, size_inf_add_size_push]

theorem view_push (le : p ≤ q) (a : S.Below q h) (X) :
    T.view S h (X.push (T.W.incl le)) = T.view S h X := by
  rw [view, fmap_push, ← push_comp, T.incl_eval le a, view]

theorem view_jet_mono (le : p ≤ q) (a : S.Below q h) (j s) :
    T.view S h (T.jet p j s) ≤ T.view S h (T.jet q j s) := by
  rw [← T.view_push le a, push_jet]
  exact T.view_mono _ _ inf_le_right

theorem view_incl (a : S.Below p h) (hh : h ≤ h') (X : Subobject (T.W.obj p)) :
    (T.view S h X).push ((T.run S).incl hh) = T.view S h' X := by
  rw [view, ← push_comp, T.eval_incl a, view]

/-- Laurent jet vanishing: take the join from global wires. -/
def laurent (S : Sector) (h : ℝ) (j : JetIndex) (s : ℝ) : Subobject ((T.run S).L h) :=
  ⨆ p : {p // S.At p h}, T.view S h (T.jet p j s)

theorem view_le_laurent (a : S.Below p h) (j s) :
    T.view S h (T.jet p j s) ≤ T.laurent S h j s := by
  obtain ⟨q,le,b⟩ := a.exists_ge
  exact le_iSup_of_le ⟨q,b⟩ (T.view_jet_mono le b.below j s)

theorem laurent_anti (S h j) : Antitone (T.laurent S h j) :=
  fun _ _ le => iSup_mono fun _ => T.view_mono _ _ (T.jet_anti _ _ le)

theorem laurent_incl (S) (hh : h ≤ h') (j s) :
    (T.laurent S h j s).push ((T.run S).incl hh) ≤ T.laurent S h' j s := by
  rw [push_le_iff_le_pull, laurent]
  refine iSup_le fun p => ?_
  rw [← push_le_iff_le_pull, T.view_incl p.property.below]
  exact T.view_le_laurent (p.property.below.raise hh) ..

namespace Regular

variable [Length.Complete C] {T} {j : JetIndex} (r : T.Regular j)
include r

theorem size_image_widen
    {ι : Type*} {p : ι → Pole}
    (a : ∀ i, S.At (p i) h)
    (hd : Directed (· ≤ ·) p)
    (hw : ∀ w : ℝ, ∃ i, w ≤ (p i).width) (s d) :
    size ((T.run S).image d (⨆ i, T.view S h (T.jet (p i) j s))) =
      max 0 (1 - max s 0 / j.1.a) * len ((T.run S).slot h d) := by
  let : Nonempty ι := (hw 0).nonempty
  let slope := max 0 (1 - max s 0 / j.1.a) * T.factor
  let z := S.widen (h • S.pole)
  have az (x) : S.At (z x) h := (S.at_pole h).widen x
  let f (x) := size (T.jet (z x) j s)
  obtain ⟨M,b⟩ := r.bound s
  have bf (x : ℝ) (hx : 0 ≤ x) : |f x - slope*x| ≤ M := by
    have := b (z x)
    rwa [T.len_obj, S.widen_width, posPart_eq_self.mpr hx, mul_comm x, ← mul_assoc] at this
  let D (x) := f x - f (x - d⁺ * S.width)
  let g (p) := (T.run S).image d (T.view S h (T.jet p j s))
  have gs (p) (a : S.At p h) : size (g p) = D p.width := by
    unfold g D f
    rw [T.size_image_view_jet a]
    exact congrArg₂ _ (r.invariant (by simp [z]) _) (r.invariant (by simp [z]) _)
  have gm {p q} (le : p ≤ q) (a : S.At q h) : g p ≤ g q :=
    (T.run S).image_mono d (T.view_jet_mono le a.below _ _)
  have mono : Monotone D := by
    have e (x) : size (g (z x)) = D x := by rw [gs _ (az x), S.widen_width]
    intro x y le
    rw [← e, ← e]
    exact size_mono (gm (S.widen_mono _ le) (az y))
  have lub : IsLUB (Set.range D) (slope * (d⁺ * S.width)) :=
    increments (mul_nonneg (posPart_nonneg _) S.width_nonneg) mono bf
  rw [Run.image_iSup]
  trans slope * (d⁺ * S.width)
  · change size (⨆ i, g (p i)) = _
    apply le_antisymm
    · have dg : Directed (· ≤ ·) (fun i => g (p i)) := by
        intro i j; obtain ⟨k,hi,hj⟩ := hd i j
        exact ⟨k,gm hi (a k),gm hj (a k)⟩
      rw [size_iSup dg]
      exact ciSup_le fun i => (gs _ (a i)).le.trans (lub.1 ⟨_,rfl⟩)
    · apply lub.2
      rintro _ ⟨w,rfl⟩
      obtain ⟨i,hi⟩ := hw w
      exact (mono hi).trans ((gs _ (a i)).ge.trans (size_mono (le_iSup (fun i => g (p i)) i)))
  · rw [Run.len_slot, run_weight]
    change _ = _ * (d⁺ * _)
    unfold slope; ring

theorem size_image_laurent (S h s d) :
    size ((T.run S).image d (T.laurent S h j s)) =
      max 0 (1 - max s 0 / j.1.a) * len ((T.run S).slot h d) := by
  unfold laurent
  refine r.size_image_widen (fun p => p.property) ?_ ?_ s d
  · intro p q; exact ⟨⟨_,p.property.sup q.property⟩,le_sup_left,le_sup_right⟩
  · intro w; exact ⟨⟨_,(S.at_pole h).widen w⟩,(S.widen_width ..).ge⟩

theorem pull_laurent (S) (hh : h ≤ h') (s) :
    (T.laurent S h' j s).pull ((T.run S).incl hh) = T.laurent S h j s :=
  (T.run S).pull_eq_of_size (X := fun h => T.laurent S h j s)
    (fun h d => r.size_image_laurent S h s d) hh (T.laurent_incl S hh j s)

/-- Local jet at a sector. -/
@[expose]
def jet (S : Sector) : (T.run S).Jet where
  width := j.1.a
  width_pos := Rat.cast_pos.mpr j.1.pos
  van h := T.laurent S h j
  van_anti h := T.laurent_anti S h j
  pull_van := r.pull_laurent S
  size_van := r.size_image_laurent S

theorem jet_width (S) : (r.jet S).width = j.1.a := rfl

theorem van_eq (S h s) : (r.jet S).van h s = T.laurent S h j s := rfl

/-- Global jet vanishing implies local jet vanishing. -/
theorem eval_jet (a : S.Below p h) (s) :
    ((T.jet p j s).fmap P.i).push (T.eval S h p) ≤ (r.jet S).van h s :=
  T.view_le_laurent a j s

theorem read_jet (a : S.Below p h) (s d) :
    (T.jet p j s).push (T.read S h d p) ≤ (T.run S).image d ((r.jet S).van h s) := by
  rw [← T.image_view a]; exact (T.run S).image_mono d (r.eval_jet a s)

theorem iSup_view {ι : Type*} {p : ι → Pole}
    (a : ∀ i, S.At (p i) h)
    (hd : Directed (· ≤ ·) p)
    (hw : ∀ w : ℝ, ∃ i, w ≤ (p i).width) (s) :
    (⨆ i, T.view S h (T.jet (p i) j s)) = (r.jet S).van h s := by
  refine (T.run S).eq_of_size (iSup_le fun i => r.eval_jet (a i).below s) fun d => ?_
  rw [r.size_image_widen a hd hw, van_eq, r.size_image_laurent]

theorem iSup_read {ι : Type*} {p : ι → Pole}
    (a : ∀ i, S.At (p i) h)
    (hd : Directed (· ≤ ·) p)
    (hw : ∀ w : ℝ, ∃ i, w ≤ (p i).width) (s d) :
    (⨆ i, (T.jet (p i) j s).push (T.read S h d (p i))) =
      (T.run S).image d ((r.jet S).van h s) := by
  rw [← r.iSup_view a hd hw, Run.image_iSup]
  exact iSup_congr fun i => (T.image_view (a i).below _ _).symm

end Regular
end Theatre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
