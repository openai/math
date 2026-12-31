module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.Realization
import OAI.NumberTheory.Langlands.ScoreCAT
import Mathlib.Tactic.LinearCombination

/-!
# Through a finite tunnel

Read a gap through a finite tunnel — clip to a fixed interval, of
finite length — to get a real directed distance and swatch
geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section
open scoped ENNReal

variable {L : Type} [CompleteLattice L]

structure Tunnel (L : Type) [CompleteLattice L] where
  j : Gap L
  lo : L
  hi : L

namespace Tunnel

variable (t : Tunnel L)

def lift (x : L) := (x ⊔ t.lo) ⊓ t.hi

def d (x y) := (t.j (t.lift x) (t.lift y)).toReal

def over (x y) := (t.j (t.lift x ⊓ t.lift y) t.lo).toReal

def len := (t.j t.hi t.lo).toReal

structure Finite : Prop where
  le : t.lo ≤ t.hi
  fin : t.j t.hi t.lo ≠ ⊤

lemma lift_le (x) : t.lift x ≤ t.hi := inf_le_right

lemma lift_mono : Monotone t.lift := fun _ _ h => inf_le_inf_right _ (sup_le_sup_right h _)

lemma nn (x y) : 0 ≤ t.d x y := ENNReal.toReal_nonneg
lemma over_nn (x y) : 0 ≤ t.over x y := ENNReal.toReal_nonneg
lemma len_nn : 0 ≤ t.len := ENNReal.toReal_nonneg

namespace Finite

variable {t} (h : t.Finite) {x y u v : L}
include h

lemma le_lift (x) : t.lo ≤ t.lift x := le_inf le_sup_right h.le

lemma lift_eq (hx : x ≤ t.hi) : t.lift x = x ⊔ t.lo :=
  inf_eq_left.mpr (sup_le hx h.le)

lemma lift_hi : t.lift t.hi = t.hi := by rw [h.lift_eq le_rfl, sup_eq_left.mpr h.le]

lemma lift_lo (hx : x ≤ t.lo) : t.lift x = t.lo := by
  rw [h.lift_eq (hx.trans h.le), sup_eq_right.mpr hx]

lemma finite (hx : x ≤ t.hi) (hy : t.lo ≤ y) : t.j x y ≠ ⊤ :=
  (lt_of_le_of_lt (t.j.mono hx hy) (lt_top_iff_ne_top.mpr h.fin)).ne

lemma lf (x y) : t.j (t.lift x) (t.lift y) ≠ ⊤ := h.finite (t.lift_le _) (h.le_lift _)

lemma d_ofReal (hx : x ≤ t.hi) (y) :
    ENNReal.ofReal (t.d x y) = t.j x (y ⊔ t.lo) := by
  rw [d, ENNReal.ofReal_toReal (h.lf _ _), show t.lift y = _ from lift.eq_def ..,
    t.j.trim_inf (t.lift_le _), h.lift_eq hx, t.j.sup_diag]

lemma d_le (x y) : ENNReal.ofReal (t.d x y) ≤ t.j x y := by
  rw [d, ENNReal.ofReal_toReal (h.lf _ _)]
  exact (t.j.inf_diag_le ..).trans (t.j.sup_diag_le ..)

lemma len (hx : x ≤ t.lo) : t.d t.hi x = t.len := by
  rw [d, h.lift_hi, h.lift_lo hx]; rfl

lemma total : t.over t.hi t.hi = t.len := by rw [over, h.lift_hi, inf_idem]; rfl

lemma mono (hx : x ≤ u) (hy : v ≤ y) : t.d x y ≤ t.d u v :=
  ENNReal.toReal_mono (h.lf _ _) (t.j.mono (t.lift_mono hx) (t.lift_mono hy))

lemma bound (x y) : t.d x y ≤ t.len :=
  ENNReal.toReal_mono h.fin (t.j.mono (t.lift_le _) (h.le_lift _))

lemma over_bound (x y) : t.over x y ≤ t.len :=
  ENNReal.toReal_mono h.fin (t.j.mono_left (inf_le_left.trans (t.lift_le _)))

lemma add (hx : y ≤ x) (hy : u ≤ y) : t.d x y + t.d y u = t.d x u := by
  unfold d
  rw [←ENNReal.toReal_add (h.lf _ _) (h.lf _ _), t.j.add (t.lift_mono hx) (t.lift_mono hy)]

lemma tri (x y u) : t.d x u ≤ t.d x y + t.d y u := by
  unfold d
  rw [←ENNReal.toReal_add (h.lf _ _) (h.lf _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.lf _ _, h.lf _ _⟩) (t.j.triangle ..)

lemma d_sup (hx : x ≤ t.hi) (hy : y ≤ t.hi) (v) :
    t.d (x ⊔ y) v ≤ t.d x v + t.d y v := by
  rw [←ENNReal.ofReal_le_ofReal_iff (add_nonneg (t.nn ..) (t.nn ..)),
      ENNReal.ofReal_add (t.nn ..) (t.nn ..),
      h.d_ofReal (sup_le hx hy), h.d_ofReal hx, h.d_ofReal hy]
  exact t.j.sup_left ..

lemma lack (x y) : t.over x x - t.over x y = t.d x y := by
  rw [over, inf_idem, t.j.split _ (h.le_lift y), ENNReal.toReal_add (h.lf _ _)
    (h.finite (inf_le_left.trans (t.lift_le _)) le_rfl), over, add_sub_cancel_right]
  rfl

lemma over_move (x y u v) :
    t.over x y ≤ t.over u v + t.d x u + t.d y v := by
  have a x y v : t.over x y ≤ t.over x v + t.d y v := by
    linear_combination h.tri x y v + h.lack x v - h.lack x y
  have c x y : t.over x y = t.over y x := by unfold over; rw [inf_comm]
  linear_combination a x y v + a v x u + c x v + c v u

lemma over_diag (x) : t.len - t.over x x = t.d t.hi x := by
  rw [←h.lack, h.total, over, over, inf_idem, h.lift_hi, inf_eq_right.mpr (t.lift_le x)]

/-- When the tunnel base splits, overlap is bounded by residual
codimension inside a meet. -/
lemma over_meet [IsModularLattice L] (hx : x ≤ t.hi) (hy : y ≤ t.hi)
    {a b} (ha : a ≤ x) (hb : b ≤ y) (e : a ⊔ b = t.lo) :
    ENNReal.ofReal (t.over x y) = t.j (x ⊓ y) t.lo := by
  rw [over, ENNReal.ofReal_toReal (h.finite (inf_le_left.trans (t.lift_le _)) le_rfl),
    h.lift_eq hx, h.lift_eq hy, ←e]
  have h₁ : x ⊔ (a ⊔ b) = b ⊔ x := by rw [←sup_assoc, sup_eq_left.mpr ha, sup_comm]
  have h₂ : y ⊔ (a ⊔ b) = a ⊔ y := by rw [sup_left_comm, sup_eq_left.mpr hb]
  rw [h₁, h₂]

  rw [sup_inf_assoc_of_le _ (hb.trans le_sup_right), sup_comm a y,
    ← inf_sup_assoc_of_le _ ha, sup_comm b, sup_assoc, t.j.sup]

lemma geometry {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    (S : Swatch M) (f : M → L) (hf : Monotone f)
    (bot : f ⊥ ≤ t.lo) (top : f ⊤ = t.hi)
    (e : ∀ x y, S.over x y = t.over (f x) (f y)) :
    S.Geometry := by
  have : Fact (t.lo ≤ t.hi) := ⟨h.le⟩
  let g : Gap (Set.Icc t.lo t.hi) :=
    { run := fun x y => t.j x y
      zero := fun l => t.j.zero l
      add := fun l m => t.j.add l m
      sup := fun _ _ => t.j.sup ..
      inf := fun _ _ => t.j.inf .. }
  have fg : g.Finite := ⟨fun x y => lt_top_iff_ne_top.mpr (h.finite x.2.2 y.2.1)⟩
  obtain ⟨R⟩ := fg.realization
  let q (x : M) : Set.Icc t.lo t.hi :=
    ⟨t.lift (f x), h.le_lift _, t.lift_le _⟩
  have qb : q ⊥ = ⊥ := Subtype.ext (h.lift_lo bot)
  have qt : q ⊤ = ⊤ := Subtype.ext ((congrArg _ top).trans h.lift_hi)
  suffices S.Witness (fun x => R.proj (q x)) 1 from this.geometry
  refine ⟨zero_le_one, R.mono.comp (fun _ _ l => t.lift_mono (hf l)),
    by rw [qb, R.proj_bot], by rw [qt, R.proj_top], fun x y => ?_⟩
  rw [one_mul, e, ←R.proj_inf, R.rk_proj]; rfl

lemma trim (hx : x ≤ t.hi) (hy : y ≤ t.hi) :
    t.d (x ⊔ y) y = t.d x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (t.nn ..) (t.nn ..),
    h.d_ofReal (sup_le hx hy), h.d_ofReal hx]
  exact t.j.trim_sup _ le_sup_left

end Finite

lemma invariant (f : L ≃o L) (lo : f t.lo = t.lo) (hi : f t.hi = t.hi)
    (j : ∀ x y, t.j (f x) (f y) = t.j x y) (x y) :
    t.over (f x) (f y) = t.over x y := by
  have l z : t.lift (f z) = f (t.lift z) := by simp [lift, lo, hi]
  rw [over, l, l, ←map_inf, ←lo, j]
  rfl

end Tunnel
end OAI.NumberTheory.Langlands.BlochKato.Pump
