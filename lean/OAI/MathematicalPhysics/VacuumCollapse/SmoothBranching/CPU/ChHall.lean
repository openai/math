module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Exact wave operations over logarithmic times

Here we record Green operator estimates obtainable just by energy,
before using ray geometry. These estimates act as controls when
neglecting errors in the kernel argument. They also give weighted
costs, useful for finite differences (compare Ch2).

The `Hall` terminology here refers to the chamber over an interval,
with margins intrinsic to the estimates: spatially the region is
open, and the time interval has an infinitesimal halo. Thus a point
being in the hall is preserved under any infinitesimal change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open EAlg Param Ultra
open scoped ContDiff

namespace Ch

/-- The linear wave expression with given coefficients. -/
def slate (c : Coeff) (u : CFld) : CFld :=
  fun z => (c z).toComplex.resid (WJ.j2 u z)

end Ch

/-- The actual linear wave operator, complexified. -/
def linWave [Clock] [Drum] : Hy (Fld → CFld → CFld) :=
  fun n => Ch.slate (lc n)

namespace Ch
open scoped Ultra.Grow

/-- Test window. -/
structure Showing [Clock] [Scale] (n : Hy Fld) (l r : Hy ℝ) : Prop where
  valid : ValidN n
  left : Alive l
  right : NearTime l r
  le : Ev (l ≤ r)

/-- Halo around the closed interval. -/
def Halo (l r t : Hy ℝ) : Prop :=
  (max (l - t) 0 ≺[Budget.level YY] 1) ∧
  (max (t - r) 0 ≺[Budget.level YY] 1)

def InHall (l r : Hy ℝ) (z : Hy (V 4)) : Prop :=
  Inner z ∧ Halo l r (z 0)

/-- Source or solution in the hall, smooth and vanishing before the left end.
Only points in the hall matter. -/
def Src (l r : Hy ℝ) (f : Hy CFld) : Prop :=
  ∀ ⦃z : Hy (V 4)⦄, InHall l r z →
    Ev (ContDiffAt ℝ ∞ f z ∧ (z 0 ≤ l → f z = 0))

def Cost [Scale] (l r p d : Hy ℝ) (f : Hy CFld) : Prop :=
  ∀ ⦃z : Hy (V 4)⦄, InHall l r z → Typed p d f z

/-- Exponential growth parameter for short-cost estimates. -/
class Volume where
  gain : Hy ℝ

export Volume (gain)

def Weighted [Scale] [Volume] (l r a : Hy ℝ) (f : Hy CFld) : Prop :=
  ∀ ⦃z : Hy (V 4)⦄, InHall l r z →
    Real.exp (-gain * (z 0 - l)) * ‖f z‖ ≲[sub] hh ^ a

section
variable [Clock] [Drum] [Green]

/-- Exact Green properties through ordinary wave uniqueness and existence. -/
class Act1 : Prop where
  star_w : Ev (∀ n : Fld, ∀ l : ℝ, ∀ f : CFld, star (w n l f) = w n l (star f))
  src_w {n : Hy Fld} {l r : Hy ℝ} {f : Hy CFld} [Scale] :
    Showing n l r → Src l r f → Src l r (w n l f)
  linWave_w {n : Hy Fld} {l r : Hy ℝ} {f : Hy CFld} {z : Hy (V 4)} [Scale] :
    Showing n l r → Src l r f → InHall l r z → Ev (linWave n (w n l f) z = f z)
  w_linWave {n : Hy Fld} {l r : Hy ℝ} {f : Hy CFld} {z : Hy (V 4)} [Scale] :
    Showing n l r → Src l r f → InHall l r z → Ev (w n l (linWave n f) z = f z)
  eq_w {n : Hy Fld} {l r b : Hy ℝ} {u f : Hy CFld} [Scale] :
    Showing n l r → Src l r u → Src l r f →
    Std YY b → Ev (0.12 ≤ b ∧ b < Rcpu) →
    (∀ z : Hy (V 4), Ev (z 0 ∈ Set.Icc l r ∧ rad (sp z) ≤ b) →
      Ev (linWave n u z = f z)) →
    (∀ z : Hy (V 4), Ev (z 0 ∈ Set.Icc l r ∧ rad (sp z) ≤ b) →
      Ev (u z = w n l f z))

export Act1 (star_w src_w linWave_w w_linWave eq_w)

/-- Coarse Green estimates via spacetime energy. -/
class Act2 [Volume] : Prop where
  gain_std : Std YY gain
  gain_ge : Ev (1 ≤ gain)
  weighted_w [Scale] {n : Hy Fld} {l r p d a : Hy ℝ} {f : Hy CFld} :
    Showing n l r → Src l r f → Cost l r p d f →
    Std YY p → Ev (1 ≤ p ∧ p ≤ 1.1) → Std YY d →
    Std YY a → Weighted l r a f → Weighted l r (a - 10) (w n l f)
  coarse_w [Scale] {n : Hy Fld} {l r : Hy ℝ} :
    Showing n l r → ∃ P : Hy ℝ, Std YY P ∧ Ev (2 ≤ P) ∧
      ∀ ⦃p d : Hy ℝ⦄ ⦃f : Hy CFld⦄, Src l r f → Cost l r p d f →
        Std YY p → Ev (1 ≤ p ∧ p ≤ 1.1) → Std YY d →
        ∃ d' : Hy ℝ, Std YY d' ∧ Cost l r P d' (w n l f)

export Act2 (gain_std gain_ge weighted_w coarse_w)

end

/-! ## The hall -/

open Set
variable {l r l' r' t t' : Hy ℝ} {z : Hy (V 4)}

lemma Halo.of_mem (ht : Ev (t ∈ Icc l r)) : Halo l r t := by
  have h : Ev (max (l - t) 0 = 0 ∧ max (t - r) 0 = 0) := by
    filter_upwards [ht] with i h
    exact ⟨max_eq_right (sub_nonpos.mpr h.1), max_eq_right (sub_nonpos.mpr h.2)⟩
  unfold Halo
  ugrow [h]

lemma Halo.trans (ht : Halo l' r' t) (hl : Halo l r l') (hr : Halo l r r') :
    Halo l r t := by
  have aux (a b c : Hy ℝ)
      (h : max (a - b) 0 ≺[Budget.level YY] 1)
      (k : max (b - c) 0 ≺[Budget.level YY] 1) :
      max (a - c) 0 ≺[Budget.level YY] 1 := by
    have m : Ev (0 ≤ max (a - c) 0 ∧ max (a - c) 0 ≤ max (a - b) 0 + max (b - c) 0) :=
      .of_forall ⟨le_max_right .., max_le
        ((sub_add_sub_cancel _ _ _).ge.trans (add_le_add (le_max_left ..) (le_max_left ..)))
        (add_nonneg (le_max_right ..) (le_max_right ..))⟩
    ugrow [h, k, m]
  exact ⟨aux _ _ _ hl.1 ht.1, aux _ _ _ ht.2 hr.2⟩

lemma Halo.move (ht : Halo l r t) (h : t' - t ≺[Budget.level YY] 1) :
    Halo l r t' := by
  suffices Halo t t t' from this.trans ht ht
  have k : Ev (0 ≤ max (t' - t) 0 ∧ max (t' - t) 0 ≤ |t' - t| ∧
      0 ≤ max (t - t') 0 ∧ max (t - t') 0 ≤ |t' - t|) :=
    .of_forall ⟨le_max_right .., max_le (le_abs_self _) (abs_nonneg _), le_max_right ..,
      by rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)⟩
  unfold Halo
  ugrow [h, k]

lemma InHall.inner (h : InHall l r z) : Inner z := h.1

lemma InHall.halo (h : InHall l r z) : Halo l r (z 0) := h.2

lemma InHall.trans (h : InHall l' r' z) (hl : Halo l r l') (hr : Halo l r r') :
    InHall l r z := ⟨h.1, h.2.trans hl hr⟩

namespace Showing

variable [Clock] [Scale] {n : Hy Fld} (h : Showing n l r)
include h

lemma ok : Scale.Ok := h.left.ok

lemma halo_left : Halo l r l := Halo.of_mem (h.le.mono fun e => ⟨le_rfl, e⟩)

lemma halo_right : Halo l r r := Halo.of_mem (h.le.mono fun e => ⟨e, le_rfl⟩)

lemma near (ht : Halo l r t) : NearTime l t := by
  have m : Ev (|t - l| ≤ max (l - t) 0 + max (t - r) 0 + |r - l|) :=
    .of_forall (by grind)
  have hr := h.right
  unfold NearTime at *
  ugrow [hr, h.ok.one_strict_L, m, ht.1, ht.2]

variable [ClockOK]

lemma alive (ht : Halo l r t) : Alive t :=
  h.left.shift <| ((h.near ht).mono level_le_powb).trans (h.ok.L_sub.1.mono sub_le_powb)

lemma inCh (hz : InHall l r z) : InCh z := ⟨h.alive hz.2, hz.1⟩

lemma narrow (hl : Halo l r l') (hr : Halo l r r') (le : Ev (l' ≤ r')) :
    Showing n l' r' := by
  refine ⟨h.valid, h.alive hl, ?_, le⟩
  have m : Ev (r' - l' = (r' - l) - (l' - l)) := .of_forall (by intro; abel)
  have f := h.near hl
  have g := h.near hr
  unfold NearTime at *
  ugrow [m, f, g]

end Showing

variable {f g : Hy CFld}

lemma Src.narrow (hf : Src l r f) (hl : Halo l r l) (hr : Halo l r r') :
    Src l r' f :=
  fun _ hz => hf (hz.trans hl hr)

lemma Src.zero : Src l r 0 :=
  fun _ _ => .of_forall ⟨contDiffAt_const, fun _ => rfl⟩

lemma Src.sub (hf : Src l r f) (hg : Src l r g) : Src l r (f - g) := by
  intro z hz
  filter_upwards [hf hz, hg hz] with i h k
  exact ⟨h.1.sub k.1, fun e => sub_eq_zero.mpr ((h.2 e).trans (k.2 e).symm)⟩

lemma Cost.narrow [Scale] {p d : Hy ℝ} (hf : Cost l r p d f)
    (hl : Halo l r l') (hr : Halo l r r') :
    Cost l' r' p d f :=
  fun _ hz => hf (hz.trans hl hr)

end Ch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
