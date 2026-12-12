module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Pattern
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ShearTest
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Exponential
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

open scoped Alphabet

class DistanceKit (M : World) : Prop extends PatternKit M where
  rd_nonneg {a : ★ Arena} {A : Wire} (x y : A.Register a) : 0 ≤ rd x y
  rd_self {a : ★ Arena} {A : Wire} (x : A.Register a) : rd x x = 0
  rd_symm {a : ★ Arena} {A : Wire} (x y : A.Register a) : rd x y = rd y x
  rd_triangle {a : ★ Arena} {A : Wire} (x y z : A.Register a) : rd x z ≤ rd x y + rd y z
  shake_nonneg {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (x : A.Register a) (y : B.Register a) : 0 ≤ shake f x y
  shake_neg {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (x : A.Register a) (y : B.Register a) :
    shake (-f) x y = shake f x y
  rd_shake {a : ★ Arena} {A : Wire} (x y : A.Register a) :
    rd x y ≤ shake (.id _) y x + shake (.id _) y x + shake (.id _) x y
  shake_fee {a : ★ Arena} {A : Wire} {B : Wire} {t : Temp} (f : Hom A B) (x : A.Register a) (y : B.Register a) :
    x.Caps t → y.Caps t → shake f x y ^ 2 ≤ (t.width + t.width) * fee f x y
  fee_shake {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (x : A.Register a) (y : B.Register a) :
    fee f x y ≤ sSqrt B.cost * shake f x y
  shake_triangle {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (x x' : A.Register a) (y y' : B.Register a) :
    shake f x y ≤ shake f x' y' + (rd y y' + rd x x') + (rd y y' + rd x x')
  cold_rd {a : ★ Arena} {A : Wire} {t : Temp} (x : A.Register a) : x.Caps t → rd x (cold a t A) ^ 2 ≤ t.width * temp t x

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena DigitWindows.PairedData in
theorem DistanceKit.event : ∀ᵂ M, DistanceKit M := by
  eventually M =>
  refine' { toPatternKit := ‡PatternKit.event, .. }
  all_goals transfer

  · intros; exact dist_nonneg
  · intros; exact dist_self _
  · intros; exact dist_comm ..
  · intros; exact dist_triangle ..
  · intros; exact dist_nonneg
  · intro a A B f x y; rw [tr_neg]; exact displacement_neg (A.tr B f) y x
  · intro a A x y; rw [tr_id,← two_mul]; exact dist_le_displacement ..
  · intro a A B t f x y h k
    rw [← two_mul]
    exact displacement_sq_le _ k.lower h.upper h.ordered
  · intro a A B f x y
    rw [← width_eq]
    exact (Arena.Proof.defect_le_sqrt ..).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (shannon_le_width _)) dist_nonneg)
  · intro a A B f x x' y y'
    unfold displacement
    let s := shear (A.tr B f)
    refine (dist_triangle4 _ (run s (y' ⊠ x')) (y' ⊠ x') _).trans ?_
    rw [dist_run,dist_comm (y' ⊠ x') (y ⊠ x),add_comm (dist (y ⊠ x) _)]
    exact add_le_add (add_le_add le_rfl (dist_pack_le ..)) (dist_pack_le ..)
  · intros _ _ _ _ h; exact h.dist_lower

namespace Wire.Register
export DistanceKit (rd_nonneg rd_self rd_symm rd_triangle shake_nonneg shake_neg rd_shake shake_fee fee_shake shake_triangle cold_rd)
end Wire.Register

open RealAPI

lemma tiny_sq [M : World] [Arith M] {x : ★ ℝ} : Tiny (x ^ 2) ↔ Tiny x := by
  refine ⟨fun h => ?_,fun h => h.pow (by decide)⟩
  rw [← sq_abs] at h
  have q := h.sqrt
  rw [sqrt_sq (abs_nonneg _)] at q
  exact q.of_abs_le le_rfl

lemma tiny_sq_div [M : World] [Arith M] {x ρ : ★ ℝ} (r : 0 ≤ ρ) :
    Tiny (x ^ 2 / ρ) ↔ Tiny (x / sSqrt ρ) := by
  rw [← tiny_sq (x := x / sSqrt ρ), div_pow, sq_sqrt r]

variable [M : World] [Arith M] [DistanceKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}

namespace Near

lemma refl (x : A.Register a) : Near ρ x x := by simp [Near,rd_self]
lemma symm {y : A.Register a} (h : Near ρ x y) : Near ρ y x := by rwa [Near,rd_symm]
lemma trans {y z : A.Register a} (h : Near ρ x y) (k : Near ρ y z) : Near ρ x z :=
  tiny_div_of_le (rd_nonneg ..) (rd_triangle x y z) (by rw [add_div]; exact Tiny.add h k)

end Near

variable {f : Hom A B}

lemma Free.tiny_shake (l : Free ρ f x y) (r : 0 ≤ ρ) (g : t.Good) (h : x.Caps t) (k : y.Caps t) :
    Tiny (shake f x y / sSqrt ρ) := by
  rw [← tiny_sq_div r]
  refine tiny_div_of_le (sq_nonneg _) (shake_fee f _ _ h k) ?_
  rw [mul_div_assoc]
  exact (g.limited.add g.limited).mul_tiny l

lemma free_of_tiny_shake (r : 0 ≤ ρ) (n : B.Narrow ρ) (h : Tiny (shake f x y / sSqrt ρ)) : Free ρ f x y := by
  refine Free.of_le (fee_shake ..) ?_
  have eq : sSqrt (B.cost / ρ) = sSqrt B.cost / sSqrt ρ := by
    refine Eq.trans ?_ (sqrt_sq (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
    rw [div_pow,sq_sqrt r,sq_sqrt (ExactWireKit.cost_nonneg B)]
  have k := (Wire.narrow_iff.mp n).sqrt
  rw [eq] at k
  simpa only [div_mul_div_comm,← sq,sq_sqrt r] using k.mul_tiny h

lemma tiny_shake_of_near {x' : A.Register a} {y' : B.Register a}
    (h : Tiny (shake f x y / sSqrt ρ)) (p : Near ρ x x') (q : Near ρ y y') :
    Tiny (shake f x' y' / sSqrt ρ) := by
  refine tiny_div_of_le (shake_nonneg ..) (shake_triangle f x' x y' y) ?_
  simp only [add_div]
  have t := Tiny.add q.symm p.symm
  exact (h.add t).add t

lemma Live.tiny_shake (l : Live ρ t x) (r : 0 ≤ ρ) (g : t.Good) :
    Tiny (shake (.id A) x x / sSqrt ρ) :=
  l.free.tiny_shake r g l.caps l.caps

lemma live_of_tiny_shake (r : 0 ≤ ρ) (n : A.Narrow ρ) (h : x.Caps t)
    (p : Tiny (shake (.id A) x x / sSqrt ρ)) : Live ρ t x :=
  ⟨h,free_of_tiny_shake r n p,free_of_tiny_shake r n (by rwa [shake_neg])⟩

lemma live_of_D (r : 0 ≤ ρ) (g : t.Good) (n : A.Narrow ρ) (h : x.Caps t)
    (p : Tiny (D x x / ρ)) : Live ρ t x :=
  live_of_tiny_shake r n h
    (Free.tiny_shake (by rwa [Free,FeeKit.fee_id]) r g h h)

open ValuedLattice

namespace RegisterModel.Rep

variable {b : RegisterModel ρ a t} {X : b.Obj A} {Y : b.Obj B} {z : A.Register a}

lemma arr_shake (hx : b.Rep x X) (hy : b.Rep y Y) (f : Hom A B) (n : B.Narrow ρ) :
    Arr f X Y ↔ Tiny (shake f x y / sSqrt ρ) := by
  rw [hx.arr hy]
  exact ⟨fun h => h.tiny_shake b.huge.nonneg b.good hx.caps hy.caps,free_of_tiny_shake b.huge.nonneg n⟩

lemma tiny_shake (hx : b.Rep x X) :
    Tiny (shake (.id A) x x / sSqrt ρ) :=
  hx.live.tiny_shake b.huge.nonneg b.good

lemma near (hx : b.Rep x X) (hz : b.Rep z X) : Near ρ x z := by
  refine tiny_div_of_le (rd_nonneg ..) (rd_shake ..) ?_
  have h := ((hz.arr hx _).mp ((arr_id ..).mpr le_rfl)).tiny_shake b.huge.nonneg b.good hz.caps hx.caps
  have k := ((hx.arr hz _).mp ((arr_id ..).mpr le_rfl)).tiny_shake b.huge.nonneg b.good hx.caps hz.caps
  rw [add_div,add_div]
  exact (h.add h).add k

lemma of_near (hx : b.Rep x X) (n : A.Narrow ρ) (h : z.Caps t) (p : Near ρ x z) :
    b.Rep z X := by
  have m := b.rep_obj (live_of_tiny_shake b.huge.nonneg n h (tiny_shake_of_near hx.tiny_shake p p))
  refine ⟨m.live,le_antisymm ?_ ?_⟩
  · rw [← arr_id,m.arr_shake hx _ n]; exact tiny_shake_of_near hx.tiny_shake p (.refl _)
  · rw [← arr_id,hx.arr_shake m _ n]; exact tiny_shake_of_near hx.tiny_shake (.refl _) p

lemma cold_le (hx : b.Rep x X) :
    trim ((rd x (cold a t A) / t.width) ^ 2 / ρ) ≤ ValuedLattice.size X := by
  rw [hx.size,zoom_apply,Temp.unit,← div_div]
  refine trim_mono (div_le_div_of_nonneg_right ?_ b.huge.nonneg)
  rw [div_pow,sq t.width,← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' b.good.width_pos).mpr ?_) b.good.width_pos.le
  exact cold_rd _ hx.caps

end RegisterModel.Rep

end OAI.AlgebraicGeometry.ZilberPink.Grid
