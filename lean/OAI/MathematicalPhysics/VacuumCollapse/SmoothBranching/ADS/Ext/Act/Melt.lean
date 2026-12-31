module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Melting a rough cutoff

Mollification entirely over the zoom field: to get a nice invariant cutoff,
it's enough to have a liftable one and some room. Convolve with a smooth
radial kernel; in particular, exact symmetries are preserved.

Used e.g. for building the pass masks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A]

variable {w : ℝ}

namespace Melt

def bump (w : ℝ) (x : A) : K :=
  K.smoothTransition (1 - pairZ x x * mon (-(w+w)))

end Melt
open Melt

/-- Radial mollification at scale `mon w`. See `Melt.uniform`, `Melt.mono`, `Melt.turn`. -/
def melt (w : ℝ) (f : A → K) (x : A) : K :=
  (∫ᶻ u, bump w u * f (u + x)) / ∫ᶻ u : A, bump w u

namespace Melt

private theorem bump_support {x : A} (h : bump w x ≠ 0) : Price w x := by
  have l : pairZ x x * mon (-(w+w)) < 1 :=
    lt_of_not_ge (fun he => h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he)))
  rw [mon_neg, ← div_eq_mul_inv, div_lt_one (mon_pos _)] at l
  exact price_pairZ_self.mp ((Price.mon _).of_le (pairZ_self_nonneg _) l.le)

private theorem bump_hol [ElemTheory] (x : A) : Hol (bump w) (disc w x) := by
  by_cases hx : Price w x
  · unfold bump
    refine (hol_smoothTransition (1 - pairZ x x * mon (-(w+w)))).comp
      ((Hol.const 1).sub ((Hol.id.bilinear Hol.id pairZLinear).mul (.const _))) ?_
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_left, ← sub_mul]
    have d : High w (x - y) := neg_sub y x ▸ (mem_disc.mp hy).neg
    have py : Price w y := sub_sub_cancel x y ▸ hx.sub d.price
    have q := (d.pairZ hx).add (py.pairZ_high d)
    rw [pairZ_sub_left, pairZ_sub_right, sub_add_sub_cancel] at q
    simpa only [add_neg_cancel] using q.mul_price (Price.mon (p := -(w+w)))
  · refine (Hol.const 0).congr fun y hy => Eq.symm (of_not_not fun h => hx ?_)
    exact sub_sub_cancel y x ▸ (bump_support h).sub (mem_disc.mp hy).price

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

private theorem bump_lifts : Lifts (bump w : A → K) :=
  ((LiftsOn.const 1).sub ((LiftsOn.id.pairZ LiftsOn.id).mul (.const _))).smoothTransition

variable [IntegrationTheory]

private theorem bump_int : IntegrableZ (bump w : A → K) volumeZ :=
  integrableZ_volumeZ.mpr ⟨bump_lifts, _, fun _ => bump_support⟩

include R
private theorem mass_pos : 0 < ∫ᶻ u : A, bump w u :=
  volumeZ_pos (x := 0) bump_int (fun _ => K.smoothTransition.nonneg _) (by simp [bump])

variable {f g : A → K}

private theorem shift_int (hf : Lifts f) (w : ℝ) (x : A) :
    IntegrableZ (fun u => bump w u * f (u+x)) volumeZ :=
  bump_int.mul_right (hf.comp (LiftsOn.id.add (.const _)) (mapsTo_univ _ _))

theorem const (w : ℝ) (x : A) (c : K) : melt w (fun _ => c) x = c := by
  rw [melt, integralZ_mul_const, mul_comm, mul_div_cancel_right₀ _ mass_pos.ne']

variable [GenericTheory]

theorem mono (hf : Lifts f) (hg : Lifts g) {x : A}
    (h : ∀ y, Price w (y-x) → f y ≤ g y) : melt w f x ≤ melt w g x := by
  rw [melt, melt, div_le_div_iff_of_pos_right mass_pos]
  refine integralZ_mono (shift_int hf _ _) (shift_int hg _ _) fun u _ => ?_
  by_cases z : bump w u = 0
  · simp only [z, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h _ (by rw [add_sub_cancel_right]; exact bump_support z))
      (K.smoothTransition.nonneg _)

theorem mem (hf : Lifts f) {x : A} {a b : K}
    (h : ∀ y, Price w (y-x) → f y ∈ Icc a b) : melt w f x ∈ Icc a b :=
  ⟨(const w x a).symm.le.trans (mono (.const a) hf (fun y hy => (h y hy).1)),
    (mono hf (.const b) (fun y hy => (h y hy).2)).trans (const w x b).le⟩

theorem eq (hf : Lifts f) {x : A} {c : K}
    (h : ∀ y, Price w (y-x) → f y = c) : melt w f x = c :=
  (mono hf (.const c) (fun y hy => (h y hy).le)).antisymm
      (mono (.const c) hf (fun y hy => (h y hy).ge)) |>.trans (const w x c)

theorem uniform [ElemTheory] (hf : Lifts f) (w : ℝ) : UniformZ w (melt w f) := by
  unfold melt
  simp only [div_eq_mul_inv]
  constructor
  · refine LiftsOn.mul (LiftsOn.integralZ ?_ ?_) (.const _)
    · exact (bump_lifts.comp LiftsOn.id.snd (mapsTo_univ _ _)).mul
        (hf.comp (LiftsOn.id.snd.add LiftsOn.id.fst) (mapsTo_univ _ _))
    · obtain ⟨t, ht, hs, h⟩ := (bump_int (A := A) (w := w)).support
      exact ⟨t, ht, hs, fun _ _ u hu hne => h u hu ((mul_ne_zero_iff.mp hne).1)⟩
  · intro x
    apply Hol.mul _ (.const _)
    let F (y u : A) := bump w (u-y) * f u
    have hi (y : A) : IntegrableZ (F y) volumeZ := by
      obtain ⟨p, hp⟩ := exists_price y
      refine integrableZ_volumeZ.mpr ⟨(bump_lifts.comp (.sub .id (.const _))
        (mapsTo_univ _ _)).mul hf, min w p, fun u hu => ?_⟩
      have hu' := bump_support (mul_ne_zero_iff.mp hu).1
      exact sub_add_cancel u y ▸ ((hu'.mono (min_le_left _ _)).add (hp.mono (min_le_right _ _)))
    refine (hol_integralZ ?_ (fun y _ => hi y)).congr fun y _ => ?_
    · intro u _
      refine ((bump_hol (u-x)).comp ((Hol.const u).sub Hol.id) ?_).mul (.const _)
      intro y hy
      rw [mem_disc, sub_sub_sub_cancel_left]
      exact neg_sub y x ▸ (mem_disc.mp hy).neg
    · simpa only [F, add_sub_cancel_right] using (volumeZ_translate y (hi y)).symm

private theorem swap (w : ℝ) (F : A → A → K) (hl : Lifts (Function.uncurry F))
    (hs : ∀ x y, F x y ≠ 0 → Price w x ∧ Price w y) :
    (∫ᶻ x, ∫ᶻ y, F x y) = ∫ᶻ y, ∫ᶻ x, F x y := by
  have i := integrableZ_volumeZ.mpr ⟨hl, w, fun z => hs z.1 z.2⟩
  refine integralZ_swap (hl.restrict _) ?_
  simpa only [volumeZ_set, univ_prod_univ] using i.support

/-- Isometries about the origin preserve volume integrals.

Proof by Fubini: convolve with a radial bump, transform by a shear, swap. -/
theorem volume_turn (hf : IntegrableZ f volumeZ)
    (T : A → A) (hl : Lifts T) (ha : ∀ x y, T (x+y) = T x + T y)
    (hs : Function.Surjective T) (hp : ∀ x, pairZ (T x) (T x) = pairZ x x) :
    (∫ᶻ y, f (T y)) = ∫ᶻ x, f x := by
  obtain ⟨lf, q, sq⟩ := integrableZ_volumeZ.mp hf
  have pt {y} (h : Price q (T y)) : Price q y :=
    price_pairZ_self.mp ((hp _) ▸ h.pairZ h)
  have it : IntegrableZ (fun y => f (T y)) volumeZ :=
    integrableZ_volumeZ.mpr ⟨lf.comp hl (mapsTo_univ _ _), q, fun y h => pt (sq _ h)⟩
  apply mul_left_cancel₀ (mass_pos (A := A) (w := q)).ne'
  calc
    _ = ∫ᶻ x, ∫ᶻ y, bump q x * f (x + T y) := by
      rw [← integralZ_mul_const]
      refine integralZ_congr fun x _ => ?_
      obtain ⟨z, rfl⟩ := hs x
      rw [integralZ_const_mul, ← volumeZ_translate z it]
      simp only [ha, add_comm _ (T z)]
    _ = ∫ᶻ y, ∫ᶻ x, bump q x * f (x + T y) := by
      refine swap q _ ((bump_lifts.comp LiftsOn.id.fst (mapsTo_univ _ _)).mul ?_) fun x y h => ?_
      · exact lf.comp (.add LiftsOn.id.fst (hl.comp LiftsOn.id.snd (mapsTo_univ _ _)))
          (mapsTo_univ _ _)
      · obtain ⟨bx, fn⟩ := mul_ne_zero_iff.mp h
        refine ⟨bump_support bx, pt ?_⟩
        simpa only [add_sub_cancel_left] using (sq _ fn).sub (bump_support bx)
    _ = ∫ᶻ y, ∫ᶻ x, bump q (x-T y) * f x := by
      refine integralZ_congr fun y _ => ?_
      have hi : IntegrableZ (fun x => bump q x * f (x+T y)) volumeZ := shift_int lf q _
      simpa only [← sub_eq_add_neg, sub_add_cancel] using (volumeZ_translate (-T y) hi).symm
    _ = ∫ᶻ x, ∫ᶻ y, bump q (x-T y) * f x := by
      refine swap q _ (LiftsOn.mul ?_ (lf.comp LiftsOn.id.snd (mapsTo_univ _ _))) fun y x h => ?_
      · exact bump_lifts.comp (.sub LiftsOn.id.snd (hl.comp LiftsOn.id.fst (mapsTo_univ _ _)))
          (mapsTo_univ _ _)
      · obtain ⟨bn, fn⟩ := mul_ne_zero_iff.mp h
        refine ⟨pt ?_, sq _ fn⟩
        simpa only [sub_sub_cancel] using (sq _ fn).sub (bump_support bn)
    _ = _ := by
      rw [← integralZ_const_mul]
      refine integralZ_congr fun x _ => ?_
      rw [integralZ_mul_const]
      obtain ⟨z, hz⟩ := hs (-x)
      rw [← volumeZ_translate z (bump_int (A := A) (w := q))]
      have e (y : A) : x - T y = -T (y+z) := by rw [ha, hz]; abel
      simp only [e, bump, pairZ_neg_left, pairZ_neg_right, hp, neg_neg]

/-- Exact covariance under a Euclidean motion (even locally). -/
theorem turn {x z : A} (hg : Lifts g)
    (T : A → A) (hl : Lifts T) (ha : ∀ x y, T (x+y) = T x + T y)
    (hs : Function.Surjective T) (hp : ∀ x, pairZ (T x) (T x) = pairZ x x)
    (h : ∀ y, Price w y → f (y+x) = g (T y + z)) :
    melt w f x = melt w g z := by
  unfold melt
  rw [← volume_turn (shift_int hg w z) T hl ha hs hp]
  refine congrArg (· / _) (integralZ_congr fun y _ => ?_)
  rw [show bump w (T y) = bump w y by unfold bump; rw [hp]]
  by_cases e : bump w y = 0
  · rw [e, zero_mul, zero_mul]
  · rw [h _ (bump_support e)]

end Melt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
