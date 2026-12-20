module

public import OAI.NumberTheory.BSD.C08.Replace.Frame
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR Filter Topology
namespace OAI.NumberTheory.BSD
open AC

variable {A : AC}

namespace AC.Bundle.Hom.Depth

variable [SharpAPI] {X Y : A.Bundle} {f : X ⟶ᵦ Y}
variable {v : A.BarePlace} {lo hi : ℝ}
variable (h : f.Depth v lo hi)
include h

private theorem bounds' {U} (hu : X.Good U) :
    Y.mass - X.mass - (Y.price (f.fiber.map U) - X.price U) ∈ Set.Icc
      (v.n * max lo 0 * (X.rank - len U))
      (v.n * hi * (X.rank - len U)) := by
  have b := h.gain_sub_gain_bounds hu X.good_top le_top
  rw [gain, Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr h.bijective.2,
    Y.price_top, X.price_top] at b
  exact b

theorem put_hi (t : ℝ) : X.put (t - v.n * hi) ≤ Y.put t := by
  refine X.put_le fun U hu => ?_
  have test := Y.le_put (hu.map f) t
  have e : X.rank = Y.rank := Obj.Hom.vol_eq h.bijective
  rw [← e, Obj.Hom.len_map_of_injective h.bijective.1] at test
  cash only [test, (h.bounds' hu).2]

theorem put_lo (t : ℝ) : Y.put t ≤ X.put (t - v.n * max lo 0) := by
  refine Y.put_le fun W hw => ?_
  let U := f.fiber.comap W
  have hu : X.Good U := hw.comap f
  have m : f.fiber.map U = W := Obj.Hom.map_comap_of_surjective h.bijective.2 W
  have e : X.rank = Y.rank := Obj.Hom.vol_eq h.bijective
  rw [← m, ← e, Obj.Hom.len_map_of_injective h.bijective.1]
  cash only [X.le_put hu (t - v.n * max lo 0), (h.bounds' hu).1]

end AC.Bundle.Hom.Depth

namespace C08.Replace

private theorem negative {X Y : A.Bundle} (f : X ⟶ᵦ Y) (hx : X.Neutral) :
    Y.law.mass - Y.law.tail' 0 ≤ Y.rank - len f.fiber.range := by
  have hx : X.Semistable 0 := hx
  have d := f.map_weak_le 0
  rw [hx.slopesGE.weak, Obj.Hom.map_top] at d
  rw [← Y.law_D, Y.closed_D.mass_law, Y.closed_D.tail'_law]
  exact sub_le_sub le_rfl (len_mono d)

private theorem put (X : A.Bundle) : X.law.put = X.put := X.closed_D.put_law

variable [SharpAPI] [A.Tensor] {pr : Set Nat.Primes}

/-- Depth condition at all slots. -/
def Deep (V : PlaceEnv A pr) (Y : RDiag A pr) : Prop :=
  ∀ (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b),
    (Y.srad B p h).Depth (V.place p) (B.depthLo p (b-a)) (B.depthHi p (b-a))

variable {V : PlaceEnv A pr} {Y : RDiag A pr}

theorem Deep.put_hi (hd : Deep V Y) (B : Box) (p : pr)
    {a b : ℝ} (h : a ≤ b) (t : ℝ) :
    (Y.slot B a).put (t - B.depthHi p (b-a)) ≤ (Y.slot B b).put t := by
  simpa only [V.wt_one, one_mul] using (hd B p h).put_hi t

theorem Deep.put_zero (hd : Deep V Y) (B : Box) (t : ℝ) :
    Tendsto (fun w => (Y.slot B w).put t) atTop (𝓝 0) := by
  obtain ⟨p⟩ := V.exists_prime

  have d : Tendsto (fun w => B.depthLo p w) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_mul_const B.band.lower_pos
  have d' : Tendsto (fun w => t - max (B.depthLo p w) 0) atTop atBot :=
    tendsto_atBot_add_const_left _ t (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_mono (fun _ => le_max_left _ _) d))
  have z : Tendsto (Y.slot B 0).put atBot (𝓝 0) := by
    rw [← put]
    exact Law.put_tendsto _
  refine squeeze_zero' (.of_forall fun w => (Y.slot B w).put_nonneg t)
    ((eventually_ge_atTop 0).mono fun w hw => ?_) (z.comp d')
  simpa only [V.wt_one, one_mul, sub_zero, Function.comp_apply] using (hd B p hw).put_lo t

namespace Frame.Top

variable {X : RDiag A pr} {c r z : ℝ} {L : Law} {F : Frame X Y c}
variable (h : F.Top r z L)
variable (hd : Deep V Y)
variable (hn : ∀ w, (Y.tape w).Neutral)
include h hd hn

theorem slot_put (B : Box) (p : pr) (w : ℝ) :
    (Y.slot B w).put 0 ≤ B.depthHi p B.m * (r * L.put (-(w-B.m+c))) := by
  rw [← put]
  refine bound_put (fun w => (Y.slot B w).law) B.m _ _ B.m_pos
    (B.depthHi_pos p B.m_pos.le).le h.nonneg (fun w => L.put (-(w+c)))
    (fun _ => L.put_nonneg _) ?_ ?_ ?_ w
  · intro w
    exact (negative (Y.eval B w) (hn w)).trans (h.eval_miss B w)
  · intro w
    rw [put, put]
    simpa only [add_sub_cancel_left] using hd.put_hi B p (le_add_of_nonneg_right (a := w) B.m_pos.le) 0
  · simp only [put]
    exact hd.put_zero B 0

/-- Any fixed width: one strike suffices, and bound via put at −c. -/
theorem slot_negative (B : Box) (p : pr) (w : ℝ) :
    (Y.slot B w).put (0 - B.depthHi p (max w B.m - w)) ≤
      B.depthHi p B.m * (r * L.put (-c)) := by
  refine (hd.put_hi B p (le_max_left w B.m) 0).trans ((h.slot_put hd hn B p _).trans ?_)
  have d := sub_nonneg.mpr (le_max_right w B.m)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (L.put_mono (neg_le_neg (le_add_of_nonneg_left d))) h.nonneg)
    (B.depthHi_pos p B.m_pos.le).le

end Frame.Top

end C08.Replace
end OAI.NumberTheory.BSD
