module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Dither.DitherCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.HullApi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Listen

/-!
Dither argument for the rotated phase estimate (Ad F.7).
This file has the final calculation abstracted from:
* inexpensive phases for IID symmetric frequencies (via tensoring test)
* inexpensive phases based on ghost statistic of low entropy
* continuity of phase (no quantitative bound needed for this).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Phase.Dither

open World Info

variable {S : World} {I X G : Type} [Fintype I] [Finite X] [Nonempty X]
  [Finite G] [Nonempty G]
variable (x : S.Sky X) (q : X → I → ℂ)

@[expose] def dot (w : G → I → ℂ) : X → G → ℂ :=
  fun a g => ∑ i, w g i * q a i

omit [Finite X] [Nonempty X] [Finite G] [Nonempty G] in
theorem continuous_dot : Continuous (dot (G:=G) q) := by
  unfold dot
  fun_prop

structure Ditherable (B : ℝ) : Prop where
  one_le : 1 ≤ B
  norm : ∀ a i, ‖q a i‖ ≤ B
  cont (P : Type) [Finite P] [Nonempty P] :
    Continuous (fun e : X → P → ℂ => x.phase e)
  iid {P : Type} [Finite P] [Nonempty P] (d : P → ℂ)
    (bd : ∀ p, ‖d p‖ ≤ 1) (r : P ≃ P) (symm : ∀ p, d (r p) = -(d p)) :
    x.phase (dot q (fun (g : I → P) i => d (g i))) ≤ B * √(Fintype.card I)
  ent {P : Type} [Finite P] [Nonempty P] (w : P → I → ℂ) :
    x.phase (dot q w) ≤ √2 * √(power q w) + 2 * √(2 * shannon w)

namespace Ditherable

variable {x q} {B : ℝ} (h : Ditherable x q B)

include h

private theorem wrap {w : G → I → ℂ} (D : Wrap w) :
    x.phase (dot q w) ≤ x.phase (dot q D.carry) + 2 * (B * √(Fintype.card I)) := by
  let g (u : I → D.P) i := D.d (u i)
  let e (a) (u : G × (I → D.P)) := dot q g a u.2
  let e' (a) (u : G × (I → D.P)) := dot q g a (D.shift u.1 u.2)
  obtain ⟨r,hr⟩ := D.symmetric
  have he : x.phase e ≤ B * √(Fintype.card I) := by
    rw [show x.phase e = _ from x.phase_snd (dot q g)]
    exact h.iid D.d D.bound r hr
  have he' : x.phase e' = x.phase e :=
    x.phase_relabel e (Equiv.prodCongrRight D.shift)
  have eq : (fun a u => dot q w a u.1) = dot q D.carry + (e' + -e) := by
    funext a u
    simp only [dot, Wrap.carry, e', e, g, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Pi.add_apply, Pi.neg_apply]
    ring
  rw [← x.phase_fst (H:=I → D.P) (dot q w), eq]
  exact (x.phase_add_le ..).trans (add_le_add le_rfl ((x.phase_add_le ..).trans
    (by rw [he', Sky.phase_neg]; linarith)))

private theorem bound (w : G → I → ℂ) :
    x.phase (dot q w) ≤
      √2 * √(3 * (power q w + 2 * (Fintype.card I * B^2))) +
      2 * √(2 * (10 * Fintype.card I + 2 * normsq w)) +
      2 * (B * √(Fintype.card I)) := by
  induction w using dense_wrap.denseRange_val.induction_on
  · refine isClosed_le ((h.cont G).comp (continuous_dot q)) ?_
    have := continuous_power (G:=G) q
    have := continuous_normsq (G:=G) (I:=I)
    fun_prop
  · rename_i w
    obtain ⟨D⟩ := w.property
    refine (h.wrap D).trans (add_le_add ((h.ent D.carry).trans ?_) le_rfl)
    gcongr
    · exact D.power_carry q B h.norm
    · exact D.shannon_carry

theorem estimate (w : G → I → ℂ) (hw : normsq w ≤ Fintype.card I)
    (hp : power q w ≤ B^2 * Fintype.card I) :
    x.phase (dot q w) ≤ 100 * B * √(Fintype.card I) := by
  have hb : 0 ≤ B := zero_le_one.trans h.one_le
  let n : ℝ := Fintype.card I
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h₂ : √2 ≤ 2 := by norm_num
  refine (h.bound w).trans ?_
  calc
    _ ≤ 2 * (3*B*√n) + 2 * (5*√n) + 2 * (B*√n) := by
      gcongr
      · apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hn]
        unfold n; linarith
      · apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hn]
        unfold n at *; linarith
    _ ≤ 100 * B * √n := by
      nlinarith [h.one_le, Real.sqrt_nonneg n]

end Ditherable
end BSD.Ad.Phase.Dither

namespace BSD.Ad.World.Sky
open Dance

variable {S : World}

section

private theorem phase_transport {X Y G H : Type}
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    [Finite G] [Nonempty G] [Finite H] [Nonempty H]
    {x : S.Sky X} {y : S.Sky Y} {u : X → G → ℂ} {v : Y → H → ℂ}
    (e : X ≃ Y) (d : G ≃ H) (ex : e ◂ₛ x = y)
    (ev : ∀ a b, u a b = v (e a) (d b)) :
    x.phase u = y.phase v := by
  rw [← ex, phase_perm, ← x.phase_relabel _ d]
  exact congrArg _ (funext fun a => funext (ev a))

theorem phase_multi_sq {I : Type} [f : Fintype I] {X G : I → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (G i)] [∀ i, Nonempty (G i)]
    (x : ∀ i, S.Sky (X i)) (u : ∀ i, X i → G i → ℂ) :
    (multi x).phase (fun a (b : ∀ i, G i) => ∑ i, u i (a i) (b i)) ^ 2 =
      ∑ i, (x i).phase (u i) ^ 2 := by
  induction I, f using fintype_split with
  | empty =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [show (fun _ : ∀ i, X i => fun _ : ∀ i, G i => (0:ℂ)) = 0 by rfl, phase_zero]
    simp
  | single =>
    simp only [Fintype.sum_unique]
    congr 1
    exact phase_transport (Equiv.piUnique X) (Equiv.piUnique G)
      (multi_unique _) (fun _ _ => rfl)
  | split I J K e hj hk =>
    let l j := e (.inl j)
    let r k := e (.inr k)
    conv_rhs => rw [← e.sum_comp, Fintype.sum_sum_type]
    rw [← hj (fun j => x (l j)) (fun j => u (l j)),
      ← hk (fun k => x (r k)) (fun k => u (r k)), ← phase_ten_sq]
    congr 1
    refine phase_transport (piSplit X e) (piSplit G e) (multi_split ..) ?_
    intro a b
    rw [← e.sum_comp,Fintype.sum_sum_type]
    rfl

end

variable {X G I : Type} [Finite X] [Nonempty X]
variable [Finite G] [Nonempty G] [Fintype I]

theorem phase_multi (x : S.Sky X) (u : X → G → ℂ) :
    (multi (fun _ : I => x)).phase (fun a (b : I → G) => ∑ i, u (a i) (b i)) =
      √(Fintype.card I) * x.phase u :=
  (sq_eq_sq₀ (phase_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (phase_nonneg ..))).mp (by
    rw [phase_multi_sq _ (fun _ => u), mul_pow, Real.sq_sqrt (by positivity)]
    simp)

open Info

theorem phase_shade_of_hull {x : S.Sky X} (hx : x ∈ S.readHull X)
    {B : Type} {e : X → G → ℂ} {r : G → B} (he : ∀ a, Determines r (e a)) :
    x.phase e ≤
      √2 * √(avg (fun a => avg (fun b => ‖e a b‖ ^ 2))) + 2*√(2 * shannon r) :=
  readHull_min (stable_phase e _) (fun _ f => phase_read_shade f he) hx

theorem smooth_hull_of_read
    (hs : ∀ (A : Type) (f : X → A), ((S.read f 0 1).fog _ 1).Smooth (chambers X G))
    {x : S.Sky X} (hx : x ∈ S.readHull X) :
    (x.fog _ 1).Smooth (chambers X G) :=
  readHull_min (stable_smooth_fog _) hs hx

open Phase.Dither

/-- Rotated phase estimate, assuming smoothness of readings
(will follow from F.3). -/
theorem dither_of_smooth
    (hs : ∀ (A P : Type) [Finite P] [Nonempty P] (f : (I → X) → A),
      ((S.read f 0 1).fog _ 1).Smooth (chambers _ P))
    {x : S.Sky X} (hx : x ∈ S.readHull X)
    {B : ℝ} (hB : 1 ≤ B) {q : X → ℂ} (hq : ∀ a, ‖q a‖ ≤ B)
    (ht : x.test q ≤ B)
    (w : G → I → ℂ) (hw : avg (fun g => ∑ i, ‖w g i‖^2) ≤ Fintype.card I)
    (hp : avg (fun a : I → X => avg (fun g => ‖∑ i, w g i * q (a i)‖^2)) ≤
      B^2 * Fintype.card I) :
    (multi (fun _ : I => x)).phase (fun a g => ∑ i, w g i * q (a i)) ≤
      100 * B * √(Fintype.card I) := by
  refine Ditherable.estimate (x:=multi (fun _ : I => x)) (B:=B)
    (q:=fun a i => q (a i)) ?_ w hw hp
  have m := multi_mem_readHull (fun _ : I => hx)
  refine ⟨hB, fun _ _ => hq _, fun P _ _ =>
    continuous_phase_of_smooth (smooth_hull_of_read (fun A => hs A P) m), ?_, ?_⟩
  · intro P _ _ d hd r hr
    unfold dot
    rw [phase_multi x (fun a g => d g * q a), mul_comm]
    exact mul_le_mul_of_nonneg_right ((phase_le_test_sym x q d hd r hr).trans ht)
      (Real.sqrt_nonneg _)
  · intro P _ _ d
    exact phase_shade_of_hull m (e:=dot (fun a i => q (a i)) d) (r:=d) (fun a _ _ h => by simp [dot,h])

end BSD.Ad.World.Sky

end OAI.NumberTheory.BirchSwinnertonDyer
