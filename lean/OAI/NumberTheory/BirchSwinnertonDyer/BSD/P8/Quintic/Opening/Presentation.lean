module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Obstacle

/-!
# Theta presents the arithmetic module

`run` sends 1 to the array. `spun` computes it on polynomials
of degree at most four. By the known presentation kernel for
pairs (codes), we have two congruences for any polynomial in
ker(`run`); `residual` combines them, so `annihilator` sees
2•(1−X) as a factor (mod Φ₅).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta

attribute [local instance] field

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber (write combo)
open Polynomial CRep

private def action₀ : End A.toGS →+* AddMonoid.End A.Sha where
  toFun f := f.onSha
  map_one' := GS.onSha_id
  map_mul' _ _ := GS.onSha_comp _ _
  map_zero' := GS.onSha_zero
  map_add' := GS.onSha_add

private def action := action₀.comp ev.toRingHom

private lemma run_X : action X = s.onSha := congrArg action₀ ev_X

private lemma fixed : action X τ = τ := by
  have h : Λ.onSha τ = 0 := (clean ..).mp ⟨basePoint,bounce⟩
  rw [run_X]
  change action₀ (1-s) τ = 0 at h
  rw [map_sub,map_one] at h
  exact (sub_eq_zero.mp h).symm

private lemma lay (v σ) :
    setup.layout (setup.z (0,v) σ) = combo setup.c setup.s v σ := by
  simp [setup.layout_z, write]

private lemma rotate (v) :
    action X (stamp (0,v)) = stamp (0,Fiber.Binary.shift (-1) v) := by
  rw [run_X]
  apply Subtype.ext
  refine congrArg H1.mk (show pushZ s (0,v) = setup.z _ from Z1.ext fun σ =>
    setup.layout_injective (funext fun i => ?_))
  refine (shift_geom (setup.z _ σ) i).trans ?_
  rw [lay, Fiber.combo_shift]
  rw [sub_eq_add_neg]
  exact congrFun (lay v σ) (i + -1)

private abbrev ribbon := stamp array

private def run : ℤ[X] →+ A.Sha where
  toFun p := action p ribbon
  map_zero' := by simp
  map_add' _ _ := by rw [map_add]; rfl

private lemma run_mul' (p q) : run (p*q) = action p (run q) := by
  change action _ ribbon = _
  rw [map_mul]
  rfl

private lemma run_pow' (k : ℕ) :
    run (X^k) = stamp (1,spike (-k : Five)) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,neg_zero, ←unit_spike]
    change action _ ribbon = ribbon
    rw [map_one]; rfl
  | succ k ih =>
    rw [pow_succ',run_mul',ih]
    have split (w) : stamp (1,w) = τ + stamp (0,w) := by rw [τ,←map_add]; simp [traceCode]
    rw [split,map_add,fixed,rotate,split]
    have : Fiber.Binary.shift (-1) (spike (-k : Five)) = spike (-(k+1 : ℕ) : Five) := by
      ext i; simp [Fiber.Binary.shift, spike,neg_add_eq_sub, sub_eq_iff_eq_add]
    rw [this]

private def spool : Vec →+ ℤ[X] where
  toFun w := ∑ i, w i • X^i.val
  map_zero' := by simp
  map_add' := by simp [add_mul, Finset.sum_add_distrib]

private lemma spun (w) :
    run (spool w) = stamp (∑ i, w i, fun j => w (-j)) := by
  change run (∑ i, w i • X^i.val) = _
  simp_rw [map_sum,map_zsmul,run_pow', ZMod.natCast_zmod_val, ←map_zsmul stamp, ←map_sum]
  apply congrArg stamp
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, spike, neg_eq_iff_eq_neg]

private lemma generates : Function.Surjective run := by
  intro x
  obtain ⟨⟨z,v⟩,rfl⟩ := many x
  let n : ℤ := z - ∑ i, v (-i)
  refine ⟨spool fun i => v (-i) + 6*n*spike 0 i, ?_⟩
  rw [spun, ← sub_eq_zero, ← map_sub, setup.visible_zero]
  constructor
  · use n
    simp [spike,n, Finset.sum_add_distrib]
    ring
  · intro i
    simp
    use 3*n*(spike 0 (-i) - spike 0 0)
    ring

private lemma act_fifth : action fifth = 0 := by
  change action₀ (ev fifth) = _
  rw [cyclo,map_zero]

private lemma act_theta (x : A.Sha) : action theta x = 0 := by
  obtain ⟨z,h⟩ := twice x
  have hx : action (1-X) (action 2 x) = 0 := by
    have : action 2 x = z • τ := by
      rw [← one_add_one_eq_two,map_add,map_one, ←h]
      exact (two_smul ℤ x).symm
    rw [this,map_zsmul,map_sub,map_one]
    change z • (τ - action X τ) = _
    rw [fixed,sub_self,smul_zero]
  rw [theta,mul_comm 2,mul_comm _ (_^2),map_mul,map_mul]
  change action _ (action (1-X) (action 2 x)) = _
  rw [hx,map_zero]

private lemma absorbs (p q) : run (fifth*p+theta*q) = 0 := by
  rw [map_add,run_mul',run_mul',act_fifth,act_theta,add_zero]
  rfl

private lemma normal (p : ℤ[X]) : ∃ w, fifth ∣ p - spool w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨w,h⟩ := hp
    obtain ⟨v,k⟩ := hq
    exact ⟨w+v, by rw [map_add,add_sub_add_comm]; exact dvd_add h k⟩
  | monomial m a =>
    use fun i => if (m:Five) = i then a else 0
    simp [spool, ←C_mul_X_pow_eq_monomial, ZMod.val_natCast]
    rw [←mul_sub]
    apply dvd_mul_of_dvd_right
    have : X^m - (X:ℤ[X])^(m%5) = X^(m%5) * ((X^5)^(m/5) - 1^(m/5)) := by
      rw [one_pow,mul_sub,mul_one, ←pow_mul, ←pow_add,Nat.mod_add_div]
    rw [this]
    apply dvd_mul_of_dvd_right
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    exact ⟨X-1, by unfold fifth; ring⟩

private lemma flax (k : ℤ) : spool (fun _ => k) = fifth * k := by
  simp [spool,fifth, ←range_five,Finset.sum_range_succ,ZMod.val_natCast]
  ring

private lemma zero_eval (v : Vec) (h : ∑ i, v i = 0) : X-1 ∣ spool v := by
  apply (dvd_iff_isRoot (a:=1)).mpr
  simp [spool,Polynomial.IsRoot,eval_finsetSum,h]

/-- Two congruences brought together: sum-zero after subtracting
the average, and then even in every coordinate. -/
private lemma residual (w) (h : run (spool w) = 0) :
    ∃ k : ℤ, ∃ v : Vec, (∑ i, v i = 0) ∧ w = (fun _ => k) + v + v := by
  rw [spun,setup.visible_zero] at h
  obtain ⟨⟨k,e⟩,h⟩ := h
  simp only [Fiber.Binary.level,neg_zero] at h
  have all (i) : 2 ∣ w i - w 0 := by simpa using h (-i)
  have d : 2 ∣ ∑ i, (w i - w 0) := Finset.dvd_sum fun i _ => all i
  dsimp at e
  rw [Finset.sum_sub_distrib, e,sum_const] at d
  have this (i) : 2 ∣ w i - k := by specialize all i; omega
  choose v hv using this
  refine ⟨k,v,?_,?_⟩
  · have : ∑ i, (w i - k) = 2 * ∑ i, v i := by simp only [hv, ←Finset.mul_sum]
    rw [Finset.sum_sub_distrib,e,sum_const] at this
    omega
  · ext i; specialize hv i; simp; omega

private lemma annihilator (p) (hp : run p = 0) :
    ∃ s t, p = fifth * s + theta * t := by
  obtain ⟨w,a,h⟩ := normal p
  rw [sub_eq_iff_eq_add] at h
  rw [h,map_add,run_mul',act_fifth] at hp
  obtain ⟨k,v,hv,rfl⟩ := residual w ((zero_add _).symm.trans hp)
  rw [map_add,map_add,flax] at h
  obtain ⟨q,hq⟩ := zero_eval v hv
  obtain ⟨b,c,e⟩ := unitRel
  use a + k - b*q, -c*q
  rw [h,hq]
  linear_combination -q * e

lemma presentation : Presentation b T where
  cyclo := by rw [spec_poly,cyclo]; rfl
  locally C p := by
    rw [spec_poly]
    apply Fiber.Bridge.locally A.toGS C (pushZ (ev p) array)
    rw [basis]
    exact Subtype.property _
  kernel p := by
    rw [spec_poly]
    refine (clean ..).trans ?_
    change run p = 0 ↔ _
    exact ⟨annihilator p, by rintro ⟨x,y,rfl⟩; exact absorbs ..⟩
  spans C z hz := by
    simp only [spec_poly]
    refine Fiber.Bridge.full A.toGS C (fun p => pushZ (ev p) array) ?_ z hz
    intro x
    obtain ⟨p,rfl⟩ := generates x
    exact ⟨p,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
