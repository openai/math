module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Block
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-! Dither: energy and coding.

Mesh shifts of a finite uniform symmetric law in the unit square
can be undone by integer translations restoring the IID law;
the integer vector has controlled entropy and energy. This file
produces such couplings for approximations to a given vector-list law.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Dither

open BSD.Ad.Info Filter Topology

variable {I X G : Type} [Fintype I] [Finite X] [Nonempty X] [Finite G] [Nonempty G]

@[expose] def normsq (w : G → I → ℂ) : ℝ := avg (fun g => ∑ i, ‖w g i‖^2)

/-- Label `X` may itself be a sequence of copy labels. -/
@[expose] def power (q : X → I → ℂ) (w : G → I → ℂ) : ℝ :=
  avg (fun x => avg (fun g => ‖∑ i, w g i * q x i‖^2))


omit [Nonempty G] in
theorem continuous_normsq : Continuous (normsq (I:=I) (G:=G)) := by
  let := Fintype.ofFinite G
  unfold normsq
  simp only [avg_eq_expect, Finset.expect]
  fun_prop

omit [Nonempty G] [Nonempty X] in
theorem continuous_power (q : X → I → ℂ) : Continuous (power (G:=G) q) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  unfold power
  simp only [avg_eq_expect, Finset.expect]
  fun_prop

/-- Second moment under IID, symmetric version. -/
theorem sym_pi_real (f : I → G → ℝ) (e : G ≃ G) (he : ∀ i g, f i (e g) = -f i g) :
    avg (fun x : I → G => (∑ i, f i (x i))^2) =
      ∑ i, avg (fun g => (f i g)^2) := by
  have h (i) : avg (f i) = 0 := by
    have := avg_relabel e (f i)
    simp_rw [he, avg_neg] at this
    linarith
  simpa [variance_eq, avg_pi_sum, h] using variance_pi_sum f

theorem sym_pi (f : I → G → ℂ) (e : G ≃ G) (he : ∀ i g, f i (e g) = -f i g) :
    avg (fun x : I → G => ‖∑ i, f i (x i)‖^2) =
      ∑ i, avg (fun g => ‖f i g‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    ← sq, avg_add, Finset.sum_add_distrib]
  congr 1
  · exact sym_pi_real (fun i g => (f i g).re) e (by simp [he])
  · exact sym_pi_real (fun i g => (f i g).im) e (by simp [he])


/-- A discrete square wrapping witness. -/
structure Wrap (w : G → I → ℂ) where
  P : Type
  [finite : Finite P]
  [ne : Nonempty P]
  d : P → ℂ
  bound : ∀ p, ‖d p‖ ≤ 1
  symmetric : ∃ e : P ≃ P, ∀ p, d (e p) = -(d p)
  shift : G → (I → P) ≃ (I → P)
  int : ∀ g y i,
    let c := w g i + d (y i) - d (shift g y i)
    (∃ m : ℤ, c.re = m) ∧ (∃ m : ℤ, c.im = m)

attribute [instance] Wrap.finite Wrap.ne

namespace Wrap

variable {w : G → I → ℂ} (D : Wrap w)

@[expose] def carry : G × (I → D.P) → I → ℂ :=
  fun (g,y) i => w g i + D.d (y i) - D.d (D.shift g y i)

omit [Fintype I] [Finite G] [Nonempty G] in
theorem norm_carry (g : G) (y : I → D.P) (i : I) :
    ‖D.carry (g,y) i‖ ≤ ‖w g i‖^2 + 3 :=
  (norm_sub_le ..).trans (by
    nlinarith [D.bound (y i), D.bound (D.shift g y i), norm_add_le (w g i) (D.d (y i))])


theorem shannon_carry :
    shannon D.carry ≤ 10 * Fintype.card I + 2 * normsq w := by
  let N : ℝ := Fintype.card I
  have hc : avg (fun z => ∑ i, ‖D.carry z i‖) ≤ normsq w + N * 3 := by
    rw [avg_prod]
    unfold normsq
    rw [← avg_const (X:=G) (N*3), ← avg_add]
    refine avg_mono fun g => avg_le fun y => ?_
    simpa [Finset.sum_add_distrib, N] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => D.norm_carry g y i))
  choose r hr using fun (z : G × (I → D.P)) i =>
    show ∃ m : ℤ, (D.carry z i).re = m from (D.int z.1 z.2 i).1
  choose s hs using fun (z : G × (I → D.P)) i =>
    show ∃ m : ℤ, (D.carry z i).im = m from (D.int z.1 z.2 i).2
  have hd : Determines (both r s) D.carry := by
    intro x y h
    funext i
    exact Complex.ext
      (by rw [hr, hr, show r x = r y from congrArg Prod.fst h])
      (by rw [hs, hs, show s x = s y from congrArg Prod.snd h])

  have hn (f : G × (I → D.P) → I → ℤ)
      (hf : ∀ z i, |(f z i : ℝ)| ≤ ‖D.carry z i‖) :
      shannon f ≤ 2*N + (normsq w + N*3) :=
    (shannon_ints f).trans (add_le_add le_rfl
      ((avg_mono fun z => Finset.sum_le_sum fun i _ => hf z i).trans hc))
  refine (hd.le.trans (shannon_both_le r s)).trans ?_
  refine (add_le_add
    (hn r (fun z i => hr z i ▸ Complex.abs_re_le_norm _))
    (hn s (fun z i => hs z i ▸ Complex.abs_im_le_norm _))).trans ?_
  unfold N
  linarith

private theorem tri (x y z : ℂ) :
    ‖x+y-z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have h : ‖x+y-z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖x‖-‖z‖), sq_nonneg (‖z‖-‖y‖)]



omit [Finite G] [Nonempty G] in
private theorem carry_energy (g : G) (q : I → ℂ) (B : ℝ) (hq : ∀ i, ‖q i‖ ≤ B) :
    avg (fun y => ‖∑ i, D.carry (g,y) i * q i‖^2) ≤
      3 * (‖∑ i, w g i * q i‖^2 + 2 * (Fintype.card I * B^2)) := by
  let f (i) (p) := D.d p * q i
  let E (y : I → D.P) := ‖∑ i, f i (y i)‖^2
  have hm : avg E ≤ Fintype.card I * B^2 := by
    obtain ⟨e,he⟩ := D.symmetric
    unfold E
    rw [sym_pi f e (by simp [f, he])]
    rw [show (Fintype.card I : ℝ) * B^2 = ∑ _ : I, B^2 by simp]
    refine Finset.sum_le_sum fun i _ => avg_le fun p => ?_
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.bound p)).trans (hq i)
  let a := ∑ i, w g i * q i
  calc
    _ ≤ avg (fun y => 3 * (‖a‖^2 + E y + E (D.shift g y))) := by
      refine avg_mono fun y => ?_
      simp only [carry, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      exact tri ..
    _ ≤ _ := by
      rw [avg_mul, avg_add, avg_add, avg_const, avg_relabel]
      change _ ≤ 3 * (‖a‖^2 + _)
      linarith


theorem power_carry (q : X → I → ℂ) (B : ℝ) (hq : ∀ x i, ‖q x i‖ ≤ B) :
    power q D.carry ≤ 3 * (power q w + 2 * (Fintype.card I * B^2)) := by
  let C : ℝ := 2 * (Fintype.card I * B^2)
  unfold power
  calc
    _ ≤ avg (fun x => avg (fun g => 3 * (‖∑ i, w g i * q x i‖^2 + C))) := by
      refine avg_mono fun x => ?_
      rw [avg_prod]
      exact avg_mono fun g => D.carry_energy g (q x) B (hq x)
    _ = _ := by simp only [avg_mul, avg_add, avg_const]; rfl

end Wrap


section Mesh

variable {n : ℕ}

private def roundQ (n : ℕ) (x : ℝ) : ℝ := ⌊x*n⌋ / (n : ℝ)

private theorem tendsto_roundQ (x : ℝ) :
    Tendsto (fun n => roundQ (n+1) x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [Real.dist_eq, roundQ]
  push_cast
  have hn : 0 < (n:ℝ) + 1 := by positivity
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hn.le
  constructor
  · linarith [Int.lt_floor_add_one (x*(n+1))]
  · linarith [Int.floor_le (x*(n+1))]

private def mesh (a : ZMod n) : ℝ := (a.val - ((n:ℝ)-1)/2) / n

variable [NeZero n]

private theorem mesh_half (a : ZMod n) : |mesh a| ≤ 1/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ha : (a.val:ℝ) + 1 ≤ n := by exact_mod_cast a.val_lt
  rw [mesh, abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) a.val)]

private theorem mesh_shift (a : ZMod n) (x : ℝ) :
    ∃ m : ℤ, roundQ n x + mesh a - mesh ((⌊x*n⌋ : ZMod n) + a) = m := by

  let b : ZMod n := (⌊x*n⌋ : ZMod n) + a
  have : (n : ℤ) ∣ (⌊x*n⌋ + a.val - b.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [b]
  obtain ⟨m,hm⟩ := this
  use m
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [roundQ, mesh, mesh, ← add_div, ← sub_div, div_eq_iff hn.ne']
  have k : (⌊x*n⌋:ℝ) + a.val - b.val = n * (m:ℝ) := by exact_mod_cast hm
  dsimp [b] at k
  linarith

private theorem mesh_neg (a : ZMod n) : mesh (-1-a) = -(mesh a) := by
  let k := n-1-a.val
  have hk : k+1+a.val=n := by have := a.val_lt; unfold k; omega
  have hm : (-1-a).val = k := by
    have h : (k:ZMod n)+1+a.val = (n:ZMod n) := by exact_mod_cast congrArg (Nat.cast (R:=ZMod n)) hk
    simp at h
    rw [show -1-a = (k:ZMod n) by linear_combination -h, ZMod.val_natCast_of_lt (by omega)]
  have h : (k:ℝ)+1+a.val=n := by exact_mod_cast hk
  rw [mesh, mesh, hm, ← neg_div]
  congr 1
  linarith


private def roundC (n : ℕ) (z : ℂ) : ℂ := ⟨roundQ n z.re, roundQ n z.im⟩

private def meshC (a : ZMod n × ZMod n) : ℂ := ⟨mesh a.1, mesh a.2⟩

private theorem meshC_bound (a : ZMod n × ZMod n) : ‖meshC a‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (mesh_half a.1)
    (mesh_half a.2)).trans ?_)
  norm_num

private def round_wrap (w : G → I → ℂ) : Wrap (fun g i => roundC n (w g i)) where
  P := ZMod n × ZMod n
  d := meshC
  bound := meshC_bound
  symmetric :=
    ⟨(Equiv.subLeft (-1)).prodCongr (Equiv.subLeft (-1)),
      fun _ => Complex.ext (mesh_neg _) (mesh_neg _)⟩
  shift g := Equiv.addLeft (fun i => (⌊(w g i).re*n⌋, ⌊(w g i).im*n⌋))
  int _ y i := ⟨mesh_shift (y i).1 _, mesh_shift (y i).2 _⟩

end Mesh

omit [Finite G] [Nonempty G] [Fintype I] in
theorem dense_wrap : Dense {w : G → I → ℂ | Nonempty (Wrap w)} := by
  intro w
  have : Tendsto (fun n g i => roundC (n+1) (w g i)) atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr (fun g => tendsto_pi_nhds.mpr (fun i => ?_))
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto ((w g i).re,(w g i).im)).comp
      ((tendsto_roundQ _).prodMk_nhds (tendsto_roundQ _))
  exact mem_closure_of_tendsto this (Eventually.of_forall (fun _ => ⟨round_wrap w⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Dither
