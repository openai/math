module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Imprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Puncture

/-!
# Tracking the completed functions
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar Spray Gantry

theorem dirichlet {Λ : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ s : ℂ, 2 < s.re →
      HasSum (fun n => a n / (n : ℂ) ^ s)
        ((2 * π : ℂ) ^ s / Complex.Gamma s * Λ s)) :
    HasDirichlet Λ a := by
  filter_upwards [eventually_gt_atTop 2] with t ht
  let s : ℂ := t
  have hs : 2 < s.re := ht
  have ng := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  have nz : (2 * π : ℂ) ^ s ≠ 0 := by simp [Real.pi_ne_zero]
  have h' := (h s hs).mul_left ((2 * π : ℂ) ^ (-s) * Complex.Gamma s)
  have e : (2 * π : ℂ) ^ (-s) * Complex.Gamma s * ((2 * π : ℂ) ^ s / Complex.Gamma s) = 1 := by
    rw [Complex.cpow_neg]; field_simp
  rw [←mul_assoc, e, one_mul] at h'
  simpa only [←mul_div_assoc] using h'

open DirichletCharacter

theorem change_nat {n m : ℕ} (χ : DirichletCharacter ℂ n) (l : n ∣ m)
    {d : ℕ} (hd : d.Coprime m) : changeLevel l χ d = χ d := by
  simpa using changeLevel_eq_cast_of_dvd' χ l (Nat.isCoprime_iff_coprime.mpr hd)

theorem critical (E : EC ℚ) {S : Finset Primes} {d m : ℕ} [NeZero m]
    (h : ∀ q : Primes, q ∈ S ↔ q.val ∣ m)
    (l : d ∣ m) (χ : DirichletCharacter ℂ d) :
    ∃ Λ, Differentiable ℂ Λ ∧
      HasDirichlet Λ (fun i => changeLevel l χ i * E.an i) ∧
      ∀ u : Primes → ℂ, (∀ q ∉ S, u q = χ q.val) → E.twS S u = 2 * π * Λ 1 := by
  obtain ⟨N, hN, c⟩ := E.cusp_wash (changeLevel l χ)
  have : NeZero N := ⟨hN⟩
  refine ⟨_, c.diff_mellin_plumb, dirichlet (fun s hs =>
    E.hasSum_hue _ (by linarith)), fun u hu => ?_⟩
  rw [E.twS_eq_hue (changeLevel l χ) ?_, EC.hue,
    Complex.cpow_one, Complex.Gamma_one, div_one]
  intro q
  have e : q.val.Coprime m ↔ q ∉ S := by rw [q.prop.coprime_iff_not_dvd, h]
  split
  · rename_i hq
    exact MulChar.map_nonunit _ (fun he => (e.mp ((ZMod.isUnit_iff_coprime ..).mp he)) hq)
  · rename_i hq
    rw [hu q hq, change_nat _ _ (e.mpr hq)]

lemma scale_dir {Λ : ℂ → ℂ} {a : ℕ → ℂ} (h : HasDirichlet Λ a) (z : ℂ) :
    HasDirichlet (fun s => z * Λ s) (fun d => z * a d) := by
  filter_upwards [h] with s hs
  convert hs.mul_left z using 1
  funext n
  ring

namespace Yard
variable {E : EC ℚ} {B M D : ℕ} {t : Style}
variable (s : Yard E.conductor t B M D) (c : Comb E)

lemma seed_box (i) :
    box (s.seed i) ![0, 1] ≠ 0 := by
  have : Fact (1 < M) := ⟨s.large⟩
  intro h
  have e := congrArg (trim s.right) h
  simp [box, Split.seed] at e

lemma wt_cov (χ : DirichletCharacter ℂ M) i Y g :
    s.wt χ i (Y * incl D g) = s.wt χ i Y := by
  rw [wt, wt, Units.val_mul, det_mul, show (incl D g).val.det = 1 from g.property, mul_one]

lemma mark_unit (Y : Label D) : IsUnit (trim s.right Y.val.det) :=
  ((isUnit_iff_isUnit_det _).mp Y.isUnit).map _

lemma wt_one : s.wt 1 = fun _ _ => 1 := by
  funext i Y
  obtain ⟨a, ha⟩ := s.mark_unit Y
  rw [wt, ←ha]
  simp

variable [NeZero D] [NeZero B]

public theorem track_high (k : ℕ) (he : (-1) ^ (k + 1) = c.e) :
    Tracks (k + 1) (fun i => dot (s.seed i)) (fun _ => dot ![0, 1]) (fun _ _ => 1)
      ((c.swan t s.band).K0 c.y)
      (fun z => knots B * c.tip t 1 1 * E.capXi (omitAt M) z) := by
  have : NeZero M := ⟨(one_pos.trans s.large).ne'⟩
  rw [←s.wt_one]
  refine ⟨sails_dot s.seed_box, s.wt_cov _,
    (E.differentiable_capXi _).const_mul _, _,
    scale_dir (dirichlet (E.hasSum_capXi _ M (fun _ => mem_omitAt))) _, fun d hd => ?_⟩
  rw [show (c.swan t s.band).K0 c.y =
    (fun Y => c.fan false t s.band (redLabel (dvd_refl D) Y)) by
      funext Y; rw [redLabel_self]; rfl]
  apply c.swell _ _ _ _ hd
  have h := s.beam_card c false 1 1 1 (k + 1) d (by
    rw [pow_succ, show (-1 : ℂ) ^ (k + 1) = c.e by exact_mod_cast he]
    have hs : (c.e : ℂ) ^ 2 = 1 := by exact_mod_cast c.sign
    have eq : (1 : DirichletCharacter ℂ M) (-1) = 1 := by
      change (1 : DirichletCharacter ℂ M) (-1 : (ZMod M)ˣ) = _
      exact MulChar.one_apply_coe _
    simpa [Comb.η, sq, eq] using hs)
  simpa [card] using h

lemma bean_beam (χ : DirichletCharacter ℂ M) (u v : Pinch E.conductor D) (d) :
    let U : ℂ := u.n
    let V : ℂ := v.n
    let test a b := c.beam true t s.band d (s.card χ 0 a b)
    c.beam true t s.band d
      (gust 0 (fun j => bean 0 u.n (s.seed j)) (fun _ => bean 0 v.n ![0, 1]) (s.wt χ)) =
      U ^ 2 * V ^ 2 * test 1 1 - U * V ^ 2 * test u 1 -
        U ^ 2 * V * test 1 v + U * V * test u v := by
  simp only [card, Comb.beam, panes_index, fleck, gust, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun Y _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [Pinch.n_one, one_smul, bean_zero, map_sub, map_smul, Pi.sub_apply,
    Pi.smul_apply, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast]
  ring

lemma bean_value {m} (l : m ∣ M) (χ : DirichletCharacter ℂ m) (he : χ (-1) = c.e)
    (u v : Pinch E.conductor D) (d) :
    c.beam true t s.band d
      (gust 0 (fun j => bean 0 u.n (s.seed j)) (fun _ => bean 0 v.n ![0, 1])
        (s.wt (changeLevel l χ))) =
      -c.cross B t u.n v.n (χ u.n)⁻¹ (χ v.n)⁻¹ * (changeLevel l χ d * E.an d) := by
  have h : (-1 : ℂ) ^ (0 + 1 : ℕ) * (changeLevel l χ (-1) * c.η) = 1 := by
    have e : changeLevel l χ (-1) = χ (-1) := by
      rw [show (-1 : ZMod M) = (-1 : (ZMod M)ˣ) from rfl, changeLevel_eq_cast_of_dvd]
      change χ (trim l (-1)) = _
      rw [map_neg, map_one]
    have hs : (c.e : ℂ) ^ 2 = 1 := by exact_mod_cast c.sign
    simpa [e, he, Comb.η, sq] using hs
  rw [s.bean_beam]
  simp only [s.beam_card c true _ _ _ _ _ h, Pinch.n_one, Nat.cast_one, map_one,
    change_nat _ _ (u.ok.of_dvd_right s.right), change_nat _ _ (v.ok.of_dvd_right s.right),
    inv_one, Comb.cross]
  ring

public theorem track_crit {D₀} [NeZero D₀] (b : Band E.conductor t.level D₀) (r : D₀ ∣ D)
    (u v : ℕ) (hu : u.Coprime D) (hv : v.Coprime D)
    (hu' : u ≡ 1 [MOD E.conductor]) (hv' : v ≡ 1 [MOD E.conductor])
    {m : ℕ} (l : m ∣ M) (χ : DirichletCharacter ℂ m) (he : χ (-1) = c.e) :
    ∃ Λ,
      Tracks 0 (fun i => bean 0 u (s.seed i)) (fun _ => bean 0 v ![0, 1])
        (fun _ g => χ (trim (l.trans s.right) g.val.det))
        (star (fun g => (c.swan t b).K0 c.y (redLabel r g))) Λ ∧
      ∀ f : Primes → ℂ, (∀ q ∉ omitAt M, f q = χ q.val) →
        2 * π * Λ 1 = -c.cross B t u v (χ u)⁻¹ (χ v)⁻¹ * E.twS (omitAt M) f := by
  have : NeZero M := ⟨(one_pos.trans s.large).ne'⟩
  obtain ⟨Λ, ha, hd, hs⟩ := critical E (S := omitAt M) (fun _ => mem_omitAt) l χ
  have wt_eq : s.wt (changeLevel l χ) =
      fun _ g => χ (trim (l.trans s.right) g.val.det) := by
    funext j g
    obtain ⟨a, ea⟩ := s.mark_unit g
    rw [wt, ← trim_trim l s.right, ←ea]
    exact changeLevel_eq_cast_of_dvd ..
  rw [← wt_eq]
  let z := -c.cross B t u v (χ u)⁻¹ (χ v)⁻¹
  refine ⟨fun w => z * Λ w, ⟨sails_bean _ (fun j => ?_), s.wt_cov _, ha.const_mul _, _,
    scale_dir hd z, fun d dpos => ?_⟩, fun f hf => ?_⟩
  · rw [←Nat.cast_smul_eq_nsmul (ZMod D), ←Nat.cast_smul_eq_nsmul (ZMod D),
      box_smul_left, box_smul_right]
    exact fun h => s.seed_box j (((ZMod.isUnit_iff_coprime ..).mpr hv).mul_right_eq_zero.mp
      (((ZMod.isUnit_iff_coprime ..).mpr hu).mul_right_eq_zero.mp h))
  · exact c.swell true t b r dpos (s.bean_value c l χ he ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩ d)
  · rw [hs f hf, mul_left_comm]

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
