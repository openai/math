module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Fan

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open scoped ComplexConjugate

namespace Disk

def between (d : Disk) (l h : ℤ) : Bool :=
  d.ok && l*u < 100*(d.x-d.r) && 100*(d.x+d.r) < h*u

def outside (d : Disk) (l : ℤ) : Bool :=
  d.ok && l*u < 100*(|d.y|-d.r)

variable {a : Disk} {z : ℂ}

theorem encl.between (e : a.encl z) (l h : ℤ) (c : a.between l h) :
    l/100 < z.re ∧ z.re < h/100 := by
  simp [Disk.between] at c
  have h₁ : (l:ℝ)*u < 100*(a.x-a.r) := by exact_mod_cast c.1.2
  have h₂ : 100*((a.x:ℝ)+a.r) < h*u := by exact_mod_cast c.2
  obtain ⟨m,n⟩ := abs_le.mp (e.real c.1.1)
  constructor <;> apply lt_of_mul_lt_mul_right _ up.le <;> linarith

def ns (d : Disk) := d * d.bar

theorem encl.ns (e : a.encl z) (l h : ℤ) (c : a.ns.between l h) :
    l/100 < ‖z‖^2 ∧ ‖z‖^2 < h/100 := by
  simpa only [Complex.ofReal_re, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    (e.mul e.bar).between l h c

theorem encl.outside (e : a.encl z) (l : ℤ) (c : a.outside l) :
    l/100 < |z.im| := by
  simp [Disk.outside] at c
  have h : (l:ℝ)*u < 100*(|(a.y:ℝ)|-a.r) := by exact_mod_cast c.2
  apply lt_of_mul_lt_mul_right _ up.le
  rw [← abs_of_pos up, ← abs_mul, abs_of_pos up]
  linarith [abs_sub_abs_le_abs_sub (a.y:ℝ) (z.im*u), abs_sub_comm (a.y:ℝ) (z.im*u), e.imag c.1]

end Disk

namespace Flame

open BSDSpec.P8.VII Disk Polynomial

def bright (i : Fin 2) :=
  if i = 0 then
    point (-262246923745903332192759692486066020610489992)
      873156676742918774005459725612824193521121642
  else
    point 662294420948632924411924718205038586664779894
      1032027502990822698359950189719787490548647735

def seed : Option Ray → Disk
  | none => point (-800094994405459184438330051437945132108579804) 0
  | some (i,false) => bright i
  | some (i,true) => (bright i).bar

def center (i) := (seed i).val/u

theorem centered (i) : (seed i).encl (center i) := by
  intro _
  unfold center
  rw [div_mul_cancel₀ _ (by exact_mod_cast up.ne'), sub_self, norm_zero]; positivity

theorem apart {i j} (hne : i ≠ j) : 0.6 ≤ ‖center i - center j‖ := by
  have b := ((centered i).sub (centered j)).ns 40 900 (by revert i j; decide +kernel)
  norm_num at b
  nlinarith [norm_nonneg (center i - center j)]

theorem residual (i) : ‖(quintic ℂ).eval (center i)‖ * u ≤ 1000 := by
  let v d := d*d*(d*d*d) + d*d*d + d*d + d + unit
  have h : (v (seed i)).encl ((quintic ℂ).eval (center i)) := by
    rw [show (quintic ℂ).eval (center i) = (center i)^5 + (center i)^3 + (center i)^2 + center i + 1 by
      simp [quintic],
      show (_:ℂ)^5 = center i^2 * center i^3 by ring, pow_succ _ 2, sq]
    have t := centered i
    have s := t.mul t
    have c := s.mul t
    exact ((((s.mul c).add c).add s).add t).add Disk.one
  refine (h.upper_bound (by unfold v; clear h; revert i; decide +kernel)).trans ?_
  exact_mod_cast show (v (seed i)).upper ≤ 1000 by
    unfold v; clear h; revert i; decide +kernel

theorem factors (z) : (quintic ℂ).eval z = ∏ t : Branch ℂ, (z - t.x) := by
  classical
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (quintic_monic ℂ) z]
  let s := (quintic ℂ).roots.toFinset
  have e : (quintic ℂ).roots = s.val :=
    (Multiset.dedup_eq_self.mpr (nodup_roots (Healthy.separable ℂ))).symm
  rw [e]
  change ∏ x ∈ s, (z-x) = _
  rw [← Finset.prod_attach, Finset.attach_eq_univ]
  exact (Fintype.prod_equiv (Branch.rootsEquiv ℂ) _ _ (fun _ => rfl)).symm

theorem near (i) : ∃ t : Branch ℂ, ‖center i - t.x‖ ≤ 0.1 := by
  by_contra! c
  have h := residual i
  rw [factors, norm_prod] at h
  have := (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun x _ => (c x).le)) up.le).trans h
  norm_num [Branch.card, u] at this

def tip (i) := (near i).choose

theorem close (i) : ‖center i - (tip i).x‖ ≤ 0.1 := (near i).choose_spec

theorem further {i j} (hne : i ≠ j) : 0.5 ≤ ‖center i - (tip j).x‖ := by
  linarith [norm_sub_le_norm_sub_add_norm_sub (center i) (tip j).x (center j), apart hne,
    close j, norm_sub_rev (tip j).x (center j)]

theorem bij : Function.Bijective tip := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Branch.card, Ray]⟩
  intro i j e
  by_contra ne
  have := further ne
  rw [← e] at this
  linarith [close i]

theorem eval (z) : (quintic ℂ).eval z = ∏ i, (z - (tip i).x) := by
  rw [factors]
  exact (Fintype.prod_equiv (Equiv.ofBijective tip bij) _ _ (fun _ => rfl)).symm

theorem pair {i j} (h : conj (center i) = center j) : conj (tip i).x = (tip j).x := by
  obtain ⟨k, e⟩ := bij.2 ((tip i).map (starRingEnd ℂ))
  have ec : (tip k).x = conj (tip i).x := congrArg Branch.x e
  rw [← ec]
  by_cases hj : j = k
  · rw [hj]
  have b := further hj
  rw [ec, ← h, ← map_sub, Complex.norm_conj] at b
  linarith [close i]

def flame (i) := { seed i with r := 16000 }

theorem encl (i) : (flame i).encl (tip i).x := by
  have h := residual i
  rw [eval, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  have a := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => by norm_num)
      (fun j hj => further (Finset.mem_erase.mp hj).1.symm)) (norm_nonneg _)) up.le).trans h
  norm_num [Ray] at a
  intro _
  have e : center i * u = (flame i).val := div_mul_cancel₀ _ (by exact_mod_cast up.ne')
  rw [← e, norm_sub_rev, ← sub_mul, norm_mul, Complex.norm_natCast]
  change _ ≤ ((16000:ℕ):ℝ)
  push_cast
  linarith

def fan : Fan := ⟨(tip none).x, fun i => (tip (some i)).x⟩

def base := flame none
def top (i) := flame (some i)
def vec (i) := top i - base

theorem centerDisk : base.encl fan.ρ := encl _
theorem topDisk (i) : (top i).encl (fan.β i) := encl _
theorem vecDisk (i) : (vec i).encl (fan.b i) := (topDisk i).sub centerDisk

theorem short (i) : ‖fan.b i‖ < 1.8 := by
  have := ((vecDisk i).ns 0 324 (by revert i; decide +kernel)).2
  norm_num at this
  nlinarith

theorem gap {i j} (hne : i ≠ j) : 1/2 ≤ |fan.slope i - fan.slope j| := by
  let v z := z * ((Complex.re z:ℂ))⁻¹
  let d i := vec i * (vec i).re.recip
  have e i : (d i).encl (v (fan.b i)) := (vecDisk i).mul (vecDisk i).re.recip
  have a := (((e i).sub (e j)).outside 50 (by unfold d; revert i j; decide +kernel)).le
  have s i : (v (fan.b i)).im = fan.slope i := by
    unfold v Fan.slope; rw [← Complex.ofReal_inv]; simp only [Complex.im_mul_ofReal, div_eq_mul_inv]
  rw [Complex.sub_im, s, s] at a
  norm_num at a
  exact a

theorem far {i j} (hne : i ≠ j) (t : ℝ) : 0.4 < ‖fan.arm i t - fan.β j‖ := by
  have a := ((vecDisk j).mul (vecDisk i).bar).outside 72
    (by revert i j; decide +kernel)
  rw [norm_sub_rev]
  have b := Complex.abs_im_le_norm ((fan.β j - fan.arm i t) * conj (fan.b i))
  rw [norm_mul, Complex.norm_conj, show _ * _ =
      fan.b j * conj (fan.b i) - t*(fan.b i * conj (fan.b i)) by
        simp [Fan.arm, Fan.b, Complex.real_smul]; ring,
      Complex.mul_conj] at b
  simp at a b
  by_contra! no
  have c := b.trans (mul_le_mul no (short i).le (norm_nonneg _) (by norm_num))
  linarith

theorem good : fan.Good where
  real := pair (by
    unfold center
    rw [map_div₀, map_natCast]
    congr 1
    apply Complex.ext <;> simp [seed,point,val])
  bars i := pair (by
    unfold center
    rw [map_div₀, map_natCast]
    congr 1
    apply Complex.ext <;> simp [seed,bar,val])
  eval x := (eval x).trans (Finset.prod_congr rfl fun i _ => by cases i <;> rfl)
  east i := by simpa using ((vecDisk i).between 0 200 (by revert i; decide +kernel)).1
  gap := gap
  small := by
    have := (centerDisk.ns 0 100 (by decide +kernel)).2
    norm_num at this; nlinarith
  short := short
  far := far

end Flame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
