module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Working with annulus bounds

In body coordinates. Price controls and also absolute controls on
derivatives in the probes (a factor χ for each spatial derivative,
unit time derivative). Used in particular for two derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ann

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc AxK Filter

variable [Zoom]
variable {x : KV 4}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
variable {n l : ℕ} {f g : KV 4 → A} {C D : K} {p q : ℝ}

/-- Prices through order n at an annulus point. -/
structure Beat (n : ℕ) (p : ℝ) (f : KV 4 → A) (x : KV 4) : Prop where
  hol : HolAt f x
  jet (l : ℕ) (hl : l ≤ n) (v : Fin l → Fin 4) :
    Price p (iterZ l f x (probe x ∘ v))

namespace Beat

lemma mono (b : Beat n p f x) (h : q ≤ p) : Beat n q f x :=
  ⟨b.hol, fun l hl v => (b.jet l hl v).mono h⟩

lemma val (b : Beat n p f x) : Price p (f x) :=
  b.jet 0 (Nat.zero_le _) 0

variable [Cart A]

lemma congr (b : Beat n p f x) (e : f =ᶠ[nhdsZ x] g) : Beat n p g x :=
  ⟨b.hol.congr e, fun l hl v => by
    rw [← iterZ_congr e]
    exact b.jet l hl v⟩

variable [ArcTheory]

lemma add (a : Beat n p f x) (b : Beat n p g x) : Beat n p (fun y => f y + g y) x :=
  ⟨a.hol.add b.hol, fun l hl v => by
    rw [a.hol.iterZ_add b.hol]
    exact (a.jet l hl v).add (b.jet l hl v)⟩

lemma sub (a : Beat n p f x) (b : Beat n p g x) : Beat n p (fun y => f y - g y) x :=
  ⟨a.hol.sub b.hol, fun l hl v => by
    rw [a.hol.iterZ_sub b.hol]
    exact (a.jet l hl v).sub (b.jet l hl v)⟩

end Beat

variable [Cart A]

/-- Absolute bounds through order n at an annulus point. -/
structure Tempo (n : ℕ) (C : K) (f : KV 4 → A) (x : KV 4) : Prop where
  hol : HolAt f x
  jet (l : ℕ) (hl : l ≤ n) (v : Fin l → Fin 4) :
    Cart.size (iterZ l f x (probe x ∘ v)) ≤ C

namespace Tempo

lemma mono (b : Tempo n C f x) (h : C ≤ D) : Tempo n D f x :=
  ⟨b.hol, fun l hl v => (b.jet l hl v).trans h⟩

lemma le (b : Tempo n C f x) (h : l ≤ n) : Tempo l C f x :=
  ⟨b.hol, fun l hl => b.jet l (hl.trans h)⟩

lemma val (b : Tempo n C f x) : Cart.size (f x) ≤ C :=
  b.jet 0 (Nat.zero_le _) 0

lemma zero (a : HolAt f x) (b : Cart.size (f x) ≤ C) : Tempo 0 C f x :=
  ⟨a, fun l hl _ => by cases l; exact b; contradiction⟩

lemma congr (b : Tempo n C f x) (e : f =ᶠ[nhdsZ x] g) : Tempo n C g x :=
  ⟨b.hol.congr e, fun l hl v => by
    rw [← iterZ_congr e]
    exact b.jet l hl v⟩

lemma succ (a : HolAt f x) (b : Cart.size (f x) ≤ C)
    (d : ∀ i, Tempo n C (fun y => difZ f y (probe x i)) x) :
    Tempo (n+1) C f x := by
  refine ⟨a, ?_⟩
  rintro (_|l) h v
  · exact b
  rw [iterZ_succ']
  exact (d _).jet l (Nat.le_of_succ_le_succ h) (fun i => v i.castSucc)

lemma d [ArcTheory] (t : Tempo (n+1) C f x) (i) :
    Tempo n C (fun y => difZ f y (probe x i)) x := by
  refine ⟨t.hol.holAt_difZ_const _, fun l hl v => ?_⟩
  have b := t.jet _ (Nat.succ_le_succ hl) (Fin.snoc v i)
  rw [iterZ_succ'] at b
  simpa only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using b

variable [GenericAPI.SizeTheory]

lemma nonneg (b : Tempo n C f x) : 0 ≤ C :=
  (Cart.size_nonneg _).trans b.val

lemma abs_val {f : KV 4 → K} (b : Tempo n C f x) : |f x| ≤ C := by
  simpa only [Cart.size_k] using b.val

lemma beat (b : Tempo n C f x) (h : Price p C) : Beat n p f x := by
  refine ⟨b.hol, fun l hl v => Cart.price_size.mp (h.of_abs_le ?_)⟩
  rw [abs_of_nonneg (Cart.size_nonneg _), abs_of_nonneg b.nonneg]
  exact b.jet l hl v

lemma of_beat (b : Beat n p f x) (pos : 0 ≤ C) (h : Low q C) (hq : q < p) :
    Tempo n C f x := by
  refine ⟨b.hol, fun l hl v => ?_⟩
  have e := ((Cart.price_size.mpr (b.jet l hl v)).high hq).abs_lt h
  rw [abs_of_nonneg (Cart.size_nonneg _), abs_of_nonneg pos] at e
  exact e.le

lemma const {a : A} (h : Cart.size a ≤ C) : Tempo n C (fun _ => a) x := by
  refine ⟨.const a, ?_⟩
  rintro (_|l) _ v
  · exact h
  rw [iterZ_const_succ, Cart.size_zero]
  exact (Cart.size_nonneg _).trans h

variable [ArcTheory]

lemma neg (b : Tempo n C f x) : Tempo n C (fun y => -f y) x :=
  ⟨b.hol.neg, fun l hl v => by
    rw [b.hol.iterZ_neg, Cart.size_neg]
    exact b.jet l hl v⟩

lemma add (a : Tempo n C f x) (b : Tempo n D g x) :
    Tempo n (C+D) (fun y => f y + g y) x :=
  ⟨a.hol.add b.hol, fun l hl v => by
    rw [a.hol.iterZ_add b.hol]
    exact (Cart.size_add_le ..).trans (add_le_add (a.jet l hl v) (b.jet l hl v))⟩

lemma sub (a : Tempo n C f x) (b : Tempo n D g x) :
    Tempo n (C+D) (fun y => f y - g y) x := by
  simp only [sub_eq_add_neg]
  exact a.add b.neg

lemma scale (a : Tempo n C f x) {c : K} (h : |c| ≤ D) :
    Tempo n (D*C) (fun y => c • f y) x :=
  ⟨(HolAt.const _).smul a.hol, fun l hl v => by
    rw [a.hol.iterZ_const_smul, Cart.size_smul]
    exact (mul_le_mul_of_nonneg_left (a.jet l hl v) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h a.nonneg)⟩

lemma smul {f : KV 4 → K} (a : Tempo n C f x) (b : Tempo n D g x) :
    Tempo n (2^n * C*D) (fun y => f y • g y) x := by
  induction n generalizing f g with
  | zero =>
    rw [pow_zero, one_mul]
    apply zero (a.hol.smul b.hol)
    rw [Cart.size_smul]
    exact mul_le_mul a.abs_val b.val (Cart.size_nonneg _) a.nonneg
  | succ n ih =>
    have a' := a.le (Nat.le_succ n)
    have b' := b.le (Nat.le_succ n)
    rw [show (2:K)^(n+1)*C*D = 2^n*C*D + 2^n*C*D by rw [pow_succ']; karith]
    refine succ (a.hol.smul b.hol)
      ((ih a' b').val.trans (le_add_of_nonneg_right (ih a' b').nonneg)) ?_
    intro i
    apply ((ih (a.d i) b').add (ih a' (b.d i))).congr
    filter_upwards [a.hol.eventually, b.hol.eventually] with y ha hb
    exact (ha.difZ_smul hb _).symm

lemma mul {f g : KV 4 → K} (a : Tempo n C f x) (b : Tempo n D g x) :
    Tempo n (2^n * C*D) (fun y => f y * g y) x :=
  a.smul b

lemma sq {f : KV 4 → K} (a : Tempo n C f x) :
    Tempo n (2^n * C*C) (fun y => f y ^ 2) x := by
  simp only [pow_two]
  exact a.mul a

lemma pi {ι : Type} [Finite ι] [Nonempty ι] {u : KV 4 → ι → A}
    (h : ∀ i, Tempo n C (fun y => u y i) x) : Tempo n C u x := by
  have a : HolAt u x := holAt_pi_iff.mpr fun i => (h i).hol
  refine ⟨a, fun l hl v => Cart.size_le_iff.mpr ⟨(h (Classical.ofNonempty)).nonneg, ?_⟩⟩
  rintro ⟨i,j⟩
  change |Cart.coord (iterZ _ u _ _ i) j| ≤ _
  rw [← a.iterZ_apply]
  exact (Cart.abs_coord_le_size _ _).trans ((h i).jet l hl v)

lemma apply {ι : Type} [Finite ι] {u : KV 4 → ι → A}
    (h : Tempo n C u x) (i) : Tempo n C (fun y => u y i) x := by
  refine ⟨h.hol.apply i, fun l hl v => Cart.size_le_iff.mpr ⟨h.nonneg, fun j => ?_⟩⟩
  rw [h.hol.iterZ_apply]
  exact (Cart.size_le_iff.mp (h.jet l hl v)).2 ⟨i,j⟩

lemma matrix {m : KV 4 → KMat 4 4}
    (h : ∀ i j, Tempo n C (fun y => m y i j) x) : Tempo n C m x := by
  change Tempo n C (fun y i j => m y i j) x
  exact pi fun i => pi (h i)

omit [ArcTheory] in
lemma ann {m : KV 4 → KMat 4 4} (h : Tempo n C m x) : AnnBound C n m x :=
  fun l hl v i j => (Cart.size_le_iff.mp (h.jet l hl v)).2 ⟨i,j,()⟩

end Tempo

/-! ### Scalar calculus -/

namespace Tempo
variable [ArcTheory] {u v w : KV 4 → K} {B L : K}

lemma eventually_ne (a : HolAt u x) (ne : u x ≠ 0) : ∀ᶠ y in nhdsZ x, u y ≠ 0 := by
  obtain ⟨p,h⟩ := exists_exact ne
  obtain ⟨q,m⟩ := a.contAtZ p
  filter_upwards [disc_mem_nhdsZ (x:=x) q] with y d
  have e := h.add (mem_disc.mp (m d))
  rw [add_sub_cancel] at e
  exact e.ne_zero

variable [GenericAPI.SizeTheory]

lemma one (a : HolAt u x) (b : |u x| ≤ C) (d : ∀ i, |difZ u x (probe x i)| ≤ C) :
    Tempo 1 C u x := by
  refine succ a (by rwa [Cart.size_k]) fun i =>
    zero (a.holAt_difZ_const _) (by rw [Cart.size_k]; exact d i)

/-- Using a chain derivative. -/
lemma step (a : Tempo (n+1) C u x) (b : Tempo n D w x) (h : HolAt v x)
    (d : ∀ᶠ y in nhdsZ x, ∀ z, difZ v y z = w y * difZ u y z)
    (c : |v x| ≤ B) (j : 2^n * D * C ≤ B) :
    Tempo (n+1) B v x := by
  refine succ h (by rwa [Cart.size_k]) fun i => ?_
  exact ((b.mul (a.d i)).mono j).congr (d.mono fun _ e => (e _).symm)

lemma step_inv (a : Tempo (n+1) C u x) (ne : u x ≠ 0)
    (b : Tempo n D (fun y => (u y)⁻¹) x) (h : |(u x)⁻¹| ≤ B)
    (j : 2^n * (2^n * D*D) * C ≤ B) :
    Tempo (n+1) B (fun y => (u y)⁻¹) x := by
  refine a.step b.sq.neg (a.hol.inv ne) ?_ h j
  filter_upwards [a.hol.eventually, eventually_ne a.hol ne] with y m r
  intro z
  rw [m.difZ_inv r, inv_pow, div_eq_mul_inv]
  karith

lemma inv_one (a : Tempo 1 C u x) (ne : u x ≠ 0) (h : |(u x)⁻¹| ≤ B)
    (hp : 1 ≤ L) (hc : B*C ≤ L) :
    Tempo 1 (B*L) (fun y => (u y)⁻¹) x := by
  have bn := (abs_nonneg _).trans h
  exact a.step_inv (D := B) ne (zero (a.hol.inv ne) (by rw [Cart.size_k]; exact h))
    (h.trans (by karith [hp * bn])) (by karith [hc * bn])

lemma inv_two (a : Tempo 2 C u x) (ne : u x ≠ 0) (h : |(u x)⁻¹| ≤ B)
    (hp : 1 ≤ L) (hc : B*C ≤ L) :
    Tempo 2 (4*B*L^3) (fun y => (u y)⁻¹) x := by
  have bn := (abs_nonneg _).trans h
  have lp := one_le_pow₀ hp (n := 3)
  exact a.step_inv ne ((a.le (by decide)).inv_one ne h hp hc)
    (h.trans (by karith [bn, lp * bn]))
    (by karith [hc * (mul_nonneg bn (sq_nonneg L))])

end Tempo

lemma cos_small (y : K) : |K.cos y - 1| ≤ y^2 := by
  have g (r : ℝ) : |Real.cos r - 1| ≤ r^2 := by
    rw [abs_le]
    have h : 1 - r^2/2 ≤ Real.cos r := Real.one_sub_sq_div_two_le_cos
    exact ⟨by karith [h,sq_nonneg r], by karith [Real.cos_le_one r,sq_nonneg r]⟩
  have h := Reads.rep y
  exact (h.cos.sub .one).abs.le (h.pow 2) (.of_forall (g _))

lemma sin_small (y : K) : |K.sin y - y| ≤ |y|^3 := by
  have g (r : ℝ) : |Real.sin r - r| ≤ |r|^3 := by
    rw [abs_sub_comm]
    karith [Real.abs_sub_sin_le r, pow_nonneg (abs_nonneg r) 3]
  have h := Reads.rep y
  exact (h.sin.sub h).abs.le (h.abs.pow 3) (.of_forall (g _))

lemma sin_le (y : K) : |K.sin y| ≤ |y| := by
  simpa only [K.sin_zero, sub_zero] using K.abs_sin_sub_sin_le y 0

section
variable [ArcTheory] [ElemTheory] [GenericAPI.SizeTheory] {u : KV 4 → K}

lemma Tempo.cos_small (a : Tempo 1 C u x) :
    Tempo 1 (C^2) (fun y => K.cos (u y) - 1) x := by
  refine .one ((((hol_cos _).at_disc mem_disc_self).comp a.hol).sub (.const _))
    ((Ann.cos_small _).trans (sq_le_sq.mpr (a.abs_val.trans (le_abs_self _)))) ?_
  intro i
  rw [((a.hol.hasDifZ _).cos.sub (.const _)).difZ, sub_zero, abs_mul, abs_neg, pow_two]
  exact mul_le_mul ((sin_le _).trans a.abs_val) (a.d i).abs_val (abs_nonneg _) a.nonneg

lemma Tempo.sin_small (a : Tempo 2 C u x) :
    Tempo 2 (2*C^3) (fun y => K.sin (u y) - u y) x := by
  refine a.step (a.le (by decide)).cos_small
    ((((hol_sin _).at_disc mem_disc_self).comp a.hol).sub a.hol)
    ?_ ?_ (by karith)
  · filter_upwards [a.hol.eventually] with y hy
    intro z
    rw [((hy.hasDifZ _).sin.sub (hy.hasDifZ _)).difZ]
    karith
  · apply (Ann.sin_small _).trans
    exact (pow_le_pow_left₀ (abs_nonneg _) a.abs_val 3).trans
      (by karith [pow_nonneg a.nonneg 3])

end

/-! ### Probes and the radius -/

lemma probe_factor (x : KV 4) (i : Fin 3) :
    (bif i.succ == 0 then (1:K) else srad x) = srad x := by
  simp [Bool.cond_eq_ite]

lemma probe_spatial (x : KV 4) (i : Fin 3) : probe x i.succ = Pi.single i.succ (srad x) := by
  rw [probe, probe_factor]

lemma dr_zero (x : KV 4) : dr x 0 = 0 := rfl

lemma dr_spatial (x : KV 4) (i : Fin 3) :
    dr x i.succ = (srad x)⁻¹ * ksp x i := by
  rw [dr, ktx, Fin.cons_succ]
  rfl

section
variable [AxK.Theory]

lemma abs_ksp (x : KV 4) (i : Fin 3) : |ksp x i| ≤ srad x := by
  have p : 0 ≤ ksp x ⬝ᵥ ksp x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [abs_le]
  apply abs_le_of_sq_le_sq'
  · rw [srad, K.sq_sqrt p, pow_two]
    exact Finset.single_le_sum (f := fun i => ksp x i * ksp x i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
  · exact srad_nonneg _

lemma abs_dr (hx : 0 < srad x) (i : Fin 4) : |dr x i| ≤ 1 := by
  cases i using Fin.cases with
  | zero => rw [dr_zero, abs_zero]; exact zero_le_one
  | succ i =>
    rw [dr_spatial, abs_mul, abs_of_pos (inv_pos.mpr hx)]
    karith [abs_ksp x i * inv_pos.mpr hx, inv_mul_cancel₀ hx.ne']

lemma srad_at (hx : 0 < srad x) : HolAt srad x :=
  let ⟨p,h⟩ := exists_low hx.ne'
  ⟨p, hol_srad h⟩

lemma dif_srad_probe {y : KV 4} (hy : 0 < srad y) (x : KV 4) (i) :
    difZ srad y (probe x i) = srad x * dr y i := by
  rw [difZ_srad hy]
  cases i using Fin.cases with
  | zero => rw [probe, dotProduct_single, dr_zero, zero_mul, mul_zero]
  | succ i => rw [probe_spatial, dotProduct_single, mul_comm]

variable [ArcTheory] [GenericAPI.SizeTheory]

lemma tempo_ksp (x : KV 4) (n : ℕ) (i : Fin 3) :
    Tempo n (srad x) (fun y => ksp y i) x := by
  have b : Cart.size (ksp x i) ≤ srad x := by rw [Cart.size_k]; exact abs_ksp x i
  have h : HolAt (fun y => ksp y i) x := HolAt.id.apply i.succ
  cases n with
  | zero => exact .zero h b
  | succ n =>
    refine .succ h b fun j => ?_
    have e (y v : KV 4) : difZ (fun z => ksp z i) y v = v i.succ := by
      rw [show (fun z => ksp z i) = (fun z : KV 4 => z i.succ) from rfl,
        HolAt.id.difZ_apply, HasDifZ.id.difZ]
    simp only [e]
    apply Tempo.const
    rw [Cart.size_k, probe, Pi.single_apply]
    split
    · subst j
      simpa only [probe_factor] using (abs_of_nonneg (srad_nonneg x)).le
    · rw [abs_zero]
      exact srad_nonneg _

lemma tempo_srad_one (hx : 0 < srad x) : Tempo 1 (srad x) srad x := by
  refine .one (srad_at hx) (abs_of_pos hx).le fun i => ?_
  rw [dif_srad_probe hx, abs_mul, abs_of_pos hx]
  karith [abs_dr hx i * hx]

lemma tempo_dr_of (a : Tempo n C (fun y => (srad y)⁻¹) x) (i : Fin 4) :
    Tempo n (2^n * C * srad x) (fun y => dr y i) x := by
  cases i using Fin.cases with
  | zero =>
    simp only [dr_zero]
    apply Tempo.const
    rw [Cart.size_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by karith) _) a.nonneg) (srad_nonneg _)
  | succ i =>
    simp only [dr_spatial]
    exact a.mul (tempo_ksp x n i)

lemma tempo_srad (hx : 0 < srad x) : Tempo 2 (2*srad x) srad x := by
  have inv := (tempo_srad_one hx).inv_one hx.ne' (abs_of_pos (inv_pos.mpr hx)).le le_rfl
    (inv_mul_cancel₀ hx.ne').le
  rw [mul_one] at inv
  refine .succ (srad_at hx) (by rw [Cart.size_k, abs_of_pos hx]; karith [hx]) fun i => ?_
  have t := tempo_dr_of inv i
  rw [pow_one, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one] at t
  rw [mul_comm]
  apply (t.scale (abs_of_pos hx).le).congr
  filter_upwards [Tempo.eventually_ne (srad_at hx) hx.ne'] with y hy
  exact (dif_srad_probe (lt_of_le_of_ne (srad_nonneg _) (Ne.symm hy)) x i).symm

lemma tempo_inv_srad (hx : 0 < srad x) : Tempo 2 (32*(srad x)⁻¹) (fun y => (srad y)⁻¹) x :=
  ((tempo_srad hx).inv_two hx.ne' (abs_of_pos (inv_pos.mpr hx)).le
    (by karith : (1:K) ≤ 2) (by karith [inv_mul_cancel₀ hx.ne'])).mono (by karith)

lemma tempo_dr (hx : 0 < srad x) (i : Fin 4) :
    Tempo 2 128 (fun y => dr y i) x :=
  (tempo_dr_of (tempo_inv_srad hx) i).mono (by karith [inv_mul_cancel₀ hx.ne'])

omit [AxK.Theory] [ArcTheory] in
lemma tempo_one : Tempo n 1 (fun _ => (1:K)) x :=
  .const (by rw [Cart.size_k, abs_one])

/-! ### Trigonometric factors in the compactification -/

def sine (x : KV 4) := K.sin (srad x)

def sinc (x : KV 4) := sine x / srad x

section
variable [ElemTheory]

lemma tempo_sinc_sub (hx : 0 < srad x) :
    Tempo 2 (2048 * srad x ^ 2) (fun y => sinc y - 1) x := by
  have a := (tempo_srad hx).sin_small.mul (tempo_inv_srad hx)
  apply (a.mono _).congr
  · filter_upwards [Tempo.eventually_ne (srad_at hx) hx.ne'] with y hy
    dsimp only [sinc, sine]
    rw [sub_mul, mul_inv_cancel₀ hy, div_eq_mul_inv]
  · karith [inv_mul_cancel₀ hx.ne' * srad x ^ 2]

lemma tempo_sinc (hx : 0 < srad x) (h : srad x ≤ 2) : Tempo 2 8200 sinc x := by
  apply (((tempo_sinc_sub hx).add tempo_one).mono _).congr
  · exact Eventually.of_forall fun _ => sub_add_cancel ..
  · karith [h, h * hx]

lemma tempo_sinc_sq_sub (hx : 0 < srad x) (h : srad x ≤ 2) :
    Tempo 2 (10^8 * srad x ^ 2) (fun y => sinc y ^ 2 - 1) x := by
  have a := ((tempo_sinc hx h).add tempo_one).mul (tempo_sinc_sub hx)
  apply (a.mono _).congr
  · refine Eventually.of_forall fun _ => ?_
    dsimp only
    karith
  · karith [sq_nonneg (srad x)]

lemma tempo_sine (hx : 0 < srad x) (h : srad x ≤ 2) : Tempo 2 (10^5*srad x) sine x := by
  apply (((tempo_sinc hx h).mul (tempo_srad hx)).mono _).congr
  · filter_upwards [Tempo.eventually_ne (srad_at hx) hx.ne'] with y hy
    exact div_mul_cancel₀ _ hy
  · karith [hx]

lemma tempo_wrap_sub (hx : 0 < srad x) (h : srad x ≤ 2) :
    Tempo 2 (10^11 * srad x ^ 2) (fun y => K.cos (srad y) ^ 2 - 1) x := by
  apply ((tempo_sine hx h).sq.neg.mono _).congr
  · refine Eventually.of_forall fun y => ?_
    dsimp only [sine]
    karith [K.sin_sq_add_cos_sq (srad y)]
  · karith [sq_nonneg (srad x)]

end

/-! ### Reference forms -/

def tt : KMat 4 4 := KerrK.square dt
def rr (x : KV 4) := KerrK.square (dr x)
def tan (x : KV 4) : KMat 4 4 := 1 - tt - rr x
def lapse (m : K) (x : KV 4) := 1 - 2*m / srad x

/-- Area Schwarzschild. -/
def black (m : K) (x : KV 4) : KMat 4 4 :=
  (-(lapse m x)) • tt + (lapse m x)⁻¹ • rr x + tan x

/-- Empty cylinder minus Minkowski. -/
def bend (x : KV 4) :=
  (sinc x ^ 2 - 1) • tan x

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory] in
lemma black_add_bend (b : Ticks K) (x : KV 4) :
    black b.m x + bend x = b.sch x := by
  rw [black, bend, add_assoc, sub_smul, one_smul, add_sub_cancel]
  rfl

lemma tempo_tt : Tempo n 1 (fun _ => tt) x := by
  refine Tempo.matrix fun i j => Tempo.const ?_
  rw [Cart.size_k, tt, KerrK.square, Matrix.vecMulVec_apply, dt_eq,
    Pi.single_apply, Pi.single_apply]
  split
  · rw [one_mul]
    split
    · rw [abs_one]
    · rw [abs_zero]
      exact zero_le_one
  · rw [zero_mul, abs_zero]
    exact zero_le_one

lemma tempo_rr (hx : 0 < srad x) : Tempo 2 (10^5) rr x :=
  Tempo.matrix fun i j => ((tempo_dr hx i).mul (tempo_dr hx j)).mono (by karith)

lemma tempo_tan (hx : 0 < srad x) : Tempo 2 (10^6) tan x := by
  have a : Tempo 2 1 (fun _ => (1 : KMat 4 4)) x := by
    refine Tempo.matrix fun i j => Tempo.const ?_
    rw [Cart.size_k, Matrix.one_apply]
    split
    · rw [abs_one]
    · rw [abs_zero]
      exact zero_le_one
  exact ((a.sub tempo_tt).sub (tempo_rr hx)).mono (by karith)

lemma tempo_bend [ElemTheory] (hx : 0 < srad x) (h : srad x ≤ 2) :
    Tempo 2 (10^15 * srad x ^ 2) bend x :=
  ((tempo_sinc_sq_sub hx h).smul (tempo_tan hx)).mono (by karith [sq_nonneg (srad x)])

variable {m : K}

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory] in
lemma lapse_lower (m0 : 0 < m) (h : 2.9*m ≤ srad x) : 0.3 ≤ lapse m x := by
  rw [lapse, div_eq_mul_inv]
  have hx : 0 < srad x := by karith [m0,h]
  karith [mul_inv_cancel₀ hx.ne', h * inv_pos.mpr hx]

lemma tempo_lapse (m0 : 0 < m) (h : 2.9*m ≤ srad x) : Tempo 2 33 (lapse m) x := by
  have hx : 0 < srad x := by karith [m0,h]
  have a : |2*m| ≤ srad x := by rw [abs_le]; constructor <;> karith [m0,h]
  have t := tempo_one.sub ((tempo_inv_srad hx).scale a)
  unfold lapse
  simp only [div_eq_mul_inv]
  exact t.mono (by karith [mul_inv_cancel₀ hx.ne'])

lemma tempo_black (m0 : 0 < m) (h : 2.9*m ≤ srad x) : Tempo 2 (10^15) (black m) x := by
  have hx : 0 < srad x := by karith [m0,h]
  have d := lapse_lower m0 h
  have e : 0 < lapse m x := by karith [d]
  have i : |(lapse m x)⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr e)]
    karith [d * inv_pos.mpr e, mul_inv_cancel₀ e.ne']
  have a := tempo_lapse m0 h
  have b := a.inv_two e.ne' i (by karith : (1:K) ≤ 132) (by karith)
  have g := ((a.neg.smul tempo_tt).add (b.smul (tempo_rr hx))).add (tempo_tan hx)
  exact g.mono (by karith)

lemma tempo_sch [ElemTheory] {b : Ticks K} (m0 : 0 < b.m) (h : 2.9*b.m ≤ srad x)
    (h' : srad x ≤ 2) : Tempo 2 (10^16) b.sch x := by
  have hx : 0 < srad x := by karith [m0,h]
  have a := (tempo_black m0 h).add (tempo_bend hx h')
  simp only [black_add_bend] at a
  exact a.mono (by karith [h', h' * hx])

end

/-! ### Annulus probes and isotropic scaling -/

def basis (i : Fin 4) : KV 4 := Pi.single i 1

lemma abs_basis (i j : Fin 4) : |basis i j| ≤ 1 := by
  rw [basis, Pi.single_apply]
  split
  · rw [abs_one]
  · rw [abs_zero]
    exact zero_le_one

lemma price_basis (i : Fin 4) : Price 0 (basis i) := by
  intro j
  rw [basis, Pi.single_apply]
  split
  exact .one
  exact .zero

lemma size_basis [GenericAPI.SizeTheory] (v : Fin n → Fin 4) :
    Cart.size (basis ∘ v) ≤ 1 :=
  Cart.size_le_iff.mpr ⟨zero_le_one, fun _ => abs_basis _ _⟩

def test (x : KV 4) (i : Fin 4) := srad x • basis i

lemma price_test (hx : Price p (srad x)) (i) : Price p (test x i) := by
  have h := hx.smul (price_basis i)
  rw [add_zero] at h
  exact h

lemma probe_test {i} (h : i ≠ 0) : probe x i = test x i := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    rw [probe_spatial, test, basis]
    ext j
    rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
    split
    exact (mul_one _).symm
    exact (mul_zero _).symm

lemma basis_time [AxK.Theory] : basis 0 = dt := dt_eq.symm

lemma probe_time (x) : probe x 0 = basis 0 := rfl

lemma stationary_probes [AxK.Theory] (h : ∀ᶠ y in nhdsZ x, StationaryAt f y)
    (v : Fin n → Fin 4) :
    iterZ n f x (probe x ∘ v) = iterZ n f x (test x ∘ v) := by
  let z (y : KV 4) := (srad x - 1) * (y 0 - x 0)
  let P (y : KV 4) := shiftT (z y) y
  have e : f =ᶠ[nhdsZ x] (fun y => f (P y)) := h.mono fun _ hy => (hy _).symm
  have b : P x = x := by
    simp only [P, shiftT_eq_add_smul, z, sub_self, mul_zero, zero_smul, add_zero]
  rw [iterZ_congr e, iterZ_change (w := test x ∘ v), b]
  intro i y t
  simp only [P, shiftT_eq_add_smul, z, Pi.add_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul]
  cases v i using Fin.cases with
  | zero =>
    rw [probe_time, test, basis_time, dt_zero, add_assoc, add_assoc,
      ← add_smul, ← mul_smul, ← add_smul]
    have c : t + (srad x - 1) * (y 0 + t * 1 - x 0) =
        (srad x - 1) * (y 0 - x 0) + t * srad x := by karith
    rw [c]
  | succ i =>
    have c : probe x i.succ 0 = 0 := by rw [probe_spatial, Pi.single_eq_of_ne (Ne.symm i.succ_ne_zero)]
    rw [c, mul_zero, add_zero, probe_test i.succ_ne_zero, add_right_comm]

lemma scaling [ArcTheory] {a : K} (ha : a ≠ 0)
    (h : HolAt (fun y => f (a • y)) x) (v : Fin n → Fin 4) :
    iterZ n (fun y => f (a • y)) x (test x ∘ v) =
      (a * srad x)^n • iterZ n f (a • x) (basis ∘ v) := by
  have e : test x ∘ v = (fun i => (a * srad x) • a⁻¹ • basis (v i)) :=
    funext fun _ => by rw [mul_comm a, mul_smul, smul_inv_smul₀ ha]; rfl
  rw [e, h.iterZ_dir_const_smul, iterZ_change (w := basis ∘ v)]
  intro i y t
  rw [smul_add, smul_comm a t, smul_inv_smul₀ ha]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ann
