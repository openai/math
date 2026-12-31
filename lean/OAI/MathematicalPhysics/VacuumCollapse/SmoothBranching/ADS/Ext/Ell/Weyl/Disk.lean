module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Ink

/-!
# Ernst equation on the disk and Kelvin inversion

To study the stationary end we will use the equation for

    f = (1−e)/(1+e),    e = F − i χ.

This potential takes values in the unit disk and vanishes at infinity.
After Kelvin inversion, the field

    u(x) = f(x/|x|²) / |x|

has slow growth at 0; we will show in the sequel that the singularity
is removable. The equation it satisfies, writing Tᵢⱼ = xᵢ ∂ⱼ, is

    (1−|x|²|u|²) Δ u = −2 conj(u) (u² + 2 u ∑ Tᵢᵢ u + ∑ (Tᵢⱼ u)²).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

open Cal
open scoped ComplexConjugate

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Lac

variable {x : X} {f g : X → E}

lemma D_germ (h : f =ᶠ[𝓝 x] g) (i) : D i f =ᶠ[𝓝 x] D i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ he => DFunLike.congr_fun he _

lemma lap_germ (h : f =ᶠ[𝓝 x] g) : lap f x = lap g x :=
  Finset.sum_congr rfl fun i _ => (D_germ (D_germ h i) i).self_of_nhds

lemma nice_D (hf : nice f x) (i) : nice (D i f) x :=
  hf.smoothNear.fderiv_right.mono fun _ h => h.clm_apply contDiffAt_const

lemma nice_clm (L : E →L[ℝ] F) (hf : nice f x) : nice (fun z => L (f z)) x :=
  (SmoothNear.of_contDiff L.contDiff).comp hf

lemma nice_pair {g : X → F} (hf : nice f x) (hg : nice g x) :
    nice (fun z => (f z, g z)) x := by
  filter_upwards [hf, hg] with z hf hg using hf.prodMk hg

lemma D_clm {n : ℕ} {f : V n → E} {x} (L : E →L[ℝ] F) (hf : nice f x) (i) :
    D i (fun z => L (f z)) x = L (D i f x) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x hf.smoothNear.differentiableAt.hasFDerivAt).fderiv _

lemma lap_clm (L : E →L[ℝ] F) (hf : nice f x) :
    lap (fun z => L (f z)) x = L (lap f x) := by
  rw [lap, lap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← D_clm L (nice_D hf i)]
  exact (D_germ (hf.smoothNear.eventually.mono fun _ h => D_clm L h i) i).self_of_nhds

lemma lap_pair {g : X → F} (hf : nice f x) (hg : nice g x) :
    lap (fun z => (f z, g z)) x = (lap f x, lap g x) :=
  Prod.ext (lap_clm (.fst ..) (nice_pair hf hg)).symm
    (lap_clm (.snd ..) (nice_pair hf hg)).symm

lemma lap_add (hf : nice f x) (hg : nice g x) :
    lap (fun z => f z + g z) x = lap f x + lap g x := by
  have h := lap_clm (.fst .. + .snd ..) (nice_pair hf hg)
  rw [lap_pair hf hg] at h
  exact h

lemma lap_sub (hf : nice f x) (hg : nice g x) :
    lap (fun z => f z - g z) x = lap f x - lap g x := by
  have h := lap_clm (.fst .. - .snd ..) (nice_pair hf hg)
  rw [lap_pair hf hg] at h
  exact h

lemma lap_smul (r : ℝ) (hf : nice f x) :
    lap (fun z => r • f z) x = r • lap f x :=
  lap_clm (r • ContinuousLinearMap.id ℝ E) hf

lemma lap_const (a : E) : lap (fun _ => a) x = 0 := by
  have hh (i) : D i (fun _ : X => a) = fun _ => 0 := by ext; simp [D_real]
  simp [lap, hh, D_real]

variable {q : X → ℝ}

lemma nice_realCast (h : nice q x) : nice (fun z => (q z : ℂ)) x :=
  nice_clm Complex.ofRealCLM h
lemma D_cast (h : nice q x) (i) :
    D i (fun z => (q z : ℂ)) x = D i q x :=
  D_clm Complex.ofRealCLM h _
lemma lap_cast (h : nice q x) :
    lap (fun z => (q z : ℂ)) x = lap q x :=
  lap_clm Complex.ofRealCLM h

lemma D_pair {n : ℕ} {f : V n → E} {g : V n → F} {y} (hf : nice f y) (hg : nice g y) (i) :
    D i (fun z => (f z,g z)) y = (D i f y, D i g y) :=
  DFunLike.congr_fun ((hf.smoothNear.differentiableAt.hasFDerivAt.prodMk
    hg.smoothNear.differentiableAt.hasFDerivAt).fderiv) _

lemma D_lap (hf : nice f x) (i) : D i (lap f) x = lap (D i f) x := by
  unfold lap
  change D i (fun y => ∑ j, D j (D j f) y) x = _
  rw [D_real, fderiv_fun_sum (fun j _ =>
    (nice_D (nice_D hf j) j).smoothNear.differentiableAt), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← D_real, real_D_comm (nice_D hf j) i j]
  exact (D_germ (hf.smoothNear.eventually.mono fun _ h => real_D_comm h i j) j).self_of_nhds

variable {ι : Type} [Fintype ι] {w : ι → X → E}

lemma nice_pi (h : ∀ i, nice (w i) x) : nice (fun z i => w i z) x :=
  SmoothNear.pi.mpr h

lemma D_pi (h : ∀ i, nice (w i) x) (j) :
    D j (fun z i => w i z) x = fun i => D j (w i) x :=
  funext fun i => (D_clm (.proj i) (nice_pi h) j).symm

lemma lap_pi (h : ∀ i, nice (w i) x) :
    lap (fun z i => w i z) x = fun i => lap (w i) x :=
  funext fun i => (lap_clm (.proj i) (nice_pi h)).symm

end Lac

open Lac

namespace Disk

def pair (a b : ℝ) : ℂ := ⟨a,-b⟩
def mob (z : ℂ) : ℂ := (1 - z) / (1 + z)

variable {z : ℂ}

lemma mob_conj (z) : mob (conj z) = conj (mob z) := by simp [mob]

lemma mob_cd (h : 1 + z ≠ 0) : ContDiffAt ℝ ω mob z := by
  unfold mob
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.sub contDiffAt_id).mul ((contDiffAt_const.add contDiffAt_id).inv h)

lemma plus_mob (h : 1 + z ≠ 0) : 1 + mob z = 2 / (1 + z) := by
  unfold mob
  field_simp
  ring

lemma mob_mob (h : 1 + z ≠ 0) : mob (mob z) = z := by
  rw [mob, plus_mob h, mob]
  field_simp
  ring

lemma ne_of_right (h : 0 < z.re) : 1 + z ≠ 0 :=
  fun e => by have := congrArg Complex.re e; simp at this; linarith

lemma ne_of_disk (h : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro e
  rw [show z = -1 by linear_combination e, norm_neg, norm_one] at h
  exact lt_irrefl _ h

lemma disk_of_right (h : 0 < z.re) : ‖mob z‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.mpr (ne_of_right h))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp [Complex.sq_norm, Complex.normSq_apply]
  linarith

lemma mob_re (z) :
    (mob z).re = (1 - Complex.normSq z) / Complex.normSq (1 + z) := by
  rw [mob, Complex.div_re, ← add_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

lemma right_of_disk (h : ‖z‖ < 1) : 0 < (mob z).re := by
  rw [mob_re, ← Complex.sq_norm]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h (by decide)))
    (Complex.normSq_pos.mpr (ne_of_disk h))

lemma mob_der {n : ℕ} {e : V n → ℂ} {x} (he : nice e x) (h : 1 + e x ≠ 0) (i) :
    D i (fun y => mob (e y)) x = (-2 / (1 + e x)^2) * D i e x := by
  unfold mob
  rw [D_div ((nice_const _).sub he) ((nice_const _).add he) h,
    D_sub (nice_const _) he, D_add (nice_const _) he, D_const]
  ring

def pairCL : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma pairCL_apply (p) : pairCL p = pair p.1 p.2 := rfl

variable {x : X} {a b : X → ℝ}

lemma nice_pairC (ha : nice a x) (hb : nice b x) : nice (fun y => pair (a y) (b y)) x :=
  nice_clm pairCL (nice_pair ha hb)

lemma D_pairC {n : ℕ} {a b : V n → ℝ} {x} (ha : nice a x) (hb : nice b x) (i) :
    D i (fun y => pair (a y) (b y)) x = pair (D i a x) (D i b x) := by
  have hc := D_clm pairCL (show nice (fun y => (a y,b y)) x from by
    filter_upwards [ha,hb] with _ ha hb using ha.prodMk hb) i
  rw [D_pair ha hb] at hc
  exact hc

lemma lap_pairC (ha : nice a x) (hb : nice b x) :
    lap (fun y => pair (a y) (b y)) x = pair (lap a x) (lap b x) := by
  have hc := lap_clm pairCL (nice_pair ha hb)
  rw [lap_pair ha hb] at hc
  exact hc

lemma hit_pairC (ha : nice a x) (hb : nice b x) :
    hit (fun y => pair (a y) (b y)) (fun y => pair (a y) (b y)) x =
      pair (hit a a x - hit b b x) (2*hit a b x) := by
  simp only [hit,D_pairC ha hb]
  apply Complex.ext
  · simp [pair, Finset.sum_sub_distrib]
  · simp [pair, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

structure Half (e : X → ℂ) (x : X) : Prop where
  right : 0 < (e x).re
  smooth : nice e x
  eqn : (e x + conj (e x)) * lap e x = 2 * hit e e x

lemma half (h : Post.Equations3 a b x) : Half (fun y => pair (a y) (b y)) x where
  right := h.pos
  smooth := nice_pairC h.nice_a h.nice_b
  eqn := by
    rw [lap_pairC h.nice_a h.nice_b, hit_pairC h.nice_a h.nice_b, ← h.real, ← h.imag,
      Complex.add_conj]
    apply Complex.ext <;> simp [pair] <;> ring

structure Ernst (f : X → ℂ) (x : X) : Prop where
  lt : ‖f x‖ < 1
  smooth : nice f x
  eqn : (1 - f x * conj (f x)) * lap f x = -2 * conj (f x) * hit f f x

variable {e : X → ℂ}

lemma nice_mob {n : ℕ} {e : V n → ℂ} {x} (he : nice e x) (h : 1 + e x ≠ 0) :
    nice (fun y => mob (e y)) x :=
  ((nice_const _).sub he).div ((nice_const _).add he) h

lemma lap_mob (he : nice e x) (h : 1 + e x ≠ 0) :
    lap (fun y => mob (e y)) x =
      -2 * lap e x / (1+e x)^2 + 4 * hit e e x / (1+e x)^3 := by
  have nf := nice_mob he h
  have hh : hit (fun y => 1 + e y) (fun y => mob (e y)) x =
      (-2 / (1+e x)^2) * hit e e x := by
    rw [hit, hit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D_add (nice_const _) he, D_const, mob_der he h]
    ring
  have heq := lap_mul ((nice_const (1:ℂ)).add he) nf
  have eg : (fun y => (1 + e y) * mob (e y)) =ᶠ[𝓝 x] (fun y => 1 - e y) := by
    filter_upwards [((nice_const _).add he).eventually_ne h] with y hy
    unfold mob; field_simp
  rw [lap_germ eg, lap_sub (nice_const _) he, lap_add (nice_const _) he, lap_const, hh,
    mob] at heq
  linear_combination (norm := (field_simp; ring)) -heq / (1 + e x)

lemma hit_mob (he : nice e x) (h : 1 + e x ≠ 0) :
    hit (fun y => mob (e y)) (fun y => mob (e y)) x =
      (4 / (1+e x)^4) * hit e e x := by
  rw [hit, hit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mob_der he h]
  field_simp
  ring

lemma Half.ernst (h : Half e x) : Ernst (fun y => mob (e y)) x := by
  have hn := ne_of_right h.right
  have hc : 1 + conj (e x) ≠ 0 := ne_of_right (by simpa using h.right)
  refine ⟨disk_of_right h.right, nice_mob h.smooth hn, ?_⟩
  rw [lap_mob h.smooth hn, hit_mob h.smooth hn, ← mob_conj]
  unfold mob
  linear_combination (norm := (field_simp; ring))
    (-4) * h.eqn / ((1 + e x)^3 * (1 + conj (e x)))

end Disk

/-! ### Inversion -/

namespace Inlay

def pole (x : X) := (rad x)⁻¹
def mirror (x : X) := (pole x * pole x) • x
def kel (f : X → ℂ) (x : X) := (pole x : ℂ) * f (mirror x)

lemma pole_smul {s : ℝ} (hs : 0 ≤ s) (x) : pole (s • x) = s⁻¹ * pole x := by
  rw [pole, rad_smul, abs_of_nonneg hs, mul_inv, pole]

lemma mirror_smul {s : ℝ} (hs : 0 < s) (x) : mirror (s • x) = s⁻¹ • mirror x := by
  rw [mirror, mirror, smul_smul, smul_smul, pole_smul hs.le]
  congr 1
  field_simp

variable {x : X} (hx : x ≠ 0)
include hx

lemma rad_pos : 0 < rad x := rad_pos_iff.mpr hx

lemma rad_mirror : rad (mirror x) = pole x := by
  have hr := rad_pos hx
  rw [mirror, rad_smul, abs_of_nonneg (mul_self_nonneg _), pole]
  field_simp

lemma pole_cd : ContDiffAt ℝ ω pole x :=
  (contDiffAt_rad hx).inv (rad_pos hx).ne'

lemma mirror_cd : ContDiffAt ℝ ω mirror x :=
  ((pole_cd hx).mul (pole_cd hx)).smul contDiffAt_id

lemma pole_nice : nice pole x := (nice_rad hx).inv (rad_pos hx).ne'

lemma mirror_nice : niceV mirror x :=
  fun j => ((pole_nice hx).mul (pole_nice hx)).mul (nice_proj j)

lemma D_pole (i) : D i pole x = (-1/(rad x)^2) * D i rad x := by
  rw [show pole = fun y => (rad y)⁻¹ from rfl, D_inv (nice_rad hx) (rad_pos hx).ne']
  ring

lemma mirror_apply (i) : mirror x i = pole x * D i rad x := by
  rw [D_rad hx, mirror, dir, pole, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc]

lemma lap_pole : lap pole x = 0 := by
  have hr := rad_pos hx
  have eh : hit pole rad x = -1/(rad x)^2 := by
    suffices hit pole rad x = -1/(rad x)^2 * hit rad rad x by rwa [hit_rad hx, mul_one] at this
    rw [hit, hit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D_pole hx, mul_assoc]
  have eq : (fun y => pole y * rad y) =ᶠ[𝓝 x] (fun _ => 1) :=
    (eventually_ne_nhds hx).mono fun _ hy => inv_mul_cancel₀ (rad_pos hy).ne'
  have he := lap_germ eq
  rw [lap_mul (pole_nice hx) (nice_rad hx), lap_const, lap_rad hx, eh, pole] at he
  push_cast at he
  linear_combination (norm := (field_simp; ring)) he / rad x

lemma harmonic (j) :
    pole x * lap (fun y => mirror y j) x + 2 * hit pole (fun y => mirror y j) x = 0 := by
  have e : (fun y => pole y * mirror y j) =ᶠ[𝓝 x] (fun y => (-1:ℝ) • D j pole y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [mirror_apply hy, D_pole hy, smul_eq_mul, pole]
    ring
  have e' : lap pole =ᶠ[𝓝 x] (fun _ => 0) :=
    (eventually_ne_nhds hx).mono fun _ => lap_pole
  have he := lap_germ e
  rw [lap_mul (pole_nice hx) (mirror_nice hx j), lap_pole hx, zero_mul, zero_add,
    lap_smul _ (nice_D (pole_nice hx) _), ← D_lap (pole_nice hx),
    (D_germ e' j).self_of_nhds, D_const, smul_zero] at he
  exact he

lemma D_mirror (i j) :
    D i (fun y => mirror y j) x =
      pole x ^ 2 * ((if i=j then 1 else 0) - 2 * D i rad x * D j rad x) := by
  change D i (fun y => pole y * pole y * y j) x = _
  rw [D_mul ((pole_nice hx).mul (pole_nice hx)) (nice_proj j),
    D_mul (pole_nice hx) (pole_nice hx), D_proj, D_pole hx, D_rad hx j, pole, dir,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma round : Round mirror x (pole x ^ 4) := by
  intro j k
  let n i := D i rad x
  calc
    _ = ∑ i, pole x ^ 4 * (
          (if i=j then (if j=k then 1 else 0) - 2*n j*n k else 0) -
          (if i=k then 2*n j*n k else 0) + (4*n j*n k) * (n i*n i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D_mirror hx, D_mirror hx]
      unfold n
      by_cases h : i = j
      · subst j
        by_cases h : i = k
        · subst k; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; ring
        · simp only [↓reduceIte, h]; ring
      · by_cases h' : i = k
        · subst k; simp only [↓reduceIte, h]; ring
        · simp only [↓reduceIte, h,h']; ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, show (∑ i, n i*n i) = 1 from hit_rad hx]
      simp only [Finset.sum_ite_eq' ,Finset.mem_univ, ↓reduceIte]
      split <;> ring

variable {f : X → ℂ}

lemma nice_kel (hf : nice f (mirror x)) : nice (kel f) x :=
  (nice_realCast (pole_nice hx)).mul (hf.comp (mirror_nice hx))

lemma hit_kel_aux (hf : nice f (mirror x)) :
    hit (fun y => (pole y : ℂ)) (fun y => f (mirror y)) x =
      ∑ j, hit pole (fun y => mirror y j) x • D j f (mirror x) := by
  simp only [hit, D_cast (pole_nice hx), D_comp hf (mirror_nice hx), Finset.mul_sum,
    Finset.sum_smul, mul_smul, Complex.real_smul]
  rw [Finset.sum_comm]

lemma lap_kel (hf : nice f (mirror x)) :
    lap (kel f) x = (pole x : ℂ) ^ 5 * lap f (mirror x) := by
  change lap (fun y => (pole y : ℂ) * f (mirror y)) x = _
  rw [lap_mul (nice_realCast (pole_nice hx)) (hf.comp (mirror_nice hx)),
    lap_cast (pole_nice hx), lap_pole hx, Complex.ofReal_zero, zero_mul, zero_add,
    (round hx).lap_comp (mirror_nice hx) hf, hit_kel_aux hx hf]
  rw [add_comm (∑ _, _), mul_add, add_assoc]
  suffices ∀ a : Fin 3 → ℂ,
      (pole x : ℂ) * (∑ j, lap (fun y => mirror y j) x • a j) +
        2 * (∑ j, hit pole (fun y => mirror y j) x • a j) = 0 by
    rw [this, add_zero, Complex.real_smul, Complex.ofReal_pow]
    ring
  intro a
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e := congrArg Complex.ofReal (harmonic hx j)
  push_cast at e
  rw [Complex.real_smul, Complex.real_smul]
  linear_combination a j * e

lemma unkel (f) : (rad x : ℂ) * kel f x = f (mirror x) := by
  rw [kel, pole, Complex.ofReal_inv, mul_inv_cancel_left₀]
  exact_mod_cast (rad_pos hx).ne'

lemma hit_unkel (hf : nice f (mirror x)) :
    hit (fun y => (rad y : ℂ) * kel f y) (fun y => (rad y : ℂ) * kel f y) x =
      (pole x : ℂ)^4 * hit f f (mirror x) := by
  have e : (fun y => (rad y : ℂ) * kel f y) =ᶠ[𝓝 x] (fun y => f (mirror y)) :=
    (eventually_ne_nhds hx).mono fun _ hy => unkel hy f
  rw [← Complex.ofReal_pow, ← Complex.real_smul, ← (round hx).hit_comp (mirror_nice hx) hf hf]
  exact Finset.sum_congr rfl fun i _ => by rw [(D_germ e i).self_of_nhds]

end Inlay

abbrev Rows (E : Type) := Fin 3 → E

def fray (u : X → E) (x : X) : Rows (Rows E) :=
  fun i j => x i • D j u x

namespace Inlay

def quad (z : ℂ) (t : Rows (Rows ℂ)) :=
  z^2 + 2*z * (∑ i, t i i) + ∑ j, ∑ i, (t i j)^2

def den (x : X) (z : ℂ) := 1 - (rad x : ℂ)^2 * z * conj z

def force (x : X) (z : ℂ) (t : Rows (Rows ℂ)) :=
  -2 * conj z * quad z t / den x z

lemma square (x : X) : (rad x : ℂ)^2 = ∑ i, (x i : ℂ)^2 := by
  rw [← Complex.ofReal_pow, rad_sq, dotProduct]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, ← sq]

lemma den_eq (x z) : den x z = 1 - (rad x • z) * conj (rad x • z) := by
  simp [den,Complex.real_smul]; ring

lemma den_ne {x z} (h : ‖rad x • z‖ < 1) : den x z ≠ 0 := by
  rw [den_eq, sub_ne_zero]
  intro e
  have he := congrArg norm e
  rw [norm_one,norm_mul,Complex.norm_conj, ← sq] at he
  exact (pow_lt_one₀ (norm_nonneg _) h (by decide : (2:ℕ) ≠ 0)).ne' he

variable {x : X} {u : X → ℂ}

lemma fray_sq (j) :
    (∑ i, (fray u x i j)^2) = (rad x : ℂ)^2 * (D j u x)^2 := by
  rw [square, Finset.sum_mul]
  simp_rw [fray, Complex.real_smul, mul_pow]

lemma fray_diag (hx : x ≠ 0) (i) :
    fray u x i i = (rad x : ℂ) * D i rad x * D i u x := by
  rw [fray, Complex.real_smul, ← Complex.ofReal_mul, D_rad hx, dir, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (rad_pos hx).ne']

lemma hit_quad (hx : x ≠ 0) (hu : nice u x) :
    quad (u x) (fray u x) =
      hit (fun y => (rad y : ℂ) * u y) (fun y => (rad y : ℂ) * u y) x := by
  rw [quad, ← mul_one ((u x)^2), ← Complex.ofReal_one, ← hit_rad hx,
    hit, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_mul (nice_realCast (nice_rad hx)) hu, D_cast (nice_rad hx), fray_sq,
    fray_diag hx, Complex.ofReal_mul]
  ring

lemma equation (hx : x ≠ 0) {f} (h : Disk.Ernst f (mirror x)) :
    lap (kel f) x = force x (kel f x) (fray (kel f) x) := by
  have hd : den x (kel f x) ≠ 0 := den_ne (by rw [Complex.real_smul, unkel hx]; exact h.lt)
  rw [force, hit_quad hx (nice_kel hx h.smooth), hit_unkel hx h.smooth,
    lap_kel hx h.smooth, eq_div_iff hd, den_eq, Complex.real_smul, unkel hx,
    kel, map_mul, Complex.conj_ofReal]
  linear_combination (pole x : ℂ)^5 * h.eqn

lemma cd_quad : ContDiff ℝ ω (fun p : ℂ × Rows (Rows ℂ) => quad p.1 p.2) := by
  unfold quad
  fun_prop

lemma cd_den : ContDiff ℝ ω (fun p : X × ℂ => den p.1 p.2) := by
  simp only [den, square]
  change ContDiff ℝ ω (fun p : X × ℂ => 1 - (∑ i, (Complex.ofRealCLM (p.1 i))^2) *
    p.2 * Complex.conjCLE p.2)
  fun_prop

lemma cd_force {w : X × ℂ × Rows (Rows ℂ)} (h : den w.1 w.2.1 ≠ 0) :
    ContDiffAt ℝ ω (fun p => force p.1 p.2.1 p.2.2) w := by
  simp only [force, div_eq_mul_inv]
  exact ((contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp w
    contDiffAt_snd.fst)).mul (cd_quad.contDiffAt.comp w contDiffAt_snd)).mul
    ((cd_den.contDiffAt.comp w (contDiffAt_fst.prodMk contDiffAt_snd.fst)).inv h)

lemma den_zero (z) : den 0 z = 1 := by simp [den]

lemma quad_scale (s : ℝ) (z t) : quad (s • z) (s • t) = (s : ℂ)^2 * quad z t := by
  simp only [quad, Pi.smul_apply, Complex.real_smul, mul_pow, ← Finset.mul_sum]
  ring

lemma force_scale (s : ℝ) (x z t) :
    force x (s • z) (s • t) = s^3 • force (s • x) z t := by
  have e : den x (s • z) = den (s • x) z := by
    simp only [den, square, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, mul_pow, ← Finset.mul_sum, map_mul, Complex.conj_ofReal]
    ring
  rw [force, force, e, quad_scale]
  simp [Complex.real_smul]
  ring

end Inlay

/-! ### Returning to the metric packets -/

variable {c : Warp}

lemma Static.limited [FiniteDimensional ℝ E] {n : ℕ} {R : ℝ}
    {u : Hy (Run → V n → E)} (h : Static R c u) (hr : 0 ≤ R)
    (i) {x : Hy (V n)} (hx : Far R x) :
    ∃ a, u i x ≈ₛ a := by
  obtain ⟨S, a, ha, hb⟩ := hx.scope hr
  obtain ⟨b, hb⟩ := Blur.exists_of_bounded (((h _ _ ha).leg i).bound hb)
  exact ⟨b,hb.congr (S.ne.mono fun hs => by rw [inv_smul_smul₀ hs])⟩

open Post Inlay

def halfField (v : Dye) (x : X) := Disk.pair (F₃ v x) (χ₃ v x)
def disk (v : Dye) (x : X) := Disk.mob (halfField v x)
def raw (v : Dye) := kel (disk v)

namespace Prism

variable [EE.Theory] {v : Hy (Run → Dye)} {x : Hy X} (h : Prism c v)
include h

lemma blur_half (i) (hx : Far 2.9 x) :
    ∃ z : ℂ, 0 < z.re ∧ halfField (v i) x ≈ₛ z := by
  obtain ⟨a,ha,hf⟩ := h.rich i hx.post
  obtain ⟨b,hb⟩ := h.fade_χ₃.static.limited (by norm_num) i hx
  exact ⟨Disk.pair a b,ha,(hf.pair hb).map Disk.pairCL.continuous.continuousAt⟩

lemma fade_half : Fade 2.9 c (fun i => halfField (v i)) 1 := by
  intro S a ha
  refine (((h.fade_F₃ _ _ ha).pair (h.fade_χ₃ _ _ ha)).map Disk.pairCL
    Disk.pairCL.contDiff).congr fun i y _ => .of_forall ?_
  intro
  change Disk.pairCL (S.fee⁻¹ • ((_,_) - ((1,0):ℝ × ℝ))) = _
  rw [map_smul,map_sub,show Disk.pairCL (1,0) = 1 from by
    apply Complex.ext <;> simp [Disk.pairCL_apply,Disk.pair]]
  rfl

lemma fade_disk : Fade 2.9 c (fun i => disk (v i)) 0 := by
  intro S a ha
  obtain ⟨z,hz,b⟩ := h.blur_half 0 (ha.unscale .self)
  have cd : ContDiffAt ℝ ω (fun z : ℂ => (1+z)⁻¹) z :=
    (contDiffAt_const.add contDiffAt_id).inv (Disk.ne_of_right hz)
  refine (((h.fade_half _ _ ha).neg).mul ((h.fade_half.zoom ha).mapAt b cd)).congr ?_
  intro i y _
  refine .of_forall ?_
  intro
  beta_reduce
  rw [disk, Disk.mob, sub_zero, div_eq_mul_inv, ← smul_mul_assoc, ← smul_neg, neg_sub]

lemma blur_disk (i) (hx : Far 2.9 x) :
    ∃ z, ‖z‖ < 1 ∧ disk (v i) x ≈ₛ z :=
  let ⟨_,hz,b⟩ := h.blur_half i hx
  ⟨_,Disk.disk_of_right hz, b.map (Disk.mob_cd (Disk.ne_of_right hz)).continuousAt⟩

lemma ernst (i) (hx : Far 2.9 x) : Ev (Disk.Ernst (disk (v i)) x) :=
  (h.post_eq i hx).mono fun h => (Disk.half h).ernst

end Prism

/-! ### Punctured estimates

For estimates at the puncture we often parameterize radius scales as t⁵.
-/

def Hole (x : Hy X) : Prop := x ≈ₛ 0 ∧ Ev (x ≠ 0)

structure Seed where
  t : Hy ℝ
  pos : Ev (0 < t)
  tiny : t ≈ₛ 0

namespace Seed
variable (s : Seed)

def r : Hy ℝ := s.t ^ 5

lemma r_pos : Ev (0 < s.r) := s.pos.mono fun h => pow_pos h _

lemma pow_blur (n : ℕ) : s.t ^ n ≈ₛ (0 : ℝ)^n := s.tiny.tendsto.pow n

lemma fourth : s.t ^ 4 ≈ₛ 0 := by simpa using s.pow_blur 4
lemma fifth : s.r ≈ₛ 0 := by simpa [r] using s.pow_blur 5

def scope : Scope := ⟨s.r,0,s.r_pos,s.fifth⟩

lemma fee : Ev (s.scope.fee = s.t ^ 4) := by
  filter_upwards [s.pos] with i h
  change (s.t ^ 5) ^ (0.8:ℝ) = _
  rw [← Real.rpow_natCast_mul h.le, ← Real.rpow_natCast]
  norm_num

end Seed

lemma Blur.smul {s : Hy ℝ} {t} {x : Hy E} {a}
    (hs : s ≈ₛ t) (hx : x ≈ₛ a) : s • x ≈ₛ t • a :=
  hs.tendsto.smul hx.tendsto

omit [NormedSpace ℝ E] in
lemma Blur.ne {x : Hy E} {a} (hx : x ≈ₛ a) (ha : a ≠ 0) :
    Ev (x ≠ 0) :=
  hx.ev (eventually_ne_nhds ha)

lemma Seed.hole (s : Seed) {x : Hy X} {a} (hx : x ≈ₛ a) (ha : a ≠ 0) :
    Hole (s.r • x) := by
  refine ⟨by simpa using s.fifth.smul hx, ?_⟩
  filter_upwards [s.r_pos,hx.ne ha] with i h hx using smul_ne_zero h.ne' hx

def Ruffle (c : Warp) (n : ℕ) (u : Hy (Run → X → E)) : Prop :=
  ∀ (s : Seed) (a), a ≠ 0 → Weave False c (fun i y => s.t^n • u i (s.r • y)) a

abbrev Bundle (E : Type) := X × E × Rows (Rows E)

/-- Bootstrapping hypotheses at the puncture. -/
structure Patch (c : Warp) (u : Hy (Run → X → E)) (H : Bundle E → E) : Prop where
  size : Ruffle c 1 u
  rhs : Ruffle c 3 (fun i => lap (u i))
  cd (b : E) : ContDiffAt ℝ ω H (0,b,0)
  pde (i) {x : Hy X} : Hole x → Ev (lap (u i) x = H (x,u i x,fray (u i) x))

lemma fderiv_zoom (u : X → E) (s t : ℝ) (y) :
    fderiv ℝ (fun z => t • u (s • z)) y = (t*s) • fderiv ℝ u (s • y) := by
  change fderiv ℝ (t • fun z => u (s • z)) y = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]

lemma D_scale (u : X → E) (s t : ℝ) (i y) :
    D i (fun z => t • u (s • z)) y = (t*s) • D i u (s • y) := by
  rw [D_real,fderiv_zoom]; rfl

lemma fray_scale (u : X → E) (s t : ℝ) (y) :
    fray (fun z => t • u (s • z)) y = t • fray u (s • y) := by
  funext i j
  rw [Pi.smul_apply, Pi.smul_apply, fray, fray, D_scale, smul_smul, smul_smul, Pi.smul_apply,
    smul_eq_mul]
  congr 1; ring

lemma Weave.D_row [FiniteDimensional ℝ E] {Q : Prop} {a}
    {u : Hy (Run → X → E)} (hu : Weave Q c u a) (j : Fin 3) :
    Weave Q c (fun i => D j (u i)) a :=
  hu.fderiv.app (.const Blur.self.bounded)

lemma Weave.frays [FiniteDimensional ℝ E] {Q : Prop} {a}
    {u : Hy (Run → X → E)} (hu : Weave Q c u a) :
    Weave Q c (fun i => fray (u i)) a :=
  .pi fun i => .pi fun j => (Weave.id.apply i).smul (hu.D_row j)

lemma Ruffle.frays [FiniteDimensional ℝ E] {u : Hy (Run → X → E)} {n} (hu : Ruffle c n u) :
    Ruffle c n (fun i => fray (u i)) :=
  fun s _ ha => (hu s _ ha).frays.congr fun _ _ _ => .of_forall (fray_scale ..)

lemma Ruffle.first {u : Hy (Run → X → E)} (hu : Ruffle c 1 u) (s : Seed) {a} (ha : a ≠ 0) :
    Weave False c (fun i y => s.t • u i (s.r • y)) a := by
  simpa using hu s _ ha

def Sky (a : X) : Prop := 2.9 * rad a < 1

lemma Sky.zero : Sky 0 := by simp [Sky]

lemma Sky.mirror_far {a} (ha : Sky a) {x : Hy X} (hx : x ≈ₛ a) (hn : Ev (x ≠ 0)) :
    Far 2.9 (mirror x) := by
  obtain ⟨b,hb,hb'⟩ : ∃ b > (2.9 : ℝ), b * rad a < 1 := by
    refine Eventually.exists (f := 𝓝[>] 2.9) (eventually_and.mpr ⟨self_mem_nhdsWithin, ?_⟩)
    exact mem_nhdsWithin_of_mem_nhds ((continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds ha))
  refine ⟨b,hb,?_⟩
  filter_upwards [hn,(Blur.self.mul hx.rad).lt .self hb'] with i hn h
  rw [rad_mirror hn,pole,← one_div]
  exact (le_div_iff₀ (Inlay.rad_pos hn)).mpr h.le

namespace Prism

variable [EE.Theory] {v : Hy (Run → Dye)} (h : Prism c v)
include h

lemma raw_equation {a} (ha : Sky a) (i) {x : Hy X} (hx : x ≈ₛ a) (hn : Ev (x ≠ 0)) :
    Ev (lap (raw (v i)) x = force x (raw (v i) x) (fray (raw (v i)) x)) := by
  filter_upwards [hn,h.ernst i (ha.mirror_far hx hn)] with j hn he using equation hn he

lemma raw_blur {a} (ha : Sky a) (i) {x : Hy X} (hx : x ≈ₛ a) (hn : Ev (x ≠ 0)) :
    ∃ z, ‖z‖ < 1 ∧ rad x • raw (v i) x ≈ₛ z := by
  obtain ⟨z,hz,b⟩ := h.blur_disk i (ha.mirror_far hx hn)
  exact ⟨z,hz,b.congr (hn.mono fun hn => (unkel hn _).symm)⟩

lemma raw_weave {a} (ha : Sky a) (hn : a ≠ 0) :
    Weave False c (fun i => raw (v i)) a := by
  have H : 2.9 < rad (mirror a) := by
    rw [rad_mirror hn,pole,← one_div, lt_div_iff₀ (Inlay.rad_pos hn)]
    exact ha
  exact (Weave.analytic (pole_cd hn)).smul
    ((h.fade_disk.static.swell.standard H).comp (.analytic (mirror_cd hn)) .self)

lemma ruffle : Ruffle c 1 (fun i => raw (v i)) := by
  intro s a ha
  have hma : s.scope.zone 2.9 (mirror a) := by
    change 2.9 * (0:ℝ) < _
    rw [mul_zero, rad_mirror ha, pole]
    exact inv_pos.mpr (Inlay.rad_pos ha)
  refine ((Weave.analytic (pole_cd ha)).smul
    ((h.fade_disk _ _ hma).comp (.analytic (mirror_cd ha)) .self)).congr ?_
  intro i y _
  filter_upwards [s.fee,s.r_pos,s.pos] with j hfee hr ht
  rw [sub_zero, raw, kel, pole_smul hr.le, mirror_smul hr, pow_one, hfee,
    ← Complex.real_smul, smul_smul, smul_smul]
  congr 1
  rw [Seed.r]
  field_simp

lemma patch : Patch c (fun i => raw (v i)) (fun p => force p.1 p.2.1 p.2.2) where
  size := h.ruffle
  cd _ := cd_force (by rw [den_zero]; exact one_ne_zero)
  pde i _ hx := h.raw_equation .zero i hx.1 hx.2
  rhs s a ha := by
    have hw := (h.ruffle.first s ha).pair (h.ruffle.frays.first s ha)
    obtain ⟨b,hb⟩ := hw.exists_blur
    have ha' : s.t ^ 4 • a ≈ₛ 0 := by simpa using s.fourth.smul (Blur.self (a := a))
    refine ((((Weave.const s.fourth.bounded).smul Weave.id).pair hw).mapAt (ha'.pair hb)
      (cd_force (by rw [den_zero]; exact one_ne_zero))).congr ?_
    intro i y hy
    have hx := s.hole hy ha
    filter_upwards [h.raw_equation .zero i hx.1 hx.2] with j he
    rw [force_scale, smul_smul, ← pow_succ', he]
    rfl

end Prism

/-! ### Interpreting the estimates one stride at a time

The Lipschitz argument will apply equally well to legs and secants.
-/

inductive Stride
  | leg (i : Run)
  | gap (j : Hop)

/-- Each stride is a linear combination of the three legs. -/
def cut (c : Warp) (p : Stride) : Hy ((Run → E) →L[ℝ] E) :=
  match p with
  | .leg i => .proj i
  | .gap j => (c.ε j)⁻¹ • (.proj j.succ - .proj j.castSucc)

def stride (c : Warp) (p : Stride) (u : Hy (Run → X → E)) : Hy (X → E) :=
  fun x => cut c p (fun i => u i x)

namespace Cut
variable {Q : Prop} {a} {u : Hy (Run → X → E)}

lemma gap_val (c : Warp) (j) [UIdx] (v : Run → E) :
    c.ε j ≠ 0 → c.ε j • cut c (.gap j) v = v j.succ - v j.castSucc :=
  fun h => smul_inv_smul₀ h _

lemma weave_gap (h : ∀ p, ∀ x : Hy X, x ≈ₛ a → AllJetAt .base 1 (stride c p u) x)
    (j : Hop) {x : Hy X} (hx : x ≈ₛ a) :
    AllJetAt .base (c.ε j) (fun z => u j.succ z - u j.castSucc z) x := by
  refine (((h (.gap j) x hx).const_smul (Budget.Bound.rfl (x := c.ε j))).mono
    (.of_ev_eq (.of_forall (mul_one _)))).congr ?_
  exact (c.pos j).mono fun hp => .of_forall fun z => (gap_val _ _ (fun i => u i z) hp.ne').symm

lemma weave_iff : Weave Q c u a ↔ ∀ p, Silk Q (stride c p u) a :=
  ⟨fun h p => by
    cases p with
    | leg i => exact h.leg i
    | gap j => exact h.secant j,
  fun h => ⟨fun i => h (.leg i), weave_gap (fun p _ hx => (h p).jet hx)⟩⟩

lemma consts {v : Hy (Run → E)} (h : ∀ p, ‖cut c p v‖ ≲ 1) :
    Weave Q c (fun i (_ : X) => v i) a :=
  weave_iff.mpr fun p => Silk.const (h p)

lemma map (c : Warp) (p : Stride) [UIdx] (L : E →L[ℝ] F) (v : Run → E) :
    cut c p (fun i => L (v i)) = L (cut c p v) := by
  cases p with
  | leg => rfl
  | gap j =>
    change _ = L ((c.ε j)⁻¹ • (v j.succ - v j.castSucc))
    rw [map_smul,map_sub]; rfl

lemma lap_stride (c : Warp) (p : Stride) [UIdx] {x} (h : ∀ i, nice (u i) x) :
    lap (stride c p u) x = cut c p (fun i => lap (u i) x) := by
  have hh := lap_clm (cut c p) (nice_pi h)
  rw [lap_pi h] at hh
  exact hh

lemma D_stride (c : Warp) (p : Stride) [UIdx] {x} (h : ∀ i, nice (u i) x) (j) :
    D j (stride c p u) x = cut c p (fun i => D j (u i) x) := by
  have hh := D_clm (cut c p) (nice_pi h) j
  rw [D_pi h] at hh
  exact hh

end Cut

def bud (x : X) : ℝ := rad x ^ (0.2:ℝ)

lemma bud_cont : Continuous bud :=
  continuous_rad.rpow_const (fun _ => .inr (by norm_num))

lemma bud_zero : bud 0 = 0 := by unfold bud; norm_num

lemma bud_pow (x) : bud x ^ 5 = rad x := by
  rw [bud, show (0.2:ℝ) = (↑(5:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (rad_nonneg _) (by decide)

lemma bud_nonneg (x) : 0 ≤ bud x := Real.rpow_nonneg (rad_nonneg _) _

lemma bud_pos {x} (hx : x ≠ 0) : 0 < bud x := Real.rpow_pos_of_pos (rad_pos_iff.mpr hx) _

namespace Hole
variable {x : Hy X} (hx : Hole x)
include hx

lemma pos : Ev (0 < bud x) := hx.2.mono fun hn => bud_pos hn

lemma blur : bud x ≈ₛ 0 := bud_zero ▸ hx.1.map bud_cont.continuousAt

lemma tiny : bud x ≺ 1 := blur_zero.mp hx.blur

def seed : Seed := ⟨bud x, hx.pos, hx.blur⟩

lemma seed_r : Ev (hx.seed.r = rad x) := .of_forall (bud_pow _)

lemma aim : ∃ a : X, a ≠ 0 ∧ hx.seed.r⁻¹ • x ≈ₛ a := by
  have h : Ev (rad (hx.seed.r⁻¹ • x) = 1) := by
    filter_upwards [hx.seed_r,hx.2] with i e hn
    rw [e]; exact rad_dir hn
  obtain ⟨a,(ha : rad a = 1),b⟩ := Blur.compact (isCompact_rad_eq 1) h
  exact ⟨a,rad_pos_iff.mp (ha.symm ▸ one_pos),b⟩

lemma germ (p : Hy (X → Prop)) (h : ∀ y : Hy X, Hole y → Ev (p y)) :
    Ev (∀ᶠ z in 𝓝 x, p z) := by
  have hh := hx.1.thicken (fun z => z ≠ 0 → p z) fun y hy => ev_imp.mpr fun hn => h y ⟨hy,hn⟩
  filter_upwards [hh,hx.2] with _ hh hn
  filter_upwards [hh,eventually_ne_nhds hn] with z hz hn using hz hn

end Hole

def Worn (n : ℕ) (u : Hy (X → E)) : Prop :=
  ∀ (s : Seed) (a), a ≠ 0 → Silk False (fun y => s.t^n • u (s.r • y)) a

lemma Ruffle.worn {n} {u : Hy (Run → X → E)} (hu : Ruffle c n u) (p : Stride) :
    Worn n (stride c p u) :=
  fun s _ ha => (Cut.weave_iff.mp (hu s _ ha) p).congr fun y _ =>
    .of_forall (map_smul (cut c p) _ (fun i => u i (s.r • y)))

namespace Worn

variable {n : ℕ} {u : Hy (X → E)} {x : Hy X}

lemma congr {v : Hy (X → E)} (hu : Worn n u)
    (he : ∀ x : Hy X, Hole x → Ev (u x = v x)) :
    Worn n v :=
  fun s _ ha => (hu s _ ha).congr fun _ hx =>
    (he _ (s.hole hx ha)).mono fun e => by beta_reduce; rw [e]

lemma cd (hu : Worn n u) (hx : Hole x) :
    Ev (ContDiffAt ℝ ∞ u x) := by
  let s := hx.seed
  obtain ⟨a,ha,b⟩ := hx.aim
  filter_upwards [(hu s _ ha).cd b,s.r_pos,s.pos] with i h hr ht
  have hz := h.comp x (f := fun z : X => s.r⁻¹ • z)
    ((contDiffAt_const (c := s.r⁻¹)).smul contDiffAt_id)
  refine (((contDiffAt_const (c := (s.t^n)⁻¹)).smul hz).of_le sheen_ge).congr_of_eventuallyEq ?_
  refine .of_forall fun z => ?_
  change u z = (s.t^n)⁻¹ • s.t^n • u (s.r • s.r⁻¹ • z)
  rw [smul_inv_smul₀ hr.ne', inv_smul_smul₀ (pow_ne_zero _ ht.ne')]

lemma smooth (hu : Worn n u) (hx : Hole x) : Ev (nice u x) :=
  hx.germ _ fun _ => hu.cd

lemma size (hu : Worn n u) (hx : Hole x) : bud x ^ n * ‖u x‖ ≲ 1 := by
  let s := hx.seed
  obtain ⟨a,ha,b⟩ := hx.aim
  refine Bound.trans (.of_ev_eq ?_) ((hu s _ ha).bound b)
  filter_upwards [s.r_pos,s.pos] with i hr ht
  rw [smul_inv_smul₀ hr.ne', norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le _)]
  rfl

end Worn

lemma Ruffle.smooth {n} {u : Hy (Run → X → E)} (hu : Ruffle c n u) {x : Hy X} (hx : Hole x) :
    Ev (∀ i, nice (u i) x) :=
  ev_finite fun i => (hu.worn (.leg i)).smooth hx

lemma Patch.worn_lap {u : Hy (Run → X → E)} {H : Bundle E → E} (h : Patch c u H) (p) :
    Worn 3 (lap (stride c p u)) :=
  (h.rhs.worn p).congr fun _ hx =>
    (h.size.smooth hx).mono fun hn => (Cut.lap_stride _ _ hn).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
