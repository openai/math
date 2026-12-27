module
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Fourier.ZMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blush

/-!
# Eichler integral of the curve

Its cusp values, symmetries and Hecke identity. Also additive and multiplicative
twists and Manin-symbol formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Filter Modular Modular.Auto UpperHalfPlane
open scoped Topology Real ComplexConjugate MatrixGroups OnePoint

variable (E : EC ℚ)

/-- Primitive of the modular form (with 2πi included). -/
def spool : ℍ → ℂ := qsum 1 (fun n => E.an n / (n:ℂ))

/-- Manin symbol from infinity. -/
def bob (u : OnePoint ℚ) : ℂ := edge ∞ u E.form

private theorem spool_spec :
    IsPrimitive E.form E.spool ∧ QSeries 1 E.spool (fun n => E.an n / (n:ℂ)) := by
  obtain ⟨F,hF,h⟩ := E.qSeries_form.primitive_one E.cusp_form
  have : E.spool = F := funext fun z => (h z).tsum_eq
  exact this ▸ ⟨hF,h⟩

theorem primitive_spool : IsPrimitive E.form E.spool := E.spool_spec.1

theorem qSeries_spool :
    QSeries 1 E.spool (fun n => E.an n / (n:ℂ)) := E.spool_spec.2

theorem tendsto_spool : Tendsto E.spool atImInfty (𝓝 0) := by
  simpa using E.qSeries_spool.limit one_pos

theorem bob_infty : E.bob ∞ = 0 := by
  have h : Tendsto E.spool (cuspFilter ∞) (𝓝 0) := by simpa using E.tendsto_spool
  simpa [bob] using E.primitive_spool.edge_eq h h

theorem tendsto_bob (u : OnePoint ℚ) : Tendsto E.spool (cuspFilter u) (𝓝 (E.bob u)) := by
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  obtain ⟨c,hc⟩ := E.primitive_spool.limit (E.cusp_form.mono (gamma_le_gamma0 _)) u
  have h : Tendsto E.spool (cuspFilter ∞) (𝓝 0) := by simpa using E.tendsto_spool
  rwa [bob, E.primitive_spool.edge_eq h hc, sub_zero]

theorem spool_period (k : ℤ) (z w : ℍ) (hw : (w : ℂ) = z + k) :
    E.spool w = E.spool z := by
  have h := (E.qSeries_spool.period one_ne_zero).periodic.int_mul k (z : ℂ)
  simpa [← hw] using h

theorem bob_period (k : ℤ) (u : ℚ) : E.bob ((u + k : ℚ) : OnePoint ℚ) = E.bob u := by
  have t := tendsto_cuspFilter (GQ.upper k) u
  have e : GQ.upper k • (u : OnePoint ℚ) = ((u + k : ℚ) : OnePoint ℚ) := by
    simp [GQ.smul_coe]
  rw [e] at t
  exact tendsto_nhds_unique
    (((E.tendsto_bob _).comp t).congr fun z => E.spool_period k z _ (by simp [GQ.moeb]))
    (E.tendsto_bob _)

open CongruenceSubgroup

theorem spool_gamma {g : SL(2, ℤ)} (hg : g ∈ Gamma0 E.conductor) (z : ℍ) :
    E.spool (g • z) = E.spool z + E.bob (GQ.int g • ∞) := by
  have h := E.primitive_spool.comp (GQ.int g)
  rw [GQ.slash_int, E.cusp_form.invariant g hg] at h
  have e := h.sub_const_limit E.primitive_spool
    ((E.tendsto_bob _).comp (tendsto_cuspFilter (GQ.int g) ∞)) (E.tendsto_bob ∞) z
  rw [bob_infty, sub_zero, GQ.real_int] at e
  exact sub_eq_iff_eq_add'.mp e

theorem bob_gamma {g : SL(2, ℤ)} (hg : g ∈ Gamma0 E.conductor) (u : OnePoint ℚ) :
    E.bob (GQ.int g • u) = E.bob u + E.bob (GQ.int g • ∞) := by
  have h := (E.tendsto_bob _).comp (tendsto_cuspFilter (GQ.int g) u)
  rw [GQ.real_int] at h
  exact tendsto_nhds_unique (h.congr (E.spool_gamma hg))
    ((E.tendsto_bob u).add tendsto_const_nhds)

theorem spool_reflect (z w : ℍ) (hw : (w:ℂ) = -conj (z:ℂ)) :
    E.spool w = conj (E.spool z) := by
  refine (E.qSeries_spool w).unique
    (((E.qSeries_spool z).map conj Complex.continuous_conj).congr_fun fun n => ?_)
  simp [map_ofNat, Function.Periodic.qParam, hw, ←Complex.exp_conj]

local notation "I" => Complex.I

theorem bob_reflect (u : ℚ) :
    E.bob (-u:ℚ) = conj (E.bob u) := by
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    ((E.tendsto_bob _).comp (vertical_cusp u))
  refine tendsto_nhds_unique ((E.tendsto_bob _).comp (vertical_cusp (-u))) (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (E.spool_reflect _ _ (by
    dsimp only
    rw [ofComplex_apply_of_im_pos (by simpa), ofComplex_apply_of_im_pos (by simpa)]
    simp [add_comm])).symm

/-! ### Hecke identity -/

def shuttle (u v : ℕ) (j : ℚ) : GQ :=
  if h : 0 < u ∧ 0 < v then GQ.of v j 0 u (by
    rw [mul_zero, sub_zero]
    exact_mod_cast Nat.mul_pos h.2 h.1)
  else 1

variable {u v : ℕ}

theorem shuttle_mat (hu : 0 < u) (hv : 0 < v) (j) :
    (shuttle u v j).mat = !![(v:ℚ),j;0,u] := by
  simp [shuttle, hu, hv]

theorem shuttle_real (hu : 0 < u) (hv : 0 < v) (j) (z : ℍ) :
    (↑((shuttle u v j).real • z) : ℂ) = (v*z + j)/u := by
  simp [GQ.moeb, shuttle_mat hu hv]

theorem shuttle_cusp (hu : 0 < u) (hv : 0 < v) (j x : ℚ) :
    shuttle u v j • (x : OnePoint ℚ) = ((v*x+j)/u : ℚ) := by
  simp [GQ.smul_coe, shuttle_mat hu hv, GL2.cuspOf, hu.ne']

open Finset

theorem sum_zmod_range {n : ℕ} [NeZero n] {A} [AddCommMonoid A] (f : ℕ → A) :
    ∑ x : ZMod n, f x.val = ∑ j ∈ Finset.range n, f j := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ e => by simpa using congrArg (fun i : ℕ => (i : ZMod n)) e)
    (fun j hj => ⟨j, mem_univ _, ?_⟩) (fun _ _ => rfl)
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]

theorem qSeries_shuttle (hu : 0 < u) (hv : 0 < v) :
    QSeries 1 (fun z => ∑ j ∈ Finset.range u, E.spool ((shuttle u v j).real • z))
      (fun n => if v ∣ n then v * (E.an (u*(n/v)):ℂ) / n else 0) := by
  have : NeZero u := ⟨hu.ne'⟩
  have h := E.qSeries_spool.compress (R := ((shuttle u 1 0).real • ·)) (d:=u) one_ne_zero
    (fun z => by simp [shuttle_real hu one_pos])
  have h' := h.stretch hv (R := ((shuttle 1 v 0).real • ·)) (fun z => by
    simp [shuttle_real one_pos hv])
  convert h'.smul (u:ℂ) using 1
  · funext z
    simp [slice, Finset.sum_apply]
    rw [← sum_zmod_range, mul_inv_cancel_left₀ (by exact_mod_cast hu.ne')]
    refine sum_congr rfl fun j _ => congrArg E.spool (UpperHalfPlane.ext ?_)
    simp [shuttle_real hu hv, shuttle_real hu one_pos, shuttle_real one_pos hv]
    simp only [ZMod.cast_eq_val, Rat.cast_natCast, Complex.ofReal_natCast]
    ring
  · funext n
    simp
    split
    · rename_i he
      obtain ⟨k,rfl⟩ := he
      rw [Nat.mul_div_cancel_left _ hv, Nat.cast_mul]
      rw [mul_div_mul_left _ _ (by exact_mod_cast hv.ne'), ← mul_div_assoc,
        mul_div_mul_left _ _ (by exact_mod_cast hu.ne')]
    · rfl

theorem halves_pos {d : ℕ} {x} (h : x ∈ d.divisorsAntidiagonal) :
    0 < x.1 ∧ 0 < x.2 := by
  obtain ⟨rfl,h⟩ := Nat.mem_divisorsAntidiagonal.mp h
  simpa [Nat.pos_iff_ne_zero] using h

theorem spool_hecke (d : ℕ) (hd : 0 < d) (z : ℍ) :
    ∑ x ∈ d.divisorsAntidiagonal, (if x.2.Coprime E.conductor then
      ∑ j ∈ Finset.range x.1, E.spool ((shuttle x.1 x.2 j).real • z)
      else 0) = E.an d * E.spool z := by
  have sh (x) (hx : x ∈ d.divisorsAntidiagonal) : QSeries 1
      (fun z => if x.2.Coprime E.conductor then
        ∑ j ∈ Finset.range x.1, E.spool ((shuttle x.1 x.2 j).real • z) else 0)
      (fun n => if x.2 ∣ n then
        (if x.2.Coprime E.conductor then x.2 * (E.an (x.1*(n/x.2)):ℂ) / n else 0)
        else 0) := by
    by_cases h : x.2.Coprime E.conductor
    · simp only [_root_.ite_eq_left h]
      exact E.qSeries_shuttle (halves_pos hx).1 (halves_pos hx).2
    · simpa [h] using! (QSeries.zero (w:=1))
  have q := QSeries.sum sh z
  rw [Finset.sum_apply] at q
  have r := E.qSeries_spool.smul (E.an d)
  refine q.unique ((r z).congr_fun fun n => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [← mul_div_assoc, ←Int.cast_mul, an_hecke]
  have e : d.divisors.filter (· ∣ n) = (d.gcd n).divisors := by
    ext; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hd.ne']
  rw [Nat.sum_divisorsAntidiagonal' (fun i v => if v ∣ n then
    (if v.Coprime E.conductor then v * (E.an (i*(n/v)):ℂ) / n else 0) else 0),
    ←sum_filter, e, Int.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem bob_hecke (d : ℕ) (hd : 0 < d) (x : ℚ) :
    ∑ y ∈ d.divisorsAntidiagonal, (if y.2.Coprime E.conductor then
      ∑ j ∈ Finset.range y.1, E.bob ((y.2*x+j)/y.1 : ℚ) else 0) =
      E.an d * E.bob x := by
  refine tendsto_nhds_unique ?_ ((E.tendsto_bob x).const_mul (E.an d : ℂ))
  simp_rw [← E.spool_hecke d hd]
  refine tendsto_finsetSum _ fun y hy => ?_
  split
  · refine tendsto_finsetSum _ fun j _ => ?_
    rw [← shuttle_cusp (halves_pos hy).1 (halves_pos hy).2]
    exact (E.tendsto_bob _).comp (tendsto_cuspFilter _ _)
  · exact tendsto_const_nhds

/-! ### Twists -/

open scoped ModularForm

def tint (x : ℚ) := E.form ∣[(2:ℤ)] GQ.upper x

theorem cusp_tint (x : ℚ) : ∃ N, N ≠ 0 ∧ IsCuspForm (Gamma N) 2 (E.tint x) := by
  have hc : CongForm 2 E.form :=
    ⟨_, E.conductor_pos.ne', (E.cusp_form.mono (gamma_le_gamma0 _)).form⟩
  obtain ⟨N,hN,h⟩ := hc.slash (GQ.upper x)
  exact ⟨N,hN,h,E.cusp_form.vanishing.slashQ _⟩

theorem qSeries_tint (x : ℚ) :
    QSeries 1 (E.tint x) (fun n => Complex.exp (2*π*I*n*x) * E.an n) := by
  rw [tint, GQ.slash_upper]
  convert E.qSeries_form.shift x using 1
  funext n
  simp [Function.Periodic.qParam, ←Complex.exp_nat_mul]
  ring_nf

theorem edge_tint (x : ℚ) : edge ∞ (0:ℚ) (E.tint x) = E.bob x := by
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  rw [tint, (E.cusp_form.mono (gamma_le_gamma0 _)).edge_slash, bob]
  simp [GQ.smul_infty, GQ.smul_coe]

/-- Additive twist of the L-function (uncompleted). -/
def dye (x : ℚ) (s : ℂ) : ℂ :=
  (2*π:ℂ)^s / Complex.Gamma s * mellin (plumb (E.tint x)) s

private theorem diff_pref : Differentiable ℂ (fun s : ℂ => (2*π:ℂ)^s / Complex.Gamma s) := by
  simp only [div_eq_mul_inv]
  refine Differentiable.mul ?_ Complex.differentiable_one_div_Gamma
  exact differentiable_const _ |>.cpow differentiable_id (fun _ => by
    left; simp [Real.pi_pos])

theorem differentiable_dye (x : ℚ) : Differentiable ℂ (E.dye x) := by
  obtain ⟨N,hN,h⟩ := E.cusp_tint x
  have : NeZero N := ⟨hN⟩
  exact diff_pref.mul h.diff_mellin_plumb

theorem hasSum_dye (x : ℚ) {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun n : ℕ => Complex.exp (2*π*I*n*x) * E.an n / (n:ℂ)^s) (E.dye x s) := by
  refine (E.qSeries_tint x).hasSum_plumb (by simp) (by linarith) ?_
  refine (E.hasSum_an hs).summable.norm.of_norm_bounded fun n => le_of_eq ?_
  simp [Complex.norm_exp]

theorem dye_one (x : ℚ) : E.dye x 1 = E.bob x := by
  obtain ⟨N,hN,h⟩ := E.cusp_tint x
  have : NeZero N := ⟨hN⟩
  rw [dye, Complex.cpow_one, Complex.Gamma_one, div_one, h.plumb_center, edge_tint]

variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)

/-- Fourier coefficient. -/
def swipe (x : ZMod d) : ℂ := ZMod.dft χ x / d

def wash : ℍ → ℂ :=
  ∑ x : ZMod d, swipe χ x • E.tint (x.val/d)

theorem cusp_wash : ∃ N, N ≠ 0 ∧ IsCuspForm (Gamma N) 2 (E.wash χ) := by
  have hc : CongForm 2 (E.wash χ) := by
    refine (CongForm.submodule 2).sum_mem fun x _ => ?_
    obtain ⟨N,hN,h⟩ := E.cusp_tint (x.val/d)
    exact ⟨N,hN,(h.smul _).form⟩
  obtain ⟨N,hN,h⟩ := hc
  refine ⟨N,hN,h,Vanishing.sum fun x _ => ?_⟩
  obtain ⟨_,_,hx⟩ := E.cusp_tint (x.val/d)
  exact (hx.smul _).vanishing

theorem qSeries_wash : QSeries 1 (E.wash χ) (fun n => χ n * E.an n) := by
  convert! QSeries.sum (s:=univ)
    (fun (x : ZMod d) _ => (E.qSeries_tint (x.val/d)).smul (swipe χ x)) using 1
  funext n
  have h := congrFun (ZMod.dft.symm_apply_apply χ) n
  rw [←h, ZMod.invDFT_apply, smul_eq_mul, mul_sum, sum_mul, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  have e : ZMod.stdAddChar (x * (n : ZMod d)) = Complex.exp (2*π*I*n*(x.val/d)) := by
    have ee := ZMod.stdAddChar_coe (N:=d) ((x.val : ℤ)*n)
    push_cast at ee
    rw [ZMod.natCast_zmod_val] at ee
    rw [ee]; congr 1; ring
  rw [smul_eq_mul, e, Pi.smul_apply, smul_eq_mul, swipe]
  push_cast
  ring

/-- Uncompleted Dirichlet twist. -/
def hue (s : ℂ) : ℂ :=
  (2*π:ℂ)^s / Complex.Gamma s * mellin (plumb (E.wash χ)) s

theorem differentiable_hue : Differentiable ℂ (E.hue χ) := by
  obtain ⟨N,hN,h⟩ := E.cusp_wash χ
  have : NeZero N := ⟨hN⟩
  exact diff_pref.mul h.diff_mellin_plumb

theorem hasSum_hue {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun n : ℕ => χ n * E.an n / (n:ℂ)^s) (E.hue χ s) := by
  refine (E.qSeries_wash χ).hasSum_plumb (by simp) (by linarith) ?_
  refine (E.hasSum_an hs).summable.norm.of_norm_bounded fun n => ?_
  rw [mul_div_assoc, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem hue_one : E.hue χ 1 = edge ∞ (0:ℚ) (E.wash χ) := by
  obtain ⟨N,hN,h⟩ := E.cusp_wash χ
  have : NeZero N := ⟨hN⟩
  rw [hue, Complex.cpow_one, Complex.Gamma_one, div_one, h.plumb_center]

theorem hue_one_formula :
    E.hue χ 1 = ∑ x : ZMod d, swipe χ x * E.bob (x.val/d : ℚ) := by
  simp [hue_one, wash, edge_tint]

theorem tendsto_hue {F : ℍ → ℂ} (h : QSeries 1 F (fun n => χ n * E.an n / n)) :
    Tendsto F (cuspFilter (0:ℚ)) (𝓝 (E.hue χ 1)) := by
  obtain ⟨N,hN,hc⟩ := E.cusp_wash χ
  have : NeZero N := ⟨hN⟩
  obtain ⟨G,hG,qG⟩ := (E.qSeries_wash χ).primitive_one hc
  obtain rfl := h.ext qG
  obtain ⟨c,hc'⟩ := hG.limit hc (0:ℚ)
  have hz : Tendsto F (cuspFilter ∞) (𝓝 0) := by simpa using h.limit one_pos
  rwa [hue_one, hG.edge_eq hz hc', sub_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
