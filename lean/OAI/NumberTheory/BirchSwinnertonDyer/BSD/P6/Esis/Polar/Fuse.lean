module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Cleat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Skein
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Branches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Whorl

/-!
# Chart pairings

Compute scalar coefficients in the period integrands. In the high
case, compute the mixed contraction as the product of two spun series
via the tie identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Plate
open Complex (I)
open scoped Real

variable {t D : ℕ} {z : ℂ}

/-! ## Horizontal pressure -/


def nap (t : ℕ) := Blade.of (dz t) * quilt t

variable (t) (v : Cov ℂ)

def pen : Hull t :=
  Blade.of (v.comp (dz t))

lemma eval_sz :
    Blade.eval (folio t) (nap t * pen t v) = v I - I * v 1 := by
  have e : Blade.of (dz t) = Blade.pull (dz t) (Blade.of LinearMap.id) := by
    rw [Blade.pull_of]; rfl
  rw [nap,pen,← Blade.pull_of,e,eval_quilt_sandwich,
    Blade.eval_cons,Blade.cut_of_mul]
  simp [Blade.eval_cons,mul_comm]

lemma eval_bar :
    Blade.eval (folio t) (Blade.bar (nap t) * pen t v) = v I + I * v 1 := by
  have e : Blade.bar (pen t v) = pen t (Blade.barCov v) := by
    rw [pen,pen,Blade.bar_of]
    congr 1
  rw [← Blade.bar_bar (pen t v),← map_mul,Blade.eval_bar,e,eval_sz]
  simp [Blade.barCov_apply]

variable {t}
variable {X : Type} [TopologicalSpace X] {B : Scene X} {b : Book D t B}
  {K : Label D → ℂ → ℂ} {φ : B.Form} {p : Peaks K} {N : ℕ}

def Peaks.stylus (p : Peaks K) (N : ℕ) (M : Label D) (z : ℂ) : Cov ℂ :=
  (fderiv ℝ (p.firm N M) z).toLinearMap

lemma Peaks.Pass.pull (q : p.Pass N b φ) (M) {x : Plane t} (hx : 0 < x.1.im) :
    b.pull M φ x = pen t (p.stylus N M x.1) := by
  have s : (flat t).SmoothAt (Room ℂ) (p.firm N M ∘ Prod.fst) x :=
    Stage.smoothAt_room_iff.mpr ((near_high hx).mono fun y hy =>
      (p.firm_smooth N M hy).comp y contDiffAt_fst)
  rw [q.chart M x hx,s.df_apply, Stage.dv_room,
    (((p.firm_smooth N M hx).differentiableAt (by simp)).hasFDerivAt.comp x hasFDerivAt_fst).fderiv]
  rfl

/-! ## Integer spokes -/

def scale (z : ℂ) : ℂ := Real.sqrt z.im

lemma scale_sq (hz : 0 < z.im) : scale z ^ 2 = z.im := by
  simp [scale, ← Complex.ofReal_pow, Real.sq_sqrt hz.le]

lemma scale_ne (hz : 0 < z.im) : scale z ≠ 0 := by
  unfold scale
  exact_mod_cast (Real.sqrt_pos.mpr hz).ne'

private lemma spine (u : ℂ) (k l : ℕ) (hp : k+l > 0) :
    spoke ((k : ℤ)-l) ((k:ℂ)+l) u = (conj u ^ k * u ^ l)⁻¹ := by
  rcases eq_or_ne u 0 with rfl|h
  · rw [spoke_zero,map_zero, ← pow_add,zero_pow hp.ne',_root_.inv_zero]
  rw [spoke_eq _ _ h, zpow_sub₀ (bead_ne h), zpow_natCast,zpow_natCast,
    ← Nat.cast_add,Complex.cpow_neg,Complex.cpow_natCast,pow_add]
  conv_rhs => rw [← bead_norm u, map_mul,Complex.conj_ofReal,conj_bead]
  simp only [mul_pow,mul_inv,inv_pow,inv_inv,div_eq_mul_inv]
  ring

private lemma pbit (a : Row ℤ) (k l : ℕ) (hp : k+l > 0) :
    pin ((k : ℤ)-l) ((k:ℂ)+l) z a =
      scale z ^ (k+l) / (conj (vz a z)^k * vz a z ^ l) := by
  rw [pin,reed,spine _ _ _ hp,map_div₀,Complex.conj_ofReal,div_pow,div_pow,div_mul_div_comm,
    inv_div, ← pow_add]
  rfl

variable [NeZero D]

def lint (n : ℕ) (M : Label D) (c : Tile D → ℚ) :=
  glint M (polarize (n+1) c)

lemma lint_sum (n) (M : Label D) {c : Tile D → ℚ} (hc : c 0 = 0) :
    ∑ v, lint n M c v = 0 :=
  glint_sum_zero (polarize_zero _ hc) _


/-! ## High pairing -/

variable (t)

def scroll (c : Tile D → ℚ) (M : Label D) (z : ℂ) :=
  wrap (lint (t+1) M c) (t+2) z

variable {c d : Tile D → ℚ}

lemma ruche_wrap (hc : c 0 = 0) (M) (hz : 0 < z.im) :
    scale z ^ (t+2) * conj (ruche t c M z)
      = factor D t * scroll t c M z (t+2) := by
  have h := ((ruche_flurry t hc M hz).linear Complex.conjCLE.toLinearEquiv.toLinearMap).mul_left
    (scale z ^ (t+2))
  have g := (wrap_flurry ((t:ℤ)+2) (lint_sum (t+1) M hc)
    (s := t+2) (by simp; positivity) hz).mul_left (factor D t)
  refine (h.congr ?_).unique g
  intro a
  change _ * conj _ = _
  have e := pbit (z := z) a (t+2) 0 (by omega)
  simp at e
  rw [comet,map_div₀,map_pow,amp_real,e]
  change _ = _
  dsimp [amp, lint]
  ring

def bobbin (t : ℕ) : ℂ := (-2*I)^t / (t+1)

private lemma tie_bar (hz : 0 < z.im) (a) :
    conj (tie t z (vz a z)) = scale z ^ t * bobbin t * pin (-t) (t+2) z a := by
  have e := pbit (z := z) a 1 (t+1) (by omega)
  push_cast at e
  rw [show (1:ℤ)-(t+1)= -t by omega,show (1:ℂ)+(t+1)=t+2 by ring] at e
  rw [tie, bobbin, e]
  simp only [map_div₀,map_pow,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
    map_add,map_natCast,map_one,RCLike.conj_conj]
  rw [pow_succ,mul_div_assoc,mul_div_mul_left _ _ (by simp : 2*(-I) ≠ 0)]
  rw [← scale_sq hz]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma shine_wrap (hc : c 0 = 0) (M) (hz : 0 < z.im) :
    shine t c M z * Blade.bar (dzw t z) =
    (scale z ^ t * bobbin t * factor D t * scroll t c M z (-t)) • Blade.bar (nap t) := by
  have h := (shine_flurry t M hc hz).linear (LinearMap.mulRight ℝ (Blade.bar (dzw t z)))
  let g := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (Blade.bar (nap t))
  have k := ((wrap_flurry (-(t:ℤ)) (lint_sum (t+1) M hc)
    (s := t+2) (by simp; positivity) hz).mul_left (scale z ^ t * bobbin t * factor D t)).linear
    (g.restrictScalars ℝ)
  refine (h.congr ?_).unique k
  intro a
  change glow t c M z a * _ = (_ : ℂ) • Blade.bar (nap t)
  rw [glow, smul_mul_assoc, ← buoy_real, ← map_mul, buoy_cross,
    Blade.bar_smul, smul_smul, chord_cast, tie_bar _ hz]
  congr 1
  dsimp [amp,lint]; ring

def chalk (c d : Tile D → ℚ) (M : Label D) (z : ℂ) :=
  (bobbin t * factor D t ^ 2) * (z.im:ℂ)⁻¹ *
    scroll t c M z (t+2) * scroll t d M z (-t)

variable {t} {Ad : Submodule ℚ B.Form} {r s : Rime b Ad}

lemma Vault.mix (hr : Vault r c) (hs : Vault s d) (M) (x : Plane t) (hx : 0 < x.1.im) :
    b.pull M s.g x * Blade.bar (b.pull M r.α x) =
      chalk t c d M x.1 • Blade.bar (nap t) := by
  erw [hr.1.chart M x hx, hs.2 M x hx, Blade.bar_smul, mul_smul_comm, shine_wrap t hs.1.zero M hx,
    smul_smul]
  congr 1
  have hr := ruche_wrap t hr.1.zero M hx
  rw [(eq_div_iff (pow_ne_zero _ (scale_ne hx))).mpr ((mul_comm _ _).trans hr),
    chalk, ← scale_sq hx]
  field_simp [scale_ne hx]
  ring

def dapple (t : ℕ) (c d : Tile D → ℚ) (M) (z) (v : Cov ℂ) :=
  conj (chalk t d c M z) * (v I - I * v 1) +
  (-1)^(t+1) * chalk t c d M z * (v I + I * v 1)

lemma Vault.leaf (hr : Vault r c) (hs : Vault s d) (q : p.Pass N b φ)
    (M) (x : Plane t) (hx : 0 < x.1.im) :
    Blade.eval (folio t) (b.pull M (tilt r s * φ) x)
      = dapple t c d M x.1 (p.stylus N M x.1) := by
  have ea := congrArg Blade.bar (hs.mix hr M x hx)
  erw [map_mul,Blade.bar_bar,Blade.bar_smul,Blade.bar_bar,
    show Blade.bar (b.pull M r.g x) = b.pull M r.g x by
      rw [hr.2 M x hx]
      exact shine_bar t M hr.1.zero hx] at ea
  have dr := b.deg_iff.mp hr.1.clear.deg.bar M x hx
  rw [b.pull_bar,Stage.bar_apply] at dr
  rw [map_mul,Pi.mul_apply,q.pull M hx,tilt,map_add,map_smul,map_mul (b.pull M),
    map_mul (b.pull M),b.pull_bar,
    Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.mul_apply,Stage.bar_apply,
    commute_adj dr (b.deg_iff.mp s.degree M x hx),
    hr.mix hs M x hx, ea,smul_smul,add_mul,smul_mul_assoc,smul_mul_assoc,map_add,map_smul,map_smul,
    eval_bar,eval_sz]
  rfl

/-! ## Critical pairing -/

def sheaf (c : Tile D → ℚ) (M : Label D) (z : ℂ) :=
  wrap (mount M (polarize 1 c)) 1 z (-1)

lemma sheaf_eq (M : Label D) (hc : c 0 = 0) (hz : 0 < z.im) :
    ice 1 (mount M (polarize 1 c)) z = sheaf c M z / scale z := by
  have h : ∑ v, mount M (polarize 1 c) v = 0 := by
    rw [mount_sum,(leaf_polarize_one hc).sum,Rat.cast_zero]
  rw [eq_div_iff (scale_ne hz)]
  refine (((ice_flurry (by decide : 0 < 1) h hz).mul_right _).congr ?_).unique
    (wrap_flurry _ h (by simp) hz)
  intro a
  have e := pbit (z:=z) a 0 1 (by decide)
  simp at e
  rw [comet,pow_one,e]; ring

def bloom (c d : Tile D → ℚ) (w : Label D → ℂ) (M : Label D) (z : ℂ) (v : Cov ℂ) :=
  (w M / (2*π*I)) * (z.im:ℂ)⁻¹ * sheaf c M z * sheaf d M z *
    (2⁻¹ * ((v I - I*v 1) + (conj (v I) - I*conj (v 1))))

lemma Cold.leaf {b : Book D 0 B} {θ : B.Form} {w} (h : Cold b θ c d w)
    (hc : c 0 = 0) (hd : d 0 = 0) (q : p.Pass N b φ)
    (M) (x : Plane 0) (hx : 0 < x.1.im) :
    Blade.eval (folio 0) (b.pull M (θ * rePart B.toStage φ) x)
      = bloom c d w M x.1 (p.stylus N M x.1) := by
  have e (v) : Blade.bar (pen 0 v) = pen 0 (Blade.barCov v) := by
    rw [pen,pen,Blade.bar_of]
    congr 1
  erw [map_mul,rePart_def,map_smul,map_add,b.pull_bar,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,
    Stage.bar_apply,q.pull M hx,e,h M x hx,
    show Blade.of (dz 0) = nap 0 by simp [nap,quilt,mast],
    smul_mul_assoc,mul_smul_comm,mul_add,map_smul,map_smul,map_add,
    eval_sz,eval_sz,sheaf_eq M hc hx,sheaf_eq M hd hx,bloom, ← scale_sq hx]
  simp only [Blade.barCov_apply,smul_eq_mul, div_eq_mul_inv, ← inv_pow]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
