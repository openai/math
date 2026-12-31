module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Change of scalars in Einstein variations

Use `ScalarMap` (see `EE.Man`) for a ring map commuting with derivatives.
Then the weighted jet, equations, currents, divergence, Lie derivative,
etc., commute too. We also use this for transferring FG jet properties
such as `Quiet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cal WAction Filter
open scoped Matrix ComplexConjugate

theorem scalarMap_conj : ScalarMap ℝ (starRingEnd ℂ) where
  nice_map hf :=
    Eventually.mono hf.smoothNear fun _ hy => Complex.conjCLE.contDiff.comp_contDiffAt _ hy
  D_map {ι} _ _ {x f} hf i := by
    rw [D_real, show (fun y => (starRingEnd ℂ) (f y)) = _ from
      (rfl : _ = Complex.conjCLE ∘ f),
      fderiv_comp _ Complex.conjCLE.differentiableAt hf.smoothNear.differentiableAt,
      Complex.conjCLE.fderiv]
    rfl

variable {F E L : Type} [Field F] [Field E] [Field L]
  [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F]
  [Algebra F E] [Spots F E] [Laws F E]
  [Algebra F L] [Spots F L] [Laws F L]
  {φ : E →+* L}

namespace ScalarMap

variable (e : ScalarMap F φ)
include e

section Time
variable {t : F} {f : F → E}

section
omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F]
  [Algebra F E] [Laws F E] [Algebra F L] [Laws F L]

theorem niceAt_map (hf : niceAt f t) : niceAt (fun s => φ (f s)) t :=
  e.nice_map hf

theorem dot_map (hf : niceAt f t) : dot (fun s => φ (f s)) t = φ (dot f t) :=
  e.D_map hf ()

end

omit [Laws F F] in
theorem coeff_map (hf : niceAt f t) (n : ℕ) :
    coeff n (fun s => φ (f s)) t = φ (coeff n f t) := by
  induction n generalizing f with
  | zero => rw [coeff_zero, coeff_zero]
  | succ n ih =>
    have h : dot (fun s => φ (f s)) =ᶠ[hoodAt t] fun s => φ (dot f s) :=
      hf.eventually.mono fun _ hy => e.dot_map hy
    rw [coeff_succ, coeff_succ, coeff_congr (e.niceAt_map hf).diff h, ih hf.diff,
      map_div₀, map_add, map_natCast, map_one]

/-- The chain rule forces a map compatible with calculus to be linear
over the field of the coordinate variables. Test the derivative on
the path `t ↦ a t`. -/
theorem commutes (a : F) :
    φ (algebraMap F E a) = algebraMap F L a := by
  let ρ := algebraMap F E
  let f := fun s => φ (ρ s)
  have hρ {t} : niceAt (ρ : F → E) t := Cal.nice_map (nice_proj ())
  have hf {t} : niceAt f t := e.niceAt_map hρ
  have df (t) : dot f t = 1 := by
    have hd : dot ρ t = ρ (dot (fun s => s) t) := Cal.D_map (nice_proj ()) ()
    rw [e.dot_map hρ, hd, dot_id, map_one, map_one]
  have hc := dot_comp hf ((niceAt.const (t := 0) a).mul niceAt.id)
  have hm (s) : f (a*s) = f a * f s := by simp [f]
  rw [show (fun s => f (a*s)) = (fun s => f a * f s) from funext hm,
    dot_mul (niceAt.const _) hf, dot_mul (niceAt.const a) niceAt.id,
    df, df, dot_const, dot_const, dot_id] at hc
  simpa [Algebra.smul_def] using hc

end Time

theorem map_smul (a : F) (b : E) :
    φ (a • b) = a • φ b := by
  rw [Algebra.smul_def, map_mul, e.commutes, ← Algebra.smul_def]

section Ops

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {z : (ι → F) → F} {x : ι → F}

theorem dz_map (hz : nice z x) : dz L z x = φ ∘ dz E z x := by
  funext i
  simp only [dz, Function.comp_apply, Cal.D_map hz, e.commutes]

theorem ddz_map (hz : nice z x) : ddz L z x = (ddz E z x).map φ := by
  ext i j
  change D i (fun y => dz L z y j) x = φ (D i (fun y => dz E z y j) x)
  have h : (fun y => dz L z y j) =ᶠ[hood x] fun y => φ (dz E z y j) :=
    hz.eventually.mono fun _ hy => congrFun (e.dz_map hy) j
  rw [D_congr (nice_dz hz j) h, e.D_map (nice_dz hz j)]

variable [Algebra ℚ E] [Algebra ℚ L]
  (o : Kind) (μ : (ι → F) → E)
  {g h k l : Tensor ι F E}

theorem wjet_map (hz : nice z x) (hg : niceM g x) :
    wjet z (fun y => (g y).map φ) x = Raw.mapJet φ (wjet z g x) := by
  simp only [wjet, jet, Raw.mapJet_weight, e.commutes, e.dm_map hg, e.ddm_map hg,
    e.dz_map hz, e.ddz_map hz]
  rfl

variable (hz : nice z x) (hg : niceM g x)
include hz hg

theorem data_map :
    data z (fun y => φ (μ y)) (fun y => (g y).map φ) x = Raw.mapState φ (data z μ g x) := by
  rw [data, e.wjet_map hz hg, inv_map_field]; rfl

theorem T_map :
    WAction.T o z (fun y => φ (μ y)) (fun y => (g y).map φ) x =
      (WAction.T o z μ g x).map φ := by
  rw [T, T, Raw.map_T, e.data_map μ hz hg]

theorem dT_map (hh : niceM h x) :
    WAction.dT o z (fun y => φ (μ y)) (fun y => (g y).map φ)
      (fun y => (h y).map φ) x =
      (WAction.dT o z μ g h x).map φ := by
  rw [dT, dT, Raw.map_dT, e.data_map μ hz hg, e.wjet_map hz hh]

theorem d2T_map (hh : niceM h x) (hk : niceM k x) :
    WAction.d2T o z (fun y => φ (μ y)) (fun y => (g y).map φ)
      (fun y => (h y).map φ) (fun y => (k y).map φ) x =
      (WAction.d2T o z μ g h k x).map φ := by
  rw [d2T, d2T, Raw.map_d2T, e.data_map μ hz hg, e.wjet_map hz hh,
    e.wjet_map hz hk]

theorem d3T_map (hh : niceM h x) (hk : niceM k x) (hl : niceM l x) :
    WAction.d3T o z (fun y => φ (μ y)) (fun y => (g y).map φ)
      (fun y => (h y).map φ) (fun y => (k y).map φ)
      (fun y => (l y).map φ) x =
      (WAction.d3T o z μ g h k l x).map φ := by
  rw [d3T, d3T, Raw.map_d3T, e.data_map μ hz hg, e.wjet_map hz hh,
    e.wjet_map hz hk, e.wjet_map hz hl]

theorem J_map (hh : niceM h x) :
    J z (fun y => φ (μ y)) (fun y => (g y).map φ)
      (fun y => (h y).map φ) x =
      φ ∘ J z μ g h x := by
  rw [J, J, Raw.map_J, e.data_map μ hz hg, e.wjet_map hz hh]

theorem W_map (hh : niceM h x) (hk : niceM k x) :
    W z (fun y => φ (μ y)) (fun y => (g y).map φ)
      (fun y => (h y).map φ) (fun y => (k y).map φ) x =
      φ ∘ W z μ g h k x := by
  rw [W, W, Raw.map_W, e.data_map μ hz hg, e.wjet_map hz hh,
    e.wjet_map hz hk]

theorem divB_map (hh : niceM h x) :
    divB z (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      φ ∘ divB z g h x := by
  funext i
  simp only [divB, inv_map_field, e.dz_map hz, Pi.add_apply, Pi.smul_apply,
    e.divDen_map hg hh, Function.comp_apply, map_add, smul_eq_mul, e.map_smul, map_mul,
    RingHom.map_mulVec, pair, map_sum, Matrix.map_apply]

theorem divC_map (hh : niceM h x) :
    divC z (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      φ ∘ divC z g h x := by
  funext i
  simp only [divC, inv_map_field, e.dz_map hz, Pi.add_apply, Pi.smul_apply,
    e.divCov_map hg hh, Function.comp_apply, map_add, smul_eq_mul, e.map_smul, map_mul,
    pair, map_sum, Matrix.map_apply]

omit hz [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F]
  [Laws F F] [Algebra F E] [Laws F E] [Algebra F L] [Laws F L] [Algebra ℚ E] [Algebra ℚ L] in
theorem wLie_map {X : (ι → F) → ι → E} (hx : niceV X x) (a : (ι → F) → E) :
    wLie o (fun y i => φ (X y i)) (fun y => φ (a y)) (fun y => (g y).map φ) x =
      (wLie o X a g x).map φ := by
  ext i j
  cases o <;> simp [wLie, e.lieCov_map hx hg, e.lieDen_map hx hg, map_ofNat]

end Ops

/-! ## FG jet -/

open Collar FG

variable {k h : Disk F E} {t : F} {w : V3 F}

theorem base_map :
    (fun x => (base (F := F) E x).map φ) = base L := by
  funext x
  ext i j
  exact e.commutes _

theorem pack_map (k : Disk F E) (y t : F) (w : V3 F) :
    pack (fun x => (k x).map φ) y t w = (pack k y t w).map φ := by
  ext i j
  simp only [pack, Matrix.smul_apply, Matrix.map_apply, e.map_smul, Matrix.mul_apply,
    map_sum, map_mul, Matrix.transpose_apply, e.commutes]

theorem gamma_map (k : Disk F E) (y t : F) (w : V3 F) :
    gamma (fun x => (k x).map φ) y t w = (gamma k y t w).map φ := by
  rw [gamma, e.pack_map]
  rfl

theorem wall_map (k : Disk F E) (t : F) (w : V3 F) :
    wall (fun x => (k x).map φ) t w = (wall k t w).map φ :=
  e.gamma_map ..

theorem packCoef_map (hk : niceM k (put t w)) (n : ℕ) :
    packCoef n (fun x => (k x).map φ) t w = (packCoef n k t w).map φ := by
  simp only [packCoef, e.pack_map]
  exact Matrix.ext fun i j => e.coeff_map (nice_pack_zero hk i j) n

theorem coef_map (hk : niceM k (put t w)) (n : ℕ) :
    coef n (fun x => (k x).map φ) t w = (coef n k t w).map φ :=
  congrArg (fun m => m.submatrix Fin.succ Fin.succ) (e.packCoef_map hk n)

theorem quiet_map (hk : niceM k (put t w)) :
    Quiet (fun x => (k x).map φ) t w ↔ Quiet k t w := by
  constructor
  · intro h
    refine ⟨fun n hn => Matrix.ext fun i j => ?_, fun i => ?_⟩
    · have e0 := h.lower n hn
      rw [e.packCoef_map hk] at e0
      exact (map_eq_zero φ).mp (congrArg (fun m => m i j) e0)
    · have e0 := h.rad i
      rw [e.packCoef_map hk] at e0
      exact (map_eq_zero φ).mp e0
  · intro h
    refine ⟨fun n hn => ?_, fun i => ?_⟩
    · rw [e.packCoef_map hk, h.lower n hn]
      ext; simp
    · rw [e.packCoef_map hk, Matrix.map_apply, h.rad, map_zero]

theorem cubicTF_map (k : Disk F E) (hh : niceM h (put t w)) :
    CubicTF (fun x => (k x).map φ) (fun x => (h x).map φ) t w ↔ CubicTF k h t w := by
  have ep (A B : M3 E) : pair (A.map φ) (B.map φ) = φ (pair A B) := by
    simp [pair]
  rw [CubicTF, e.coef_map hh, e.wall_map, inv_map_field, ep, map_eq_zero]
  rfl

theorem radialVar_map (k : Disk F E) (x : V4 F) :
    RadialVar (fun y => (k y).map φ) x ↔ RadialVar k x := by
  let v := put 0 (tail x)
  have eq : algebraMap F L ∘ v = φ ∘ (algebraMap F E ∘ v) :=
    funext fun _ => (e.commutes _).symm
  dsimp [v] at eq
  simp only [RadialVar, funext_iff, Pi.zero_apply, eq, ← RingHom.map_mulVec, map_eq_zero]

theorem strip_map {f : V4 F → E} {x} (hf : nice f x) (n : ℕ) :
    strip n (fun y => φ (f y)) x = φ (strip n f x) := by
  unfold strip
  split
  · exact e.coeff_map (nice_ray (by rwa [put_tail])) n
  · exact (e.map_smul ..).symm

theorem stripM_map {x} (hk : niceM k x) (n : ℕ) :
    stripM n (fun y => (k y).map φ) x = (stripM n k x).map φ :=
  Matrix.ext fun i j => e.strip_map (hk i j) n

end ScalarMap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot
