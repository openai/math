module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolBasic

/-!
# Local symbol filtration for half-waves

Matrix symbols with linear derivatives (extended to nonsmooth input), and
a filtration combining size with *parity*, at a fixed phase-space point.
In normalized frequency variables, a symbol of depth `n` has size
`(q/p)^n` where `q` is the spatial roughness scale, with real leading
part at even depths, imaginary at odd.

This makes it possible to run the estimates at sharp and rough
scales simultaneously. Only the sharp application needs parity
(to detect a skew symmetry through the subsubprincipal order).

Also the positive-order terms of the left symbolic product in normalized
notation, and conversion of the primitive skew condition to the desired
bounds on symbols in actual variables.

Notation:
* `S I J` is time-dependent matrix symbols, rows `I`, columns `J`.
  `sMap` lifts linear operations (notably `cx`, `tr`, `real`, `imag`);
  `⨟` below lifts multiplication.
* `Dξ` normalized spatial frequency derivative; `δ` is spacetime,
  natural time, and `transportD` includes the small imaginary factor
  `ih`, so raises depth by one.
* `Spot` bundles the point, scales and budget. `Size` is the fundamental
  all-jets bound there, `Coin` an exact agreement on a germ. `Same` means
  difference in the depth filtration.
* `bias` the divergence correction (depth shift one), `balance` the sum
  with the leading term. `Harmonized`: difference from balanced scalar phase
  has depth one, and its symmetric part depth two.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Phase := ℝ × PS 3

abbrev CM (I J : Type) := Matrix I J ℂ

abbrev S (I J : Type) := Sym (CM I J)

/-! ## Elementary operations on symbols -/

def sMap (L : E →L[ℝ] F) : Sym E →ₗ[ℝ] Sym F where
  toFun f t z := L (f t z)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

theorem sMap_apply (L : E →L[ℝ] F) (f : Sym E) (t : ℝ) (z : PS 3) :
    sMap L f t z = L (f t z) := rfl

def smu {E : Type} [SMul ℝ E] (x : Sym ℝ) (f : Sym E) : Sym E :=
  fun t z => x t z • f t z

def mx (f : S I J) (g : S J K) : S I K :=
  fun t z => f t z * g t z

local infixl:70 " ⨟ " => mx

section
omit [Fintype I] [Fintype K]

theorem mx_add (f : S I J) (g h : S J K) : f ⨟ (g+h) = f ⨟ g + f ⨟ h :=
  funext fun _ => funext fun _ => Matrix.mul_add ..

theorem mx_sub (f : S I J) (g h : S J K) : f ⨟ (g-h) = f ⨟ g - f ⨟ h :=
  funext fun _ => funext fun _ => Matrix.mul_sub ..

theorem add_mx (f g : S I J) (h : S J K) : (f+g) ⨟ h = f ⨟ h + g ⨟ h :=
  funext fun _ => funext fun _ => Matrix.add_mul ..

theorem sub_mx (f g : S I J) (h : S J K) : (f-g) ⨟ h = f ⨟ h - g ⨟ h :=
  funext fun _ => funext fun _ => Matrix.sub_mul ..

end

/-! ## Differentiation -/

def ey (i : Ix) : Phase :=
  Fin.cases (1,0,0) (fun j => (0,Pi.single j 1,0)) i

def eξ (i : Fin 3) : Phase := (0,0,Pi.single i 1)

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def sd (v : Phase) : Sym E →ₗ[ℝ] Sym E where
  toFun f t z := hdiff v (Function.uncurry f) (t,z)
  map_add' _ _ := funext fun _ => funext fun _ => hdiff_add ..
  map_smul' _ _ := funext fun _ => funext fun _ => hdiff_smul ..

theorem sd_map (v : Phase) (L : E →L[ℝ] F) (f : Sym E) :
    sd v (sMap L f) = sMap L (sd v f) :=
  funext fun _ => funext fun _ => hdiff_map _ _ _ L.toLinearMap

def δ (c : Chart) (i : Ix) : Sym E →ₗ[ℝ] Sym E :=
  c.rate i • sd (ey i)

def Dξ (p : ℝ) (i : Fin 3) : Sym E →ₗ[ℝ] Sym E :=
  p • sd (eξ i)

theorem δ_apply (c : Chart) (i : Ix) (f : Sym E) :
    δ c i f = c.rate i • sd (ey i) f := rfl

theorem Dξ_apply (p : ℝ) (i : Fin 3) (f : Sym E) :
    Dξ p i f = p • sd (eξ i) f := rfl

theorem δ_map (c : Chart) (i : Ix) (L : E →L[ℝ] F) (f : Sym E) :
    δ c i (sMap L f) = sMap L (δ c i f) := by
  rw [δ_apply, δ_apply, sd_map, map_smul]

theorem Dξ_map (p : ℝ) (i : Fin 3) (L : E →L[ℝ] F) (f : Sym E) :
    Dξ p i (sMap L f) = sMap L (Dξ p i f) := by
  rw [Dξ_apply, Dξ_apply, sd_map, map_smul]

variable {f : Sym E} {t : ℝ} {z : PS 3}

theorem sd_eq (hd : DifferentiableAt ℝ (Function.uncurry f) (t,z)) (v : Phase) :
    sd v f t z = fderiv ℝ (Function.uncurry f) (t,z) v := hdiff_eq v hd

theorem ey_split (i : Ix) :
    ey i = ((Pi.single i 1 : T) 0, sp (Pi.single i 1), 0) := by
  induction i using Fin.cases <;> ext <;> simp [ey, sp, Pi.single_apply]

theorem sd_yd (hd : DifferentiableAt ℝ (Function.uncurry f) (t,z)) (i : Ix) :
    sd (ey i) f t z = yd i f t z := by
  have hs := (txCLE 3).symm.hasFDerivAt (x := tx t z.1)
  have h := hs.fst.prodMk (hs.snd.prodMk (hasFDerivAt_const z.2 _))
  have hd' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t,z))
      (((tx t z.1) 0), sp (tx t z.1), z.2) := by
    simpa only [tx_zero, sp_tx] using hd.hasFDerivAt
  rw [sd_eq hd, ey_split]
  exact (DFunLike.congr_fun ((hd'.comp (f := fun y : T => (y 0, sp y, z.2)) _ h).fderiv)
    (Pi.single i 1)).symm

theorem sd_slice (hd : DifferentiableAt ℝ (Function.uncurry f) (t,z)) (v : PS 3) :
    sd (0,v) f t z = fderiv ℝ (f t) z v := by
  rw [sd_eq hd]
  exact (DFunLike.congr_fun (hd.hasFDerivAt.comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id _))).fderiv v).symm

theorem δ_px (c : Chart) (hd : DifferentiableAt ℝ (Function.uncurry f) (t,z)) (i : Fin 3) :
    δ c i.succ f t z = px i (f t) z := by
  rw [δ_apply, Chart.rate, ite_eq_right (Fin.succ_ne_zero _), one_smul, ey]
  exact sd_slice hd _

theorem Dξ_pξ (p : ℝ) (hd : DifferentiableAt ℝ (Function.uncurry f) (t,z)) (i : Fin 3) :
    Dξ p i f t z = p • pξ i (f t) z :=
  congrArg (p • ·) (sd_slice hd _)

end

/-! ## Local size -/

structure Spot where
  b : Budget
  z : Hy Phase
  c : Hy Chart
  p : Hy ℝ
  q : Hy ℝ
  r : Hy ℝ
  qlo : 1 ≲[b] q
  sep : q ≲[b] p
  nD : Ev (c.D ≠ 0)
  time : r ≐[b] c.D * q

abbrev Spot.μ (s : Spot) : Hy ℝ := s.q / s.p

def Size (s : Spot) (A : Hy ℝ) (f : Hy (Sym E)) : Prop :=
  TGoodAt s.b s.r s.p s.q A f s.z.1 s.z.2.1 s.z.2.2

/-- On the germ. -/
abbrev Here (s : Spot) (P : Hy (ℝ → PS 3 → Prop)) : Prop :=
  Ev (∀ᶠ w in 𝓝 s.z, P w.1 w.2)

abbrev Coin (s : Spot) {E : Type} (f g : Hy (Sym E)) : Prop :=
  Here s fun t z => f t z = g t z

namespace Spot

variable (s : Spot)

theorem nq : Ev (s.q ≠ 0) := by fgrow [s.qlo]

theorem np : Ev (s.p ≠ 0) := by fgrow [s.sep, s.nq]

theorem nr : Ev (s.r ≠ 0) := by fgrow [s.time, s.nD, s.nq]

theorem small : s.μ ≲[s.b] 1 := by unfold μ; fgrow [s.sep]

end Spot

variable {s : Spot} {A B : Hy ℝ}

namespace Here

variable {P Q : Hy (ℝ → PS 3 → Prop)}

theorem of_ev (h : Ev (∀ t z, P t z)) : Here s P :=
  h.mono fun h => .of_forall fun _ => h ..

theorem of_all (h : ∀ [UIdx] t z, P t z) : Here s P :=
  of_ev (.of_forall h)

theorem imp (h : Here s P) (h' : ∀ [UIdx] t z, P t z → Q t z) : Here s Q :=
  h.mono fun h => h.mono fun _ => h' _ _

theorem both (h : Here s P) (g : Here s Q) : Here s (fun t z => P t z ∧ Q t z) :=
  (h.and g).mono fun ⟨p, q⟩ => p.and q

theorem lift {P : Hy Prop} (h : Ev P) : Here s (fun _ _ => P) :=
  h.mono fun h => .of_forall fun _ => h

theorem all {ι : Type} [Finite ι] {P : Hy (ℝ → PS 3 → ι → Prop)}
    (h : ∀ i, Here s (fun t z => P t z i)) : Here s (fun t z => ∀ i, P t z i) := by
  simp only [Here, Ev, eventually_all]
  exact h

theorem again (h : Here s P) :
    Here s (fun t z => ∀ᶠ w in 𝓝 (t,z), P w.1 w.2) :=
  h.mono fun h => eventually_eventually_nhds.mpr h

end Here

namespace Coin

section
variable {R : Type} {f g k : Hy (Sym R)}

theorem here (h : Coin s f g) : Here s (fun t z => f t z = g t z) := h

theorem rfl : Coin s f f := Here.of_all (fun _ _ => Eq.refl _)

theorem symm (h : Coin s f g) : Coin s g f := h.here.imp fun _ _ => Eq.symm

theorem trans (h : Coin s f g) (h' : Coin s g k) : Coin s f k :=
  (h.here.both h'.here).imp fun _ _ ⟨a,b⟩ => a.trans b

theorem of_ev (h : Ev (f = g)) : Coin s f g :=
  Here.of_ev (h.mono fun h t z => congrFun (congrFun h t) z)

end

variable [FiniteDimensional ℝ E] {f g : Hy (Sym E)}

protected theorem sd (h : Coin s f g) (v : Hy Phase) : Coin s (sd v f) (sd v g) :=
  h.here.again.imp fun _ _ e => hdiff_congr _ e

protected theorem δ (h : Coin s f g) (i : Ix) : Coin s (δ s.c i f) (δ s.c i g) :=
  (h.sd (ey i)).here.imp fun _ _ => congrArg (s.c.rate i • ·)

protected theorem Dξ (h : Coin s f g) (i : Fin 3) : Coin s (Dξ s.p i f) (Dξ s.p i g) :=
  (h.sd (eξ i)).here.imp fun _ _ => congrArg (s.p • ·)

end Coin

namespace Size

variable {f g : Hy (Sym E)}

theorem good (h : Size s A f) :
    TGoodAt s.b s.r s.p s.q A f s.z.1 s.z.2.1 s.z.2.2 := h

theorem mono (h : Size s A f) (h' : A ≲[s.b] B) : Size s B f :=
  h.good.mono h'

theorem congr (h : Size s A f) (he : Coin s g f) : Size s A g :=
  h.good.congr he

theorem eq (h : Size s A f) (he : ∀ [UIdx], g = f) : Size s A g :=
  h.congr (.of_ev (.of_forall he))

theorem zero : Size s A (0 : Hy (Sym E)) := TGoodAt.zero

theorem const {v : Hy E} (h : ‖v‖ ≲[s.b] A) : Size s A (fun _ _ => v) :=
  TGoodAt.const h

theorem std (v : E) : Size s 1 (fun _ _ => v) := const (.const _)

theorem add (h : Size s A f) (g' : Size s A g) : Size s A (f + g) :=
  h.good.add g'.good

theorem neg (h : Size s A f) : Size s A (-f) :=
  h.good.neg

theorem sub (h : Size s A f) (g' : Size s A g) : Size s A (f - g) :=
  h.good.sub g'.good

theorem sum {ι : Type} {l : Finset ι} {f : Hy (ι → Sym E)}
    (h : ∀ i ∈ l, Size s A (f i)) :
    Size s A (∑ i ∈ l, f i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp; exact zero
  | @insert a l ha ih =>
    simp [ha] at *
    exact h.1.add (ih h.2)

theorem map (L : E →L[ℝ] F) (h : Size s A f) : Size s A (sMap L f) :=
  h.good.map L

theorem bil (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (Sym F)}
    (h : Size s A f) (k : Size s B g) :
    Size s (A*B) (fun t z => L (f t z) (g t z)) :=
  h.good.bilinear L k.good

theorem mul {f : Hy (S I J)} {g : Hy (S J K)} (h : Size s A f) (k : Size s B g) :
    Size s (A*B) (f ⨟ g) :=
  h.good.mat_mul k.good

protected theorem smu {x : Hy (Sym ℝ)} (k : Size s A x) (h : Size s B f) :
    Size s (A*B) (smu x f) :=
  k.good.smul h.good

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul {v : Hy R} (h : Size s A f) (hv : ‖v‖ ≲[s.b] B) :
    Size s (A*B) (v • f) :=
  (h.good.const_smul hv).mono (by fgrow [])

theorem scale (v : R) (h : Size s A f) : Size s A (v • f) :=
  h.good.const_smul_std v

end

theorem diff (h : Size s A f) :
    Here s (fun t z => DifferentiableAt ℝ (Function.uncurry f) (t,z)) :=
  h.good.diff_nhds s.nr s.np s.nq

variable [FiniteDimensional ℝ E]

protected theorem sd {v : Hy Phase} (h : Size s A f)
    (hv : ‖dil s.r⁻¹ s.p⁻¹ s.q⁻¹ v‖ ≲[s.b] B) :
    Size s (A*B) (sd v f) :=
  (h.good.directional s.nr s.np s.nq hv).congr (h.diff.imp fun _ _ hd => sd_eq hd _)

theorem ey_cost (h : Size s A f) (hr : s.r ≲[s.b] B) (hq : s.q ≲[s.b] B) (i : Ix) :
    Size s (A*B) (sd (ey i) f) := by
  refine h.sd ?_
  induction i using Fin.cases
  · simp [ey, dil_apply, Prod.norm_def]
    fgrow [hr]
  · simp [ey, dil_apply, Prod.norm_def, norm_smul]
    fgrow [hq]

protected theorem δ (h : Size s A f) (i : Ix) :
    Size s (A*s.q) (δ s.c i f) := by
  induction i using Fin.cases
  · simp only [δ_apply, Chart.rate, ite_eq_left]
    refine ((h.sd (B := s.r) (v := ey 0) ?_).smul
      (B := s.c.D⁻¹) (by fgrow [])).mono (by fgrow [s.time])
    simp [ey, dil_apply, Prod.norm_def]
    fgrow []
  · simp only [δ_apply, Chart.rate, ite_eq_right (Fin.succ_ne_zero _), one_smul]
    refine h.sd ?_
    simp [ey, dil_apply, Prod.norm_def, norm_smul]
    fgrow []

protected theorem Dξ (h : Size s A f) (i : Fin 3) :
    Size s A (Dξ s.p i f) := by
  refine ((h.sd (B := s.p⁻¹) (v := eξ i) ?_).smul
    (B := s.p) (v := s.p) (by fgrow [])).mono (by fgrow [])
  simp [eξ, dil_apply, Prod.norm_def, norm_smul]
  fgrow []

end Size

theorem ih_bar (p : ℝ) : starRingEnd ℂ (ih p) = -ih p := by simp [ih]

theorem ih_size {b : Budget} {p : Hy ℝ} : ‖ih p‖ ≲[b] p⁻¹ := by
  simp only [ih, norm_smul, norm_neg, Complex.norm_I, mul_one]
  fgrow []

def transportD (c : Chart) (p : ℝ) (i : Ix) : S I J →ₗ[ℝ] S I J :=
  ih p • δ c i

theorem transportD_apply (c : Chart) (p : ℝ) (i : Ix) (f : S I J) :
    transportD c p i f = ih p • δ c i f := rfl

theorem Size.td {f : Hy (S I J)} (h : Size s A f) (i : Ix) :
    Size s (A*s.μ) (transportD s.c s.p i f) :=
  ((h.δ i).smul (ih_size (p := s.p))).mono (by unfold Spot.μ; fgrow [])

theorem Coin.td {f g : Hy (S I J)} (h : Coin s f g) (i : Ix) :
    Coin s (transportD s.c s.p i f) (transportD s.c s.p i g) :=
  (h.δ i).here.imp fun _ _ => congrArg (ih s.p • ·)

/-! ## Depth -/

def flipN (n : ℕ) : S I J →ₗ[ℝ] S I J :=
  ((-1 : ℝ) ^ n) • sMap bar

theorem flipN_apply (n : ℕ) (f : S I J) :
    flipN n f = ((-1 : ℝ) ^ n) • sMap bar f := rfl

structure Depth (s : Spot) (n : ℕ) (f : Hy (S I J)) : Prop where
  size : Size s (s.μ ^ n) f
  parity : Size s (s.μ ^ (n+1)) (f - flipN n f)

def Same (s : Spot) (n : ℕ) (f g : Hy (S I J)) : Prop :=
  Depth s n (f-g)

section
variable (m n : ℕ) (f : S I J)

theorem flipN_succ : flipN (n+1) f = -flipN n f := by
  rw [flipN_apply, flipN_apply, pow_succ, mul_neg_one, neg_smul]

theorem flipN_mx (g : S J K) :
    flipN (m+n) (f ⨟ g) = flipN m f ⨟ flipN n g := by
  funext t z
  simp only [flipN_apply, mx, Pi.smul_apply, sMap_apply]
  rw [bar_mul, pow_add, mul_smul, Matrix.smul_mul, Matrix.mul_smul]

theorem flipN_ih (p : ℝ) :
    flipN (n+1) (ih p • f) = ih p • flipN n f := by
  funext t z
  rw [flipN_succ]
  simp only [flipN_apply, Pi.neg_apply, Pi.smul_apply, sMap_apply]
  rw [bar_smul, ih_bar, neg_smul, smul_neg, neg_neg, smul_comm]

theorem flipN_td (c : Chart) (p : ℝ) (i : Ix) :
    flipN (n+1) (transportD c p i f) = transportD c p i (flipN n f) := by
  rw [transportD_apply, flipN_ih, transportD_apply, flipN_apply, flipN_apply, map_smul, δ_map]

theorem flipN_Dξ (p : ℝ) (i : Fin 3) :
    flipN n (Dξ p i f) = Dξ p i (flipN n f) := by
  rw [flipN_apply, flipN_apply, map_smul, Dξ_map]

theorem flipN_tr : flipN n (sMap tr f) = sMap tr (flipN n f) := rfl

theorem flipN_smu (x : Sym ℝ) :
    flipN n (smu x f) = smu x (flipN n f) := by
  funext t z
  simp only [flipN_apply, smu, Pi.smul_apply, sMap_apply, map_smul]
  rw [smul_comm]

end

section

variable {m n : ℕ} {f g k : Hy (S I J)}

theorem Size.flip (h : Size s A f) (n : ℕ) :
    Size s A (flipN n f) := (h.map bar).scale ((-1 : ℝ)^n)

theorem Coin.flip (h : Coin s f g) (n : ℕ) :
    Coin s (flipN n f) (flipN n g) :=
  h.here.imp fun _ _ => congrArg (fun z => ((-1 : ℝ) ^ n) • bar z)

namespace Depth

theorem congr (h : Depth s n f) (he : Coin s g f) : Depth s n g :=
  ⟨h.size.congr he, h.parity.congr
    ((he.here.both (he.flip n).here).imp fun _ _ ⟨a,b⟩ => congrArg₂ (· - ·) a b)⟩

theorem eq (h : Depth s n f) (he : ∀ [UIdx], g = f) : Depth s n g :=
  h.congr (.of_ev (.of_forall he))

theorem of_small (h : Size s (s.μ ^ (n+1)) f) : Depth s n f :=
  ⟨h.mono (by simp only [pow_succ]; fgrow [s.small]), h.sub (h.flip n)⟩

theorem mono (h : Depth s n f) (le : m ≤ n) : Depth s m f := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (of_small h.size)

theorem top (h : Depth s n f) : Size s 1 f := by
  simpa only [pow_zero] using (h.mono (Nat.zero_le _)).size

theorem zero : Depth s n (0 : Hy (S I J)) := of_small .zero

theorem add (h : Depth s n f) (h' : Depth s n g) : Depth s n (f+g) :=
  ⟨h.size.add h'.size, (h.parity.add h'.parity).eq (by intro; rw [map_add]; abel)⟩

theorem neg (h : Depth s n f) : Depth s n (-f) :=
  ⟨h.size.neg, h.parity.neg.eq (by intro; rw [map_neg]; abel)⟩

theorem sub (h : Depth s n f) (h' : Depth s n g) : Depth s n (f-g) :=
  (h.add h'.neg).eq (by intro; rw [sub_eq_add_neg])

theorem sum {ι : Type} {l : Finset ι} {f : Hy (ι → S I J)}
    (h : ∀ i ∈ l, Depth s n (f i)) :
    Depth s n (∑ i ∈ l, f i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp; exact zero
  | @insert a l ha ih =>
    simp [ha] at *
    exact h.1.add (ih h.2)

theorem mul {g : Hy (S J K)} (h : Depth s m f) (h' : Depth s n g) :
    Depth s (m+n) (f ⨟ g) := by
  refine ⟨by simpa only [pow_add] using h.size.mul h'.size, ?_⟩
  refine (Size.add ((h.parity.mul h'.size).mono ?_)
    (((h.size.flip m).mul h'.parity).mono ?_)).eq ?_
  · simp only [pow_add]; fgrow []
  · simp only [pow_add]; fgrow []
  · intro
    rw [flipN_mx, sub_mx, mx_sub]
    abel

theorem mulR {g : Hy (S J K)} (h : Depth s m f) (h' : Depth s 0 g) :
    Depth s m (f ⨟ g) := h.mul h'

theorem mulL {g : Hy (S J K)} (h : Depth s 0 f) (h' : Depth s n g) :
    Depth s n (f ⨟ g) := by simpa only [zero_add] using h.mul h'

theorem scale (a : ℝ) (h : Depth s n f) : Depth s n (a • f) :=
  ⟨h.size.scale a, (h.parity.scale a).eq (by intro; rw [map_smul, smul_sub])⟩

protected theorem smu {x : Hy (Sym ℝ)} (h : Depth s n f) (hx : Size s 1 x) :
    Depth s n (smu x f) :=
  ⟨(hx.smu h.size).mono (by fgrow []),
    ((hx.smu h.parity).mono (by fgrow [])).eq (by
      intro
      rw [flipN_smu]
      exact funext fun _ => funext fun _ => (smul_sub ..).symm)⟩

protected theorem tr (h : Depth s n f) : Depth s n (sMap tr f) :=
  ⟨h.size.map tr, (h.parity.map tr).eq (by intro; rw [flipN_tr, map_sub])⟩

protected theorem Dξ (h : Depth s n f) (i : Fin 3) : Depth s n (Dξ s.p i f) :=
  ⟨h.size.Dξ i, (h.parity.Dξ i).eq (by intro; rw [flipN_Dξ, map_sub])⟩

theorem td (h : Depth s n f) (i : Ix) :
    Depth s (n+1) (transportD s.c s.p i f) :=
  ⟨by simpa only [pow_succ] using h.size.td i,
    ((h.parity.td i).mono (by simp only [pow_succ]; exact .rfl)).eq
      (by intro; rw [flipN_td, map_sub])⟩

protected theorem ih (h : Depth s n f) : Depth s (n+1) (ih s.p • f) := by
  have hm : ‖ih s.p‖ ≲[s.b] s.μ :=
    ih_size.trans (by unfold Spot.μ; fgrow [s.qlo])
  exact ⟨by simpa only [pow_succ] using h.size.smul hm,
    ((h.parity.smul hm).mono (by simp only [pow_succ]; exact .rfl)).eq
      (by intro; rw [flipN_ih, smul_sub])⟩

theorem of_flip (h : Size s (s.μ^n) f) (he : ∀ [UIdx], flipN n f = f) :
    Depth s n f :=
  ⟨h, Size.zero.eq (by intro; rw [he, sub_self])⟩

variable {a : Hy (Sym (Matrix I J ℝ))}

theorem cx0 (h : Size s 1 a) : Depth s 0 (sMap cx a) := by
  refine of_flip (by simpa only [pow_zero] using h.map cx) ?_
  intro
  rw [flipN_apply, pow_zero, one_smul]
  exact funext fun _ => funext fun _ => bar_cx _

theorem one [DecidableEq I] : Depth s 0 (1 : Hy (S I I)) :=
  (cx0 (.std (1 : Matrix I I ℝ))).eq
    (fun [_] => funext fun _ => funext fun _ => cx_one.symm)

theorem cx2 (h : Size s (s.μ^2) a) : Depth s 2 (sMap cx a) := by
  refine of_flip (h.map cx) ?_
  intro
  rw [flipN_apply, neg_one_sq, one_smul]
  exact funext fun _ => funext fun _ => bar_cx _

theorem lower (h : Size s s.q a) : Depth s 1 (ih s.p • sMap cx a) := by
  have h1 := h.map cx
  have h2 := h1.smul (v := Wave.ih s.p) ih_size
  refine of_flip (h2.mono ?_) ?_
  · unfold Spot.μ; fgrow []
  · intro
    rw [flipN_ih, flipN_apply, pow_zero, one_smul]
    exact congrArg _ (funext fun _ => funext fun _ => bar_cx _)

theorem re1 (h : Depth s 1 f) : Size s (s.μ^2) (sMap real f) := by
  refine ((h.parity.map real).scale (2:ℝ)⁻¹).eq ?_
  intro
  rw [map_sub, flipN_apply, pow_one, neg_one_smul, map_neg]
  rw [show sMap real (sMap bar f) = sMap real f from rfl, sub_neg_eq_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem im2 (h : Depth s 2 f) : Size s (s.μ^3) (sMap imag f) := by
  refine ((h.parity.map imag).scale (2:ℝ)⁻¹).eq ?_
  intro
  rw [map_sub, flipN_apply, neg_one_sq, one_smul]
  rw [show sMap imag (sMap bar f) = -sMap imag f from rfl, sub_neg_eq_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

end Depth

namespace Same

theorem depth (h : Same s n f g) : Depth s n (f-g) := h

theorem of (h : Depth s n (f-g)) : Same s n f g := h

theorem mono (h : Same s n f g) (le : m ≤ n) : Same s m f g := of (h.depth.mono le)

theorem coin (h : Coin s f g) : Same s n f g :=
  of (Depth.zero.congr (h.here.imp fun _ _ => sub_eq_zero.mpr))

theorem rfl : Same s n f f := coin .rfl

theorem symm (h : Same s n f g) : Same s n g f :=
  of (h.depth.neg.eq (fun [_] => (neg_sub ..).symm))

theorem trans (h : Same s n f g) (h' : Same s n g k) : Same s n f k :=
  of ((h.depth.add h'.depth).eq (fun [_] => (sub_add_sub_cancel ..).symm))

theorem also (h : Same s n f g) (h' : Depth s n g) : Depth s n f :=
  (h.depth.add h').eq (fun [_] => (sub_add_cancel ..).symm)

theorem also0 (h : Same s n f g) (h' : Depth s 0 g) : Depth s 0 f :=
  (h.mono (Nat.zero_le _)).also h'

theorem both (hf : Depth s n f) (hg : Depth s n g) : Same s n f g := of (hf.sub hg)

variable {f' g' : Hy (S I J)}

theorem eq (h : Same s n f g) (he : ∀ [UIdx], f' - g' = f - g) :
    Same s n f' g' :=
  of (h.depth.eq he)

theorem add (h : Same s n f f') (h' : Same s n g g') :
    Same s n (f+g) (f'+g') := of ((h.depth.add h'.depth).eq (by intro; abel))

theorem sub (h : Same s n f f') (h' : Same s n g g') :
    Same s n (f-g) (f'-g') := of ((h.depth.sub h'.depth).eq (by intro; abel))

theorem right {g : Hy (S J K)} (h : Same s m f f') (h' : Depth s n g) :
    Same s (m+n) (f ⨟ g) (f' ⨟ g) :=
  of ((h.depth.mul h').eq (by intro; rw [sub_mx]))

theorem left {g g' : Hy (S J K)} (h : Same s n g g') (h' : Depth s m f) :
    Same s (m+n) (f ⨟ g) (f ⨟ g') :=
  of ((h'.mul h.depth).eq (by intro; rw [mx_sub]))

protected theorem tr (h : Same s n f g) : Same s n (sMap tr f) (sMap tr g) :=
  of (h.depth.tr.eq (by intro; rw [map_sub]))

theorem td (h : Same s n f g) (i : Ix) :
    Same s (n+1) (transportD s.c s.p i f) (transportD s.c s.p i g) :=
  of ((h.depth.td i).eq (by intro; rw [map_sub]))

end Same

/-! ## The left symbolic product (positive-order terms) -/

section
variable (c : Chart) (p : ℝ)

def stir : ℕ → S I J → S J K → S I K
  | 0, f, g => f ⨟ g
  | k+1, f, g => ∑ i, stir k (Dξ p i f) (transportD c p i.succ g)

theorem stir_add (k : ℕ) (f : S I J) (g h : S J K) :
    stir c p k f (g+h) = stir c p k f g + stir c p k f h := by
  induction k generalizing f g h with
  | zero => exact mx_add ..
  | succ _ ih => simp only [stir, map_add, ih, Finset.sum_add_distrib]

theorem add_stir (k : ℕ) (f g : S I J) (h : S J K) :
    stir c p k (f+g) h = stir c p k f h + stir c p k g h := by
  induction k generalizing f g h with
  | zero => exact add_mx ..
  | succ _ ih => simp only [stir, map_add, ih, Finset.sum_add_distrib]

/-- First term and `l` more terms. -/
def stirred (l : ℕ) (f : S I J) (g : S J K) : S I K :=
  stir c p 1 f g + ∑ i ∈ Finset.range l, ((i+2).factorial:ℝ)⁻¹ • stir c p (i+2) f g

theorem stirred_add (l : ℕ) (f : S I J) (g h : S J K) :
    stirred c p l f (g+h) = stirred c p l f g + stirred c p l f h := by
  simp only [stirred, stir_add, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem add_stirred (l : ℕ) (f g : S I J) (h : S J K) :
    stirred c p l (f+g) h = stirred c p l f h + stirred c p l g h := by
  simp only [stirred, add_stir, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem stir_sum (l : ℕ) (f : S I J) (g : S J K) :
    ∑ i ∈ Finset.range (l+2), (i.factorial:ℝ)⁻¹ • stir c p i f g =
      f ⨟ g + stirred c p l f g := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [stirred, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, one_smul]
  rw [add_comm, add_comm _ (stir c p 1 f g)]
  rfl

end

namespace Depth

variable {g : Hy (S J K)}

protected theorem stir (h : Depth s m f) (h' : Depth s n g) (i : ℕ) :
    Depth s (m+n+i) (stir s.c s.p i f g) := by
  induction i generalizing f n g with
  | zero => exact h.mul h'
  | succ i ih =>
    simp only [stir]
    exact sum fun j _ => (ih (h.Dξ j) (h'.td j.succ)).mono (by omega)

theorem first (h : Depth s m f) (h' : Depth s n g) (l : ℕ) :
    Same s (m+n+2) (stirred s.c s.p l f g) (stir s.c s.p 1 f g) := by
  apply Same.of
  simp only [stirred, add_sub_cancel_left]
  exact sum fun i _ => ((h.stir h' _).scale _).mono (by omega)

protected theorem stirred (h : Depth s m f) (h' : Depth s n g) (l : ℕ) :
    Depth s (m+n+1) (stirred s.c s.p l f g) :=
  ((h.first h' l).mono (Nat.le_succ _)).also (h.stir h' 1)

end Depth

/-! ### Comparison to actual Taylor terms -/

section
variable [FiniteDimensional ℝ E] {a b : Hy (Sym E)}

theorem Coin.slice {L : Hy (E →L[ℝ] E)} (h : Coin s b (sMap L a))
    (ha : Size s A a) (v : PS 3) :
    Here s (fun t z => fderiv ℝ (b t) z v = L (sd (0,v) a t z)) := by
  refine ((h.sd (0,v)).here.both (h.here.again.both ha.diff)).imp ?_
  rintro _ t z ⟨e,he,hf⟩
  have hd : DifferentiableAt ℝ (Function.uncurry b) (t,z) :=
    (L.differentiableAt.comp (t,z) hf).congr_of_eventuallyEq he
  rw [← sd_slice hd, e, sd_map, sMap_apply]

theorem Coin.slice_x {L : Hy (E →L[ℝ] E)} (h : Coin s b (sMap L a))
    (ha : Size s A a) (i : Fin 3) :
    Here s (fun t z => px i (b t) z = L (δ s.c i.succ a t z)) := by
  simp only [δ_apply, Chart.rate, ite_eq_right (Fin.succ_ne_zero i), one_smul]
  exact h.slice ha _

theorem Coin.slice_ξ {L : Hy (E →L[ℝ] E)} (h : Coin s b (sMap L a))
    (ha : Size s A a) (i : Fin 3) :
    Here s (fun t z => pξ i (b t) z = s.p⁻¹ • L (Dξ s.p i a t z)) :=
  ((h.slice ha (0,Pi.single i 1)).both (.lift s.np)).imp (by
    rintro _ t z ⟨e,hp⟩
    rw [Dξ_apply, Pi.smul_apply, Pi.smul_apply, map_smul, inv_smul_smul₀ hp]
    exact e)

end

theorem ih_factor {p : ℝ} (hp : p ≠ 0) : ((p:ℂ) * Complex.I) * ih p = 1 := by
  rw [ih, Complex.real_smul, mul_mul_mul_comm, Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp), mul_neg, Complex.I_mul_I, neg_neg, one_mul]

section

variable {f' : Hy (S I J)} {g g' : Hy (S J K)} {a b : Hy ℂ}

theorem Coin.slice_ξc (h : Coin s f' (a • f)) (hf : Size s A f) (i : Fin 3) :
    Coin s (fun t => pξ i (f' t)) ((((s.p⁻¹:ℝ):ℂ) * a) • Dξ s.p i f) :=
  ((Coin.slice_ξ (L := ContinuousLinearMap.lsmul ℝ ℂ a) h hf i)).imp (by
    intro _ t z e
    dsimp only
    rw [e, Pi.smul_apply, Pi.smul_apply, mul_smul, Complex.coe_smul]
    rfl)

theorem Coin.slice_xc (h : Coin s f' (a • f)) (hf : Size s A f) (i : Fin 3) :
    Coin s (fun t => px i (f' t)) ((a * ((s.p:ℂ)*Complex.I)) • transportD s.c s.p i.succ f) :=
  ((Coin.slice_x (L := ContinuousLinearMap.lsmul ℝ ℂ a) h hf i).both (.lift s.np)).imp (by
    rintro _ t z ⟨e,hp⟩
    dsimp only
    rw [transportD_apply, smul_smul, mul_assoc, ih_factor hp, mul_one]
    exact e)

local notation "σ" => Mix.comp 0 0 0

theorem mix_left_step (i : ℕ) (F : MSym 3 J I) (G : MSym 3 K J) (z : PS 3) :
    mixIter σ (i+1) (fun u v => u z * v z) F G =
      ∑ j, (1/Complex.I) • mixIter σ i (fun u v => u z * v z) (pξ j F) (px j G) := by
  rw [mixIter, Function.iterate_succ_apply', mixD]
  simp [Mix.comp, mixIter]

theorem stir_actual
    (hf : Size s A f) (hg : Size s B g)
    (he : Coin s f' (a • f)) (he' : Coin s g' (b • g)) (i : ℕ) :
    Here s (fun t z => mixIter σ i (fun u v => u z * v z) (f' t) (g' t) =
      (a*b) • stir s.c s.p i f g t z) := by
  induction i generalizing f f' g g' a b B with
  | zero =>
    refine (he.here.both he'.here).imp ?_
    rintro _ t z ⟨h,h'⟩
    simp only [Pi.smul_apply] at h h'
    rw [mixIter, Function.iterate_zero_apply, h, h', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl
  | succ i ih =>
    have hi := fun j => ih (hf.Dξ j) (hg.td j.succ) (he.slice_ξc hf j) (he'.slice_xc hg j)
    refine ((Here.all hi).both (.lift s.np)).imp ?_
    rintro _ t z ⟨hj,hp⟩
    rw [mix_left_step, stir, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hj, smul_smul]
    congr 1
    rw [Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hp]

theorem stirred_actual
    (hf : Size s A f) (hg : Size s B g)
    (he : Coin s f' f) (he' : Coin s g' (b • g)) (l : ℕ) :
    Here s (fun t z =>
      ∑ i ∈ Finset.range (l+2), mixTerm σ i (f' t) (g' t) z =
      b • (f ⨟ g + stirred s.c s.p l f g) t z) := by
  have he1 : Coin s f' ((1:ℂ) • f) := by simpa only [one_smul]
  refine (Here.all fun i : Fin (l+2) => stir_actual hf hg he1 he' i).imp ?_
  intro _ t z h
  rw [← stir_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have heq := h ⟨i, Finset.mem_range.mp hi⟩
  dsimp only at heq
  rw [mixTerm, heq, one_mul, smul_comm, Pi.smul_apply, Pi.smul_apply,
    ← Complex.coe_smul ((i.factorial:ℝ)⁻¹), Complex.ofReal_inv, Complex.ofReal_natCast]

end

/-! ## Phase correction -/

/-- The normalized divergence correction. -/
def beta (c : Chart) (p : ℝ) (h : Sym ℝ) : Sym ℝ :=
  (2:ℝ)⁻¹ • ∑ i, δ c i.succ (Dξ p i h)

def bias (c : Chart) (p : ℝ) : S I J →ₗ[ℝ] S I J :=
  (2:ℝ)⁻¹ • ∑ i, (transportD c p i.succ).comp (Dξ (E := CM I J) p i)

def balance (c : Chart) (p : ℝ) : S I J →ₗ[ℝ] S I J :=
  LinearMap.id + bias c p

theorem bias_apply (c : Chart) (p : ℝ) (f : S I J) :
    bias c p f = (2:ℝ)⁻¹ • ∑ i, transportD c p i.succ (Dξ p i f) := by
  simp only [bias, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

theorem balance_apply (c : Chart) (p : ℝ) (f : S I J) :
    balance c p f = f + bias c p f := rfl

theorem Depth.bias (h : Depth s n f) : Depth s (n+1) (bias s.c s.p f) := by
  simp only [bias_apply]
  exact (Depth.sum fun i _ => (h.Dξ i).td _).scale _

theorem Depth.balance (h : Depth s n f) : Depth s n (balance s.c s.p f) :=
  h.add (h.bias.mono (Nat.le_succ _))

theorem Same.balance (h : Same s n f g) : Same s n (balance s.c s.p f) (balance s.c s.p g) :=
  of (h.depth.balance.eq (by intro; rw [map_sub]))

theorem Size.bias (h : Size s A f) : Size s (A*s.μ) (bias s.c s.p f) := by
  simp only [bias_apply]
  exact (Size.sum fun i _ => (h.Dξ i).td _).scale _

def idMat : ℝ →L[ℝ] M :=
  ContinuousLinearMap.toSpanSingleton ℝ 1

def scalarL : ℝ →L[ℝ] CM SymIx SymIx := cx.comp idMat

abbrev scalar : Sym ℝ →ₗ[ℝ] Gen := sMap scalarL

theorem scalar_apply (h : Sym ℝ) (t : ℝ) (z : PS 3) :
    scalar h t z = h t z • 1 :=
  (map_smul cx (h t z) 1).trans (congrArg _ cx_one)

theorem scalar_bias (c : Chart) (p : ℝ) (h : Sym ℝ) :
    bias c p (scalar h) = ih p • scalar (beta c p h) := by
  simp only [bias_apply, transportD_apply, scalar, Dξ_map, δ_map, beta, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [smul_comm]

omit [Fintype I] in
theorem mx_scalar (h : Sym ℝ) (f : S I SymIx) :
    f ⨟ scalar h = smu h f := by
  funext t z
  rw [mx, scalar_apply, Matrix.mul_smul, Matrix.mul_one, smu]

variable {h h' : Hy (Sym ℝ)}

theorem Size.phase (hf : Size s 1 h) : Depth s 0 (scalar h) :=
  Depth.cx0 (hf.map idMat)

theorem Size.sec (hf : Size s (s.μ^2) (h-h')) :
    Same s 2 (scalar h) (scalar h') :=
  Same.of ((show Depth s 2 (scalar (h-h')) from Depth.cx2 (hf.map idMat)).eq
    (by intro; rw [map_sub]))

/-- Comparing divergence of the actual extended phase with normalized beta. -/
theorem beta_div (hf : Size s A h) (h' : Hy (Sym ℝ))
    (he : Coin s h' ((-(s.c.D*s.p)) • h)) :
    Here s (fun t z => divξ h' t z = (-2*s.c.D) * beta s.c s.p h t z) := by
  have h₁ (i : Fin 3) :
      Coin s (fun t => pξ i (h' t)) ((-s.c.D) • Dξ s.p i h) := by
    refine ((Coin.slice_ξ
      (L := (-(s.c.D*s.p)) • ContinuousLinearMap.id ℝ ℝ) he hf i).both (.lift s.np)).imp ?_
    rintro _ t z ⟨e,hp⟩
    dsimp only
    rw [e, _root_.smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      Pi.smul_apply, smul_smul, mul_neg, mul_comm _ (s.c.D*s.p), mul_assoc,
      mul_inv_cancel₀ hp, mul_one]
  have h₂ : Here s (fun t z => ∀ i, px i (pξ i (h' t)) z =
      -s.c.D * δ s.c i.succ (Dξ s.p i h) t z) := Here.all fun i =>
    Coin.slice_x (L := (-s.c.D) • ContinuousLinearMap.id ℝ ℝ) (h₁ i) (hf.Dξ i) i
  refine h₂.imp ?_
  intro _ t z h₂
  simp only [divξ, h₂, ← Finset.mul_sum, beta, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  ring

end

/-! ## Extracting the parity information -/

def sk : CM SymIx SymIx →L[ℝ] CM SymIx SymIx :=
  ContinuousLinearMap.id ℝ _ - adjCLM

theorem sk_apply (m : CM SymIx SymIx) : sk m = m - mᴴ := rfl

/-- The deviation from the divergence-corrected seed should be oblique. -/
structure Oblique (s : Spot) (f : Hy Gen) : Prop where
  depth : Depth s 1 f
  skew : Depth s 2 (f + sMap tr f)

variable {f g : Hy Gen}

namespace Oblique

theorem congr (h : Oblique s f) (he : Coin s g f) : Oblique s g :=
  ⟨h.depth.congr he,
    h.skew.congr (he.here.imp fun _ _ => congrArg (fun z => z + tr z))⟩

theorem of (h : Depth s 2 f) : Oblique s f :=
  ⟨h.mono (Nat.le_succ _), h.add h.tr⟩

theorem zero : Oblique s 0 := of .zero

theorem add (h : Oblique s f) (h' : Oblique s g) : Oblique s (f+g) :=
  ⟨h.depth.add h'.depth, (h.skew.add h'.skew).eq (by intro; rw [map_add]; abel)⟩

theorem sub (h : Oblique s f) (h' : Oblique s g) : Oblique s (f-g) :=
  ⟨h.depth.sub h'.depth, (h.skew.sub h'.skew).eq (by intro; rw [map_sub]; abel)⟩

theorem same (h : Oblique s f) (he : Same s 2 g f) : Oblique s g := by
  simpa only [sub_add_cancel] using (of he.depth).add h

protected theorem smu {x : Hy (Sym ℝ)} (h : Oblique s f) (hx : Size s 1 x) :
    Oblique s (smu x f) :=
  ⟨h.depth.smu hx, (h.skew.smu hx).eq (fun [_] =>
    funext fun _ => funext fun _ => (smul_add ..).symm)⟩

protected theorem sk (h : Oblique s f) : Size s (s.μ^2) (sMap sk f) :=
  (h.skew.size.sub (h.depth.parity.map tr)).eq (by
    intro
    rw [flipN_apply, pow_one, neg_one_smul, sub_neg_eq_add, map_add]
    change f - sMap tr (sMap bar f) = _
    abel)

end Oblique

structure Harmonized (s : Spot) (h : Hy (Sym ℝ)) (f : Hy Gen) : Prop where
  phase : Size s 1 h
  correction : Oblique s (f - balance s.c s.p (scalar h))

variable {h h' : Hy (Sym ℝ)}

namespace Harmonized

theorem sub (hf : Harmonized s h f) (hg : Harmonized s h' g) :
    Harmonized s (h-h') (f-g) := by
  refine ⟨hf.phase.sub hg.phase, (hf.correction.sub hg.correction).congr ?_⟩
  refine .of_ev (.of_forall ?_)
  intro
  rw [map_sub, map_sub]
  abel

theorem lower (hf : Harmonized s h f) : Same s 1 f (scalar h) :=
  Same.of ((hf.correction.depth.add hf.phase.phase.bias).eq (by
    intro
    rw [balance_apply]
    abel))

theorem full (hf : Harmonized s h f) : Depth s 0 f :=
  hf.lower.also0 hf.phase.phase

theorem test (hf : Harmonized s h f) (hs : Size s s.μ f) :
    Size s (s.μ ^ 2) (sMap sk f) := by
  have h1 : Size s s.μ (scalar h) := by
    have ht := hf.lower.depth.size
    simp only [pow_one] at ht
    simpa only [sub_sub_cancel] using hs.sub ht
  have h2 := h1.bias
  refine (hf.correction.sk.add ((h2.map sk).mono (by simp only [pow_two]; exact .rfl))).eq ?_
  intro
  have he : sMap sk (scalar h) = 0 := by
    funext t z
    rw [sMap_apply, scalar_apply, map_smul, sk_apply, conjTranspose_one, sub_self, smul_zero]
    rfl
  rw [balance_apply, map_sub, map_add, he, zero_add, sub_add_cancel]

end Harmonized

def actual (c : Chart) (p : ℝ) (f : Gen) : Gen := (c.D * p) • Complex.I • f

theorem actual_factor (c : Chart) (p : ℝ) (f : Gen) :
    actual c p f = (((c.D*p:ℝ) : ℂ) * Complex.I) • f := by
  rw [mul_smul, Complex.coe_smul]; rfl

theorem actual_bias (c : Chart) {p : ℝ} (hp : p ≠ 0) (h : Sym ℝ) :
    actual c p (bias c p (scalar h)) = c.D • scalar (beta c p h) := by
  rw [actual_factor, scalar_bias, smul_smul, Complex.ofReal_mul, mul_assoc _ _ Complex.I,
    mul_assoc, ih_factor hp, mul_one, Complex.coe_smul]

theorem Size.actual (hf : Size s A f) :
    Size s (A * (s.c.D * s.p)) (actual s.c s.p f) :=
  (hf.scale Complex.I).smul (v := s.c.D * s.p) (by fgrow [])

structure LeftSize (s : Spot) (H : Hy (Sym ℝ)) (F : Hy Gen) : Prop where
  ham : Size s (s.c.D * s.p) H
  full : Size s (s.c.D * s.p) F
  lower : Size s s.c.D (F + Complex.I • scalar H)
  re : Size s s.c.D (sMap real F)
  sym : Size s (s.c.D / s.p^2) (sMap real (F + sMap tr F) + sMap idMat (divξ H))
  im : Size s (s.c.D / s.p) (sMap imag F + sMap idMat H)

theorem actual_sub (c : Chart) (p : ℝ) (f g : Gen) :
    actual c p (f-g) = actual c p f - actual c p g := by simp only [actual, smul_sub]

theorem actual_real (c : Chart) (p : ℝ) (f : Gen) :
    sMap real (actual c p f) = (c.D*p) • -sMap imag f := by
  rw [actual, map_smul]
  exact congrArg _ (funext fun _ => funext fun _ => real_I _)

theorem actual_imag (c : Chart) (p : ℝ) (f : Gen) :
    sMap imag (actual c p f) = (c.D*p) • sMap real f := by
  rw [actual, map_smul]
  exact congrArg _ (funext fun _ => funext fun _ => imag_I _)

theorem balance_real (c : Chart) {p : ℝ} (hp : p ≠ 0) (h : Sym ℝ) :
    sMap real (actual c p (balance c p (scalar h))) =
      c.D • sMap idMat (beta c p h) := by
  rw [balance_apply]
  have ha (f g : Gen) : actual c p (f+g) = actual c p f + actual c p g := by
    simp only [actual, smul_add]
  rw [ha, map_add, actual_real, show sMap imag (scalar h) = 0 from rfl,
    neg_zero, smul_zero, zero_add, actual_bias c hp, map_smul]
  rfl

theorem sym_balance (c : Chart) {p : ℝ} (hp : p ≠ 0) (h : Sym ℝ) (f : Gen) :
    let e := f - balance c p (scalar h)
    sMap real (actual c p f + sMap tr (actual c p f)) -
        (2*c.D) • sMap idMat (beta c p h) =
      (c.D*p) • -sMap imag (e + sMap tr e) := by
  have ha (a : Gen) :
      actual c p (a + sMap tr a) = actual c p a + sMap tr (actual c p a) := by
    rw [actual, smul_add, smul_add]
    rfl
  have ht (a : Gen) : sMap real (sMap tr a) = sMap tr (sMap real a) := rfl
  have hu (a : Sym ℝ) : sMap tr (sMap idMat a) = sMap idMat a := by
    funext t z
    change (a t z • (1:M))ᵀ = _
    rw [transpose_smul, transpose_one]
    rfl
  dsimp only
  rw [← actual_real, ha, actual_sub]
  simp only [map_add, ht, map_sub, balance_real c hp, map_smul, hu]
  rw [mul_smul, two_smul ℝ]
  abel

theorem Harmonized.left (hf : Harmonized s h f) (low : s.q ≲[s.b] 1)
    (H : Hy (Sym ℝ)) (he : Ev (H = (-(s.c.D*s.p)) • h)) :
    LeftSize s H (actual s.c s.p f) := by
  have mul {a : Hy (Sym M)} {A : Hy ℝ} (h : Size s A a) :=
    h.smul (v := s.c.D*s.p) (B := s.c.D*s.p) (by fgrow [])
  have hlow := hf.lower.depth.size.actual.mono
    (show _ ≲[s.b] s.c.D by unfold Spot.μ; fgrow [low])
  refine ⟨?_, hf.full.top.actual.mono (by fgrow []), ?_, ?_, ?_, ?_⟩
  · exact ((hf.phase.smul (v := -(s.c.D*s.p)) (B := s.c.D*s.p) (by fgrow [])).mono
      (by fgrow [])).congr (.of_ev he)
  · refine hlow.congr (.of_ev (he.mono ?_))
    intro _ e
    rw [actual_sub, e, map_smul, smul_comm Complex.I, neg_smul, ← sub_eq_add_neg]
    rfl
  · refine (hlow.map real).eq ?_
    intro
    rw [actual_sub, map_sub, actual_real _ _ (scalar h),
      show sMap imag (scalar h) = 0 from rfl, neg_zero, smul_zero, sub_zero]
  · refine ((mul hf.correction.skew.im2.neg).mono (by unfold Spot.μ; fgrow [low])).congr ?_
    refine ((beta_div hf.phase H (.of_ev he)).both (.lift s.np)).imp ?_
    rintro _ t z ⟨e,hp⟩
    dsimp only
    rw [← sym_balance s.c hp h f]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, sMap_apply, e]
    rw [neg_mul, ← smul_eq_mul (α := ℝ), map_smul, neg_smul, sub_eq_add_neg]
  · refine ((mul hf.lower.depth.re1).mono (by unfold Spot.μ; fgrow [low])).congr
      (.of_ev (he.mono ?_))
    intro _ e
    rw [actual_imag, e, map_smul, neg_smul, map_sub, smul_sub, sub_eq_add_neg]
    rfl

/-- Put back the factors of `i` in synthesis jets. -/
def paint : Lift ℂ →L[ℝ] Lift ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => of fun i j => Complex.I ^ i.1.order * v i j
      map_add' := fun _ _ => Matrix.ext fun _ _ => mul_add ..
      map_smul' := fun c v => Matrix.ext fun i j => mul_smul_comm c _ (v i j) }

theorem paint_spin (v : Lift ℂ) : paint v = spin Complex.I * v := by
  refine Matrix.ext fun ⟨d,i⟩ j => ?_
  rw [← pick_mul d (_ * v), ← Matrix.mul_assoc, pick_spin,
    Matrix.smul_mul, Matrix.smul_apply, pick_mul]
  rfl

theorem paint_cx (v : Lift ℝ) : paint (cx v) = oscillate v := rfl

theorem strip_paint (v : Lift ℂ) : strip (paint v) = v := by
  refine Matrix.ext fun i j => ?_
  change (-Complex.I) ^ i.1.order * (Complex.I ^ i.1.order * v i j) = _
  rw [← mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]

theorem paint_strip (v : Lift ℂ) : paint (strip v) = v := by
  refine Matrix.ext fun i j => ?_
  change Complex.I ^ i.1.order * ((-Complex.I) ^ i.1.order * v i j) = _
  rw [← mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]

structure CastSize (s : Spot) (v : Hy (Sym (Lift ℝ))) (j : Hy Synth) : Prop where
  prin : Size s 1 v
  full : Size s 1 j
  lower : Size s s.p⁻¹ (j - sMap paint (sMap cx v))
  re : Size s ((s.p ^ 2)⁻¹) (fun t z => real (strip (j t z)) - v t z)
  im : Size s s.p⁻¹ (fun t z => imag (strip (j t z)))

theorem Size.cast {v : Hy (Sym (Lift ℝ))} {j : Hy Synth}
    (hv : Size s 1 v) (hj : Same s 1 j (sMap cx v)) (low : s.q ≲[s.b] 1) :
    CastSize s v (sMap paint j) := by
  have ht := hj.depth.size.mono (show _ ≲[s.b] s.p⁻¹ by unfold Spot.μ; fgrow [low])
  refine ⟨hv, (hj.also0 (.cx0 hv)).top.map paint, (ht.map paint).eq (by intro; rw [map_sub]),
    ?_, ?_⟩
  · simp only [sMap_apply, strip_paint]
    exact (hj.depth.re1.mono (by unfold Spot.μ; fgrow [low])).eq (by intro; rw [map_sub]; rfl)
  · simp only [sMap_apply, strip_paint]
    refine (ht.map imag).eq ?_
    intro
    rw [map_sub, show sMap imag (sMap cx v) = 0 from rfl, sub_zero]
    rfl

def skPlus : CM SymIx SymIx →L[ℝ] CM SymIx SymIx :=
  ContinuousLinearMap.id ℝ _ + adjCLM

theorem skPlus_actual (c : Chart) (p : ℝ) (f : Gen) :
    sMap skPlus (actual c p f) = actual c p (sMap sk f) := by
  rw [actual, actual, map_smul]
  refine congrArg _ (funext fun t => funext fun z => ?_)
  change Complex.I • _ + (Complex.I • f t z)ᴴ = Complex.I • (f t z - (f t z)ᴴ)
  rw [conjTranspose_smul, show star Complex.I = -Complex.I from Complex.conj_I,
    neg_smul, smul_sub, sub_eq_add_neg]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
