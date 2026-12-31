module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol

/-!
# Rapid symbol calculus (Rf)

Elementary tools for covariance and transport calculations of Rf7.
We use `Micro.Symb` with the standard calculus and the sharp budget.

| | ordinary | rapid |
|---|---|---|
| static | `Symb sharp 1 0` | `RapidSym` |
| time-dependent | `TSym` | `TRapidSym` |

The time-dependent symbols use estimates on joint jets.
All four notions take an order parameter `m`. Rapid symbols
admit, equivalently:

* multiplying the ordinary jet cost by `(brk ξ / N)^d` for every
  real `d` (`RapidSym.of_jet`);
* multiplying the symbol by `N^d` and paying ordinary estimates at
  order `m+d` (`TRapidSym.of_scaled`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra Filter
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {m l : ℝ} {I J K : Type}

section
variable {a c : Hy (ℝ → PS 3 → E)}

/-! ## Time-dependent symbols -/

/-- Sharp symbol with time derivatives. -/
structure TSym (m : ℝ) (a : Hy (ℝ → PS 3 → E)) : Prop where
  per : Ev (∀ t ξ, TPer fun x => a t (x, ξ))
  jet (t : Hy ℝ) (z : Hy (PS 3)) :
    AllJetAt sharp (brk z.2 ^ m)
      (fun h => a h.1 (symZoom 1 0 z h.2)) (t, 0)

private theorem freeze {B : Hy ℝ} {f : Hy (ℝ × F → E)} {t : Hy ℝ}
    (h : AllJetAt sharp B f (t, 0)) :
    AllJetAt sharp B (fun x => f (t, x)) 0 := by
  refine h.comp_centered (f := fun x => (t, x)) ?_
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  exact AllJetAt.zero.prodMk (.id (.const _))

private theorem prolong {B : Hy ℝ} {f : Hy (F → E)}
    (h : AllJetAt sharp B f 0) (t : Hy ℝ) :
    AllJetAt sharp B (fun x => f x.2) (t, 0) :=
  (AllJetAt.of_clm (L := ContinuousLinearMap.snd ℝ ℝ F) (x := (t, 0))
    (.const _) (.const ‖(0 : F)‖)).comp_left (g := f) h

namespace TSym

theorem at_time (ha : TSym m a) (t : Hy ℝ) : Symb sharp 1 0 m (a t) :=
  ⟨fun _ => ha.per.mono fun h => h t, fun z _ k _ => freeze (ha.jet t z) k⟩

theorem of_symb {u : Hy (PS 3 → E)} (h : Symb sharp 1 0 m u) :
    TSym m (fun _ => u) :=
  ⟨h.per.mono (fun h _ => h), fun t z => prolong (h.allJet z) t⟩

theorem cd (ha : TSym m a) (k : ℕ) : Ev (ContDiff ℝ k (Function.uncurry a)) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  intro u
  filter_upwards [(ha.jet u.1 u.2 k).cd] with _ h
  rw [← unzoom_self 1 0 u.2] at h
  simpa only [Function.comp_def, sym_unzoom] using!
    h.comp u (contDiffAt_fst.prodMk (unzoom_cd.contDiffAt.comp u contDiffAt_snd))

theorem diff (ha : TSym m a) : Ev (Differentiable ℝ (Function.uncurry a)) :=
  (ha.cd 1).mono fun h => h.differentiable (by simp)

theorem diff_time (ha : TSym m a) : Ev (∀ z, Differentiable ℝ fun t => a t z) :=
  ha.diff.mono fun h _ => h.comp (differentiable_id.prodMk (differentiable_const _))

theorem diff_slice (ha : TSym m a) : Ev (∀ t, Differentiable ℝ (a t)) :=
  ha.diff.mono fun h _ => h.comp ((differentiable_const _).prodMk differentiable_id)

theorem cong_order (ha : TSym m a) (h : m = l) : TSym l a :=
  h ▸ ha

theorem mono_order (ha : TSym m a) (h : m ≤ l) : TSym l a :=
  ⟨ha.per, fun t z => (ha.jet t z).mono (brk_pow_mono _ h)⟩

theorem congr (ha : TSym m a) (he : Ev (a = c)) : TSym m c where
  per := by
    filter_upwards [ha.per, he] with _ h g
    rwa [← g]
  jet t z := (ha.jet t z).congr (he.mono fun h => by rw [h])

theorem zero : TSym m (fun _ _ => (0 : E)) :=
  of_symb .zero

theorem add (ha : TSym m a) (hc : TSym m c) : TSym m (a + c) where
  per := (ha.per.and hc.per).mono fun h _ _ _ _ => congrArg₂ (· + ·) (h.1 ..) (h.2 ..)
  jet t z := (ha.jet t z).add (hc.jet t z)

theorem neg (ha : TSym m a) : TSym m (-a) where
  per := ha.per.mono fun h _ _ _ _ => congrArg (-·) (h ..)
  jet t z := (ha.jet t z).neg

theorem sub (ha : TSym m a) (hc : TSym m c) : TSym m (a - c) := by
  simpa only [sub_eq_add_neg] using ha.add hc.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ → PS 3 → E)}
    (h : ∀ i ∈ s, TSym m (f i)) :
    TSym m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_apply {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ → PS 3 → E)}
    (h : ∀ i ∈ s, TSym m (f i)) :
    TSym m (fun t z => ∑ i ∈ s, f i t z) :=
  (sum (f := f) h).congr (.of_forall (funext fun _ => funext fun _ => by
    rw [Finset.sum_apply, Finset.sum_apply]))

theorem map (ha : TSym m a) (L : E →L[ℝ] F) :
    TSym m (fun t z => L (a t z)) where
  per := ha.per.mono fun h _ _ _ _ => congrArg L (h ..)
  jet t z := (ha.jet t z).map L

theorem bilinear {b : Hy (ℝ → PS 3 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (ha : TSym m a) (hb : TSym l b) :
    TSym (m + l) (fun t z => L (a t z) (b t z)) where
  per := (ha.per.and hb.per).mono fun h _ _ _ _ =>
    congrArg₂ (fun x y => L x y) (h.1 ..) (h.2 ..)
  jet t z := by
    simp only [Real.rpow_add (brk_pos _)]
    exact (ha.jet t z).bilinear L (hb.jet t z)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (ℝ → PS 3 → R)}

theorem mul (hf : TSym m f) (hg : TSym l g) :
    TSym (m + l) (fun t z => f t z * g t z) :=
  hf.bilinear (ContinuousLinearMap.mul ℝ R) hg

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul (hf : TSym m f) (ha : TSym l a) :
    TSym (m + l) (fun t z => f t z • a t z) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ R) ha

theorem const_smul (ha : TSym m a) (r : R) : TSym m (r • a) :=
  ((of_symb (.const r)).smul ha).cong_order (zero_add _)

end

section
variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (ℝ → PS 3 → (i : ι) → W i)}

theorem apply (hf : TSym m f) (i : ι) : TSym m (fun t z => f t z i) :=
  hf.map (ContinuousLinearMap.proj i)

theorem pi (hf : ∀ i, TSym m (fun t z => f t z i)) : TSym m f where
  per := by
    have h : Ev (∀ i t ξ, TPer fun x => f t (x, ξ) i) :=
      eventually_all.mpr fun i => (hf i).per
    exact h.mono fun h _ _ _ _ => funext fun i => h i ..
  jet t z := .pi fun i => (hf i).jet t z

end

section
variable [Fintype I] [Fintype J] [Fintype K]
  {f : Hy (ℝ → MSym 3 I J)} {g : Hy (ℝ → MSym 3 K I)}

theorem entry (hf : TSym m f) (j : J) (i : I) : TSym m (fun t z => f t z j i) :=
  (apply (f := fun t z j i => f t z j i) hf j).apply i

theorem matrix (hf : ∀ j i, TSym m (fun t z => f t z j i)) : TSym m f :=
  pi (f := fun t z j i => f t z j i) fun j => pi (hf j)

theorem conjTranspose (hf : TSym m f) : TSym m (fun t z => (f t z)ᴴ) :=
  matrix fun i j => (hf.entry j i).map Complex.conjCLE.toContinuousLinearMap

theorem mat_mul (hf : TSym m f) (hg : TSym l g) :
    TSym (m + l) (fun t z => f t z * g t z) :=
  matrix fun j k =>
    sum_apply (s := Finset.univ) (f := fun i t z => f t z j i * g t z i k)
      fun i _ => (hf.entry j i).mul (hg.entry i k)

end

/-! ### Derivatives

The phase-direction argument is the ordinary one from `Micro.PDO.Symbol`,
with the time direction passive. Pass to the zoomed expression in each
jet, charging the corresponding scaled vector as an input to the derivative.
-/

private theorem dt_joint {f : ℝ × F → E} {p}
    (h : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t, p.2)) p.1 = fderiv ℝ f p (1, 0) :=
  (h.hasFDerivAt.comp (f := fun t => (t, p.2)) p.1
    ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const p.2 _))).hasDerivAt.deriv

theorem dt (ha : TSym m a) : TSym m (fun t z => deriv (fun u => a u z) t) where
  per := ha.per.mono fun h _ _ _ _ =>
    congrArg (deriv · _) (funext fun u => h u ..)
  jet t z := by
    have hj := ha.jet t z
    have h := hj.fderiv.clm_apply_const (.const ‖((1, 0) : ℝ × PS 3)‖)
    simp only [one_mul] at h
    refine h.congr ((hj 1).cd.mono fun h => ?_)
    exact (h.eventually (by simp)).mono fun _ h =>
      dt_joint (h.differentiableAt (by simp))

private theorem dphase_from_zoom {f : ℝ → PS 3 → E} {p : ℝ × PS 3} {z : PS 3}
    (h : DifferentiableAt ℝ (fun y => f y.1 (symZoom 1 0 z y.2)) p) (v : PS 3) :
    fderiv ℝ (f p.1) (symZoom 1 0 z p.2) v =
      fderiv ℝ (fun y => f y.1 (symZoom 1 0 z y.2)) p
        (0, brk z.2 ^ (0 : ℝ) • v.1, brk z.2 ^ (-1 : ℝ) • v.2) := by
  have hu : HasFDerivAt (unzoom 1 0 z)
      (boxScale (brk z.2 ^ (0 : ℝ)) (brk z.2 ^ (-1 : ℝ)))
      (symZoom 1 0 z p.2) :=
    (boxScale ..).hasFDerivAt.comp _ ((hasFDerivAt_id ..).sub_const z)
  have he : (p.1, unzoom 1 0 z (symZoom 1 0 z p.2)) = p := by rw [un_symZoom]
  have hc := ((he.symm ▸ h).hasFDerivAt.comp (symZoom 1 0 z p.2)
    ((hasFDerivAt_const p.1 _).prodMk hu)).fderiv
  simpa only [Function.comp_def, sym_unzoom, he] using! DFunLike.congr_fun hc v

private theorem dphase (ha : TSym m a) (v : PS 3) (hv : ∀ ξ : V 3,
    ‖((0 : ℝ), brk ξ ^ (0 : ℝ) • v.1, brk ξ ^ (-1 : ℝ) • v.2)‖ = brk ξ ^ l) :
    TSym (m + l) (fun t z => fderiv ℝ (a t) z v) where
  per := ha.per.mono fun h t _ _ _ => DFunLike.congr_fun (tper_xy_fderiv (h t) ..) v
  jet t z := by
    rw [add_comm m]
    simp only [Real.rpow_add (brk_pos _)]
    have hj := ha.jet t z
    refine (hj.fderiv.clm_apply_const (.of_ev_eq (.of_forall (hv z.2)))).congr ?_
    refine (hj 1).cd.mono fun h => (h.eventually (by simp)).mono fun _ h => ?_
    exact dphase_from_zoom (h.differentiableAt (by simp)) v

protected theorem px (ha : TSym m a) (i : Fin 3) : TSym m (fun t => px i (a t)) :=
  (ha.dphase (l := 0) _ (fun ξ => by simp [Pi.norm_single, Prod.norm_def])).cong_order (add_zero _)

protected theorem pξ (ha : TSym m a) (i : Fin 3) : TSym (m - 1) (fun t => pξ i (a t)) := by
  rw [sub_eq_add_neg]
  refine ha.dphase _ (fun ξ => ?_)
  have h := Real.rpow_pos_of_pos (brk_pos ξ) (-1)
  simp [Pi.norm_single, Prod.norm_def, norm_smul, abs_of_pos h, h.le]

end TSym

end

variable [Freq]
local notation "N" => Freq.N

/-! ## Time-dependent rapid symbols -/

namespace TRapidSym

variable {a c : Hy (ℝ → PS 3 → E)}

theorem scaled (ha : TRapidSym m a) (d : ℝ) : TSym (m + d) ((N ^ d : ℝ) • a) where
  per := ha.per.mono fun h _ _ _ _ => congrArg ((N ^ d : ℝ) • ·) (h ..)
  jet t z := by
    refine ((ha.jet t z d).const_smul (c := N ^ d) .rfl).mono (.of_ev_eq ?_)
    filter_upwards [Freq.huge.pos] with _ hn
    rw [Real.div_rpow (brk_pos _).le hn.le, Real.rpow_add (brk_pos _),
      mul_left_comm, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn d).ne']

theorem of_scaled (h : ∀ d : ℝ, TSym (m + d) ((N ^ d : ℝ) • a)) : TRapidSym m a where
  per := by simpa only [Real.rpow_zero, one_smul] using (h 0).per
  jet t z d := by
    refine ((((h d).jet t z).const_smul (c := (N ^ d)⁻¹) .rfl).mono (.of_ev_eq ?_)).congr ?_
    · filter_upwards [Freq.huge.pos] with _ hn
      rw [Real.div_rpow (brk_pos _).le hn.le, Real.rpow_add (brk_pos _), mul_left_comm, inv_mul_eq_div]
    · exact Freq.huge.pos.mono fun hn => .of_forall fun _ =>
        (inv_smul_smul₀ (Real.rpow_pos_of_pos hn d).ne' _).symm

theorem basic (ha : TRapidSym m a) : TSym m a := by
  simpa only [add_zero, Real.rpow_zero, one_smul] using ha.scaled 0

theorem at_time (ha : TRapidSym m a) (t : Hy ℝ) : RapidSym m (a t) :=
  fun d => (ha.scaled d).at_time t

theorem cong_order (ha : TRapidSym m a) (h : m = l) : TRapidSym l a :=
  h ▸ ha

theorem mono_order (ha : TRapidSym m a) (h : m ≤ l) : TRapidSym l a :=
  of_scaled fun d => (ha.scaled d).mono_order (add_le_add_left h d)

theorem congr (ha : TRapidSym m a) (he : Ev (a = c)) : TRapidSym m c :=
  of_scaled fun d =>
    (ha.scaled d).congr (he.mono fun h => congrArg ((N ^ d : ℝ) • ·) h)

theorem zero : TRapidSym m (fun _ _ => (0 : E)) :=
  ⟨.of_forall (fun _ _ _ _ => rfl), fun _ _ _ => .zero⟩

theorem add (ha : TRapidSym m a) (hc : TRapidSym m c) : TRapidSym m (a + c) :=
  of_scaled fun d => by
    simp only [smul_add]
    exact (ha.scaled d).add (hc.scaled d)

theorem neg (ha : TRapidSym m a) : TRapidSym m (-a) :=
  of_scaled fun d => by
    simp only [smul_neg]
    exact (ha.scaled d).neg

theorem sub (ha : TRapidSym m a) (hc : TRapidSym m c) : TRapidSym m (a - c) := by
  simpa only [sub_eq_add_neg] using ha.add hc.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ → PS 3 → E)}
    (h : ∀ i ∈ s, TRapidSym m (f i)) :
    TRapidSym m (∑ i ∈ s, f i) :=
  of_scaled fun d => by
    simp only [Finset.smul_sum]
    exact .sum fun i hi => (h i hi).scaled d

theorem sum_apply {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ → PS 3 → E)}
    (h : ∀ i ∈ s, TRapidSym m (f i)) :
    TRapidSym m (fun t z => ∑ i ∈ s, f i t z) :=
  (sum (f := f) h).congr (.of_forall (funext fun _ => funext fun _ => by
    rw [Finset.sum_apply, Finset.sum_apply]))

theorem shift (ha : TRapidSym m a) (d : ℝ) :
    TRapidSym (m + d) ((N ^ d : ℝ) • a) :=
  of_scaled fun e => ((ha.scaled (e + d)).cong_order (by abel)).congr
    (Freq.huge.pos.mono fun hn => by rw [Real.rpow_add hn, smul_smul])

theorem map (ha : TRapidSym m a) (L : E →L[ℝ] F) :
    TRapidSym m (fun t z => L (a t z)) where
  per := ha.per.mono fun h _ _ _ _ => congrArg L (h ..)
  jet t z d := (ha.jet t z d).map L

theorem bilinear {b : Hy (ℝ → PS 3 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (ha : TRapidSym m a) (hb : TSym l b) :
    TRapidSym (m + l) (fun t z => L (a t z) (b t z)) where
  per := (ha.per.and hb.per).mono fun h _ _ _ _ =>
    congrArg₂ (fun x y => L x y) (h.1 ..) (h.2 ..)
  jet t z d := ((ha.jet t z d).bilinear L (hb.jet t z)).mono
    (.of_ev_eq (.of_forall (by intro; rw [Real.rpow_add (brk_pos _), mul_right_comm])))

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (ℝ → PS 3 → R)}

theorem mul (hf : TRapidSym m f) (hg : TSym l g) :
    TRapidSym (m + l) (fun t z => f t z * g t z) :=
  hf.bilinear (ContinuousLinearMap.mul ℝ R) hg

theorem mul_left (hf : TRapidSym m f) (hg : TSym l g) :
    TRapidSym (l + m) (fun t z => g t z * f t z) :=
  (hf.bilinear (ContinuousLinearMap.mul ℝ R).flip hg).cong_order (add_comm ..)

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul (hf : TRapidSym m f) (ha : TSym l a) :
    TRapidSym (m + l) (fun t z => f t z • a t z) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ R) ha

theorem smul_left (ha : TRapidSym m a) (hf : TSym l f) :
    TRapidSym (l + m) (fun t z => f t z • a t z) :=
  (ha.bilinear (ContinuousLinearMap.lsmul ℝ R).flip hf).cong_order (add_comm ..)

theorem const_smul (ha : TRapidSym m a) (r : R) : TRapidSym m (r • a) :=
  (ha.smul_left (.of_symb (.const r))).cong_order (zero_add _)

end

section
variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (ℝ → PS 3 → (i : ι) → W i)}

theorem apply (hf : TRapidSym m f) (i : ι) : TRapidSym m (fun t z => f t z i) :=
  hf.map (ContinuousLinearMap.proj i)

theorem pi (hf : ∀ i, TRapidSym m (fun t z => f t z i)) : TRapidSym m f :=
  of_scaled fun d => .pi fun i => (hf i).scaled d

end

section
variable [Fintype I] [Fintype J] [Fintype K]
  {f : Hy (ℝ → MSym 3 I J)} {g : Hy (ℝ → MSym 3 K I)}

theorem entry (hf : TRapidSym m f) (j : J) (i : I) :
    TRapidSym m (fun t z => f t z j i) :=
  of_scaled fun d => (hf.scaled d).entry j i

theorem matrix (hf : ∀ j i, TRapidSym m (fun t z => f t z j i)) :
    TRapidSym m f :=
  of_scaled fun d => .matrix fun j i => (hf j i).scaled d

theorem conjTranspose (hf : TRapidSym m f) :
    TRapidSym m (fun t z => (f t z)ᴴ) :=
  matrix fun i j => (hf.entry j i).map Complex.conjCLE.toContinuousLinearMap

theorem mat_mul (hf : TRapidSym m f) (hg : TSym l g) :
    TRapidSym (m + l) (fun t z => f t z * g t z) :=
  matrix fun j k =>
    sum_apply (s := Finset.univ) (f := fun i t z => f t z j i * g t z i k)
      fun i _ => (hf.entry j i).mul (hg.entry i k)

theorem mat_mul_left (hg : TRapidSym l g) (hf : TSym m f) :
    TRapidSym (m + l) (fun t z => f t z * g t z) :=
  matrix fun j k =>
    sum_apply (s := Finset.univ) (f := fun i t z => f t z j i * g t z i k)
      fun i _ => (hg.entry i k).mul_left (hf.entry j i)

end

theorem dt (ha : TRapidSym m a) : TRapidSym m (fun t z => deriv (fun u => a u z) t) :=
  of_scaled fun d => (ha.scaled d).dt.congr
    (.of_forall (funext fun _ => funext fun z =>
      deriv_fun_const_smul_field (N ^ d : ℝ) (fun u => a u z)))

protected theorem px (ha : TRapidSym m a) (i : Fin 3) :
    TRapidSym m (fun t => px i (a t)) :=
  of_scaled fun d => ((ha.scaled d).px i).congr
    (.of_forall (funext fun _ => funext fun _ => by
      rw [Pi.smul_apply, px, fderiv_const_smul_field]
      rfl))

protected theorem pξ (ha : TRapidSym m a) (i : Fin 3) :
    TRapidSym (m - 1) (fun t => pξ i (a t)) :=
  of_scaled fun d => (((ha.scaled d).pξ i).cong_order (by abel)).congr
    (.of_forall (funext fun _ => funext fun _ => by
      rw [Pi.smul_apply, pξ, fderiv_const_smul_field]
      rfl))

end TRapidSym

/-! ## Static rapid symbols -/

namespace RapidSym

variable {a c : Hy (PS 3 → E)}

theorem basic (ha : RapidSym m a) : Symb sharp 1 0 m a := by
  simpa only [add_zero, Real.rpow_zero, one_smul] using ha 0

theorem per (ha : RapidSym m a) : Ev (∀ ξ, TPer fun x => a (x, ξ)) :=
  ha.basic.per

theorem const_time (ha : RapidSym m a) : TRapidSym m (fun _ => a) :=
  .of_scaled fun d => .of_symb (ha d)

theorem jet (ha : RapidSym m a) (z : Hy (PS 3)) (d : ℝ) :
    AllJetAt sharp (brk z.2 ^ m * (brk z.2 / N) ^ d)
      (fun h => a (symZoom 1 0 z h)) 0 :=
  freeze (ha.const_time.jet 0 z d)

theorem val (ha : RapidSym m a) (z : Hy (PS 3)) (d : ℝ) :
    ‖a z‖ ≲[sharp] brk z.2 ^ m * (brk z.2 / N) ^ d := by
  simpa only [symZoom_zero] using (ha.jet z d).val

theorem of_jet (hp : Ev (∀ ξ, TPer fun x => a (x, ξ)))
    (h : ∀ (z : Hy (PS 3)) (d : ℝ),
      AllJetAt sharp (brk z.2 ^ m * (brk z.2 / N) ^ d)
        (fun h => a (symZoom 1 0 z h)) 0) :
    RapidSym m a :=
  have h' : TRapidSym m (fun _ => a) :=
    ⟨hp.mono (fun h _ => h), fun t z d => prolong (h z d) t⟩
  h'.at_time 0

theorem cong_order (ha : RapidSym m a) (h : m = l) : RapidSym l a :=
  h ▸ ha

theorem mono_order (ha : RapidSym m a) (h : m ≤ l) : RapidSym l a :=
  fun d => (ha d).mono_order (add_le_add_left h d)

theorem congr (ha : RapidSym m a) (he : Ev (a = c)) : RapidSym m c :=
  fun d => (ha d).congr (he.mono fun h => congrArg ((N ^ d : ℝ) • ·) h)

theorem zero : RapidSym m (fun _ => (0 : E)) :=
  TRapidSym.zero.at_time 0

theorem add (ha : RapidSym m a) (hc : RapidSym m c) : RapidSym m (a + c) :=
  (ha.const_time.add hc.const_time).at_time 0

theorem neg (ha : RapidSym m a) : RapidSym m (-a) :=
  ha.const_time.neg.at_time 0

theorem sub (ha : RapidSym m a) (hc : RapidSym m c) : RapidSym m (a - c) :=
  (ha.const_time.sub hc.const_time).at_time 0

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → PS 3 → E)}
    (h : ∀ i ∈ s, RapidSym m (f i)) :
    RapidSym m (∑ i ∈ s, f i) :=
  fun d => by
    simp only [Finset.smul_sum]
    exact .sum fun i hi => h i hi d

theorem sum_apply {ι : Type*} {s : Finset ι} {f : Hy (ι → PS 3 → E)}
    (h : ∀ i ∈ s, RapidSym m (f i)) :
    RapidSym m (fun z => ∑ i ∈ s, f i z) :=
  (sum (f := f) h).congr (.of_forall (funext fun _ => Finset.sum_apply ..))

theorem shift (ha : RapidSym m a) (d : ℝ) : RapidSym (m + d) ((N ^ d : ℝ) • a) :=
  (ha.const_time.shift d).at_time 0

theorem map (ha : RapidSym m a) (L : E →L[ℝ] F) :
    RapidSym m (fun z => L (a z)) :=
  (ha.const_time.map L).at_time 0

theorem bilinear {b : Hy (PS 3 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (ha : RapidSym m a) (hb : Symb sharp 1 0 l b) :
    RapidSym (m + l) (fun z => L (a z) (b z)) :=
  (ha.const_time.bilinear L (.of_symb hb)).at_time 0

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (PS 3 → R)}

theorem mul (hf : RapidSym m f) (hg : Symb sharp 1 0 l g) :
    RapidSym (m + l) (fun z => f z * g z) :=
  (hf.const_time.mul (.of_symb hg)).at_time 0

theorem mul_left (hf : RapidSym m f) (hg : Symb sharp 1 0 l g) :
    RapidSym (l + m) (fun z => g z * f z) :=
  (hf.const_time.mul_left (.of_symb hg)).at_time 0

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul (hf : RapidSym m f) (ha : Symb sharp 1 0 l a) :
    RapidSym (m + l) (fun z => f z • a z) :=
  (hf.const_time.smul (.of_symb ha)).at_time 0

theorem smul_left (ha : RapidSym m a) (hf : Symb sharp 1 0 l f) :
    RapidSym (l + m) (fun z => f z • a z) :=
  (ha.const_time.smul_left (.of_symb hf)).at_time 0

theorem const_smul (ha : RapidSym m a) (r : R) : RapidSym m (r • a) :=
  (ha.const_time.const_smul r).at_time 0

end

section
variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (PS 3 → (i : ι) → W i)}

theorem apply (hf : RapidSym m f) (i : ι) : RapidSym m (fun z => f z i) :=
  fun d => (hf d).apply i

theorem pi (hf : ∀ i, RapidSym m (fun z => f z i)) : RapidSym m f :=
  fun d => .pi fun i => hf i d

end

section
variable [Fintype I] [Fintype J] [Fintype K]
  {f : Hy (MSym 3 I J)} {g : Hy (MSym 3 K I)}

theorem entry (hf : RapidSym m f) (j : J) (i : I) :
    RapidSym m (fun z => f z j i) :=
  fun d => (hf d).entry j i

theorem matrix (hf : ∀ j i, RapidSym m (fun z => f z j i)) :
    RapidSym m f :=
  fun d => .matrix fun j i => hf j i d

theorem conjTranspose (hf : RapidSym m f) :
    RapidSym m (fun z => (f z)ᴴ) :=
  hf.const_time.conjTranspose.at_time 0

theorem transpose (hf : RapidSym m f) :
    RapidSym m (fun z => (f z)ᵀ) :=
  matrix fun i j => hf.entry j i

theorem mat_mul (hf : RapidSym m f) (hg : Symb sharp 1 0 l g) :
    RapidSym (m + l) (fun z => f z * g z) :=
  (hf.const_time.mat_mul (.of_symb hg)).at_time 0

theorem mat_mul_left (hg : RapidSym l g) (hf : Symb sharp 1 0 m f) :
    RapidSym (m + l) (fun z => f z * g z) :=
  (hg.const_time.mat_mul_left (.of_symb hf)).at_time 0

end

protected theorem px (ha : RapidSym m a) (i : Fin 3) :
    RapidSym m (px i a) :=
  (ha.const_time.px i).at_time 0

protected theorem pξ (ha : RapidSym m a) (i : Fin 3) :
    RapidSym (m - 1) (pξ i a) :=
  (ha.const_time.pξ i).at_time 0

end RapidSym

/-! ## Frequency reflection -/

omit [Freq] in
theorem reflect_symb {n : ℕ} {b : Budget} {ρ δ : ℝ} {a : Hy (PS n → E)}
    (ha : Symb b ρ δ m a) :
    Symb b ρ δ m (fun z => a (z.1, -z.2)) where
  periodic _ := ha.per.mono fun h ξ => h (-ξ)
  jetAt z _ k _ := by
    have hi : JetAt b k 1 (fun h : PS n => h) 0 := .id (.const _)
    have hf := ha.allJet (z.1, -z.2) k
    simp only [brk_neg] at hf
    have he : Ev (0 = ((0 : V n), -(0 : V n))) := .of_forall (by intro; rw [neg_zero]; rfl)
    refine ((hi.fst.prodMk hi.snd.neg).comp_left (hf.congr_point he) (.const _)).congr ?_
    exact .of_forall (.of_forall fun h => by
      simp only [symZoom, zoom, neg_add, brk_neg, smul_neg])

theorem RapidSym.reflect {a : Hy (PS 3 → E)} (ha : RapidSym m a) :
    RapidSym m (fun z => a (z.1, -z.2)) :=
  fun d => reflect_symb (ha d)

/-! ## Covariance symbols -/

theorem Model.qsum_rapid [Fintype I] {X : Indices}
    {s : Hy (Sys I X)} {q : Hy (Spectrum I)} (h : Model s q) :
    TRapidSym 0 (qsum q) :=
  (TRapidSym.sum (s := Finset.univ) (f := q) (fun i _ => h.rapid i)).congr
    (.of_forall (funext fun _ => Finset.sum_apply ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
