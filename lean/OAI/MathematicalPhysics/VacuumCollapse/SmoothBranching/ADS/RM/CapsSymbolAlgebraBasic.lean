module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs
import Mathlib.LinearAlgebra.Matrix.Bilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Symbol estimates: basic operations

Arithmetic for `SymbolAt`, `TorSymbol` and `Symbol`. For `SymbolAt`, also
coordinate derivatives and pullbacks (in particular the rescaled-box
calculus). For `TorSymbol`, derivatives. Further operations on cylinder
symbols in `SymbolAlgebra.API`, as they use geometry of the atlas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter Topology
open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Bilinear products -/

/-- The multiplication in expressions such as the Poisson bracket is
assumed to be continuous bilinear over ℝ. -/
class BracketMul (E F G : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [HMul E F G] : Prop where
  bilinear : ∃ L : E →L[ℝ] F →L[ℝ] G, ∀ x y, L x y = x * y

namespace BracketMul

instance instAlg {R : Type} [NormedRing R] [NormedAlgebra ℝ R] : BracketMul R R R :=
  ⟨ContinuousLinearMap.mul ℝ R, fun _ _ => rfl⟩

theorem smul (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI : HMul ℝ E E := ⟨(· • ·)⟩
    BracketMul ℝ E E :=
  letI : HMul ℝ E E := ⟨(· • ·)⟩
  ⟨ContinuousLinearMap.lsmul ℝ ℝ, fun _ _ => rfl⟩

private theorem of_linear {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [HMul E F G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) (hL : ∀ x y, L x y = x * y) : BracketMul E F G :=
  ⟨(LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap, hL⟩

instance instMatrix {I J K R : Type} [Fintype I] [Fintype J] [Fintype K]
    [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] :
    BracketMul (Matrix I J R) (Matrix J K R) (Matrix I K R) :=
  of_linear (mulLinearMap ℝ) fun _ _ => rfl

end BracketMul

variable {n : ℕ} {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
variable {I J : Type} [Fintype I] [Fintype J] {ι : Type}
variable {b c : Budget} {A B C : Hy ℝ} {m l r : ℝ}

/-! ## At a phase point -/

namespace SymbolAt

variable {x p : Hy (V n)} {f f' : Hy (PS n → E)} {g : Hy (PS n → F)}

theorem box (h : SymbolAt b A m f x p) :
    AllJetAt b (A * brk p ^ m)
      (fun z : PS n => f (x + z.1, p + brk p • z.2)) 0 := by
  unfold SymbolAt at h
  exact h

theorem of_box (h : AllJetAt b (A * brk p ^ m)
    (fun z : PS n => f (x + z.1, p + brk p • z.2)) 0) : SymbolAt b A m f x p := by
  unfold SymbolAt
  exact h

theorem val (h : SymbolAt b A m f x p) : ‖f (x, p)‖ ≲[b] A * brk p ^ m := by
  simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using h.box.val

theorem mono_weight (h : SymbolAt b A m f x p)
    (w : A * brk p ^ m ≲[b] B * brk p ^ l) : SymbolAt b B l f x p :=
  .of_box (h.box.mono w)

theorem mono_budget (h : SymbolAt b A m f x p) (hb : b ≤ c) : SymbolAt c A m f x p :=
  .of_box (h.box.mono_budget hb)

theorem adjust (h : SymbolAt b A m f x p) (w : A ≲[b] B) (hm : m ≤ l) :
    SymbolAt b B l f x p := by
  refine h.mono_weight (w.mul (.of_le (.of_forall (Real.rpow_nonneg (brk_pos _).le _)) ?_))
  exact .of_forall (Real.rpow_le_rpow_of_exponent_le
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))) hm)

theorem mono (h : SymbolAt b A m f x p) (w : A ≲[b] B) : SymbolAt b B m f x p :=
  h.adjust w le_rfl

theorem of_le (h : SymbolAt b A m f x p) (hm : m ≤ l) : SymbolAt b A l f x p :=
  h.adjust .rfl hm

theorem congr (h : SymbolAt b A m f x p) (e : Ev (f' =ᶠ[𝓝 (x, p)] f)) :
    SymbolAt b A m f' x p := by
  refine of_box (h.box.congr ?_)
  filter_upwards [e] with i hi
  refine hi.comp_tendsto ?_
  simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using
    (show ContinuousAt (fun z : PS n => (x + z.1, p + brk p • z.2)) 0 from
      (continuousAt_const.add continuousAt_fst).prodMk
        (continuousAt_const.add (continuousAt_snd.const_smul (brk p)))).tendsto

theorem congr_point {x' p' : Hy (V n)} (h : SymbolAt b A m f x p)
    (e : Ev (x = x')) (d : Ev (p = p')) : SymbolAt b A m f x' p' := by
  refine of_box ((h.box.mono (.of_ev_eq (d.mono fun hi => by rw [hi]))).congr ?_)
  filter_upwards [e, d] with i hi hp
  rw [hi, hp]

theorem of_bound {v : Hy E} (hv : ‖v‖ ≲[b] A * brk p ^ m) :
    SymbolAt b A m (fun _ => v) x p :=
  .of_box (.const hv)

theorem const {v : Hy E} (hv : ‖v‖ ≲[b] A) : SymbolAt b A 0 (fun _ => v) x p :=
  .of_bound (by simpa only [Real.rpow_zero, mul_one])

theorem zero : SymbolAt b A m (fun _ => (0 : E)) x p :=
  .of_box .zero

theorem add (hf : SymbolAt b A m f x p) (hg : SymbolAt b A m f' x p) :
    SymbolAt b A m (fun z => f z + f' z) x p :=
  .of_box (hf.box.add hg.box)

theorem neg (hf : SymbolAt b A m f x p) : SymbolAt b A m (fun z => -f z) x p :=
  .of_box hf.box.neg

theorem sub (hf : SymbolAt b A m f x p) (hg : SymbolAt b A m f' x p) :
    SymbolAt b A m (fun z => f z - f' z) x p :=
  .of_box (hf.box.sub hg.box)

theorem sum {s : Finset ι} {a : Hy (ι → PS n → E)}
    (h : ∀ i ∈ s, SymbolAt b A m (a i) x p) :
    SymbolAt b A m (fun z => ∑ i ∈ s, a i z) x p :=
  .of_box (AllJetAt.sum (f := fun i (z : PS n) => a i (x + z.1, p + brk p • z.2))
    fun i hi => (h i hi).box)

theorem map (L : E →L[ℝ] F) (hf : SymbolAt b A m f x p) :
    SymbolAt b A m (fun z => L (f z)) x p :=
  .of_box (hf.box.map L)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (hf : SymbolAt b A m f x p) (hg : SymbolAt b B l g x p) :
    SymbolAt b (A * B) (m + l) (fun z => L (f z) (g z)) x p :=
  .of_box ((hf.box.bilinear L hg.box).mono (.of_ev_eq (.of_forall (by
    intro i
    rw [Real.rpow_add (brk_pos _), mul_mul_mul_comm]))))

theorem mul [HMul E F G] [BracketMul E F G]
    (hf : SymbolAt b A m f x p) (hg : SymbolAt b B l g x p) :
    SymbolAt b (A * B) (m + l) (fun z => f z * g z) x p := by
  obtain ⟨L, hL⟩ := BracketMul.bilinear (E := E) (F := F) (G := G)
  simpa only [hL] using hf.bilinear L hg

theorem smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {a : Hy (PS n → R)} (ha : SymbolAt b A m a x p) (hg : SymbolAt b B l g x p) :
    SymbolAt b (A * B) (m + l) (fun z => a z • g z) x p :=
  ha.bilinear (ContinuousLinearMap.lsmul ℝ R) hg

theorem apply {a : Hy (PS n → I → E)} (ha : SymbolAt b A m a x p) (i : I) :
    SymbolAt b A m (fun z => a z i) x p :=
  .of_box (ha.box.apply i)

theorem pi {a : Hy (PS n → I → E)}
    (h : ∀ i, SymbolAt b A m (fun z => a z i) x p) : SymbolAt b A m a x p :=
  .of_box (.pi fun i => (h i).box)

theorem entry {a : Hy (PS n → Matrix I J E)}
    (ha : SymbolAt b A m a x p) (i : I) (j : J) :
    SymbolAt b A m (fun z => a z i j) x p :=
  (ha.apply i).apply j

theorem matrix {a : Hy (PS n → Matrix I J E)}
    (h : ∀ i j, SymbolAt b A m (fun z => a z i j) x p) : SymbolAt b A m a x p :=
  pi fun i => pi fun j => h i j

theorem conjTranspose {a : Hy (PS n → Matrix I J ℂ)} (ha : SymbolAt b A m a x p) :
    SymbolAt b A m (fun z => (a z)ᴴ) x p :=
  matrix fun i j => (ha.entry j i).map Complex.conjCLE.toContinuousLinearMap

/-- Test a symbol estimate on an arbitrary parametrization through the
point, which varies at unit scale in position and bracket scale in frequency. -/
theorem pull {u : Hy (F → PS n)} {z : Hy F} (h : SymbolAt b A m f x p)
    (he : Ev (u z = (x, p))) (hx : AllJetAt b 1 (fun w => (u w).1 - x) z)
    (hp : AllJetAt b (brk p) (fun w => (u w).2) z) :
    AllJetAt b (A * brk p ^ m) (fun w => f (u w)) z := by
  have hp₀ : ‖p‖ ≲[b] brk p :=
    .trans (.of_ev_eq (he.mono fun h => by rw [h])) hp.val
  let v : Hy (F → PS n) := fun w => ((u w).1 - x, (brk p)⁻¹ • ((u w).2 - p))
  have hv : AllJetAt b 1 v z :=
    hx.prodMk (((hp.sub (.const hp₀)).const_smul (.refl _)).mono
      (.of_ev_eq (.of_forall (inv_mul_cancel₀ (brk_pos _).ne'))))
  have hz : Ev (0 = v z) := he.mono fun h => by ext <;> simp [v, h]
  refine (hv.comp_left (h.box.congr_point hz)).congr (.of_forall ?_)
  intro i
  refine Eventually.of_forall fun w => ?_
  simp only [v, smul_smul, mul_inv_cancel₀ (brk_pos _).ne', one_smul, add_sub_cancel]

-- Also in Micro.Fourier.Frequency; repeated to reduce imports.

private theorem norm_brk (p : V n) : ‖p‖ ≤ brk p := by
  rw [pi_norm_le_iff_of_nonneg (brk_pos p).le]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (le_add_of_nonneg_of_le zero_le_one ?_)
  exact Finset.single_le_sum (f := fun j => p j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Unscaled jet estimate (weaker at high frequency). -/
theorem unscaled (h : SymbolAt b A m f x p) :
    AllJetAt b (A * brk p ^ m) f (x, p) := by
  let v : Hy (PS n → PS n) := fun z => -(x, p) + z
  have hv : AllJetAt b 1 v (x, p) := by
    refine AllJetAt.comp_add_left (-(x, p)) (.id ?_)
    simpa only [neg_add_cancel, norm_zero] using (show 0 ≲[b] 1 from .zero)
  refine h.pull (u := fun z => z) (.of_forall rfl) ?_ ?_
  · exact hv.fst.congr (.of_forall (.of_forall fun _ => sub_eq_neg_add ..))
  · have h1 : 1 ≲[b] brk p :=
      .of_le (.of_forall zero_le_one) (.of_forall
        (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))))
    have h2 : ‖p‖ ≲[b] brk p :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_brk _))
    exact ((AllJetAt.const h2).add (hv.snd.mono h1)).congr
      (.of_forall (.of_forall fun _ => (add_neg_cancel_left ..).symm))

theorem cd (h : SymbolAt b A m f x p) (k : ℕ) : Ev (ContDiffAt ℝ k f (x, p)) :=
  (h.unscaled k).cd

theorem diff (h : SymbolAt b A m f x p) : Ev (DifferentiableAt ℝ f (x, p)) :=
  (h.cd 1).mono fun hi => hi.differentiableAt (by simp)

private theorem test_id : AllJetAt b 1 (fun z : PS n => z) 0 :=
  .id (by simp only [norm_zero]; exact .zero)

/-- Lift from the base. -/
theorem posOnly {a : Hy (V n → E)} (ha : AllJetAt b A a x) (p : Hy (V n)) :
    SymbolAt b A 0 (fun z => a z.1) x p := by
  apply of_box
  simp only [Real.rpow_zero, mul_one]
  exact test_id.fst.comp_left (AllJetAt.comp_add_left x
    (ha.congr_point (.of_forall (add_zero _).symm)))

/-- Frequency variables. -/
theorem covector : SymbolAt b 1 1 (fun z => z.2) x p := by
  apply of_box
  simp only [Real.rpow_one, one_mul]
  refine (AllJetAt.const (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_brk p)))).add ?_
  simpa only [mul_one] using (test_id (b := b) (n := n)).snd.const_smul (.refl (brk p))

theorem coord (i : Fin n) : SymbolAt b 1 1 (fun z => z.2 i) x p :=
  covector.apply i

/-- Freeze the frequency. -/
theorem freeze (h : SymbolAt b A m f x p) : AllJetAt b (A * brk p ^ m) (fun y => f (y, p)) x :=
  h.unscaled.comp_centered (f := fun y => (y, p)) (by
    let t : Hy (V n → V n) := fun y => -x + y
    have ht : AllJetAt b 1 t x :=
      .comp_add_left _ (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))
    refine (ht.prodMk (AllJetAt.zero (F := V n))).congr
      (.of_forall (.of_forall fun y => Prod.ext (sub_eq_neg_add ..) (sub_self _))))

/-- Apply a change of variables to a symbol. -/
theorem comp {n' : ℕ} {x' p' : Hy (V n')} {u : Hy (PS n' → PS n)}
    (h : SymbolAt b A m f x p)
    (he : Ev (u (x', p') = (x, p)))
    (h₁ : SymbolAt b 1 0 (fun z => (u z).1 - x) x' p')
    (h₂ : SymbolAt b 1 1 (fun z => (u z).2) x' p')
    (hr : brk p' ≐[b] brk p) :
    SymbolAt b A m (fun z => f (u z)) x' p' := by
  apply of_box
  have hh₁ := h₁.box
  have hh₂ := h₂.box
  simp only [Real.rpow_zero, Real.rpow_one, one_mul] at hh₁ hh₂
  refine (h.pull (u := fun z : PS n' => u (x' + z.1, p' + brk p' • z.2)) ?_
    hh₁ (hh₂.mono hr.1)).mono ?_
  · simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using he
  · have hb : b.StdPowers 0 := by
      intro k hk
      obtain ⟨j, e⟩ := std_zero_iff.mp hk
      exact (Budget.PowClosed.const j).of_le (e.mono le_of_eq)
    exact .mul .rfl ((hr.rpow hb (.const m)
      (.of_forall (brk_pos _)) (.of_forall (brk_pos _))).2)

private theorem scaled_fderiv (a : PS n → E) (x p : V n) (t : ℝ) (v : PS n)
    (ha : ContDiffAt ℝ 1 a (x, p)) :
    (fun z : PS n => fderiv ℝ a (x + z.1, p + t • z.2) (v.1, t • v.2)) =ᶠ[𝓝 0]
    (fun z => fderiv ℝ (fun w : PS n => a (x + w.1, p + t • w.2)) z v) := by
  let L : PS n →L[ℝ] PS n := (ContinuousLinearMap.fst ..).prod
    (t • ContinuousLinearMap.snd ..)
  let f := fun w => (x, p) + L w
  have hf (w) : HasFDerivAt f L w := L.hasFDerivAt.const_add _
  have ht : Tendsto f (𝓝 0) (𝓝 (x, p)) := by
    simpa only [f, map_zero, add_zero] using (hf 0).continuousAt.tendsto
  filter_upwards [ht.eventually (ha.eventually (by simp))] with w hw
  change fderiv ℝ a (f w) (L v) = fderiv ℝ (a ∘ f) w v
  rw [((hw.differentiableAt (by simp)).hasFDerivAt.comp _ (hf w)).fderiv]
  rfl

private theorem dscaled (h : SymbolAt b A m f x p) (v : PS n) :
    SymbolAt b A m (fun z => fderiv ℝ f z (v.1, brk p • v.2)) x p := by
  apply of_box
  refine ((h.box.fderiv.clm_apply_const (c := v) (.const ‖v‖)).mono ?_).congr ?_
  · exact .of_ev_eq (.of_forall (one_mul _))
  · exact (h.cd 1).mono fun hi => scaled_fderiv _ _ _ _ _ (by simpa using hi)

/-- Position derivatives cost no order. -/
protected theorem px (h : SymbolAt b A m f x p) (i : Fin n) :
    SymbolAt b A m (px i f) x p := by
  simpa only [smul_zero] using! h.dscaled (Pi.single i 1, 0)

/-- Frequency derivatives lower the order. -/
protected theorem pξ (h : SymbolAt b A m f x p) (i : Fin n) :
    SymbolAt b A (m - 1) (pξ i f) x p := by
  apply of_box
  refine (((h.dscaled (0, Pi.single i 1)).box.const_smul (.refl (brk p)⁻¹)).mono ?_).congr ?_
  · refine .of_ev_eq (.of_forall ?_)
    intro i
    rw [Real.rpow_sub (brk_pos _), Real.rpow_one, div_eq_mul_inv, mul_comm, mul_assoc]
  · refine .of_forall (.of_forall fun z => ?_)
    have he : ((0 : V n), brk p • Pi.single i 1) = brk p • ((0 : V n), Pi.single i 1) :=
      Prod.ext (smul_zero _).symm rfl
    dsimp only
    rw [he, map_smul, inv_smul_smul₀ (brk_pos _).ne']
    rfl

protected theorem pbracket {K : Type} [Fintype K] {a : Hy (MSym n J K)} {d : Hy (MSym n I J)}
    (ha : SymbolAt b A m a x p) (hd : SymbolAt b B l d x p) :
    SymbolAt b (A * B) (m + l - 1) (pbracket a d) x p := by
  unfold Micro.pbracket
  refine sum ?_
  intro i _
  exact (((ha.pξ i).mul (hd.px i)).of_le (by rw [sub_add_eq_add_sub])).sub
    (((ha.px i).mul (hd.pξ i)).of_le (by rw [← add_sub_assoc]))

end SymbolAt

theorem px_eq_pd {a : PS n → E} {z : PS n} (ha : DifferentiableAt ℝ a z) (i : Fin n) :
    px i a z = pd i (fun x => a (x, z.2)) z.1 :=
  (ha.hasFDerivAt.comp (f := fun x => (x, z.2)) z.1
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))).pd.symm

theorem pξ_eq_pd {a : PS n → E} {z : PS n} (ha : DifferentiableAt ℝ a z) (i : Fin n) :
    pξ i a z = pd i (fun p => a (z.1, p)) z.2 :=
  (ha.hasFDerivAt.comp (f := fun p => (z.1, p)) z.2
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).pd.symm

/-! ## Torus -/

namespace TorSymbol

variable {f f' : Hy (PS n → E)} {g : Hy (PS n → F)}

theorem mono_budget (h : TorSymbol b A m f) (hb : b ≤ c) : TorSymbol c A m f :=
  ⟨h.per, fun x p => (h.jet x p).mono_budget hb⟩

theorem adjust (h : TorSymbol b A m f) (w : A ≲[b] B) (hm : m ≤ l) : TorSymbol b B l f :=
  ⟨h.per, fun x p => (h.jet x p).adjust w hm⟩

theorem mono (h : TorSymbol b A m f) (w : A ≲[b] B) : TorSymbol b B m f :=
  h.adjust w le_rfl

theorem of_le (h : TorSymbol b A m f) (hm : m ≤ l) : TorSymbol b A l f :=
  h.adjust .rfl hm

theorem congr (h : TorSymbol b A m f) (e : Ev (f' = f)) : TorSymbol b A m f' := by
  refine ⟨?_, fun x p => (h.jet x p).congr (e.mono fun hi => by rw [hi])⟩
  filter_upwards [e, h.per] with i hi h
  rwa [hi]

theorem const {v : Hy E} (hv : ‖v‖ ≲[b] A) : TorSymbol b A 0 (fun _ => v) (n := n) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ => .const hv⟩

theorem zero : TorSymbol b A m (fun _ => (0 : E)) (n := n) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ => .zero⟩

private theorem op (hf : TorSymbol b A m f) (L : E → F)
    (h : ∀ x p : Hy (V n), SymbolAt b B l (fun z => L (f z)) x p) :
    TorSymbol b B l (fun z => L (f z)) :=
  ⟨hf.per.mono (fun hi p x k => congrArg L (hi p x k)), h⟩

private theorem op₂ (hf : TorSymbol b A m f) (hg : TorSymbol b B l g) (L : E → F → G)
    (h : ∀ x p : Hy (V n), SymbolAt b C r (fun z => L (f z) (g z)) x p) :
    TorSymbol b C r (fun z => L (f z) (g z)) := by
  refine ⟨?_, h⟩
  filter_upwards [hf.per, hg.per] with i hf hg
  exact fun p x k => congrArg₂ L (hf p x k) (hg p x k)

theorem add (hf : TorSymbol b A m f) (hg : TorSymbol b A m f') :
    TorSymbol b A m (fun z => f z + f' z) :=
  hf.op₂ hg _ fun x p => (hf.jet x p).add (hg.jet x p)

theorem neg (hf : TorSymbol b A m f) : TorSymbol b A m (fun z => -f z) :=
  hf.op _ fun x p => (hf.jet x p).neg

theorem sub (hf : TorSymbol b A m f) (hg : TorSymbol b A m f') :
    TorSymbol b A m (fun z => f z - f' z) :=
  hf.op₂ hg _ fun x p => (hf.jet x p).sub (hg.jet x p)

theorem sum {s : Finset ι} {a : Hy (ι → PS n → E)}
    (h : ∀ i ∈ s, TorSymbol b A m (a i)) : TorSymbol b A m (fun z => ∑ i ∈ s, a i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem map (L : E →L[ℝ] F) (hf : TorSymbol b A m f) :
    TorSymbol b A m (fun z => L (f z)) :=
  hf.op _ fun x p => (hf.jet x p).map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (hf : TorSymbol b A m f) (hg : TorSymbol b B l g) :
    TorSymbol b (A * B) (m + l) (fun z => L (f z) (g z)) :=
  hf.op₂ hg (fun v => L v) fun x p => (hf.jet x p).bilinear L (hg.jet x p)

theorem mul [HMul E F G] [BracketMul E F G]
    (hf : TorSymbol b A m f) (hg : TorSymbol b B l g) :
    TorSymbol b (A * B) (m + l) (fun z => f z * g z) :=
  hf.op₂ hg _ fun x p => (hf.jet x p).mul (hg.jet x p)

theorem smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {a : Hy (PS n → R)} (ha : TorSymbol b A m a) (hg : TorSymbol b B l g) :
    TorSymbol b (A * B) (m + l) (fun z => a z • g z) :=
  ha.bilinear (ContinuousLinearMap.lsmul ℝ R) hg

theorem apply {a : Hy (PS n → I → E)} (ha : TorSymbol b A m a) (i : I) :
    TorSymbol b A m (fun z => a z i) :=
  ha.op (· i) fun x p => (ha.jet x p).apply i

theorem pi {a : Hy (PS n → I → E)}
    (h : ∀ i, TorSymbol b A m (fun z => a z i)) : TorSymbol b A m a := by
  refine ⟨?_, fun x p => .pi fun i => (h i).jet x p⟩
  filter_upwards [eventually_all.mpr fun i => (h i).per] with i hi
  exact fun p x k => funext fun j => hi j p x k

theorem entry {a : Hy (PS n → Matrix I J E)} (ha : TorSymbol b A m a) (i : I) (j : J) :
    TorSymbol b A m (fun z => a z i j) :=
  (ha.apply i).apply j

theorem matrix {a : Hy (PS n → Matrix I J E)}
    (h : ∀ i j, TorSymbol b A m (fun z => a z i j)) : TorSymbol b A m a :=
  pi fun i => pi fun j => h i j

theorem conjTranspose {a : Hy (PS n → Matrix I J ℂ)} (ha : TorSymbol b A m a) :
    TorSymbol b A m (fun z => (a z)ᴴ) :=
  matrix fun i j => (ha.entry j i).map Complex.conjCLE.toContinuousLinearMap

theorem covector : TorSymbol b 1 1 (n := n) (fun z => z.2) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ => .covector⟩

theorem coord (i : Fin n) : TorSymbol b 1 1 (fun z => z.2 i) :=
  covector.apply i

theorem posOnly {a : Hy (V n → E)} (ha : Ev (TPer a))
    (h : ∀ x : Hy (V n), AllJetAt b A a x) :
    TorSymbol b A 0 (fun z => a z.1) :=
  ⟨ha.mono fun hi _ => hi, fun x p => .posOnly (h x) p⟩

theorem freeze (h : TorSymbol b A m f) (p : Hy (V n)) :
    TorSymbol b (A * brk p ^ m) 0 (fun z => f (z.1, p)) :=
  posOnly (a := fun y => f (y, p)) (h.per.mono fun hi => hi p) fun x => (h.jet x p).freeze

private theorem per_deriv (h : TorSymbol b A m f) (v : PS n) :
    Ev (∀ p, TPer (fun x => fderiv ℝ f (x, p) v)) := by
  filter_upwards [h.per] with i hi
  intro p x k
  have e : (fun z => f (z + (grid k, 0))) = f := by
    funext ⟨y, q⟩
    change f (y + grid k, q + 0) = f (y, q)
    rw [add_zero]
    exact hi q y k
  dsimp only
  rw [show (x + grid k, p) = (x, p) + (grid k, 0) from
    Prod.ext rfl (add_zero p).symm, ← fderiv_comp_add_right, e]

protected theorem px (h : TorSymbol b A m f) (i : Fin n) : TorSymbol b A m (px i f) :=
  ⟨h.per_deriv _, fun x p => (h.jet x p).px i⟩

protected theorem pξ (h : TorSymbol b A m f) (i : Fin n) : TorSymbol b A (m - 1) (pξ i f) :=
  ⟨h.per_deriv _, fun x p => (h.jet x p).pξ i⟩

protected theorem pbracket {K : Type} [Fintype K] {a : Hy (MSym n J K)} {d : Hy (MSym n I J)}
    (ha : TorSymbol b A m a) (hd : TorSymbol b B l d) :
    TorSymbol b (A * B) (m + l - 1) (pbracket a d) := by
  unfold Micro.pbracket
  refine sum ?_
  intro i _
  exact (((ha.pξ i).mul (hd.px i)).of_le (by rw [sub_add_eq_add_sub])).sub
    (((ha.px i).mul (hd.pξ i)).of_le (by rw [← add_sub_assoc]))

/-- At unit cost, the torus notion of symbol agrees with that in the torus
PDO API (at parameters (1, 0)). -/
theorem unit_iff : TorSymbol b 1 m f ↔ Symb b 1 0 m f := by
  constructor
  · intro h
    refine ⟨fun _ => h.per, fun z _ j _ => ?_⟩
    simpa only [symZoom, zoom, neg_zero, Real.rpow_zero, one_smul, Real.rpow_one, one_mul] using
      (h.jet z.1 z.2).box j
  · intro h
    refine ⟨h.periodic trivial, fun x p => .of_box fun j => ?_⟩
    simpa only [symZoom, zoom, neg_zero, Real.rpow_zero, one_smul, Real.rpow_one, one_mul] using
      h.jetAt (x, p) trivial j le_top

/-- Factor out the size to reduce to unit cost, even in the degenerate case. -/
theorem factor (h : TorSymbol b A m f) :
    ∃ a : Hy (PS n → E), TorSymbol b 1 m a ∧ Ev (f = A • a) := by
  rcases ev_or.mp (show Ev (A = 0 ∨ A ≠ 0) from .of_forall (Classical.em _)) with hA | hA
  · have hv : Ev (∀ z, f z = 0) := ev_forall.mpr fun z => by
      obtain ⟨D, _, _, hd⟩ := (h.jet z.1 z.2).val
      filter_upwards [hd, hA] with i hd hi
      rw [hi, zero_mul, abs_zero, mul_zero, abs_norm] at hd
      exact norm_le_zero_iff.mp hd
    refine ⟨0, zero, ?_⟩
    filter_upwards [hv] with i hi
    rw [smul_zero]
    exact funext hi
  · refine ⟨A⁻¹ • f, ?_, hA.mono fun hi => (smul_inv_smul₀ hi _).symm⟩
    have hinv : ‖A⁻¹‖ ≲[b] A⁻¹ := Budget.Bound.rfl.abs
    exact ((const hinv).smul h).adjust
      (.of_ev_eq (hA.mono fun hi => inv_mul_cancel₀ hi)) (zero_add m).le

end TorSymbol

/-! ## Cylinder -/

namespace Symbol

variable [HPeriod] {f f' : Hy (ESU → V 4 → E)} {g : Hy (ESU → V 4 → F)}

theorem mono_budget (h : Symbol b A m f) (hb : b ≤ c) : Symbol c A m f :=
  ⟨h.per, fun s x p hx hp => (h.jet s x p hx hp).mono_budget hb⟩

theorem adjust (h : Symbol b A m f) (w : A ≲[b] B) (hm : m ≤ l) : Symbol b B l f :=
  ⟨h.per, fun s x p hx hp => (h.jet s x p hx hp).adjust w hm⟩

theorem mono (h : Symbol b A m f) (w : A ≲[b] B) : Symbol b B m f :=
  h.adjust w le_rfl

theorem of_le (h : Symbol b A m f) (hm : m ≤ l) : Symbol b A l f :=
  h.adjust .rfl hm

theorem congr (h : Symbol b A m f) (e : Ev (f' = f)) : Symbol b A m f' := by
  refine ⟨?_, fun s x p hx hp => (h.jet s x p hx hp).congr (e.mono fun hi => by rw [hi])⟩
  filter_upwards [e, h.per] with i hi h
  rwa [hi]

theorem const {v : Hy E} (hv : ‖v‖ ≲[b] A) : Symbol b A 0 (fun _ _ => v) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ _ _ _ => .const hv⟩

theorem zero : Symbol b A m (fun _ _ => (0 : E)) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ _ _ _ => .zero⟩

private theorem op (hf : Symbol b A m f) (L : E → F)
    (h : ∀ (s : Hy Patch) (x p : Hy (V 4)), Ev (‖x‖ ≤ 1 / 4) → Ev (1 < ‖p‖) →
      SymbolAt b B l (fun z => L (f (s.pt z.1) z.2)) x p) :
    Symbol b B l (fun q p => L (f q p)) :=
  ⟨hf.per.mono (fun hi p hp q => congrArg L (hi p hp q)), h⟩

private theorem op₂ (hf : Symbol b A m f) (hg : Symbol b B l g) (L : E → F → G)
    (h : ∀ (s : Hy Patch) (x p : Hy (V 4)), Ev (‖x‖ ≤ 1 / 4) → Ev (1 < ‖p‖) →
      SymbolAt b C r (fun z => L (f (s.pt z.1) z.2) (g (s.pt z.1) z.2)) x p) :
    Symbol b C r (fun q p => L (f q p) (g q p)) := by
  refine ⟨?_, h⟩
  filter_upwards [hf.per, hg.per] with i hf hg
  exact fun p hp q => congrArg₂ L (hf p hp q) (hg p hp q)

theorem add (hf : Symbol b A m f) (hg : Symbol b A m f') :
    Symbol b A m (fun q p => f q p + f' q p) :=
  hf.op₂ hg _ fun s x p hx hp => (hf.jet s x p hx hp).add (hg.jet s x p hx hp)

theorem neg (hf : Symbol b A m f) : Symbol b A m (fun q p => -f q p) :=
  hf.op _ fun s x p hx hp => (hf.jet s x p hx hp).neg

theorem sub (hf : Symbol b A m f) (hg : Symbol b A m f') :
    Symbol b A m (fun q p => f q p - f' q p) :=
  hf.op₂ hg _ fun s x p hx hp => (hf.jet s x p hx hp).sub (hg.jet s x p hx hp)

theorem sum {s : Finset ι} {a : Hy (ι → ESU → V 4 → E)}
    (h : ∀ i ∈ s, Symbol b A m (a i)) : Symbol b A m (fun q p => ∑ i ∈ s, a i q p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem map (L : E →L[ℝ] F) (hf : Symbol b A m f) :
    Symbol b A m (fun q p => L (f q p)) :=
  hf.op _ fun s x p hx hp => (hf.jet s x p hx hp).map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Symbol b A m f) (hg : Symbol b B l g) :
    Symbol b (A * B) (m + l) (fun q p => L (f q p) (g q p)) :=
  hf.op₂ hg (fun v => L v) fun s x p hx hp => (hf.jet s x p hx hp).bilinear L (hg.jet s x p hx hp)

theorem mul [HMul E F G] [BracketMul E F G]
    (hf : Symbol b A m f) (hg : Symbol b B l g) :
    Symbol b (A * B) (m + l) (fun q p => f q p * g q p) :=
  hf.op₂ hg _ fun s x p hx hp => (hf.jet s x p hx hp).mul (hg.jet s x p hx hp)

theorem smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {a : Hy (ESU → V 4 → R)} (ha : Symbol b A m a) (hg : Symbol b B l g) :
    Symbol b (A * B) (m + l) (fun q p => a q p • g q p) :=
  ha.bilinear (ContinuousLinearMap.lsmul ℝ R) hg

theorem apply {a : Hy (ESU → V 4 → I → E)} (ha : Symbol b A m a) (i : I) :
    Symbol b A m (fun q p => a q p i) :=
  ha.op (· i) fun s x p hx hp => (ha.jet s x p hx hp).apply i

theorem pi {a : Hy (ESU → V 4 → I → E)}
    (h : ∀ i, Symbol b A m (fun q p => a q p i)) : Symbol b A m a := by
  refine ⟨?_, fun s x p hx hp => .pi fun i => (h i).jet s x p hx hp⟩
  filter_upwards [eventually_all.mpr fun i => (h i).per] with i hi
  exact fun p hp q => funext fun j => hi j p hp q

theorem entry {a : Hy (ESU → V 4 → Matrix I J E)} (ha : Symbol b A m a) (i : I) (j : J) :
    Symbol b A m (fun q p => a q p i j) :=
  (ha.apply i).apply j

theorem matrix {a : Hy (ESU → V 4 → Matrix I J E)}
    (h : ∀ i j, Symbol b A m (fun q p => a q p i j)) : Symbol b A m a :=
  pi fun i => pi fun j => h i j

theorem conjTranspose {a : Hy (ESU → V 4 → Matrix I J ℂ)} (ha : Symbol b A m a) :
    Symbol b A m (fun q p => (a q p)ᴴ) :=
  matrix fun i j => (ha.entry j i).map Complex.conjCLE.toContinuousLinearMap

theorem covector : Symbol b 1 1 (fun _ p => p) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ _ _ _ => .covector⟩

theorem coord (i : Fin 4) : Symbol b 1 1 (fun _ p => p i) :=
  covector.apply i

theorem congr_high (h : Symbol b A m f) (e : Ev (∀ q p, 1 < ‖p‖ → f' q p = f q p)) :
    Symbol b A m f' := by
  constructor
  · filter_upwards [h.per, e] with i hi he
    exact fun p hp q => by
      dsimp only
      rw [he _ _ hp, he _ _ hp]
      exact hi p hp q
  · intro s x p hx hp
    refine (h.jet s x p hx hp).congr ?_
    filter_upwards [e, hp] with i hi hp
    have ht : ∀ᶠ z in 𝓝 (x, p), 1 < ‖z.2‖ := continuousAt_snd.norm.eventually (lt_mem_nhds hp)
    exact ht.mono fun z hz => hi _ _ hz

theorem posOnly {a : Hy (ESU → E)} (ha : Ev (Per a))
    (h : ∀ (s : Hy Patch) (x : Hy (V 4)), Ev (‖x‖ ≤ 1 / 4) →
      AllJetAt b A (fun y => a (s.pt y)) x) :
    Symbol b A 0 (fun q _ => a q) :=
  ⟨ha.mono fun hi _ _ => hi, fun s x p hx _ => .posOnly (h s x hx) p⟩

protected theorem pd (h : Symbol b A m f) (i : Fin 4) :
    Symbol b A (m - 1) (fun q => pd i (f q)) := by
  constructor
  · filter_upwards [h.per] with j hj
    intro p hp q
    refine (Filter.EventuallyEq.pd ?_ i).eq_of_nhds
    have ht : ∀ᶠ y in 𝓝 p, 1 < ‖y‖ := continuousAt_id.norm.eventually (lt_mem_nhds hp)
    exact ht.mono fun y hy => hj y hy q
  · intro s x p hx hp
    have ha := h.jet s x p hx hp
    refine (ha.pξ i).congr ?_
    filter_upwards [ha.cd 1] with j hj
    refine (hj.eventually (by simp)).mono fun z hz => ?_
    exact (pξ_eq_pd (hz.differentiableAt (by simp)) i).symm

end Symbol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
