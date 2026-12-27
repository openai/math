module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageOps

/-! Smooth maps with Euclidean target. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

section

variable (M)

/-- Shorthand for `M.D (Room E) f x` with codomain `E`. -/
abbrev dv (f : X → E) (x : X) : M.Tx x →ₗ[ℝ] E := M.D (Room E) f x

theorem D_eq_dv (f : X → E) (x : X) : M.D (Room E) f x = M.dv f x := rfl

theorem DTo_eq_dv (f : X → E) (x : X) (y : E) :
    M.DTo (Room E) f x y = M.dv f x := rfl

theorem dv_room (a : E → F) (x : E) :
    (Room E).dv a x = (fderiv ℝ a x).toLinearMap := rfl

theorem dv_congr {f g : X → E} (he : f =ᶠ[𝓝 x] g) : M.dv f x = M.dv g x :=
  M.D_congr he

theorem dv_const (c : E) (x : X) : M.dv (fun _ => c) x = 0 :=
  M.D_const (Room E) c x

variable {M}

theorem SmoothAt.dv_trans {f : X → Y} {p : Y → E}
    (hf : M.SmoothAt N f x) (hp : N.SmoothAt (Room E) p (f x)) :
    M.dv (fun x => p (f x)) x = N.dv p (f x) ∘ₗ M.D N f x :=
  hf.D_trans hp

theorem SmoothAt.dv_trans_of_eq {f : X → Y} {p : Y → E}
    (hf : M.SmoothAt N f x) (hp : N.SmoothAt (Room E) p y) (he : f x = y) :
    M.dv (fun x => p (f x)) x = N.dv p y ∘ₗ M.DTo N f x y :=
  (hf.DTo_trans hp he rfl :)

theorem SmoothAt.dv_chain {f : X → E} {p : E → F}
    (hf : M.SmoothAt (Room E) f x) (hp : (Room E).SmoothAt (Room F) p (f x)) :
    M.dv (fun x => p (f x)) x = (fderiv ℝ p (f x)).toLinearMap ∘ₗ M.dv f x :=
  hf.D_trans hp

variable {f : X → E} {g : X → F} {p : E → F} {q : E × F → G}

/-- Postcompose with an ordinary C∞ map. -/
theorem SmoothAt.post (hf : M.SmoothAt (Room E) f x) (hp : ContDiff ℝ ∞ p) :
    M.SmoothAt (Room F) (fun x => p (f x)) x :=
  hf.trans ((smooth_room_iff.mpr hp) _)

theorem Smooth.post (hf : M.Smooth (Room E) f) (hp : ContDiff ℝ ∞ p) :
    M.Smooth (Room F) (fun x => p (f x)) :=
  fun x => (hf x).post hp

/-- Pair of room-valued maps, targeting a `Room` (rather than defeq `Stage.prod`). -/
theorem SmoothAt.pair (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room F) g x) :
    M.SmoothAt (Room (E × F)) (fun x => (f x, g x)) x :=
  hf.prodMk hg

theorem Smooth.pair (hf : M.Smooth (Room E) f) (hg : M.Smooth (Room F) g) :
    M.Smooth (Room (E × F)) (fun x => (f x, g x)) :=
  hf.prodMk hg

theorem SmoothAt.dv_pair (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room F) g x) :
    M.dv (fun x => (f x, g x)) x = (M.dv f x).prod (M.dv g x) :=
  hf.D_prodMk hg

theorem SmoothAt.post₂ (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room F) g x)
    (hq : ContDiff ℝ ∞ q) :
    M.SmoothAt (Room G) (fun x => q (f x, g x)) x :=
  (hf.pair hg).post hq

theorem Smooth.post₂ (hf : M.Smooth (Room E) f) (hg : M.Smooth (Room F) g)
    (hq : ContDiff ℝ ∞ q) :
    M.Smooth (Room G) (fun x => q (f x, g x)) :=
  (hf.pair hg).post hq

theorem SmoothAt.linear (hf : M.SmoothAt (Room E) f x) (L : E →ₗ[ℝ] F) :
    M.SmoothAt (Room F) (fun x => L (f x)) x :=
  hf.trans (smooth_linear L _)

theorem Smooth.linear (hf : M.Smooth (Room E) f) (L : E →ₗ[ℝ] F) :
    M.Smooth (Room F) (fun x => L (f x)) :=
  hf.trans (smooth_linear L)

theorem SmoothAt.dv_linear (hf : M.SmoothAt (Room E) f x) (L : E →ₗ[ℝ] F) :
    M.dv (fun x => L (f x)) x = L ∘ₗ M.dv f x := by
  rw [hf.dv_trans (smooth_linear L _), dv, D_linear]

theorem SmoothAt.clm (hf : M.SmoothAt (Room E) f x) (L : E →L[ℝ] F) :
    M.SmoothAt (Room F) (fun x => L (f x)) x :=
  hf.linear L.toLinearMap

theorem Smooth.clm (hf : M.Smooth (Room E) f) (L : E →L[ℝ] F) :
    M.Smooth (Room F) (fun x => L (f x)) :=
  hf.linear L.toLinearMap

theorem SmoothAt.dv_clm (hf : M.SmoothAt (Room E) f x) (L : E →L[ℝ] F) :
    M.dv (fun x => L (f x)) x = L.toLinearMap ∘ₗ M.dv f x :=
  hf.dv_linear L.toLinearMap

end

section Add

variable {f g : X → E}

theorem SmoothAt.add (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room E) g x) :
    M.SmoothAt (Room E) (fun x => f x + g x) x :=
  (hf.post₂ hg contDiff_add :)

theorem Smooth.add (hf : M.Smooth (Room E) f) (hg : M.Smooth (Room E) g) :
    M.Smooth (Room E) (fun x => f x + g x) :=
  fun x => (hf x).add (hg x)

theorem SmoothAt.dv_add (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room E) g x) :
    M.dv (fun x => f x + g x) x = M.dv f x + M.dv g x := by
  have h := (hf.pair hg).dv_linear (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)
  rw [hf.dv_pair hg] at h
  exact h

theorem SmoothAt.neg (hf : M.SmoothAt (Room E) f x) :
    M.SmoothAt (Room E) (fun x => -f x) x :=
  (hf.post contDiff_neg :)

theorem Smooth.neg (hf : M.Smooth (Room E) f) :
    M.Smooth (Room E) (fun x => -f x) :=
  fun x => (hf x).neg

theorem SmoothAt.dv_neg (hf : M.SmoothAt (Room E) f x) :
    M.dv (fun x => -f x) x = -M.dv f x :=
  (hf.dv_linear (-LinearMap.id : E →ₗ[ℝ] E) :)

theorem SmoothAt.sub (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room E) g x) :
    M.SmoothAt (Room E) (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Smooth.sub (hf : M.Smooth (Room E) f) (hg : M.Smooth (Room E) g) :
    M.Smooth (Room E) (fun x => f x - g x) :=
  fun x => (hf x).sub (hg x)

theorem SmoothAt.dv_sub (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room E) g x) :
    M.dv (fun x => f x - g x) x = M.dv f x - M.dv g x := by
  simp only [sub_eq_add_neg, hf.dv_add hg.neg, hg.dv_neg]

variable {ι : Type*} {s : Finset ι} {a : ι → X → E}

theorem SmoothAt.sum (ha : ∀ i ∈ s, M.SmoothAt (Room E) (a i) x) :
    M.SmoothAt (Room E) (fun x => ∑ i ∈ s, a i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact M.smoothAt_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem Smooth.sum (ha : ∀ i ∈ s, M.Smooth (Room E) (a i)) :
    M.Smooth (Room E) (fun x => ∑ i ∈ s, a i x) :=
  fun x => SmoothAt.sum fun i hi => ha i hi x

theorem SmoothAt.dv_sum (ha : ∀ i ∈ s, M.SmoothAt (Room E) (a i) x) :
    M.dv (fun x => ∑ i ∈ s, a i x) x = ∑ i ∈ s, M.dv (a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := fun j (hj : j ∈ s) => ha j (Finset.mem_insert_of_mem hj)
    rw [(ha i (by simp)).dv_add (SmoothAt.sum h), ih h]

end Add

section Bilinear

omit [FiniteDimensional ℝ G] in
private theorem bounded (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    IsBoundedBilinearMap ℝ (fun p : E × F => B p.1 p.2) :=
  (LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)).isBoundedBilinearMap

variable {f : X → E} {g : X → F}

theorem SmoothAt.bilinear (hf : M.SmoothAt (Room E) f x)
    (hg : M.SmoothAt (Room F) g x) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    M.SmoothAt (Room G) (fun x => B (f x) (g x)) x :=
  (hf.post₂ hg (bounded B).contDiff :)

theorem Smooth.bilinear (hf : M.Smooth (Room E) f)
    (hg : M.Smooth (Room F) g) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    M.Smooth (Room G) (fun x => B (f x) (g x)) :=
  fun x => (hf x).bilinear (hg x) B

theorem SmoothAt.dv_bilinear (hf : M.SmoothAt (Room E) f x)
    (hg : M.SmoothAt (Room F) g x) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (v : M.Tx x) :
    M.dv (fun x => B (f x) (g x)) x v =
      B (M.dv f x v) (g x) + B (f x) (M.dv g x v) := by
  have h := (hf.pair hg).dv_chain (smooth_room_iff.mpr (bounded B).contDiff _)
  rw [((bounded B).hasFDerivAt _).fderiv, hf.dv_pair hg] at h
  rw [add_comm]
  exact LinearMap.congr_fun h v

end Bilinear

section Mul

variable [Mul E] [LeftDistribClass E] [RightDistribClass E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
variable {f g : X → E}

private def mulB : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (· * ·)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)

theorem SmoothAt.mul (hf : M.SmoothAt (Room E) f x) (hg : M.SmoothAt (Room E) g x) :
    M.SmoothAt (Room E) (fun x => f x * g x) x :=
  hf.bilinear hg mulB

theorem Smooth.mul (hf : M.Smooth (Room E) f) (hg : M.Smooth (Room E) g) :
    M.Smooth (Room E) (fun x => f x * g x) :=
  fun x => (hf x).mul (hg x)

theorem SmoothAt.dv_mul (hf : M.SmoothAt (Room E) f x)
    (hg : M.SmoothAt (Room E) g x) (v : M.Tx x) :
    M.dv (fun x => f x * g x) x v = M.dv f x v * g x + f x * M.dv g x v :=
  hf.dv_bilinear hg mulB v

end Mul

section SMul

variable {R : Type} [NormedRing R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [Module R E] [IsScalarTower ℝ R E] [SMulCommClass ℝ R E]
variable {a : X → R} {f : X → E}

private def smulB : R →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (· • ·)
    (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => (smul_comm _ _ _).symm)

theorem SmoothAt.smul (ha : M.SmoothAt (Room R) a x) (hf : M.SmoothAt (Room E) f x) :
    M.SmoothAt (Room E) (fun x => a x • f x) x :=
  ha.bilinear hf smulB

theorem Smooth.smul (ha : M.Smooth (Room R) a) (hf : M.Smooth (Room E) f) :
    M.Smooth (Room E) (fun x => a x • f x) :=
  fun x => (ha x).smul (hf x)

theorem SmoothAt.dv_smul (ha : M.SmoothAt (Room R) a x)
    (hf : M.SmoothAt (Room E) f x) (v : M.Tx x) :
    M.dv (fun x => a x • f x) x v = M.dv a x v • f x + a x • M.dv f x v :=
  ha.dv_bilinear hf smulB v

end SMul

section const_smul

variable {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E] {f : X → E}

theorem SmoothAt.const_smul (hf : M.SmoothAt (Room E) f x) (c : R) :
    M.SmoothAt (Room E) (fun x => c • f x) x :=
  hf.linear (c • (LinearMap.id : E →ₗ[ℝ] E))

theorem Smooth.const_smul (hf : M.Smooth (Room E) f) (c : R) :
    M.Smooth (Room E) (fun x => c • f x) :=
  fun x => (hf x).const_smul c

theorem SmoothAt.dv_const_smul (hf : M.SmoothAt (Room E) f x) (c : R) :
    M.dv (fun x => c • f x) x = c • M.dv f x :=
  hf.dv_linear (c • (LinearMap.id : E →ₗ[ℝ] E))

end const_smul

section Pow

variable [Monoid E] [LeftDistribClass E] [RightDistribClass E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
variable {f : X → E}

theorem SmoothAt.pow (hf : M.SmoothAt (Room E) f x) (n : ℕ) :
    M.SmoothAt (Room E) (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact M.smoothAt_const _
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Smooth.pow (hf : M.Smooth (Room E) f) (n : ℕ) :
    M.Smooth (Room E) (fun x => f x ^ n) :=
  fun x => (hf x).pow n

end Pow

section Prod

variable [CommMonoid E] [LeftDistribClass E] [RightDistribClass E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
variable {ι : Type*} {s : Finset ι} {a : ι → X → E}

theorem SmoothAt.prod (ha : ∀ i ∈ s, M.SmoothAt (Room E) (a i) x) :
    M.SmoothAt (Room E) (fun x => ∏ i ∈ s, a i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact M.smoothAt_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ha i (by simp)).mul (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem Smooth.prod (ha : ∀ i ∈ s, M.Smooth (Room E) (a i)) :
    M.Smooth (Room E) (fun x => ∏ i ∈ s, a i x) :=
  fun x => SmoothAt.prod fun i hi => ha i hi x

end Prod

section Field

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
variable {f g : X → K}

theorem SmoothAt.inv (hf : M.SmoothAt (Room K) f x) (h : f x ≠ 0) :
    M.SmoothAt (Room K) (fun x => (f x)⁻¹) x := by
  have hh : (Room K).SmoothAt (Room K) (fun a => a⁻¹) (f x) :=
    smoothAt_room_iff.mpr ((eventually_ne_nhds h).mono fun _ h => contDiffAt_inv _ h)
  exact hf.trans hh

theorem Smooth.inv (hf : M.Smooth (Room K) f) (h : ∀ x, f x ≠ 0) :
    M.Smooth (Room K) (fun x => (f x)⁻¹) :=
  fun x => (hf x).inv (h x)

theorem SmoothAt.div (hf : M.SmoothAt (Room K) f x)
    (hg : M.SmoothAt (Room K) g x) (h : g x ≠ 0) :
    M.SmoothAt (Room K) (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem Smooth.div (hf : M.Smooth (Room K) f)
    (hg : M.Smooth (Room K) g) (h : ∀ x, g x ≠ 0) :
    M.Smooth (Room K) (fun x => f x / g x) :=
  fun x => (hf x).div (hg x) (h x)

theorem SmoothAt.dv_inv (hf : M.SmoothAt (Room K) f x) (h : f x ≠ 0) (v : M.Tx x) :
    M.dv (fun x => (f x)⁻¹) x v = -(M.dv f x v) / (f x) ^ 2 := by
  have he : (fun x => f x * (f x)⁻¹) =ᶠ[𝓝 x] (fun _ => 1) :=
    (hf.continuousAt.eventually (eventually_ne_nhds h)).mono fun _ => mul_inv_cancel₀
  have hh := hf.dv_mul (hf.inv h) v
  rw [M.dv_congr he, dv_const, LinearMap.zero_apply] at hh
  rw [eq_div_iff (pow_ne_zero 2 h)]
  linear_combination -f x * hh - M.dv f x v * mul_inv_cancel₀ h

theorem SmoothAt.dv_div (hf : M.SmoothAt (Room K) f x)
    (hg : M.SmoothAt (Room K) g x) (h : g x ≠ 0) (v : M.Tx x) :
    M.dv (fun x => f x / g x) x v =
      (M.dv f x v * g x - f x * M.dv g x v) / (g x)^2 := by
  simp only [div_eq_mul_inv]
  rw [hf.dv_mul (hg.inv h), hg.dv_inv h]
  field_simp
  ring

end Field

section Pi

variable {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]
  {f : X → ∀ i, V i}

theorem SmoothAt.apply (hf : M.SmoothAt (Room (∀ i, V i)) f x) (i : ι) :
    M.SmoothAt (Room (V i)) (fun x => f x i) x :=
  hf.linear (LinearMap.proj i)

theorem Smooth.apply (hf : M.Smooth (Room (∀ i, V i)) f) (i : ι) :
    M.Smooth (Room (V i)) (fun x => f x i) :=
  fun x => (hf x).apply i

theorem SmoothAt.pi (h : ∀ i, M.SmoothAt (Room (V i)) (fun x => f x i) x) :
    M.SmoothAt (Room (∀ i, V i)) f x := by
  have hh := eventually_all.mpr fun i => (h i).eventually
  refine ⟨hh.mono fun y hy => ?_⟩
  exact ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt,
    (contDiffAt_pi (Φ := f ∘ M.param y)).mpr fun i => (hy i).room_target⟩

theorem Smooth.pi (h : ∀ i, M.Smooth (Room (V i)) (fun x => f x i)) :
    M.Smooth (Room (∀ i, V i)) f :=
  fun x => SmoothAt.pi fun i => h i x

theorem smoothAt_pi_iff :
    M.SmoothAt (Room (∀ i, V i)) f x ↔
      ∀ i, M.SmoothAt (Room (V i)) (fun x => f x i) x :=
  ⟨SmoothAt.apply, SmoothAt.pi⟩

theorem smooth_pi_iff :
    M.Smooth (Room (∀ i, V i)) f ↔
      ∀ i, M.Smooth (Room (V i)) (fun x => f x i) :=
  ⟨Smooth.apply, Smooth.pi⟩

theorem SmoothAt.dv_apply (hf : M.SmoothAt (Room (∀ i, V i)) f x)
    (i : ι) (v : M.Tx x) :
    M.dv (fun x => f x i) x v = M.dv f x v i :=
  (LinearMap.congr_fun (hf.dv_linear (LinearMap.proj i)) v :)

end Pi

section clm

variable {a : X → E →L[ℝ] F} {f : X → E}

private def applyB : (E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.toContinuousLinearMap.symm.toLinearMap

theorem SmoothAt.clm_apply (ha : M.SmoothAt (Room (E →L[ℝ] F)) a x)
    (hf : M.SmoothAt (Room E) f x) :
    M.SmoothAt (Room F) (fun x => a x (f x)) x :=
  ha.bilinear hf applyB

theorem Smooth.clm_apply (ha : M.Smooth (Room (E →L[ℝ] F)) a)
    (hf : M.Smooth (Room E) f) :
    M.Smooth (Room F) (fun x => a x (f x)) :=
  fun x => (ha x).clm_apply (hf x)

theorem SmoothAt.dv_clm_apply (ha : M.SmoothAt (Room (E →L[ℝ] F)) a x)
    (hf : M.SmoothAt (Room E) f x) (v : M.Tx x) :
    M.dv (fun x => a x (f x)) x v =
      M.dv a x v (f x) + a x (M.dv f x v) :=
  ha.dv_bilinear hf applyB v

end clm

/-- A separating family of linear maps has a finite separating subfamily.
Used to test smoothness (or holomorphicity). -/
theorem finite_detect {K A ι : Type} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A]
    {B : ι → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    (L : ∀ i, A →ₗ[K] B i) (hL : ∀ a, (∀ i, L i a = 0) → a = 0) :
    ∃ s : Finset ι, Injective (LinearMap.pi fun i : s => L i) := by
  classical
  let p (s : Finset ι) := LinearMap.pi fun i : s => L i
  let n (s : Finset ι) := Module.finrank K (p s).ker
  obtain ⟨s, hs⟩ : ∃ s, ∀ t, n s ≤ n t := by
    obtain ⟨s, -, hs⟩ := (measure n).wf.has_min univ univ_nonempty
    exact ⟨s, fun t => not_lt.mp (hs t trivial)⟩
  refine ⟨s, (injective_iff_map_eq_zero (p s)).mpr fun a ha => hL a fun i => ?_⟩
  have he : (p (insert i s)).ker = (p s).ker := by
    apply Submodule.eq_of_le_of_finrank_le _ (hs _)
    intro a ha
    apply LinearMap.mem_ker.mpr
    funext j
    exact congrFun (LinearMap.mem_ker.mp ha) ⟨j, Finset.mem_insert_of_mem j.2⟩
  have hh : a ∈ (p (insert i s)).ker := he.symm ▸ LinearMap.mem_ker.mpr ha
  exact congrFun (LinearMap.mem_ker.mp hh) ⟨i, by simp⟩

theorem smoothAt_linear_iff (L : E →ₗ[ℝ] F) (hL : Injective L)
    {f : X → E} :
    M.SmoothAt (Room F) (fun x => L (f x)) x ↔ M.SmoothAt (Room E) f x := by
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  exact ⟨fun h => (h.linear g).congr (.of_forall fun x => LinearMap.congr_fun hg (f x)),
    (·.linear L)⟩

/-- Smoothness can be tested by any family of linear images separating points. -/
theorem smoothAt_detect {ι : Type} {V : ι → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    (L : ∀ i, E →ₗ[ℝ] V i) (hL : ∀ a, (∀ i, L i a = 0) → a = 0)
    {f : X → E} (h : ∀ i, M.SmoothAt (Room (V i)) (fun x => L i (f x)) x) :
    M.SmoothAt (Room E) f x := by
  obtain ⟨s, hs⟩ := finite_detect L hL
  exact (smoothAt_linear_iff _ hs).mp (SmoothAt.pi fun i => h i)

theorem smoothAt_clm_iff {f : X → E →L[ℝ] F} :
    M.SmoothAt (Room (E →L[ℝ] F)) f x ↔
      ∀ v, M.SmoothAt (Room F) (fun x => f x v) x := by
  refine ⟨fun h v => h.clm_apply (M.smoothAt_const _), fun h => ?_⟩
  exact smoothAt_detect (fun v => (ContinuousLinearMap.apply ℝ F v).toLinearMap)
    (fun _ h => ContinuousLinearMap.ext fun v => h v) h

protected theorem SmoothAt.fderiv {f : E → F} {x : E}
    (hf : (Room E).SmoothAt (Room F) f x) :
    (Room E).SmoothAt (Room (E →L[ℝ] F)) (fderiv ℝ f) x :=
  smoothAt_room_iff.mpr ((smoothAt_room_iff.mp hf).mono fun _ h =>
    h.fderiv_right (by simp))

protected theorem Smooth.fderiv {f : E → F} (hf : (Room E).Smooth (Room F) f) :
    (Room E).Smooth (Room (E →L[ℝ] F)) (fderiv ℝ f) :=
  fun x => (hf x).fderiv

theorem smoothAt_iff_param {f : X → Y} :
    M.SmoothAt N f x ↔ (Room (M.Model x)).SmoothAt N
      (fun v => f (M.param x v)) (M.coord x x) := by
  rw [← (M.chart x).symm.smoothAt_iff, M.param_coord]

theorem smoothAt_iff_contDiffAt {f : X → E} :
    M.SmoothAt (Room E) f x ↔
      ∀ᶠ v in 𝓝 (M.coord x x), ContDiffAt ℝ ∞ (fun v => f (M.param x v)) v :=
  smoothAt_iff_param.trans smoothAt_room_iff

/-- Parameter-dependent derivative. -/
theorem SmoothAt.param_fderiv {g : X → E} {f : X × E → F}
    (hg : M.SmoothAt (Room E) g x)
    (hf : (M.prod (Room E)).SmoothAt (Room F) f (x, g x)) :
    M.SmoothAt (Room (E →L[ℝ] F))
      (fun x => fderiv ℝ (fun y => f (x, y)) (g x)) x := by
  have h1 := smoothAt_iff_param.mp hg
  have h2 : (Room (M.Model x × E)).SmoothAt (Room F)
      (fun p => f (M.param x p.1, p.2))
      (M.coord x x, g (M.param x (M.coord x x))) := by
    rw [M.param_coord]
    exact smoothAt_iff_param.mp hf
  rw [smoothAt_iff_contDiffAt]
  filter_upwards [h1.eventually,
    (continuousAt_id.prodMk_nhds h1.continuousAt).eventually h2.eventually]
    with v h1 h2
  exact ContDiffAt.fderiv (f := fun v y => f (M.param x v, y))
    h2.contDiffAt h1.contDiffAt (by simp)

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
