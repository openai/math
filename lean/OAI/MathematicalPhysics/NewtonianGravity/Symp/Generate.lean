module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology ContDiff

set_option maxSynthPendingDepth 3

/-! ## Smooth closure and velocities -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set Filter Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Bil E} {S : Set (E → E)} {f g : E → E} {H K : E → ℝ}

/-! ### Smooth closure -/

namespace InClosure

theorem of_mem (hm : f ∈ S) (hd : ContDiff ℝ ∞ f) : InClosure S f :=
  ⟨fun _ => f, fun _ => hm, fun _ _ => cConv_fixed (Eventually.of_forall fun _ => hd.contDiffAt)⟩

theorem smooth (hf : InClosure S f) : ContDiff ℝ ∞ f := by
  obtain ⟨_, _, h⟩ := hf
  exact contDiff_iff_contDiffAt.mpr fun x => (h x trivial).contDiffAt

theorem diff (hf : InClosure S f) (x : E) : DifferentiableAt ℝ f x :=
  hf.smooth.differentiable (by simp) _

variable [FiniteDimensional ℝ E]

theorem limit {F : ℕ → E → E} (hf : ∀ n, InClosure S (F n))
    (hc : CConvOn ∞ atTop univ F f) : InClosure S f := by
  choose W hw h using hf
  obtain ⟨a, -, ha⟩ := hc.diagonal isOpen_univ h (P := fun _ _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨_, fun n => hw n (a n), ha⟩

theorem limit_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → E → E}
    {a : ℕ → P} {p : P}
    (hc : ContDiff ℝ ∞ (uncurry F)) (ha : Tendsto a atTop (𝓝 p))
    (hf : ∀ n, InClosure S (F (a n))) : InClosure S (F p) :=
  limit hf fun _ _ => cConv_param (Eventually.of_forall fun _ => hc.contDiffAt) ha

theorem comp (hf : InClosure S f) (hg : InClosure S g) (hs : ClosedComp S) :
    InClosure S (f ∘ g) := by
  obtain ⟨_, hw, hc⟩ := hf
  obtain ⟨_, hw', hc'⟩ := hg
  exact ⟨_, fun n => hs (hw n) (hw' n), hc.comp hc' (mapsTo_univ ..)⟩

end InClosure

/-! ### Reversible maps -/

theorem reversible_id (Ω : Bil E) (hi : InClosure S id) : Reversible Ω S id id :=
  ⟨hi, hi, fun _ => rfl, fun _ => rfl, fun _ => by rw [fderiv_id]; exact preserves_id _⟩

namespace Reversible

theorem smooth (h : Reversible Ω S f g) : ContDiff ℝ ∞ f :=
  h.forward.smooth

theorem diff (h : Reversible Ω S f g) (x : E) : DifferentiableAt ℝ f x :=
  h.forward.diff _

theorem right_inv_fderiv (h : Reversible Ω S f g) (x : E) :
    RightInverse (fderiv ℝ g x) (fderiv ℝ f (g x)) := by
  have he := fderiv_comp x (h.diff _) (h.backward.diff x)
  rw [show f ∘ g = id from funext h.right_inv, fderiv_id] at he
  exact fun v => DFunLike.congr_fun he.symm v

theorem symm (h : Reversible Ω S f g) : Reversible Ω S g f :=
  ⟨h.backward, h.forward, h.right_inv, h.left_inv,
    fun x => (h.preserves (g x)).rightInverse (h.right_inv_fderiv x)⟩

variable [FiniteDimensional ℝ E]

theorem comp {f' g' : E → E} (h : Reversible Ω S f g) (h' : Reversible Ω S f' g')
    (hs : ClosedComp S) : Reversible Ω S (f ∘ f') (g' ∘ g) where
  forward := h.forward.comp h'.forward hs
  backward := h'.backward.comp h.backward hs
  left_inv _ := by rw [Function.comp_apply, Function.comp_apply, h.left_inv, h'.left_inv]
  right_inv _ := by rw [Function.comp_apply, Function.comp_apply, h'.right_inv, h.right_inv]
  preserves x := by
    rw [fderiv_comp x (h.diff _) (h'.diff _)]
    exact (h.preserves _).comp (h'.preserves _)

theorem pull_ham (h : Reversible Ω S f g) (hs : IsSymp Ω) {x : E}
    (hh : DifferentiableAt ℝ H (f x)) :
    ham (fun _ => Ω) (H ∘ f) x = fderiv ℝ g (f x) (ham (fun _ => Ω) H (f x)) :=
  ((h.symm.right_inv_fderiv x _).symm).trans
    (congrArg _ ((h.preserves _).map_ham_const hs (h.diff x) hh))

end Reversible

/-! ### Velocities -/

theorem velocity_const (Ω : Bil E) (hi : InClosure S id) (c : ℝ) :
    Velocity Ω S (fun _ => c) :=
  ⟨contDiff_const, fun _ => id, contDiff_snd, rfl,
    fun x => by rw [ham_const]; exact hasDerivAt_const ..,
    fun _ => ⟨_, reversible_id Ω hi⟩⟩

namespace Velocity

theorem smooth (h : Velocity Ω S H) : ContDiff ℝ ∞ H := h.1

theorem smul (h : Velocity Ω S H) (c : ℝ) : Velocity Ω S (c • H) := by
  obtain ⟨hs, f, hf, h0, hd, hr⟩ := h
  refine ⟨hs.const_smul c, fun t => f (c * t),
    hf.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd),
    by simpa only [mul_zero], fun x => ?_, fun t => hr (c * t)⟩
  rw [ham_smul, Pi.smul_apply]
  exact HasDerivAt.scomp (h := fun t => c * t) (g₁ := fun t => f t x) 0
    (by simpa only [mul_zero] using hd x) (by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c)

theorem neg (h : Velocity Ω S H) : Velocity Ω S (-H) :=
  neg_one_smul ℝ H ▸ h.smul (-1)

variable [FiniteDimensional ℝ E]

theorem add (h : Velocity Ω S H) (h' : Velocity Ω S K) (hs : ClosedComp S) :
    Velocity Ω S (H + K) := by
  obtain ⟨hh, f, hf, h0, hd, hr⟩ := h
  obtain ⟨hk, g, hg, h0', hd', hr'⟩ := h'
  refine ⟨hh.add hk, fun t => f t ∘ g t, hf.comp (contDiff_fst.prodMk hg),
    by simp only [h0, h0', Function.id_comp], fun x => ?_, fun t => ?_⟩
  · refine (hasDerivAt_comp (f := f) (hf.differentiable (by simp) _) (hd' x)).congr_deriv ?_
    rw [h0', h0, id_eq, fderiv_id, ham_add _ (hh.differentiable (by simp) _)
      (hk.differentiable (by simp) _)]
    exact congrArg₂ (· + ·) (hd x).deriv rfl
  · obtain ⟨_, hf⟩ := hr t
    obtain ⟨_, hg⟩ := hr' t
    exact ⟨_, hf.comp hg hs⟩

theorem sub (h : Velocity Ω S H) (h' : Velocity Ω S K) (hs : ClosedComp S) :
    Velocity Ω S (H - K) :=
  (sub_eq_add_neg H K).symm ▸ h.add h'.neg hs

theorem comp (h : Velocity Ω S H) (hr : Reversible Ω S f g)
    (ho : IsSymp Ω) (hs : ClosedComp S) :
    Velocity Ω S (H ∘ f) := by
  obtain ⟨hh, F, hf, h0, hd, hr'⟩ := h
  refine ⟨hh.comp hr.smooth, fun t => g ∘ F t ∘ f,
    hr.symm.smooth.comp (hf.comp (contDiff_fst.prodMk (hr.smooth.comp contDiff_snd))),
    by simp only [h0]; exact funext hr.left_inv, fun x => ?_, fun t => ?_⟩
  · refine ((hr.symm.diff _).hasFDerivAt.comp_hasDerivAt _ (hd (f x))).congr_deriv ?_
    rw [h0, id_eq, hr.pull_ham ho (hh.differentiable (by simp) _)]
  · obtain ⟨_, hr'⟩ := hr' t
    exact ⟨_, hr.symm.comp (hr'.comp hr hs) hs⟩

end Velocity

theorem preserves_complete [FiniteDimensional ℝ E] {F : ℝ → E → E}
    (hs : IsSymp Ω) (hh : Differentiable ℝ H) (hf : ContDiff ℝ 2 (uncurry F))
    (hi : F 0 = id)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (ham (fun _ => Ω) H (F t x)) t)
    (t : ℝ) (x : E) :
    Preserves Ω Ω (fderiv ℝ (F t) x) :=
  preserves_of_hamilton (Ω := fun _ => Ω) (H := fun _ => H)
    (fun _ _ => isClosedAt_const hs.skew _) (fun _ _ => hf.contDiffAt)
    (fun u _ => Eventually.of_forall fun y => by
      rw [vel, (hd u y).deriv]
      exact hasFDerivAt_ham (Ω := fun _ => Ω) hs (hh _))
    (EventuallyEq.of_eq hi)

/-- A complete flow gives a velocity as soon as all its maps are in the closure. -/
theorem velocity_complete [FiniteDimensional ℝ E] {F : ℝ → E → E}
    (hs : IsSymp Ω) (hh : ContDiff ℝ ∞ H) (hf : ContDiff ℝ ∞ (uncurry F))
    (hi : F 0 = id)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (ham (fun _ => Ω) H (F t x)) t)
    (hinv : ∀ t, LeftInverse (F (-t)) (F t))
    (hc : ∀ t, InClosure S (F t)) : Velocity Ω S H :=
  ⟨hh, F, hf, hi, fun x => by simpa only [hi, id_eq] using hd 0 x,
    fun t => ⟨_, hc t, hc (-t), hinv t, by simpa only [RightInverse, neg_neg] using hinv (-t),
      preserves_complete hs (hh.differentiable (by simp)) (hf.of_le (by decide)) hi hd t⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Symp

/-! ## Shears -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shear along v. -/
def shear (Ω : Bil E) (v : E) (f : ℝ → ℝ) (x : E) : E :=
  x + f (Ω v x) • v

/-- Power shear. -/
def powShear (Ω : Bil E) (v : E) (n : ℕ) (t : ℝ) (x : E) : E :=
  x + (t * Ω v x ^ n) • v

variable {Ω : Bil E} {S : Set (E → E)}

section
variable {f : ℝ → ℝ} {v x : E}

theorem IsSkew.pair_shear (hs : IsSkew Ω) (v : E) (f : ℝ → ℝ) (x : E) :
    Ω v (shear Ω v f x) = Ω v x := by
  rw [shear, map_add, map_smul, hs.self, smul_zero, add_zero]

theorem IsSkew.shear_add (hs : IsSkew Ω) (v : E) (f g : ℝ → ℝ) :
    shear Ω v (f + g) = shear Ω v f ∘ shear Ω v g := by
  funext x
  rw [shear, Function.comp_apply, shear, hs.pair_shear, shear,
    Pi.add_apply, add_smul, add_assoc, add_comm (f _ • v)]

theorem hasFDerivAt_shear {c : ℝ} (hf : HasDerivAt f c (Ω v x)) :
    HasFDerivAt (shear Ω v f) (transv Ω v c) x := by
  have he : transv Ω v c = .id ℝ E + (c • Ω v).smulRight v :=
    ContinuousLinearMap.ext fun u => transv_apply Ω v c u
  rw [he]
  exact (hasFDerivAt_id x).add
    ((hf.comp_hasFDerivAt x (Ω v).hasFDerivAt).smul_const v)

theorem IsSkew.preserves_shear (hs : IsSkew Ω)
    (hf : DifferentiableAt ℝ f (Ω v x)) :
    Preserves Ω Ω (fderiv ℝ (shear Ω v f) x) := by
  rw [(hasFDerivAt_shear hf.hasDerivAt).fderiv]
  exact hs.preserves_transv _ _

end

theorem powShear_one (Ω : Bil E) (v : E) (t : ℝ) :
    powShear Ω v 1 t = transv Ω v t := by
  funext x
  rw [powShear, pow_one, transv_apply]

@[simp] theorem powShear_zero_time (Ω : Bil E) (v : E) (n : ℕ) :
    powShear Ω v n 0 = id := by
  funext x
  rw [powShear, zero_mul, zero_smul, add_zero]
  rfl

theorem IsSkew.powShear_add (hs : IsSkew Ω) (v : E) (n : ℕ) (s t : ℝ) :
    powShear Ω v n (s + t) = powShear Ω v n s ∘ powShear Ω v n t := by
  have he : (fun z : ℝ => (s + t) * z ^ n) =
      (fun z => s * z ^ n) + (fun z => t * z ^ n) := funext fun _ => add_mul ..
  exact (congrArg (shear Ω v) he).trans (hs.shear_add ..)

theorem IsSkew.preserves_powShear (hs : IsSkew Ω) (v : E) (n : ℕ) (t : ℝ) (x : E) :
    Preserves Ω Ω (fderiv ℝ (powShear Ω v n t) x) :=
  hs.preserves_shear (f := fun z => t * z ^ n)
    ((differentiableAt_const _).mul (differentiableAt_id.pow _))

theorem contDiff_powShear {m : ℕ∞ω} (Ω : Bil E) (v : E) (n : ℕ) :
    ContDiff ℝ m (Function.uncurry (powShear Ω v n)) :=
  contDiff_snd.add ((contDiff_fst.mul (((Ω v).contDiff.comp contDiff_snd).pow _)).smul
    contDiff_const)

theorem reversible_powShear (hs : IsSkew Ω) {v : E} {n : ℕ} {t : ℝ}
    (h : InClosure S (powShear Ω v n t)) (h' : InClosure S (powShear Ω v n (-t))) :
    Reversible Ω S (powShear Ω v n t) (powShear Ω v n (-t)) where
  forward := h
  backward := h'
  left_inv x := by
    change (powShear Ω v n (-t) ∘ powShear Ω v n t) x = x
    rw [← hs.powShear_add, neg_add_cancel, powShear_zero_time]
    rfl
  right_inv x := by
    change (powShear Ω v n t ∘ powShear Ω v n (-t)) x = x
    rw [← hs.powShear_add, add_neg_cancel, powShear_zero_time]
    rfl
  preserves := hs.preserves_powShear v n t

/-- Velocity criterion for a straight-line path. -/
theorem velocity_of_line {H : E → ℝ} (hh : ContDiff ℝ ∞ H)
    (hr : ∀ t : ℝ, ∃ g, Reversible Ω S (fun x => x + t • ham (fun _ => Ω) H x) g) :
    Velocity Ω S H := by
  let X := ham (fun _ => Ω) H
  refine ⟨hh, (fun t x => x + t • X x), ?_, ?_, ?_, hr⟩
  · exact contDiff_snd.add (contDiff_fst.smul ((contDiff_ham_const Ω hh).comp contDiff_snd))
  · funext x
    simp only [zero_smul, add_zero, id_eq]
  · intro x
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (X x)).const_add x

variable [FiniteDimensional ℝ E]

theorem velocity_powShear (hs : IsSymp Ω) {v : E} {n : ℕ}
    (h : ∀ t, InClosure S (powShear Ω v n t)) :
    Velocity Ω S (fun x => Ω v x ^ (n + 1)) := by
  refine velocity_of_line ((Ω v).contDiff.pow _) fun t => ?_
  have he : (fun x => x + t • ham (fun _ => Ω) (fun y => Ω v y ^ (n + 1)) x)
      = powShear Ω v n (t * (n + 1 : ℕ)) := by
    funext x
    rw [ham_pow_clm, hs.inverse_apply, smul_smul, ← mul_assoc, Nat.add_sub_cancel, powShear]
  rw [he]
  exact ⟨_, reversible_powShear hs.skew (h _) (h _)⟩

omit [FiniteDimensional ℝ E] in
theorem generates_one_of_pow (h : ∀ (a : Lin E ℝ) (n : ℕ), Available Ω S (fun x => a x ^ n)) :
    Generates Ω S 1 :=
  fun a n => (h a n).add (h a n)

theorem generates_one_of_powShear (hs : IsSymp Ω)
    (h : ∀ v n t, InClosure S (powShear Ω v n t)) :
    Generates Ω S 1 := by
  refine generates_one_of_pow fun a n => ?_
  obtain ⟨v, rfl⟩ := hs.surjective a
  cases n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ n => exact .velocity (velocity_powShear hs (h v n))

end OAI.MathematicalPhysics.NewtonianGravity.Symp

/-! ## Generation from low-degree polynomials -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Bil E} {S : Set (E → E)} {F G H : E → ℝ}

def availableSubmodule (Ω : Bil E) (S : Set (E → E)) : Submodule ℝ (E → ℝ) where
  carrier := {F | Available Ω S F}
  add_mem' := Available.add
  zero_mem' := .const 0
  smul_mem' c _ := Available.smul c

theorem mem_availableSubmodule : F ∈ availableSubmodule Ω S ↔ Available Ω S F := Iff.rfl

namespace Available

theorem congr (hf : Available Ω S F) (he : ∀ x, F x = G x) : Available Ω S G :=
  funext he ▸ hf

protected theorem zero : Available Ω S 0 := .const 0

protected theorem neg (hf : Available Ω S F) : Available Ω S (-F) :=
  (availableSubmodule Ω S).neg_mem hf

theorem sub (hf : Available Ω S F) (hg : Available Ω S G) : Available Ω S (F - G) :=
  (availableSubmodule Ω S).sub_mem hf hg

theorem scale (hf : Available Ω S F) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ x, F x = c * G x) : Available Ω S G :=
  (hf.smul c⁻¹).congr fun x => by rw [Pi.smul_apply, he, smul_eq_mul, inv_mul_cancel_left₀ hc]

theorem const_mul (hf : Available Ω S F) (c : ℝ) :
    Available Ω S (fun x => c * F x) :=
  hf.smul c

theorem bracket_scale (hf : Available Ω S F) (hg : Available Ω S G) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ x, poisson (fun _ => Ω) F G x = c * H x) : Available Ω S H :=
  (hf.bracket hg).scale hc he

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, Available Ω S (f i)) :
    Available Ω S (∑ i ∈ s, f i) :=
  (availableSubmodule Ω S).sum_mem hf

theorem fun_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, Available Ω S (f i)) :
    Available Ω S (fun x => ∑ i ∈ s, f i x) :=
  (sum hf).congr fun _ => Finset.sum_apply ..

end Available

/-! ### Dual pairings -/

/-- Poisson pairing on linear forms. -/
def dualPair (Ω : Bil E) : Bil (Lin E ℝ) :=
  ((ContinuousLinearMap.apply ℝ ℝ).comp Ω.inverse).flip

theorem dualPair_apply (Ω : Bil E) (a b : Lin E ℝ) :
    dualPair Ω a b = a (Ω.inverse b) := rfl

section
variable [FiniteDimensional ℝ E]

theorem IsSymp.dualPair_right (hs : IsSymp Ω) (a : Lin E ℝ) (x : E) :
    dualPair Ω a (Ω x) = a x :=
  congrArg a (hs.inverse_apply x)

theorem IsSymp.dualPair (hs : IsSymp Ω) : IsSymp (dualPair Ω) where
  skew := hs.inverse_skew
  injective _ _ he := ContinuousLinearMap.ext fun x =>
    (hs.dualPair_right _ x).symm.trans ((DFunLike.congr_fun he _).trans (hs.dualPair_right _ x))

theorem Preserves.dualPair_involutive (hs : IsSymp Ω) {σ : Lin E E}
    (hp : Preserves Ω Ω σ) (hi : Function.Involutive σ)
    (a b : Lin E ℝ) :
    dualPair Ω (a.comp σ) b = dualPair Ω a (b.comp σ) := by
  obtain ⟨x, rfl⟩ := hs.surjective b
  have e : (Ω x).comp σ = Ω (σ x) :=
    ContinuousLinearMap.ext fun y => (hp.involutive_pair hi x y).symm
  rw [e, hs.dualPair_right, hs.dualPair_right, comp_apply]

end

/-! ### Poisson calculations -/

section
variable (β : E → Bil E) {x : E}

theorem poisson_clm (a b : Lin E ℝ) (x : E) :
    poisson β a b x = dualPair (β x) a b := by rw [poisson, a.fderiv, ham_clm, dualPair_apply]

theorem poisson_const_left (c : ℝ) (H : E → ℝ) (x : E) :
    poisson β (fun _ => c) H x = 0 := by rw [poisson, fderiv_const_apply, zero_apply]

theorem poisson_const_right (H : E → ℝ) (c : ℝ) (x : E) :
    poisson β H (fun _ => c) x = 0 := by rw [poisson, ham_const, Pi.zero_apply, map_zero]

theorem poisson_add_left (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (H : E → ℝ) :
    poisson β (fun y => F y + G y) H x =
      poisson β F H x + poisson β G H x := by
  change poisson β (F + G) H x = _
  rw [poisson, fderiv_add hf hg]
  rfl

theorem poisson_add_right (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (H : E → ℝ) :
    poisson β H (fun y => F y + G y) x =
      poisson β H F x + poisson β H G x := by
  change poisson β H (F + G) x = _
  rw [poisson, ham_add β hf hg, map_add]
  rfl

theorem poisson_sub_left (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (H : E → ℝ) :
    poisson β (fun y => F y - G y) H x =
      poisson β F H x - poisson β G H x := by
  change poisson β (F - G) H x = _
  rw [poisson, fderiv_sub hf hg]
  rfl

theorem poisson_sub_right (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (H : E → ℝ) :
    poisson β H (fun y => F y - G y) x =
      poisson β H F x - poisson β H G x := by
  change poisson β H (F - G) x = _
  rw [poisson, ham_sub β hf hg, map_sub]
  rfl

theorem poisson_mul_left (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (H : E → ℝ) :
    poisson β (fun y => F y * G y) H x =
      F x * poisson β G H x + G x * poisson β F H x := by
  change poisson β (F * G) H x = _
  rw [poisson, fderiv_mul hf hg]
  rfl

theorem poisson_mul_right (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (H : E → ℝ) :
    poisson β H (fun y => F y * G y) x =
      F x * poisson β H G x + G x * poisson β H F x := by
  change poisson β H (F * G) x = _
  rw [poisson, ham_mul β hf hg, map_add, map_smul, map_smul]
  rfl

theorem poisson_pow_left (hf : DifferentiableAt ℝ F x) (n : ℕ)
    (H : E → ℝ) :
    poisson β (fun y => F y ^ n) H x =
      (n * F x ^ (n - 1)) * poisson β F H x := by
  change poisson β (F ^ n) H x = _
  rw [poisson, fderiv_pow n hf, nsmul_eq_mul]
  rfl

theorem poisson_pow_right (hf : DifferentiableAt ℝ F x) (n : ℕ)
    (H : E → ℝ) :
    poisson β H (fun y => F y ^ n) x =
      (n * F x ^ (n - 1)) * poisson β H F x := by
  change poisson β H (F ^ n) x = _
  rw [poisson, ham_pow β hf n, map_smul]
  rfl

end

/-- Expand Poisson brackets of sums/products/powers of linear forms, leaving
`dualPair` on linear forms and pointwise arithmetic. Expects Hamiltonians written
in lambda form (e.g. `fun x => c * a x ^ 2`). -/
macro "poisson_expand" : tactic =>
  `(tactic| simp (disch := fun_prop) only [
    poisson_clm, poisson_const_left, poisson_const_right, poisson_add_left, poisson_add_right,
    poisson_sub_left, poisson_sub_right, poisson_mul_left, poisson_mul_right,
    poisson_pow_left, poisson_pow_right])

/-! ### Quadratic propagation -/

theorem Available.mixed {a b : Lin E ℝ}
    (ha : Available Ω S (fun x => a x ^ 2))
    (hb : Available Ω S (fun x => b x ^ 2)) (hne : dualPair Ω a b ≠ 0) :
    Available Ω S (fun x => a x * b x) :=
  ha.bracket_scale hb (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hne) fun _ => by
    poisson_expand
    ring

end OAI.MathematicalPhysics.NewtonianGravity.Symp

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Bil E} {S : Set (E → E)} {σ : Lin E E} {a b : Lin E ℝ}

/-! ### Parity blocks of linear forms -/

def evenDual (σ : Lin E E) : Submodule ℝ (Lin E ℝ) where
  carrier := {a | ∀ x, a (σ x) = a x}
  zero_mem' _ := rfl
  add_mem' ha hb x := congrArg₂ (· + ·) (ha x) (hb x)
  smul_mem' t _ ha x := congrArg (t • ·) (ha x)

def oddDual (σ : Lin E E) : Submodule ℝ (Lin E ℝ) where
  carrier := {a | ∀ x, a (σ x) = -a x}
  zero_mem' _ := (neg_zero).symm
  add_mem' ha hb x := (congrArg₂ (· + ·) (ha x) (hb x)).trans (neg_add ..).symm
  smul_mem' t _ ha x := (congrArg (t • ·) (ha x)).trans (smul_neg ..)

theorem mem_evenDual : a ∈ evenDual σ ↔ ∀ x, a (σ x) = a x := Iff.rfl

theorem mem_oddDual : a ∈ oddDual σ ↔ ∀ x, a (σ x) = -a x := Iff.rfl

/-- Parity decomposition. -/
theorem dual_split (hi : Function.Involutive σ) (l : Lin E ℝ) :
    ∃ a ∈ evenDual σ, ∃ b ∈ oddDual σ, l = a + b := by
  refine ⟨(2 : ℝ)⁻¹ • (l + l.comp σ), fun x => ?_, (2 : ℝ)⁻¹ • (l - l.comp σ), fun x => ?_,
    ContinuousLinearMap.ext fun x => ?_⟩ <;>
    simp only [smul_apply, add_apply, sub_apply, comp_apply, hi _, smul_eq_mul] <;> ring

theorem dualPair_even_odd [FiniteDimensional ℝ E] (hs : IsSymp Ω)
    (hp : Preserves Ω Ω σ) (hi : Function.Involutive σ)
    (ha : a ∈ evenDual σ) (hb : b ∈ oddDual σ) : dualPair Ω a b = 0 := by
  have h := hp.dualPair_involutive hs hi a b
  rw [show a.comp σ = a from ContinuousLinearMap.ext ha,
      show b.comp σ = -b from ContinuousLinearMap.ext hb, ContinuousLinearMap.map_neg] at h
  exact neg_eq_self.mp h.symm

/-! ### A block with all squares -/

structure QuadBlock (Ω : Bil E) (S : Set (E → E)) (V : Submodule ℝ (Lin E ℝ)) : Prop where
  skew : IsSkew (dualPair Ω)
  pair_pair {a b : Lin E ℝ} : a ∈ V → b ∈ V → a ≠ 0 → b ≠ 0 →
    ∃ c ∈ V, dualPair Ω a c ≠ 0 ∧ dualPair Ω c b ≠ 0
  sq {a : Lin E ℝ} : a ∈ V → Available Ω S (fun x => a x ^ 2)

variable {V W : Submodule ℝ (Lin E ℝ)}

private theorem quadBlock_of_isCompl [FiniteDimensional ℝ E] (hs : IsSymp Ω)
    (hc : ∀ l, ∃ a ∈ V, ∃ b ∈ W, l = a + b)
    (ho : ∀ ⦃a b⦄, a ∈ V → b ∈ W → dualPair Ω a b = 0)
    (hsq : ∀ a ∈ V, Available Ω S (fun x => a x ^ 2)) : QuadBlock Ω S V where
  skew := hs.dualPair.skew
  pair_pair {a b} ha hb hna hnb := by
    obtain ⟨z, -, haz, hzb⟩ := hs.dualPair.exists_orth₂
      (W := ⊥) (x := a) (y := b) hna hnb
    rw [hs.dualPair.skew, neg_ne_zero] at haz
    obtain ⟨x, hx, y, hy, rfl⟩ := hc z
    rw [ContinuousLinearMap.map_add, ho ha hy, add_zero] at haz
    rw [ContinuousLinearMap.map_add, add_apply, hs.dualPair.skew y, ho hb hy, neg_zero,
        add_zero] at hzb
    exact ⟨x, hx, haz, hzb⟩
  sq := hsq _

theorem quadBlock_evenDual [FiniteDimensional ℝ E] (hs : IsSymp Ω)
    (hp : Preserves Ω Ω σ) (hi : Function.Involutive σ)
    (hsq : ∀ a ∈ evenDual σ, Available Ω S (fun x => a x ^ 2)) :
    QuadBlock Ω S (evenDual σ) :=
  quadBlock_of_isCompl hs (dual_split hi) (fun _ _ => dualPair_even_odd hs hp hi) hsq

theorem quadBlock_oddDual [FiniteDimensional ℝ E] (hs : IsSymp Ω)
    (hp : Preserves Ω Ω σ) (hi : Function.Involutive σ)
    (hsq : ∀ a ∈ oddDual σ, Available Ω S (fun x => a x ^ 2)) :
    QuadBlock Ω S (oddDual σ) := by
  refine quadBlock_of_isCompl (W := evenDual σ) hs ?_ ?_ hsq
  · intro l
    obtain ⟨a, ha, b, hb, rfl⟩ := dual_split hi l
    exact ⟨_, hb, _, ha, add_comm ..⟩
  · intro a b ha hb
    rw [hs.dualPair.skew, dualPair_even_odd hs hp hi hb ha, neg_zero]

namespace QuadBlock

theorem pair (h : QuadBlock Ω S V) (ha : a ∈ V) (hna : a ≠ 0) :
    ∃ c ∈ V, dualPair Ω a c ≠ 0 := by
  obtain ⟨c, hc, hac, -⟩ := h.pair_pair ha ha hna hna
  exact ⟨c, hc, hac⟩

variable {c : Lin E ℝ} {n : ℕ}

-- Use bracketing with b² to trade every power of a for a power of b.
private theorem point_transfer_aux (h : QuadBlock Ω S V)
    (hb : b ∈ V) (hp : dualPair Ω a b ≠ 0) (ho : dualPair Ω c b = 0)
    (m k : ℕ)
    (ha : Available Ω S (fun x => a x ^ m * b x ^ k * c x ^ n)) :
    Available Ω S (fun x => b x ^ (m + k) * c x ^ n) := by
  induction m generalizing k with
  | zero => simpa only [zero_add, pow_zero, one_mul] using ha
  | succ m ih =>
    rw [Nat.succ_add_eq_add_succ]
    refine ih (k + 1) (ha.bracket_scale (h.sq hb)
      (mul_ne_zero (by positivity : (2 * ((m + 1 : ℕ) : ℝ) : ℝ) ≠ 0) hp) (fun x => ?_))
    poisson_expand
    simp only [h.skew.self b, ho, Nat.add_sub_cancel, mul_zero, zero_add]
    ring

/-- Transfer powers in one block while retaining a power orthogonal to the block. -/
theorem transfer (h : QuadBlock Ω S V)
    (ha : a ∈ V) (hna : a ≠ 0) (hb : b ∈ V)
    (ho : ∀ l ∈ V, dualPair Ω c l = 0) {m : ℕ}
    (hp : Available Ω S (fun x => a x ^ m * c x ^ n)) :
    Available Ω S (fun x => b x ^ m * c x ^ n) := by
  by_cases hnb : b = 0
  · cases m with
    | zero => simpa only [pow_zero] using hp
    | succ m => simp only [hnb, zero_apply, pow_succ, mul_zero, zero_mul]; exact .const 0
  obtain ⟨l, hl, hal, hlb⟩ := h.pair_pair ha hb hna hnb
  apply h.point_transfer_aux hb hlb (ho _ hb) m 0
  simp only [pow_zero, mul_one]
  apply h.point_transfer_aux hl hal (ho _ hl) m 0
  simpa only [pow_zero, mul_one]

theorem transfer_pure (h : QuadBlock Ω S V)
    (ha : a ∈ V) (hna : a ≠ 0) (hb : b ∈ V)
    (hp : Available Ω S (fun x => a x ^ n)) :
    Available Ω S (fun x => b x ^ n) := by
  have t := h.transfer ha hna hb (c := 0)
    (fun _ _ => by rw [ContinuousLinearMap.map_zero, zero_apply]) (n := 0) (m := n)
  simp only [pow_zero, mul_one] at t
  exact t hp

/-- All powers in the block generated by one linear and one cubic. -/
theorem pure (h : QuadBlock Ω S V)
    (hl : ∃ l ∈ V, l ≠ 0 ∧ Available Ω S l)
    (hc : ∃ a ∈ V, a ≠ 0 ∧ Available Ω S (fun x => a x ^ 3))
    (b : Lin E ℝ) (hb : b ∈ V) (m : ℕ) :
    Available Ω S (fun x => b x ^ m) := by
  obtain ⟨a, ha, hna, h3⟩ := hc
  obtain ⟨p, hp, hap⟩ := h.pair ha hna
  have hm : Available Ω S (fun x => a x ^ 2 * p x) :=
    h3.bracket_scale (h.sq hp) (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hap)
      (fun x => by poisson_expand; ring)
  apply h.transfer_pure ha hna hb
  induction m with
  | zero => simp only [pow_zero]; exact .const 1
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨l, hl, hnl, hav⟩ := hl
      apply h.transfer_pure hl hnl ha
      simpa only [zero_add, pow_one] using hav
    | succ m =>
      refine ih.bracket_scale hm (mul_ne_zero (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0) hap) (fun x => ?_)
      poisson_expand
      simp only [h.skew.self a, mul_zero, add_zero, Nat.add_sub_cancel]
      ring

private theorem mixed_aux (h : QuadBlock Ω S V)
    (ha : a ∈ V) (hc : c ∈ V) (hp : dualPair Ω a c ≠ 0)
    (ho : ∀ l ∈ V, dualPair Ω l b = 0)
    (hseed : Available Ω S (fun x => c x * b x ^ 2))
    (hpure : ∀ m : ℕ, Available Ω S (fun x => a x ^ m))
    (m n : ℕ) :
    Available Ω S (fun x => a x ^ m * b x ^ (2 * n)) := by
  induction n generalizing m with
  | zero => simpa only [mul_zero, pow_zero, mul_one] using hpure m
  | succ n ih =>
    refine (ih (m + 1)).bracket_scale hseed (mul_ne_zero (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0) hp)
      (fun x => ?_)
    have hbc : dualPair Ω b c = 0 := by rw [h.skew, ho _ hc, neg_zero]
    poisson_expand
    simp only [h.skew.self b, ho _ ha, hbc, mul_zero, zero_add, add_zero, Nat.add_sub_cancel]
    ring

theorem mixed_powers (h : QuadBlock Ω S V) (hw : QuadBlock Ω S W)
    (ho : ∀ ⦃a b⦄, a ∈ V → b ∈ W → dualPair Ω a b = 0)
    (hpure : ∀ a ∈ V, ∀ m : ℕ, Available Ω S (fun x => a x ^ m))
    (hseed : W ≠ ⊥ → ∃ c ∈ V, c ≠ 0 ∧ ∃ d ∈ W, d ≠ 0 ∧
      Available Ω S (fun x => c x * d x ^ 2))
    (ha : a ∈ V) (hb : b ∈ W) (m n : ℕ) :
    Available Ω S (fun x => a x ^ m * b x ^ (2 * n)) := by
  by_cases hbot : W = ⊥
  · have : b = 0 := (show b ∈ (⊥ : Submodule ℝ (Lin E ℝ)) from hbot ▸ hb)
    rw [this]
    exact ((hpure _ ha m).const_mul (0 ^ (2 * n))).congr fun _ => mul_comm ..
  obtain ⟨c, hc, hnc, d, hd, hnd, hav⟩ := hseed hbot
  obtain ⟨l, hl, hcl⟩ := h.pair hc hnc
  have hnl : l ≠ 0 := by rintro rfl; exact hcl (ContinuousLinearMap.map_zero _)
  have hlc : dualPair Ω l c ≠ 0 := by rw [h.skew]; exact neg_ne_zero.mpr hcl
  refine h.transfer hl hnl ha (fun _ hk => by rw [h.skew, ho hk hb, neg_zero])
    (h.mixed_aux hl hc hlc (fun _ hk => ho hk hb) ?_ (hpure _ hl) m n)
  have h' : Available Ω S (fun x => b x ^ 2 * c x ^ 1) :=
    hw.transfer hd hnd hb (fun _ hk => ho hc hk)
      (hav.congr fun _ => by rw [pow_one, mul_comm])
  exact h'.congr fun _ => by rw [pow_one, mul_comm]

end QuadBlock

/-! ### Generation criterion -/

theorem generates_of_mixed (hi : Function.Involutive σ)
    (hav : ∀ a ∈ evenDual σ, ∀ b ∈ oddDual σ, ∀ m n : ℕ,
      Available Ω S (fun x => a x ^ m * b x ^ (2 * n))) :
    Generates Ω S σ := by
  intro l n
  obtain ⟨a, ha, b, hb, rfl⟩ := dual_split hi l
  simp only [add_apply, ha _, hb _, add_pow, ← Finset.sum_add_distrib]
  refine Available.fun_sum (fun m _ => ?_)
  rcases Nat.even_or_odd (n - m) with he | ho
  · simp only [he.neg_pow]
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    rw [hk]
    exact ((hav a ha b hb m k).const_mul (2 * (n.choose m))).congr fun _ => by ring
  · simp only [ho.neg_pow, mul_neg, neg_mul, add_neg_cancel]
    exact .const 0

variable [FiniteDimensional ℝ E]

/-- Generation from quadratics and three seeds. -/
theorem generates_of_quadratic (hs : IsSymp Ω)
    (hp : Preserves Ω Ω σ) (hi : Function.Involutive σ)
    (he : ∀ a ∈ evenDual σ, Available Ω S (fun x => a x ^ 2))
    (ho : ∀ b ∈ oddDual σ, Available Ω S (fun x => b x ^ 2))
    (hl : ∃ a ∈ evenDual σ, a ≠ 0 ∧ Available Ω S a)
    (hc : ∃ a ∈ evenDual σ, a ≠ 0 ∧ Available Ω S (fun x => a x ^ 3))
    (hm : oddDual σ ≠ ⊥ → ∃ a ∈ evenDual σ, a ≠ 0 ∧ ∃ b ∈ oddDual σ, b ≠ 0 ∧
      Available Ω S (fun x => a x * b x ^ 2)) :
    Generates Ω S σ :=
  have hv := quadBlock_evenDual hs hp hi he
  generates_of_mixed hi fun _ ha _ hb =>
    hv.mixed_powers (quadBlock_oddDual hs hp hi ho) (fun _ _ => dualPair_even_odd hs hp hi)
      (hv.pure hl hc) hm ha hb

end OAI.MathematicalPhysics.NewtonianGravity.Symp
