module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserPolarGeometry

/-!
# Calculus on blow-up profiles

* Closure of `Axis`, `Far` and `B` under basic algebra.
* Differentiation: time derivatives; spatial derivatives cost one radial weight.
* Evaluation: bounds after rescaling.
* Examples (radial functions, Cartesian-tame backgrounds).
* Simple lifts of one-face profiles to two-face profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

/-! ## Algebra

Similar wrappers for all three classes, based on the corresponding
`LogChart` operations. -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {β : Budget} {a : Hy ℝ} {d : ℝ}

namespace Axis

variable {f g : Hy (V 4 → E)}

theorem mono_budget (hf : Axis β d f) {β' : Budget} (hb : β ≤ β') : Axis β' d f := by
  obtain ⟨f', hF, he⟩ := hf
  exact ⟨f', hF.mono_budget hb, he⟩

theorem congr (hf : Axis β d f)
    (h : Ev (∀ z, punct d z → f z = g z)) :
    Axis β d g := by
  obtain ⟨f', hF, he⟩ := hf
  refine ⟨f', hF, ?_⟩
  filter_upwards [he, h] with i hi hi' s z hz hs
  exact (hi' _ (punct_of_axis hz hs)).symm.trans (hi s z hz hs)

theorem const {c : Hy E} (hc : ‖c‖ ≲[β] 1) : Axis β d (fun _ => c) :=
  ⟨_, LogChart.const hc, .of_forall (by intro i s z hz hs; rfl)⟩

theorem standard (c : E) : Axis β d (fun _ => c) :=
  const (β.bound_one.mpr (β.const _))

theorem zero : Axis β d (fun _ => (0 : E)) := standard _

theorem map (L : E →L[ℝ] F) (hf : Axis β d f) :
    Axis β d (fun z => L (f z)) := by
  obtain ⟨f', hF, he⟩ := hf
  refine ⟨_, hF.map L, ?_⟩
  filter_upwards [he] with i hi s z hz hs
  rw [hi s z hz hs]

theorem prodMk {g : Hy (V 4 → F)} (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => (f z, g z)) := by
  obtain ⟨f', hF, he⟩ := hf
  obtain ⟨g', hG, he'⟩ := hg
  refine ⟨_, hF.prodMk hG, ?_⟩
  filter_upwards [he, he'] with i hi hi' s z hz hs
  rw [hi s z hz hs, hi' s z hz hs]

theorem fst {f : Hy (V 4 → E × F)} (hf : Axis β d f) :
    Axis β d (fun z => (f z).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (V 4 → E × F)} (hf : Axis β d f) :
    Axis β d (fun z => (f z).2) :=
  hf.map (.snd ℝ E F)

theorem add (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => f z + g z) :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E)

theorem neg (hf : Axis β d f) : Axis β d (fun z => -f z) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear {g : Hy (V 4 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => L (f z) (g z)) := by
  obtain ⟨f', hF, he⟩ := hf
  obtain ⟨g', hG, he'⟩ := hg
  refine ⟨_, hF.bilinear L hG, ?_⟩
  filter_upwards [he, he'] with i hi hi' s z hz hs
  rw [hi s z hz hs, hi' s z hz hs]

theorem clm_apply {f : Hy (V 4 → E →L[ℝ] F)}
    (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => f z (g z)) :=
  hf.bilinear (.id ℝ _) hg

theorem smul {f : Hy (V 4 → ℝ)} (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => f z • g z) :=
  hf.bilinear (.lsmul ℝ ℝ) hg

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (V 4 → R)}

theorem mul (hf : Axis β d f) (hg : Axis β d g) :
    Axis β d (fun z => f z * g z) :=
  hf.bilinear (.mul ℝ R) hg

theorem pow (hf : Axis β d f) (n : ℕ) : Axis β d (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact standard _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end

theorem sum {ι : Type*} {t : Finset ι} {f : Hy (ι → V 4 → E)}
    (hf : ∀ i ∈ t, Axis β d (f i)) :
    Axis β d (fun z => ∑ i ∈ t, f i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

variable {ι : Type} [Fintype ι] {T : ι → Type}
variable [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
variable {p : Hy (V 4 → ∀ i, T i)}

theorem apply (hp : Axis β d p) (i : ι) : Axis β d (fun z => p z i) :=
  hp.map (.proj i)

theorem pi (hp : ∀ i, Axis β d (fun z => p z i)) : Axis β d p := by
  classical
  have h : Axis β d (fun z => ∑ i, Pi.single i (p z i)) :=
    sum fun i _ => (hp i).map (.single ℝ T i)
  simpa only [Finset.univ_sum_single] using h

end Axis

namespace Far

variable {f g : Hy (V 4 → E)}

theorem mono_budget (hf : Far β d f) {β' : Budget} (hb : β ≤ β') : Far β' d f := by
  obtain ⟨f', hF, he⟩ := hf
  exact ⟨f', hF.mono_budget hb, he⟩

theorem congr (hf : Far β d f)
    (h : Ev (∀ z, slab d z → f z = g z)) :
    Far β d g := by
  obtain ⟨f', hF, he⟩ := hf
  refine ⟨f', hF, ?_⟩
  filter_upwards [he, h] with i hi hi' s z hz hs
  exact (hi' _ (slab_sh.mpr hz.2.2)).symm.trans (hi s z hz hs)

theorem const {c : Hy E} (hc : ‖c‖ ≲[β] 1) : Far β d (fun _ => c) :=
  ⟨_, LogChart.const hc, .of_forall (by intro i s z hz hs; rfl)⟩

theorem standard (c : E) : Far β d (fun _ => c) :=
  const (β.bound_one.mpr (β.const _))

theorem zero : Far β d (fun _ => (0 : E)) := standard _

theorem map (L : E →L[ℝ] F) (hf : Far β d f) :
    Far β d (fun z => L (f z)) := by
  obtain ⟨f', hF, he⟩ := hf
  refine ⟨_, hF.map L, ?_⟩
  filter_upwards [he] with i hi s z hz hs
  rw [hi s z hz hs]

theorem prodMk {g : Hy (V 4 → F)} (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => (f z, g z)) := by
  obtain ⟨f', hF, he⟩ := hf
  obtain ⟨g', hG, he'⟩ := hg
  refine ⟨_, hF.prodMk hG, ?_⟩
  filter_upwards [he, he'] with i hi hi' s z hz hs
  rw [hi s z hz hs, hi' s z hz hs]

theorem fst {f : Hy (V 4 → E × F)} (hf : Far β d f) :
    Far β d (fun z => (f z).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (V 4 → E × F)} (hf : Far β d f) :
    Far β d (fun z => (f z).2) :=
  hf.map (.snd ℝ E F)

theorem add (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => f z + g z) :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E)

theorem neg (hf : Far β d f) : Far β d (fun z => -f z) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear {g : Hy (V 4 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => L (f z) (g z)) := by
  obtain ⟨f', hF, he⟩ := hf
  obtain ⟨g', hG, he'⟩ := hg
  refine ⟨_, hF.bilinear L hG, ?_⟩
  filter_upwards [he, he'] with i hi hi' s z hz hs
  rw [hi s z hz hs, hi' s z hz hs]

theorem clm_apply {f : Hy (V 4 → E →L[ℝ] F)}
    (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => f z (g z)) :=
  hf.bilinear (.id ℝ _) hg

theorem smul {f : Hy (V 4 → ℝ)} (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => f z • g z) :=
  hf.bilinear (.lsmul ℝ ℝ) hg

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (V 4 → R)}

theorem mul (hf : Far β d f) (hg : Far β d g) :
    Far β d (fun z => f z * g z) :=
  hf.bilinear (.mul ℝ R) hg

theorem pow (hf : Far β d f) (n : ℕ) : Far β d (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact standard _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end

theorem sum {ι : Type*} {t : Finset ι} {f : Hy (ι → V 4 → E)}
    (hf : ∀ i ∈ t, Far β d (f i)) :
    Far β d (fun z => ∑ i ∈ t, f i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

variable {ι : Type} [Fintype ι] {T : ι → Type}
variable [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
variable {p : Hy (V 4 → ∀ i, T i)}

theorem apply (hp : Far β d p) (i : ι) : Far β d (fun z => p z i) :=
  hp.map (.proj i)

theorem pi (hp : ∀ i, Far β d (fun z => p z i)) : Far β d p := by
  classical
  have h : Far β d (fun z => ∑ i, Pi.single i (p z i)) :=
    sum fun i _ => (hp i).map (.single ℝ T i)
  simpa only [Finset.univ_sum_single] using h

end Far

namespace B

variable {f g : Hy (ℝ → V 4 → E)}

theorem mono_budget (hf : B β a d f) {β' : Budget} (hb : β ≤ β') : B β' a d f := by
  obtain ⟨f', hF, he⟩ := hf
  exact ⟨f', hF.mono_budget hb, he⟩

theorem congr (hf : B β a d f)
    (h : Ev (∀ b, bOK a b → ∀ z, diamond d z → f b z = g b z)) :
    B β a d g := by
  obtain ⟨f', hF, he⟩ := hf
  refine ⟨f', hF, ?_⟩
  filter_upwards [he, h] with i hi hi' s p z b hz hs hp hm
  exact (hi' b (bOK_of_bDom hz hs hp hm) _ hz.2.2.2.1).symm.trans (hi s p z b hz hs hp hm)

theorem const {c : Hy E} (hc : ‖c‖ ≲[β] 1) : B β a d (fun _ _ => c) :=
  ⟨_, LogChart.const hc, .of_forall (by intro i s p z b hz hs hp hm; rfl)⟩

theorem standard (c : E) : B β a d (fun _ _ => c) :=
  const (β.bound_one.mpr (β.const _))

theorem zero : B β a d (fun _ _ => (0 : E)) := standard _

theorem map (L : E →L[ℝ] F) (hf : B β a d f) :
    B β a d (fun b z => L (f b z)) := by
  obtain ⟨f', hF, he⟩ := hf
  refine ⟨_, hF.map L, ?_⟩
  filter_upwards [he] with i hi s p z b hz hs hp hm
  beta_reduce
  rw [hi s p z b hz hs hp hm]

theorem prodMk {g : Hy (ℝ → V 4 → F)} (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => (f b z, g b z)) := by
  obtain ⟨f', hF, he⟩ := hf
  obtain ⟨g', hG, he'⟩ := hg
  refine ⟨_, hF.prodMk hG, ?_⟩
  filter_upwards [he, he'] with i hi hi' s p z b hz hs hp hm
  beta_reduce
  rw [hi s p z b hz hs hp hm, hi' s p z b hz hs hp hm]

theorem fst {f : Hy (ℝ → V 4 → E × F)} (hf : B β a d f) :
    B β a d (fun b z => (f b z).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (ℝ → V 4 → E × F)} (hf : B β a d f) :
    B β a d (fun b z => (f b z).2) :=
  hf.map (.snd ℝ E F)

theorem add (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => f b z + g b z) :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E)

theorem neg (hf : B β a d f) : B β a d (fun b z => -f b z) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => f b z - g b z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear {g : Hy (ℝ → V 4 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => L (f b z) (g b z)) := by
  obtain ⟨f', hF, he⟩ := hf
  obtain ⟨g', hG, he'⟩ := hg
  refine ⟨_, hF.bilinear L hG, ?_⟩
  filter_upwards [he, he'] with i hi hi' s p z b hz hs hp hm
  beta_reduce
  rw [hi s p z b hz hs hp hm, hi' s p z b hz hs hp hm]

theorem clm_apply {f : Hy (ℝ → V 4 → E →L[ℝ] F)}
    (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => f b z (g b z)) :=
  hf.bilinear (.id ℝ _) hg

theorem smul {f : Hy (ℝ → V 4 → ℝ)} (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => f b z • g b z) :=
  hf.bilinear (.lsmul ℝ ℝ) hg

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (ℝ → V 4 → R)}

theorem mul (hf : B β a d f) (hg : B β a d g) :
    B β a d (fun b z => f b z * g b z) :=
  hf.bilinear (.mul ℝ R) hg

theorem pow (hf : B β a d f) (n : ℕ) : B β a d (fun b z => f b z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact standard _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end

theorem sum {ι : Type*} {t : Finset ι} {f : Hy (ι → ℝ → V 4 → E)}
    (hf : ∀ i ∈ t, B β a d (f i)) :
    B β a d (fun b z => ∑ i ∈ t, f i b z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

variable {ι : Type} [Fintype ι] {T : ι → Type}
variable [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
variable {p : Hy (ℝ → V 4 → ∀ i, T i)}

theorem apply (hp : B β a d p) (i : ι) : B β a d (fun b z => p b z i) :=
  hp.map (.proj i)

theorem pi (hp : ∀ i, B β a d (fun b z => p b z i)) : B β a d p := by
  classical
  have h : B β a d (fun b z => ∑ i, Pi.single i (p b z i)) :=
    sum fun i _ => (hp i).map (.single ℝ T i)
  simpa only [Finset.univ_sum_single] using h

end B

/-! ## Smoothness and derivatives

At fixed radial variables the annulus is open in the remaining spacetime variable.
Spatial derivatives cost an inverse radius. -/

structure Slice (f : V 4 → E) (s : ℝ) (z : V 4) (D : V 4 → E) : Prop where
  smooth : ContDiffAt ℝ ∞ f (sh s z)
  time : pd 0 f (sh s z) = D (Pi.single 0 1)
  space (i : Fin 3) : s • pd i.succ f (sh s z) = D (Pi.single i.succ 1)

theorem slice_of {s : ℝ} (hs : 0 < s) {z : V 4} (φ : V 4 → F) {D : V 4 →L[ℝ] F}
    {g : F → E} {f : V 4 → E}
    (hD : HasFDerivAt φ D z) (hφ : ContDiffAt ℝ ∞ φ z)
    (hg : ContDiffAt ℝ ∞ g (φ z))
    (he : ∀ᶠ y in 𝓝 z, f (sh s y) = g (φ y)) :
    Slice f s z (fun v => fderiv ℝ g (φ z) (D v)) := by
  have hf : ContDiffAt ℝ ∞ f (sh s z) :=
    smooth_of_comp_sh hs.ne' ((hg.comp _ hφ).congr_of_eventuallyEq he)
  have hfd := hf.differentiableAt (by simp)
  have hd : HasFDerivAt (fun y => f (sh s y)) _ z :=
    (((hg.differentiableAt (by simp)).hasFDerivAt).comp z hD).congr_of_eventuallyEq he
  refine ⟨hf, ?_, fun i => ?_⟩
  · rw [← pd_time_comp_sh hfd, pd, hd.fderiv]
    rfl
  · rw [← pd_space_comp_sh hfd, pd, hd.fderiv]
    rfl

theorem axis_slice {g : Hy ((ℝ × V 4) × ℝ → E)} {f : Hy (V 4 → E)}
    (hg : LogChart β (axisDom d) g)
    (he : Ev (∀ s z, (s, z) ∈ axisDom d → 0 < s → f (sh s z) = g ((s, z), Real.log s))) :
    Ev (∀ s z, (s, z) ∈ axisDom d → 0 < s →
      Slice f s z (fun v => fderiv ℝ g ((s, z), Real.log s) ((0, v), 0))) := by
  filter_upwards [hg.smooth, he] with i hi hi' s z hz hs
  exact slice_of hs (fun y => ((s, y), Real.log s))
    (((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _))
    ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
    (hi _ hz _) ((axisDom_eventually hz).mono fun y hy => hi' s y hy hs)

theorem far_slice {g : Hy ((ℝ × V 4) × ℝ → E)} {f : Hy (V 4 → E)}
    (hg : LogChart β (farDom d) g)
    (he : Ev (∀ p z, (p, z) ∈ farDom d → 0 < p → f (sh p⁻¹ z) = g ((p, z), Real.log p))) :
    Ev (∀ p z, (p, z) ∈ farDom d → 0 < p →
      Slice f p⁻¹ z (fun v => fderiv ℝ g ((p, z), Real.log p) ((0, v), 0))) := by
  filter_upwards [hg.smooth, he] with i hi hi' p z hz hp
  exact slice_of (inv_pos.mpr hp) (fun y => ((p, y), Real.log p))
    (((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _))
    ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
    (hi _ hz _) ((farDom_eventually hz).mono fun y hy => hi' p y hy hp)

theorem b_slice {g : Hy (BCoord × ℝ × ℝ → E)} {f : Hy (ℝ → V 4 → E)}
    (hg : LogChart β (bDom a d) g) (he : Ev (BRep a d f g)) :
    Ev (∀ s p z b, (s, p, z, b) ∈ bDom a d → 0 < s → 0 < p → s*p = b^4 →
      Slice (f b) s z (fun v =>
        fderiv ℝ g ((s, p, z, b), Real.log s, Real.log p) ((0, 0, v, 0), 0))) := by
  filter_upwards [hg.smooth, he] with i hi hi' s p z b hz hs hp h
  exact slice_of hs (fun y => ((s, p, y, b), Real.log s, Real.log p))
    (((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))).prodMk (hasFDerivAt_const _ _))
    ((contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (contDiffAt_id.prodMk contDiffAt_const))).prodMk contDiffAt_const)
    (hi _ hz _) ((bDom_eventually hz).mono fun y hy => hi' s p y b hy hs hp h)

/-! ## Outer face -/

private theorem along (z v : V 4) :
    Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
  have hc : Continuous (fun t : ℝ => z + t • v) :=
    continuous_const.add (continuous_id'.smul continuous_const)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using hc.tendsto 0

lemma LogChart.axis_deriv {g : Hy ((ℝ × V 4) × ℝ → E)} (h : LogChart β (axisDom d) g)
    (v : V 4) :
    LogChart β (axisDom d) (fun y => fderiv ℝ g y ((0, v), 0)) := by
  apply h.direction
  refine .of_forall ?_
  intro i x hx
  filter_upwards [(along x.2 v).eventually (axisDom_eventually hx)] with t ht'
  change (x.1 + t • (0:ℝ), x.2 + t • v) ∈ _
  rwa [smul_zero, add_zero]

namespace Axis

variable {f : Hy (V 4 → E)}

theorem mono (hf : Axis β d f) {d' : ℝ} (hd : d' ≤ d) : Axis β d' f := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, hg.mono (.of_forall (fun h => axisDom_mono hd h)),
    he.mono fun hi s z hz => hi s z (axisDom_mono hd hz)⟩

theorem smooth (hf : Axis β d f) :
    Ev (∀ z, punct d z → ContDiffAt ℝ ∞ f z) := by
  obtain ⟨g, hg, he⟩ := hf
  filter_upwards [axis_slice hg he] with i hi z hz
  have := (hi _ _ (axisDom_canon hz) hz.2).smooth
  rwa [sh_sh_inv hz.2.ne'] at this

theorem pd_time (hf : Axis β d f) : Axis β d (pd 0 f) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.axis_deriv (Pi.single 0 1),
    (axis_slice hg he).mono fun hi s z hz hs => (hi s z hz hs).time⟩

theorem pd_space (hf : Axis β d f) (i : Fin 3) :
    Axis β d (fun z => rz z • pd i.succ f z) := by
  obtain ⟨g, hg, he⟩ := hf
  apply Axis.of_canon (hg.axis_deriv (Pi.single i.succ 1))
  filter_upwards [axis_slice hg he] with j hj z hz
  have := (hj _ _ (axisDom_canon hz) hz.2).space i
  rwa [sh_sh_inv hz.2.ne'] at this

/-- Seed from smooth Cartesian data. -/
theorem of_tame (h : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt β f z) :
    Axis β d f := by
  refine ⟨_, LogChart.of_base (f := fun y => f (sh y.1 y.2)) ?_, .of_forall (by intros; rfl)⟩
  intro x hx
  have hid := JAt.id (s := True) (b := β) (axis_bound hx)
  exact (hid.fst.sh1 hid.snd).comp_left (h _ (hx.mono fun hx => hx.2.2))

theorem radius : Axis β d rz :=
  Axis.of_canon (LogChart.of_base fun _ hx => (JAt.id (axis_bound hx)).fst)
    (.of_forall (by intros; rfl))

theorem log_radius : Axis β d (fun z => Real.log (rz z)) :=
  Axis.of_canon LogChart.coord (.of_forall (by intros; rfl))

theorem angular : Axis β d (fun z => dir (sp z)) := by
  refine Axis.of_canon (LogChart.of_base fun _ hx => (JAt.id (axis_bound hx)).snd.sp1) ?_
  exact .of_forall (by intro i z hz; rw [sp_sh]; rfl)

/-- Evaluation in scaled coordinates, in any annular representation. -/
theorem eval (hf : Axis β d f) {s : Hy ℝ} {z : Hy (V 4)}
    (hz : Ev ((s, z) ∈ axisDom d)) (hs : Ev (0 < s)) (hl : Real.log s ≲[β] 1) :
    TameAt β (fun y => f (sh s y)) z := by
  obtain ⟨g, hg, he⟩ := hf
  have hu : ‖Real.log s‖ ≲[β] 1 := by ugrow [hl]
  have hpt : TameAt β (fun y : ℝ × V 4 => y) (s, z) := .id (axis_bound hz)
  have hm : TameAt β (fun y => ((s, y), Real.log s)) z :=
    ((JAt.const hpt.fst.val).prodMk (.id hpt.snd.val)).prodMk (.const hu)
  refine (hm.comp_left (hg.tame β le_rfl _ hz _ hu)).congr ?_
  filter_upwards [he, hz, hs] with i hi hi' hi''
  exact (axisDom_eventually hi').mono fun y hy => hi s y hy hi''

end Axis

theorem tame_of_sh {f : Hy (V 4 → E)} {z : Hy (V 4)} {s : Hy ℝ}
    (h : TameAt β (fun y => f (sh s y)) (sh s⁻¹ z))
    (hs : 1 ≲[β] s) : TameAt β f z := by
  have hi : ‖s⁻¹‖ ≲[β] 1 := by ugrow [hs]
  have hd : TameAt β (fun y => sh s⁻¹ y - sh s⁻¹ z) z := by
    simp only [← shCLM_apply, ← map_sub]
    exact (JAt.const hi).sh1 .id_center
  refine (h.comp_centered (f := sh s⁻¹) hd).congr ?_
  exact (hs.nz (.of_forall one_ne_zero)).mono fun hi =>
    Eventually.of_forall fun _ => (congrArg f (sh_sh_inv hi _)).symm

theorem Axis.tame {f : Hy (V 4 → E)} (hf : Axis β d f)
    {z : Hy (V 4)} (hz : Ev (punct d z)) (hr : 1 ≲[β] rz z) :
    TameAt β f z := by
  have hid : TameAt β (fun y => y) z :=
    .id (diamond_bound (hz.mono fun h => h.1))
  exact tame_of_sh (hf.eval (hz.mono fun h => axisDom_canon h) (hz.mono fun h => h.2)
    ((hid.rz1 hr).log1 hr).val1) hr

/-! ## Inner face -/

lemma LogChart.far_deriv {g : Hy ((ℝ × V 4) × ℝ → E)} (h : LogChart β (farDom d) g)
    (v : V 4) :
    LogChart β (farDom d) (fun y => fderiv ℝ g y ((0, v), 0)) := by
  apply h.direction
  refine .of_forall ?_
  intro i x hx
  filter_upwards [(along x.2 v).eventually (farDom_eventually hx)] with t ht'
  change (x.1 + t • (0:ℝ), x.2 + t • v) ∈ _
  rwa [smul_zero, add_zero]

namespace Far

variable {f : Hy (V 4 → E)}

theorem mono (hf : Far β d f) {d' : ℝ} (hd : d' ≤ d) : Far β d' f := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, hg.mono (.of_forall (fun h => farDom_mono hd h)),
    he.mono fun hi s z hz => hi s z (farDom_mono hd hz)⟩

theorem smooth (hf : Far β d f) :
    Ev (∀ z, slab d z → ContDiffAt ℝ ∞ f z) := by
  obtain ⟨g, hg, he⟩ := hf
  filter_upwards [far_slice hg he] with i hi z hz
  have := (hi _ _ (farDom_canon hz) (inv_pos.mpr (kap_one_pos z))).smooth
  rwa [inv_inv, sh_sh_inv (kap_one_pos z).ne'] at this

theorem pd_time (hf : Far β d f) : Far β d (pd 0 f) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.far_deriv (Pi.single 0 1),
    (far_slice hg he).mono fun hi s z hz hs => (hi s z hz hs).time⟩

theorem pd_space (hf : Far β d f) (i : Fin 3) :
    Far β d (fun z => kap 1 z • pd i.succ f z) := by
  obtain ⟨g, hg, he⟩ := hf
  apply Far.of_canon (hg.far_deriv (Pi.single i.succ 1))
  filter_upwards [far_slice hg he] with j hj z hz
  have := (hj _ _ (farDom_canon hz) (inv_pos.mpr (kap_one_pos z))).space i
  rwa [inv_inv, sh_sh_inv (kap_one_pos z).ne'] at this

/-- Evaluation in scaled coordinates, in any annular representation. -/
theorem eval (hf : Far β d f) {s : Hy ℝ} {z : Hy (V 4)}
    (hz : Ev ((s, z) ∈ farDom d)) (hs : Ev (0 < s)) (hl : Real.log s ≲[β] 1) :
    TameAt β (fun y => f (sh s⁻¹ y)) z := by
  obtain ⟨g, hg, he⟩ := hf
  have hu : ‖Real.log s‖ ≲[β] 1 := by ugrow [hl]
  have hpt : TameAt β (fun y : ℝ × V 4 => y) (s, z) := .id (far_bound hz)
  have hm : TameAt β (fun y => ((s, y), Real.log s)) z :=
    ((JAt.const hpt.fst.val).prodMk (.id hpt.snd.val)).prodMk (.const hu)
  refine (hm.comp_left (hg.tame β le_rfl _ hz _ hu)).congr ?_
  filter_upwards [he, hz, hs] with i hi hi' hi''
  exact (farDom_eventually hi').mono fun y hy => hi s y hy hi''

end Far

theorem Far.tame {f : Hy (V 4 → E)} (hf : Far β d f)
    {z : Hy (V 4)} (hz : Ev (slab d z)) (hl : Real.log (kap 1 z) ≲[β] 1) :
    TameAt β f z := by
  refine tame_of_sh ?_ (one_kap_bound z)
  have hl' : Real.log ((kap 1 z)⁻¹) ≲[β] 1 := by
    simp only [Real.log_inv]
    ugrow [hl]
  simpa only [inv_inv] using hf.eval (hz.mono fun h => farDom_canon h)
    (.of_forall (inv_pos.mpr (kap_one_pos _))) hl'

theorem Far.inv_radius : Far β d (fun z => (kap 1 z)⁻¹) :=
  Far.of_canon (LogChart.of_base fun _ hx => (JAt.id (far_bound hx)).fst)
    (.of_forall (by intros; rfl))

theorem Far.log_radius : Far β d (fun z => Real.log (kap 1 z)) :=
  Far.of_canon LogChart.coord.neg (.of_forall (by intros; simp))

theorem Far.normalized : Far β d (fun z => sh (kap 1 z)⁻¹ z) :=
  Far.of_canon (LogChart.of_base fun _ hx => (JAt.id (far_bound hx)).snd)
    (.of_forall (by intros; rfl))

/-! ## Two faces -/

lemma LogChart.b_deriv {g : Hy (BCoord × ℝ × ℝ → E)} (h : LogChart β (bDom a d) g)
    (v : V 4) :
    LogChart β (bDom a d) (fun y => fderiv ℝ g y ((0, 0, v, 0), 0)) := by
  apply h.direction
  refine .of_forall ?_
  intro i x hx
  filter_upwards [(along x.2.2.1 v).eventually (bDom_eventually hx)] with t ht
  change (x.1 + t • (0:ℝ), x.2.1 + t • (0:ℝ), x.2.2.1 + t • v, x.2.2.2 + t • (0:ℝ)) ∈ _
  simpa only [smul_zero, add_zero]

namespace B

variable {f : Hy (ℝ → V 4 → E)}

theorem mono (hf : B β a d f) {a' : Hy ℝ} {d' : ℝ} (ha : Ev (a' ≤ a)) (hd : d' ≤ d) :
    B β a' d' f := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨g, hg.mono (ha.mono fun h => bDom_mono h hd), ?_⟩
  filter_upwards [he, ha] with i hi hi' s p z b hz
  exact hi _ _ _ _ (bDom_mono hi' hd hz)

theorem smooth (hf : B β a d f) :
    Ev (∀ b, bOK a b → ∀ z, diamond d z → ContDiffAt ℝ ∞ (f b) z) := by
  obtain ⟨g, hg, he⟩ := hf
  filter_upwards [b_slice hg he] with i hi b hb z hz
  have := (hi _ _ _ _ (bDom_canon hb hz) (rho_pos hb.1 z) (frac_pos hb.1 z)
    (rho_mul_frac hb.1 z)).smooth
  rwa [sh_base hb.1] at this

theorem pd_time (hf : B β a d f) : B β a d (fun b => pd 0 (f b)) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.b_deriv (Pi.single 0 1),
    (b_slice hg he).mono fun hi s p z b hz hs hp hm => (hi s p z b hz hs hp hm).time⟩

theorem pd_space (hf : B β a d f) (i : Fin 3) :
    B β a d (fun b z => rho b z • pd i.succ (f b) z) := by
  obtain ⟨g, hg, he⟩ := hf
  apply B.of_canon (hg.b_deriv (Pi.single i.succ 1))
  filter_upwards [b_slice hg he] with j hj b hb z hz
  have := (hj _ _ _ _ (bDom_canon hb hz) (rho_pos hb.1 z) (frac_pos hb.1 z)
    (rho_mul_frac hb.1 z)).space i
  rwa [sh_base hb.1] at this

/-- Seed, using the canonical section. -/
theorem seed {g : Hy (BCoord → E)}
    (hg : ∀ x : Hy BCoord, Ev (x ∈ bDom a d) → TameAt β g x) :
    B β a d (fun b z => g (rho b z, frac b z, base b z, b)) :=
  B.of_canon (LogChart.of_base hg) (.of_forall (by intros; rfl))

theorem radius : B β a d rho :=
  seed (g := Prod.fst) fun _ hx => (JAt.id (b_bound hx)).fst

theorem fraction : B β a d frac :=
  seed (g := fun x => x.2.1) fun _ hx => (JAt.id (b_bound hx)).snd.fst

theorem normalized : B β a d base :=
  seed (g := fun x => x.2.2.1) fun _ hx => (JAt.id (b_bound hx)).snd.snd.fst

theorem parameter : B β a d (fun b _ => b) :=
  seed (g := fun x => x.2.2.2) fun _ hx => (JAt.id (b_bound hx)).snd.snd.snd

theorem log_radius : B β a d (fun b z => Real.log (rho b z)) :=
  B.of_canon LogChart.coord.fst (.of_forall (by intros; rfl))

theorem log_fraction : B β a d (fun b z => Real.log (frac b z)) :=
  B.of_canon LogChart.coord.snd (.of_forall (by intros; rfl))

theorem log_parameter : B β a d (fun b _ => Real.log b) := by
  apply ((log_radius.add log_fraction).mul (standard (1/4))).congr
  refine .of_forall ?_
  intro i b hb z _
  rw [← Real.log_mul (rho_pos hb.1 z).ne' (frac_pos hb.1 z).ne',
    rho_mul_frac hb.1, Real.log_pow]
  norm_num
  ring

theorem of_cartesian
    (h : ∀ b : Hy ℝ, Ev (|b| ≤ min a 1) → ∀ z : Hy (V 4), Ev (diamond d z) →
      TameAt β (fun y : ℝ × V 4 => f y.1 y.2) (b, z)) :
    B β a d f := by
  refine ⟨_, LogChart.of_base
    (f := fun y => f y.2.2.2 (sh y.1 y.2.2.1)) ?_, .of_forall (by intro i s p z b hz hs hp hm; rfl)⟩
  intro x hx
  have hid := JAt.id (s := True) (b := β) (b_bound hx)
  exact (hid.snd.snd.snd.prodMk (hid.fst.sh1 hid.snd.snd.fst)).comp_left
    (h _ (hx.mono fun hx => hx.2.2.2.2.2) _ (hx.mono fun hx => hx.2.2.2.1))

theorem of_tame {g : Hy (V 4 → E)}
    (h : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt β g z) :
    B β a d (fun _ z => g z) :=
  of_cartesian fun _ _ z hz => (h z hz).pre_snd

theorem flip (hf : B β a d f) : B β a d (fun b => f (-b)) := by
  obtain ⟨g, hg, he⟩ := hf
  let φ (x : BCoord) : BCoord := (x.1, x.2.1, x.2.2.1, -x.2.2.2)
  have hm (A : ℝ) : MapsTo φ (bDom A d) (bDom A d) :=
    fun _ hx => bDom_mono_b hx (abs_neg _).le
  refine ⟨_, hg.pull_base φ (.of_forall (by intro i; exact hm _)) ?_, ?_⟩
  · intro x hx
    have h := JAt.id (s := True) (b := β) (b_bound hx)
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk h.snd.snd.snd.neg))
  · filter_upwards [he] with i hi s p z b hz hs hp he
    exact hi s p z (-b) (hm _ hz) hs hp (by rw [(by decide : Even 4).neg_pow, he])

theorem eval_of_logs (hf : B β a d f)
    {s p b : Hy ℝ} {z : Hy (V 4)}
    (hz : Ev ((s, p, z, b) ∈ bDom a d))
    (hs : Ev (0 < s)) (hp : Ev (0 < p)) (hm : Ev (s*p = b^4))
    (hls : Real.log s ≲[β] 1) (hlp : Real.log p ≲[β] 1) :
    TameAt β (fun y => f b (sh s y)) z := by
  obtain ⟨g, hg, he⟩ := hf
  have hu : ‖(Real.log s, Real.log p)‖ ≲[β] 1 :=
    (JAt.id_prod (s := True) (by ugrow [hls]) (by ugrow [hlp])).val
  have h := JAt.id (s := True) (b := β) (b_bound hz)
  have hk : TameAt β (fun y => ((s, p, y, b), Real.log s, Real.log p)) z :=
    ((JAt.const h.fst.val).prodMk ((JAt.const h.snd.fst.val).prodMk
      ((JAt.id h.snd.snd.fst.val).prodMk (.const h.snd.snd.snd.val)))).prodMk (.const hu)
  refine (hk.comp_left (hg.tame β le_rfl _ hz _ hu)).congr ?_
  filter_upwards [he, hz, hs, hp, hm] with i hi hz hs hp hm
  exact (bDom_eventually hz).mono fun y hy => hi s p y b hy hs hp hm

/-- Evaluation after rescaling space by the local radius. -/
theorem eval (hf : B β a d f)
    {b : Hy ℝ} {z : Hy (V 4)} (hb : Ev (bOK a b)) (hz : Ev (diamond d z))
    (hl : Real.log b ≲[β] 1) :
    TameAt β (fun y => f b (sh (rho b z) y)) (base b z) :=
  hf.eval_of_logs ((hb.and hz).mono fun h => bDom_canon h.1 h.2)
    (hb.mono fun h => rho_pos h.1 z) (hb.mono fun h => frac_pos h.1 z)
    (hb.mono fun h => rho_mul_frac h.1 z)
    (log_bound hb hz hl).1 (log_bound hb hz hl).2

end B

/-! ## Lifts -/

/-- Evaluate an inner profile at the inner variable. -/
theorem Far.inner {f : Hy (V 4 → E)} (hf : Far β d f) :
    B β a d (fun b z => f (sh (b^4)⁻¹ z)) := by
  obtain ⟨g, hg, he⟩ := hf
  let φ (x : BCoord × ℝ × ℝ) := ((x.1.2.1, x.1.2.2.1), x.2.2)
  refine ⟨_, hg.pull φ ?_ ?_, ?_⟩
  · exact .of_forall (by
      intro i x hx u v
      exact ⟨_, far_of_bDom hx, u.2, v.2, fun _ => rfl⟩)
  · intro γ _ x hx u hu
    have hp : TameAt γ (fun p => p) (x, u) := .id_prod (b_bound hx) hu
    exact (hp.fst.snd.fst.prodMk hp.fst.snd.snd.fst).prodMk hp.snd.snd
  · filter_upwards [he] with i hi s p z b hz hs hp h
    beta_reduce
    rw [sh_sh, ← h, mul_inv_rev, inv_mul_cancel_right₀ hs.ne']
    exact hi p z (far_of_bDom hz) hp

section
variable {cut : ℝ → ℝ}

private def outRatio (x : BCoord) : ℝ :=
  x.2.1 / kap x.2.1 x.2.2.1

private theorem outRatio_mem {a : ℝ} {x : BCoord} (h : x ∈ bDom a d) :
    outRatio x ∈ Icc (0:ℝ) 1 := by
  have hk := h.2.2.1.kap_pos
  exact ⟨div_nonneg h.2.1 hk.le, (div_le_one hk).mpr (le_kap ..)⟩

private theorem outRatio_chart {cut : ℝ → E} (hc : ∀ p ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ cut p) :
    LogChart β (bDom a d) (fun x : BCoord × ℝ × ℝ => cut (outRatio x.1)) := by
  apply LogChart.of_base (f := fun y => cut (outRatio y))
  intro x hx
  have hp : TameAt β (fun p => p) x := .id (b_bound hx)
  have hb : 1 ≲[β] kap x.2.1 x.2.2.1 := ann_kap_bound (hx.mono fun hx => hx.2.2.1)
  have hr : TameAt β outRatio x :=
    hp.snd.fst.div1 (hp.snd.fst.kap1 hp.snd.snd.fst hb) hb
  exact hr.comp_left (.of_compact isCompact_Icc hc (hx.mono fun hx => outRatio_mem hx))

theorem B.of_fraction {cut : ℝ → E} (hc : ∀ p ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ cut p) :
    B β a d (fun b z => cut (frac b z)) := by
  refine ⟨_, outRatio_chart hc, .of_forall ?_⟩
  intro i s p z b hz hs hp h
  beta_reduce
  rw [frac_sh hs h]
  rfl

private theorem outRatio_zero (h : ∀ᶠ p in 𝓝 1, cut p = 0) (d : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a x, x ∈ bDom a d → rz x.2.2.1 < δ →
      ∀ᶠ y in 𝓝 x, cut (outRatio y) = 0 := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2, half_pos hε, ?_⟩
  intro a x hx hδ
  have hk := hx.2.2.1.kap_pos
  have ht : ContinuousAt outRatio x :=
    continuous_snd.fst.continuousAt.div
      (continuous_kap.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).continuousAt
      hk.ne'
  have hr : dist (outRatio x) 1 < ε := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (outRatio_mem hx).2), neg_sub, sub_lt_comm]
    refine (lt_div_iff₀ hk).mpr ?_
    have hk' := hx.2.2.1.kap_lower
    linarith only [kap_upper hx.2.1 x.2.2.1, hδ, mul_lt_mul_of_pos_left hk' hε]
  filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hr)] with y hy using he hy

private theorem outer_mem {a s p b : ℝ} {z : V 4}
    (h : (s, p, z, b) ∈ bDom a d) (hz : 0 < rz z) :
    (s * rz z, sh (rz z)⁻¹ z) ∈ axisDom d := by
  rw [mem_axisDom, ann_zero_iff, sh_sh, mul_inv_cancel_right₀ hz.ne',
    rz_sh (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
  exact ⟨mul_nonneg h.1 hz.le, by norm_num, h.2.2.2.1⟩

/-- Evaluate an outer profile away from the axis, cutting off toward the inner face. -/
theorem Axis.outer {f : Hy (V 4 → E)} (hf : Axis β d f)
    (hc : ∀ p ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ cut p) (hz : ∀ᶠ p in 𝓝 1, cut p = 0) :
    B β a d (fun b z => cut (frac b z) • f z) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨δ, hδ, hzero⟩ := outRatio_zero hz d
  let φ (x : BCoord × ℝ × ℝ) :=
    let k := rz x.1.2.2.1
    ((x.1.1 * k, sh k⁻¹ x.1.2.2.1), x.2.1 + Real.log k)
  let t : Hy (Set BCoord) := {x | x ∈ bDom a d ∧ δ ≤ rz x.2.2.1}
  have hφ : LogChart β t (fun x => g (φ x)) := by
    apply hg.pull φ
    · refine .of_forall ?_
      intro i x hx u v
      refine ⟨_, outer_mem hx.1 (hδ.trans_le hx.2),
        u.1 + Real.log (rz x.2.2.1), v.1, fun r => ?_⟩
      exact Prod.ext rfl (add_right_comm ..)
    · intro γ _ x hx u hu
      have hp : TameAt γ (fun p => p) (x, u) :=
        .id_prod (b_bound (hx.mono fun hx => hx.1)) hu
      have hb : 1 ≲[γ] rz x.2.2.1 :=
        .trans (y := δ) (by ugrow [hδ]) (.of_le (.of_forall hδ.le) (hx.mono fun hx => hx.2))
      have hk := hp.fst.snd.snd.fst.rz1 hb
      exact ((hp.fst.fst.mul1 hk).prodMk ((hk.inv1 hb).sh1 hp.fst.snd.snd.fst)).prodMk
        (hp.snd.fst.add (hk.log1 hb))
  have hsub : Ev (t ⊆ bDom a d) := .of_forall (fun hx => hx.1)
  refine ⟨_, (((outRatio_chart hc).mono hsub).smul hφ).extend ?_, ?_⟩
  · refine .of_forall ?_
    intro i x hx hxt u
    have hlt : rz x.2.2.1 < δ := lt_of_not_ge fun hk => hxt ⟨hx, hk⟩
    filter_upwards [(continuous_fst.tendsto (x, u)).eventually (hzero _ _ hx hlt)]
      with y hy
    rw [hy, zero_smul]
  · filter_upwards [he] with i hi s p z b h hs hp hm
    beta_reduce
    rw [frac_sh hs hm]
    change cut (outRatio (s, p, z, b)) • _ = cut (outRatio (s, p, z, b)) •
      g ((s * rz z, sh (rz z)⁻¹ z), Real.log s + Real.log (rz z))
    rcases lt_or_ge (rz z) δ with hlt|hk
    · rw [(hzero _ _ h hlt).self_of_nhds, zero_smul, zero_smul]
    · have hr := hδ.trans_le hk
      have he := hi _ _ (outer_mem h hr) (mul_pos hs hr)
      rw [sh_sh, mul_inv_cancel_right₀ hr.ne', Real.log_mul hs.ne' hr.ne'] at he
      rw [he]

theorem radius_ratio {b : ℝ} (hb : b ≠ 0) (z : V 4) :
    rz z / rho b z = √(1 - frac b z ^ 2) := by
  have hr := rho_pos hb z
  have he := kap_sq (b^4) z
  change rho b z ^ 2 = _ at he
  have h : 1 - frac b z ^ 2 = (rz z / rho b z)^2 := by
    rw [frac, div_pow, div_pow, sub_eq_iff_eq_add, ← add_div, ← he, div_self (by positivity)]
  rw [h, Real.sqrt_sq (div_nonneg (rz_nonneg _) hr.le)]

/-- Variant allowing a weight depending on the ratio between outer and regularized
radius (e.g., its reciprocal). -/
theorem Axis.outer_weight {f : Hy (V 4 → E)} (hf : Axis β d f)
    (hc : ∀ p ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ cut p) (hz : ∀ᶠ p in 𝓝 1, cut p = 0)
    {w : ℝ → ℝ} (hw : ∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ w r) :
    B β a d (fun b z => cut (frac b z) • w (rz z / rho b z) • f z) := by
  let c p := cut p * w (√(1 - p^2))
  have hz' : ∀ᶠ p in 𝓝 1, c p = 0 := by
    filter_upwards [hz] with p hp
    simp only [c, hp, zero_mul]
  have hc' (p) (hp : p ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ c p := by
    rcases hp.2.eq_or_lt with rfl|h
    · exact contDiffAt_const.congr_of_eventuallyEq hz'
    · have h' : 0 < 1 - p^2 := sub_pos.mpr (pow_lt_one₀ hp.1 h (by decide))
      exact (hc p hp).mul ((hw _ (Real.sqrt_pos.mpr h')).comp (f := fun p => √(1-p^2)) p
        ((contDiffAt_const.sub (contDiffAt_id.pow _)).sqrt h'.ne'))
  apply (hf.outer hc' hz').congr
  refine .of_forall ?_
  intro i b hb z _
  rw [radius_ratio hb.1, smul_smul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
