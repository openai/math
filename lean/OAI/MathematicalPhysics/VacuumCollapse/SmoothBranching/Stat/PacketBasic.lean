module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic

/-!
# Packet basics (V.D1.1)

Basic calculus for `NiceAt` (pointwise jet bounds with frequency
`p` — derivatives of order `k` may cost `p ^ k`), `Nice` (such bounds
everywhere), `Speed` and `Moderate`. Also elementary algebra of
`Spect`, `Low` and `Packed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

open Ultra Filter Topology
open scoped FastInstances FastInstances.Normed

variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Changing scale -/

theorem iter_rescale (k : ℕ) (f : X → E) (x : X) {r : ℝ} (hr : r ≠ 0) :
    iteratedFDeriv ℝ k (fun y => f (x + r • y)) 0 = r ^ k • iteratedFDeriv ℝ k f x := by
  let L : X ≃L[ℝ] X := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have h := L.iteratedFDerivWithin_comp_right (fun y => f (x + y))
    uniqueDiffOn_univ (Set.mem_univ (L 0)) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    map_zero, iteratedFDeriv_comp_add_left, add_zero] at h
  refine h.trans (ContinuousMultilinearMap.ext fun v => ?_)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
  change (iteratedFDeriv ℝ k f x) (fun i => r • v i) = _
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (iteratedFDeriv ℝ k f x).map_smul_univ (fun _ => r) v

private theorem rescale_cd (k : ℕ) (f : X → E) (x : X) {p : ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun y => f (x + p⁻¹ • y)) 0 ↔ ContDiffAt ℝ k f x := by
  constructor
  · intro h
    have c : ContDiffAt ℝ k (fun y => p • (y - x)) x :=
      contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const)
    rw [← smul_zero p, ← sub_self x] at h
    simpa only [Function.comp_def, inv_smul_smul₀ hp, add_sub_cancel] using h.comp x c
  · intro h
    rw [← add_zero x, ← smul_zero p⁻¹] at h
    have c : ContDiffAt ℝ k (fun y => x + p⁻¹ • y) 0 :=
      contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
    exact h.comp 0 c

variable {b c : Budget} {p q A B : Hy ℝ}

section

variable {f g : Hy (X → E)} {x : Hy X}

theorem sum_bound {ι : Type*} {s : Finset ι} {v : Hy (ι → ℝ)}
    (h : ∀ i ∈ s, v i ≲[b] A) : ∑ i ∈ s, v i ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem allJet_of_iter (cd : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x))
    (h : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≲[b] A) : AllJetAt b A f x := by
  intro k
  refine .of_iter (cd k) fun i hi => ?_
  obtain ⟨j, hj⟩ := std_zero_iff.mp ((Std.const k).of_le hi)
  refine .trans (.of_ev_eq ?_) (h j)
  exact hj.mono fun e => by rw [e]

namespace NiceAt

theorem jet (h : NiceAt b p A f x) :
    AllJetAt b A (fun y => f (x + p⁻¹ • y)) 0 := h

private theorem rescale_iter (k : ℕ) (hp : Ev (p ≠ 0)) :
    (‖iteratedFDeriv ℝ k (fun y => f (x + p⁻¹ • y)) 0‖ ≲[b] A) ↔
    (‖iteratedFDeriv ℝ k f x‖ ≲[b] A * p ^ k) := by
  have he : Ev (‖iteratedFDeriv ℝ k (fun y => f (x + p⁻¹ • y)) 0‖ =
      |(p ^ k)⁻¹| * ‖iteratedFDeriv ℝ k f x‖) := by
    filter_upwards [hp] with i hi
    rw [iter_rescale _ _ _ (inv_ne_zero hi), norm_smul, inv_pow, Real.norm_eq_abs]
  have nz : Ev (p ^ k ≠ 0) := hp.mono (pow_ne_zero _)
  constructor <;> intro h <;> fgrow [he, nz, h]

theorem val (h : NiceAt b p A f x) : ‖f x‖ ≲[b] A := by
  simpa only [smul_zero, add_zero] using h.jet.val

theorem cd (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k f x) :=
  (hp.and (h k).cd).mono fun h => (rescale_cd k f x h.1).mp h.2

theorem iter (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f x‖ ≲[b] A * p ^ k :=
  (rescale_iter k hp).mp ((h k).iter (.of_forall le_rfl))

theorem of_iter (hp : Ev (p ≠ 0)) (cd : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x))
    (h : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≲[b] A * p ^ k) :
    NiceAt b p A f x :=
  allJet_of_iter (fun k => (hp.and (cd k)).mono fun h => (rescale_cd k f x h.1).mpr h.2)
    (fun k => (rescale_iter k hp).mpr (h k))

theorem one_iff : NiceAt b 1 A f x ↔ AllJetAt b A f x := by
  have nz : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero
  constructor
  · intro h
    exact allJet_of_iter (h.cd nz)
      fun k => by simpa only [one_pow, mul_one] using h.iter nz k
  · intro h
    refine of_iter nz (fun k => (h k).cd) ?_
    simp only [one_pow, mul_one]
    exact fun k => (h k).iter (.of_forall le_rfl)

theorem mono (h : NiceAt b p A f x) (hA : A ≲[b] B) :
    NiceAt b p B f x :=
  h.jet.mono hA

theorem mono_budget (h : NiceAt b p A f x) (hb : b ≤ c) :
    NiceAt c p A f x :=
  h.jet.mono_budget hb

theorem mono_freq (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (hq : p ≲[b] q) :
    NiceAt b q A f x :=
  of_iter (hq.nz hp) (h.cd hp)
    fun k => (h.iter hp k).trans (.mul .rfl (hq.pow k))

theorem plain (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (hp' : p ≲[b] 1) :
    AllJetAt b A f x :=
  one_iff.mp (h.mono_freq hp hp')

theorem congr (h : NiceAt b p A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : NiceAt b p A g x := by
  refine h.jet.congr ?_
  filter_upwards [he] with i hi
  refine hi.comp_tendsto ?_
  have hc : ContinuousAt (fun y => x + p⁻¹ • y) 0 :=
    continuousAt_const.add (continuousAt_const.smul continuousAt_id)
  simpa only [ContinuousAt, smul_zero, add_zero] using hc

theorem congr_point {y : Hy X} (h : NiceAt b p A f x) (he : Ev (x = y)) :
    NiceAt b p A f y :=
  h.jet.congr (he.mono fun h => by rw [h])

protected theorem fderiv (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) :
    NiceAt b p (A * p) (fderiv ℝ f) x := by
  refine of_iter hp (fun k => (h.cd hp (k + 1)).mono fun c =>
    c.fderiv_right (Nat.cast_succ k).ge) ?_
  intro k
  simpa only [norm_iteratedFDeriv_fderiv, pow_succ', mul_assoc] using h.iter hp (k + 1)

theorem of_fderiv (hp : Ev (p ≠ 0)) (hv : ‖f x‖ ≲[b] A)
    (hd : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y))
    (h : NiceAt b p (A * p) (fderiv ℝ f) x) : NiceAt b p A f x := by
  refine of_iter hp (fun k => ?_) ?_
  · filter_upwards [hd, h.cd hp k] with i hd hc
    have h' : ContDiffAt ℝ (k + 1) f x := by
      rw [contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨_, (hd.mono fun _ c => c.hasFDerivAt).exists_mem, hc⟩
    exact h'.of_le (le_self_add ..)
  · intro k
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hv
    | succ k =>
      simpa only [norm_iteratedFDeriv_fderiv, pow_succ', mul_assoc] using h.iter hp k

/-! ## Elementary operations -/

theorem const {v : Hy E} (hv : ‖v‖ ≲[b] A) :
    NiceAt b p A (fun _ => v) x := AllJetAt.const hv

theorem zero : NiceAt b p A (fun _ => (0 : E)) x := AllJetAt.zero

theorem add (hf : NiceAt b p A f x) (hg : NiceAt b p A g x) :
    NiceAt b p A (fun y => f y + g y) x := hf.jet.add hg.jet

theorem neg (hf : NiceAt b p A f x) :
    NiceAt b p A (fun y => -f y) x := hf.jet.neg

theorem sub (hf : NiceAt b p A f x) (hg : NiceAt b p A g x) :
    NiceAt b p A (fun y => f y - g y) x := hf.jet.sub hg.jet

theorem center (hf : NiceAt b p A f x) :
    NiceAt b p A (fun y => f y - f x) x := hf.sub (.const hf.val)

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → X → E)}
    (h : ∀ i ∈ s, NiceAt b p A (f i) x) :
    NiceAt b p A (fun y => ∑ i ∈ s, f i y) x :=
  AllJetAt.sum (f := fun i y => f i (x + p⁻¹ • y)) h

theorem prodMk {g : Hy (X → F)} (hf : NiceAt b p A f x) (hg : NiceAt b p A g x) :
    NiceAt b p A (fun y => (f y, g y)) x := hf.jet.prodMk hg.jet

theorem clm_comp {L : Hy (E →L[ℝ] F)} (hf : NiceAt b p A f x) (hL : ‖L‖ ≲[b] B) :
    NiceAt b p (B * A) (fun y => L (f y)) x := hf.jet.clm_comp hL

theorem map (L : E →L[ℝ] F) (hf : NiceAt b p A f x) :
    NiceAt b p A (fun y => L (f y)) x := hf.jet.map L

theorem clm_apply {f : Hy (X → E →L[ℝ] F)} (hf : NiceAt b p A f x) (hg : NiceAt b p B g x) :
    NiceAt b p (A * B) (fun y => f y (g y)) x := hf.jet.clm_apply hg.jet

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (X → F)}
    (hf : NiceAt b p A f x) (hg : NiceAt b p B g x) :
    NiceAt b p (A * B) (fun y => L (f y) (g y)) x := hf.jet.bilinear L hg.jet

theorem smul {f : Hy (X → ℝ)} (hf : NiceAt b p A f x) (hg : NiceAt b p B g x) :
    NiceAt b p (A * B) (fun y => f y • g y) x := hf.jet.smul hg.jet

theorem const_smul {c : Hy ℝ} (hf : NiceAt b p A f x) (hc : c ≲[b] B) :
    NiceAt b p (B * A) (fun y => c • f y) x := hf.jet.const_smul hc

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (X → R)}
    (hf : NiceAt b p A f x) (hg : NiceAt b p B g x) :
    NiceAt b p (A * B) (fun y => f y * g y) x := hf.jet.mul hg.jet

section
variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (X → ∀ i, W i)}

theorem apply (hf : NiceAt b p A f x) (i : ι) :
    NiceAt b p A (fun y => f y i) x := hf.jet.apply i

theorem pi (hf : ∀ i, NiceAt b p A (fun y => f y i) x) :
    NiceAt b p A f x := AllJetAt.pi hf

end

theorem boost (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (hq : p ≲[b] q)
    (hv : ‖f x‖ ≲[b] B) (hd : A * p ≲[b] B * q) : NiceAt b q B f x := by
  refine of_iter (hq.nz hp) (h.cd hp) ?_
  intro k
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hv
  | succ k =>
    refine (h.iter hp (k + 1)).trans ?_
    simpa only [pow_succ', mul_assoc] using hd.mul (hq.pow k)

/-! ## Composition -/

theorem comp_center {g : Hy (E → F)} (hg : NiceAt b p A g (f x)) (hp : Ev (p ≠ 0))
    (hf : NiceAt b q p⁻¹ (fun y => f y - f x) x) : NiceAt b q A (g ∘ f) x := by
  let F₀ : Hy (X → E) := fun y => p • (f (x + q⁻¹ • y) - f x)
  have h : AllJetAt b 1 F₀ 0 :=
    (hf.jet.const_smul (.refl p)).mono (by fgrow [hp])
  have hz : Ev (0 = F₀ 0) := by
    simp only [F₀, smul_zero, add_zero, sub_self]
    exact .of_forall trivial
  refine (h.comp_left (hg.jet.congr_point hz)).congr ?_
  filter_upwards [hp] with i hi
  simp only [F₀, inv_smul_smul₀ hi, add_sub_cancel, Function.comp_apply]
  exact .rfl

theorem comp {g : Hy (E → F)} (hg : NiceAt b p A g (f x)) (hp : Ev (p ≠ 0))
    (hf : NiceAt b q p⁻¹ f x) : NiceAt b q A (g ∘ f) x :=
  hg.comp_center hp hf.center

theorem comp_slow_center {g : Hy (E → F)} (hg : NiceAt b p A g (f x))
    (hp : 1 ≲[b] p) (hf : AllJetAt b 1 (fun y => f y - f x) x) :
    NiceAt b p A (g ∘ f) x := by
  have nz : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero
  refine hg.comp_center (hp.nz nz) ((one_iff.mpr hf).boost nz hp ?_ (by fgrow [hp]))
  simp only [sub_self, norm_zero]
  exact .zero

theorem comp_slow {g : Hy (E → F)} (hg : NiceAt b p A g (f x))
    (hp : 1 ≲[b] p) (hf : AllJetAt b 1 f x) :
    NiceAt b p A (g ∘ f) x :=
  hg.comp_slow_center hp (hf.sub (.const hf.val))

theorem comp_clm (L : X →L[ℝ] E) {g : Hy (E → F)} (hg : NiceAt b p A g (L x)) :
    NiceAt b p A (fun y => g (L y)) x := by
  have h : AllJetAt b 1 (fun y => L y) 0 :=
    .of_clm (L := L) (.const _) (.const _)
  simpa only [NiceAt, map_add, map_smul] using
    h.comp_left (hg.jet.congr_point (.of_forall (map_zero L).symm))

theorem comp_add_left (a : Hy X) (h : NiceAt b p A f (a + x)) :
    NiceAt b p A (fun y => f (a + y)) x := by
  simpa only [NiceAt, add_assoc] using h

/-! ## Partials -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}

protected theorem pd (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (i : ι) :
    NiceAt b p (A * p) (pd i f) x :=
  (h.fderiv hp).map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

protected theorem pds (h : NiceAt b p A f x) (hp : Ev (p ≠ 0)) (l : List ι) :
    NiceAt b p (A * p ^ l.length) (pds l f) x := by
  induction l with
  | nil => simpa only [List.length_nil, pow_zero, mul_one, pds_nil] using h
  | cons i l ih =>
    simpa only [List.length_cons, pow_succ, mul_assoc, pds_cons] using ih.pd hp i

theorem of_pds (hp : Ev (p ≠ 0)) (cd : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x))
    (h : ∀ l : List ι, ‖pds l f x‖ ≲[b] A * p ^ l.length) : NiceAt b p A f x := by
  refine of_iter hp cd fun k => .trans
    (.of_le (.of_forall (norm_nonneg _)) ((cd k).mono norm_iteratedFDeriv_le_sum_pds))
    (sum_bound (v := fun i => ‖pds (List.ofFn i) f x‖) fun i _ => ?_)
  simpa only [List.length_ofFn] using h (List.ofFn i)

end

end NiceAt

/-! ## Global bounds -/

namespace Nice

theorem congr (h : Nice b p A f) (he : Ev (f = g)) : Nice b p A g :=
  fun x => (h x).congr (he.mono fun e => by rw [e])

theorem val (h : Nice b p A f) (x : Hy X) : ‖f x‖ ≲[b] A :=
  (h x).val

theorem cd (h : Nice b p A f) (hp : Ev (p ≠ 0)) (k : ℕ) :
    Ev (ContDiff ℝ k f) :=
  (ev_forall.mpr fun x => (h x).cd hp k).mono contDiff_iff_contDiffAt.mpr

theorem mono (h : Nice b p A f) (hA : A ≲[b] B) :
    Nice b p B f :=
  fun x => (h x).mono hA

theorem mono_budget (h : Nice b p A f) (hb : b ≤ c) :
    Nice c p A f :=
  fun x => (h x).mono_budget hb

theorem mono_freq (h : Nice b p A f) (hp : Ev (p ≠ 0)) (hq : p ≲[b] q) :
    Nice b q A f :=
  fun x => (h x).mono_freq hp hq

protected theorem fderiv (h : Nice b p A f) (hp : Ev (p ≠ 0)) :
    Nice b p (A * p) (fderiv ℝ f) :=
  fun x => (h x).fderiv hp

theorem const {v : Hy E} (hv : ‖v‖ ≲[b] A) :
    Nice b p A (fun _ : X => v) :=
  fun _ => .const hv

theorem zero : Nice b p A (fun _ : X => (0 : E)) :=
  fun _ => .zero

theorem add (hf : Nice b p A f) (hg : Nice b p A g) :
    Nice b p A (fun y => f y + g y) :=
  fun x => (hf x).add (hg x)

theorem neg (hf : Nice b p A f) :
    Nice b p A (fun y => -f y) :=
  fun x => (hf x).neg

theorem sub (hf : Nice b p A f) (hg : Nice b p A g) :
    Nice b p A (fun y => f y - g y) :=
  fun x => (hf x).sub (hg x)

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → X → E)}
    (h : ∀ i ∈ s, Nice b p A (f i)) :
    Nice b p A (fun y => ∑ i ∈ s, f i y) :=
  fun x => NiceAt.sum (f := f) fun i hi => h i hi x

theorem prodMk {g : Hy (X → F)} (hf : Nice b p A f) (hg : Nice b p A g) :
    Nice b p A (fun y => (f y, g y)) :=
  fun x => (hf x).prodMk (hg x)

theorem clm_comp {L : Hy (E →L[ℝ] F)} (hf : Nice b p A f) (hL : ‖L‖ ≲[b] B) :
    Nice b p (B * A) (fun y => L (f y)) :=
  fun x => (hf x).clm_comp hL

theorem map (L : E →L[ℝ] F) (hf : Nice b p A f) :
    Nice b p A (fun y => L (f y)) :=
  fun x => (hf x).map L

theorem clm_apply {f : Hy (X → E →L[ℝ] F)} (hf : Nice b p A f) (hg : Nice b p B g) :
    Nice b p (A * B) (fun y => f y (g y)) :=
  fun x => (hf x).clm_apply (hg x)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (X → F)}
    (hf : Nice b p A f) (hg : Nice b p B g) :
    Nice b p (A * B) (fun y => L (f y) (g y)) :=
  fun x => (hf x).bilinear L (hg x)

theorem smul {f : Hy (X → ℝ)} (hf : Nice b p A f) (hg : Nice b p B g) :
    Nice b p (A * B) (fun y => f y • g y) :=
  fun x => (hf x).smul (hg x)

theorem const_smul {c : Hy ℝ} (hf : Nice b p A f) (hc : c ≲[b] B) :
    Nice b p (B * A) (fun y => c • f y) :=
  fun x => (hf x).const_smul hc

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (X → R)}
    (hf : Nice b p A f) (hg : Nice b p B g) :
    Nice b p (A * B) (fun y => f y * g y) :=
  fun x => (hf x).mul (hg x)

section
variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (X → ∀ i, W i)}

theorem apply (hf : Nice b p A f) (i : ι) :
    Nice b p A (fun y => f y i) :=
  fun x => (hf x).apply i

theorem pi (hf : ∀ i, Nice b p A (fun y => f y i)) :
    Nice b p A f :=
  fun x => .pi fun i => hf i x

end

theorem comp {g : Hy (E → F)} (hg : Nice b p A g) (hp : Ev (p ≠ 0))
    (hf : Nice b q p⁻¹ f) : Nice b q A (g ∘ f) :=
  fun x => (hg (f x)).comp hp (hf x)

theorem comp_clm (L : X →L[ℝ] E) {g : Hy (E → F)} (hg : Nice b p A g) :
    Nice b p A (fun y => g (L y)) :=
  fun x => (hg (L x)).comp_clm L

theorem comp_add_left (a : Hy X) (h : Nice b p A f) :
    Nice b p A (fun y => f (a + y)) :=
  fun x => (h (a + x)).comp_add_left a

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Hy ((ι → ℝ) → E)}

protected theorem pd (h : Nice b p A f) (hp : Ev (p ≠ 0)) (i : ι) :
    Nice b p (A * p) (pd i f) :=
  fun x => (h x).pd hp i

protected theorem pds (h : Nice b p A f) (hp : Ev (p ≠ 0)) (l : List ι) :
    Nice b p (A * p ^ l.length) (pds l f) :=
  fun x => (h x).pds hp l

end

end Nice

variable [Freq]

namespace Moderate

theorem congr (hf : Moderate f) (he : Ev (f = g)) : Moderate g :=
  fun x => (hf x).congr (he.mono fun e => by rw [e])

theorem val (hf : Moderate f) (x : Hy X) : ‖f x‖ ≲[poly] 1 :=
  (hf x).val

theorem nice (hf : Moderate f) : Nice poly 1 1 f :=
  fun x => NiceAt.one_iff.mpr (hf x)

theorem cd (hf : Moderate f) (k : ℕ) : Ev (ContDiff ℝ k f) :=
  hf.nice.cd (.of_forall one_ne_zero) k

theorem cont (hf : Moderate f) : Ev (Continuous f) :=
  (hf.cd 0).mono fun h => h.continuous

theorem const {v : Hy E} (hv : ‖v‖ ≲[poly] 1) : Moderate (fun _ : X => v) :=
  fun _ => .const hv

theorem zero : Moderate (0 : Hy (X → E)) := fun _ => .zero

theorem add (hf : Moderate f) (hg : Moderate g) : Moderate (f + g) :=
  fun x => (hf x).add (hg x)

theorem neg (hf : Moderate f) : Moderate (-f) :=
  fun x => (hf x).neg

theorem sub (hf : Moderate f) (hg : Moderate g) : Moderate (f - g) :=
  fun x => (hf x).sub (hg x)

theorem prodMk {g : Hy (X → F)} (hf : Moderate f) (hg : Moderate g) :
    Moderate (fun x => (f x, g x)) :=
  fun x => (hf x).prodMk (hg x)

theorem clm_comp {L : Hy (E →L[ℝ] F)} (hf : Moderate f) (hL : ‖L‖ ≲[poly] 1) :
    Moderate (fun x => L (f x)) :=
  fun x => by simpa only [one_mul] using (hf x).clm_comp hL

theorem map (L : E →L[ℝ] F) (hf : Moderate f) : Moderate (fun x => L (f x)) :=
  fun x => (hf x).map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (X → F)}
    (hf : Moderate f) (hg : Moderate g) : Moderate (fun x => L (f x) (g x)) :=
  fun x => by simpa only [one_mul] using (hf x).bilinear L (hg x)

theorem comp {g : Hy (E → F)} (hg : Moderate g) (hf : Moderate f) : Moderate (g ∘ f) :=
  fun x => (hf x).comp_left (hg (f x))

protected theorem fderiv (hf : Moderate f) : Moderate (fderiv ℝ f) :=
  fun x => (hf x).fderiv

end Moderate

theorem Nice.moderate (hf : Nice b p A f) (hb : b ≤ poly)
    (hp : Tame p) (hA : A ≲[poly] 1) : Moderate f :=
  fun x => ((((hf x).mono_budget hb).mono hA).plain hp.nz hp.1)

/-! ## Speeds -/

theorem exists_envelope (hA : A ≲[poly] 1) :
    ∃ B : Hy ℝ, Tame B ∧ A ≲ₛ B := by
  rcases tame_or_tiny hA with h | h
  · exact ⟨A, h, .rfl⟩
  · exact ⟨1, .one, h.small .one⟩

theorem exists_pair_envelope (hA : A ≲[poly] 1) (hB : B ≲[poly] 1) :
    ∃ C : Hy ℝ, Tame C ∧ A ≲ₛ C ∧ B ≲ₛ C := by
  rcases bound_total A B with h | h
  · obtain ⟨C, hc, h'⟩ := exists_envelope hB
    exact ⟨C, hc, (subpow.of_bound h).trans h', h'⟩
  · obtain ⟨C, hc, h'⟩ := exists_envelope hA
    exact ⟨C, hc, h', (subpow.of_bound h).trans h'⟩

theorem Nice.speed (hf : Nice subpow p A f) (hA : A ≲[poly] 1) :
    Speed p f := by
  obtain ⟨B, hb, h⟩ := exists_envelope hA
  exact ⟨B, hb, hf.mono h⟩

namespace Speed

theorem moderate (hf : Speed p f) (hp : Tame p) : Moderate f := by
  obtain ⟨A, h, hf⟩ := hf
  exact hf.moderate subpow_le_poly hp h.1

theorem congr (hf : Speed p f) (he : Ev (f = g)) : Speed p g := by
  obtain ⟨A, h, hf⟩ := hf
  exact ⟨A, h, hf.congr he⟩

theorem mono (hf : Speed p f) (hp : Ev (p ≠ 0)) (hq : p ≲ₛ q) : Speed q f := by
  obtain ⟨A, h, hf⟩ := hf
  exact ⟨A, h, hf.mono_freq hp hq⟩

theorem joint {g : Hy (X → F)} (hf : Speed p f) (hg : Speed p g) :
    ∃ C : Hy ℝ, Tame C ∧ Nice subpow p C f ∧ Nice subpow p C g := by
  obtain ⟨A, ha, hf⟩ := hf
  obtain ⟨B, hb, hg⟩ := hg
  obtain ⟨C, hc, h, h'⟩ := exists_pair_envelope ha.1 hb.1
  exact ⟨C, hc, hf.mono h, hg.mono h'⟩

theorem const {v : Hy E} (hv : ‖v‖ ≲[poly] 1) : Speed p (fun _ : X => v) :=
  (Nice.const .rfl).speed hv

theorem zero : Speed p (0 : Hy (X → E)) := ⟨1, .one, .zero⟩

theorem add (hf : Speed p f) (hg : Speed p g) : Speed p (f + g) := by
  obtain ⟨C, h, hf, hg⟩ := hf.joint hg
  exact ⟨C, h, hf.add hg⟩

theorem neg (hf : Speed p f) : Speed p (-f) := by
  obtain ⟨A, h, hf⟩ := hf
  exact ⟨A, h, hf.neg⟩

theorem sub (hf : Speed p f) (hg : Speed p g) : Speed p (f - g) := by
  obtain ⟨C, h, hf, hg⟩ := hf.joint hg
  exact ⟨C, h, hf.sub hg⟩

theorem map (L : E →L[ℝ] F) (hf : Speed p f) : Speed p (fun x => L (f x)) := by
  obtain ⟨A, h, hf⟩ := hf
  exact ⟨A, h, hf.map L⟩

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (X → F)}
    (hf : Speed p f) (hg : Speed p g) : Speed p (fun x => L (f x) (g x)) := by
  obtain ⟨A, ha, hf⟩ := hf
  obtain ⟨B, hb, hg⟩ := hg
  exact ⟨A * B, ha.mul hb, hf.bilinear L hg⟩

theorem comp {g : Hy (E → F)} (hg : Speed p g) (hp : 1 ≲ₛ p)
    (hf : ∀ x : Hy X, AllJetAt subpow 1 (fun y => f y - f x) x) :
    Speed p (g ∘ f) := by
  obtain ⟨A, h, hg⟩ := hg
  exact ⟨A, h, fun x => (hg (f x)).comp_slow_center hp (hf x)⟩

protected theorem fderiv (hf : Speed p f) (hp : Tame p) : Speed p (fderiv ℝ f) := by
  obtain ⟨A, h, hf⟩ := hf
  exact ⟨A * p, h.mul hp, hf.fderiv hp.nz⟩

end Speed

end

variable [Freq]

/-! ## Fields on the torus -/

open Micro

variable {n : ℕ} {f g : Hy (V n → E)}

namespace TReg

theorem congr (hf : TReg f) (he : Ev (f = g)) : TReg g :=
  ⟨(he.and hf.per).mono (fun h => by rw [← h.1]; exact h.2), hf.mod.congr he⟩

theorem val (hf : TReg f) (x : Hy (V n)) : ‖f x‖ ≲[poly] 1 := hf.mod.val x

theorem cd (hf : TReg f) (k : ℕ) : Ev (ContDiff ℝ k f) := hf.mod.cd k

theorem cont (hf : TReg f) : Ev (Continuous f) := hf.mod.cont

theorem const {v : Hy E} (hv : ‖v‖ ≲[poly] 1) :
    TReg (fun _ : V n => v) :=
  ⟨.of_forall (.const _), .const hv⟩

theorem zero : TReg (0 : Hy (V n → E)) := ⟨.of_forall .zero, .zero⟩

theorem add (hf : TReg f) (hg : TReg g) : TReg (f + g) :=
  ⟨(hf.per.and hg.per).mono (fun h => h.1.add h.2), hf.mod.add hg.mod⟩

theorem neg (hf : TReg f) : TReg (-f) :=
  ⟨hf.per.mono TPer.neg, hf.mod.neg⟩

theorem sub (hf : TReg f) (hg : TReg g) : TReg (f - g) :=
  ⟨(hf.per.and hg.per).mono (fun h => h.1.sub h.2), hf.mod.sub hg.mod⟩

theorem prodMk {g : Hy (V n → F)} (hf : TReg f) (hg : TReg g) :
    TReg (fun x => (f x, g x)) :=
  ⟨(hf.per.and hg.per).mono (fun h => h.1.map₂ h.2 Prod.mk), hf.mod.prodMk hg.mod⟩

theorem map (L : E →L[ℝ] F) (hf : TReg f) : TReg (fun x => L (f x)) :=
  ⟨hf.per.mono (fun h => h.map L), hf.mod.map L⟩

theorem clm_comp {L : Hy (E →L[ℝ] F)} (hf : TReg f) (hL : ‖L‖ ≲[poly] 1) :
    TReg (fun x => L (f x)) :=
  ⟨hf.per.mono (fun h => h.map L), hf.mod.clm_comp hL⟩

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V n → F)}
    (hf : TReg f) (hg : TReg g) : TReg (fun x => L (f x) (g x)) :=
  ⟨(hf.per.and hg.per).mono (fun h => h.1.map₂ h.2 (fun x y => L x y)), hf.mod.bilinear L hg.mod⟩

theorem const_smul {c : Hy ℝ} (hf : TReg f) (hc : c ≲[poly] 1) : TReg (c • f) :=
  (const (v := c) hc.abs).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem shift (hf : TReg f) (a : Hy (V n)) : TReg (fun x => f (a + x)) := by
  refine ⟨?_, fun x => (hf.mod (a + x)).comp_add_left a⟩
  filter_upwards [hf.per] with i h
  intro x k
  simpa only [add_assoc] using h (a + x) k

protected theorem fderiv (hf : TReg f) : TReg (fderiv ℝ f) := by
  refine ⟨?_, hf.mod.fderiv⟩
  filter_upwards [hf.per] with i h
  intro x k
  rw [← fderiv_comp_add_right, show (fun y => f (y + grid k)) = f from funext fun y => h y k]

protected theorem pd (hf : TReg f) (i : Fin n) : TReg (pd i f) :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

end TReg

/-! ## Time slices -/

omit [Freq] in
theorem txPlus (t s : ℝ) (x y : V n) :
    tx (t + s) (x + y) = tx t x + tx s y :=
  map_add (txCLE n) (t, x) (s, y)

omit [Freq] in
theorem gridCons (i : ℤ) (k : Λ n) :
    grid (Fin.cons i k) = tx i (grid k) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rw [tx_succ]; simp only [grid, Fin.cons_succ]

omit [Freq] in
theorem slicePer {Z : Type*} {f : V (n + 1) → Z} (h : TPer f) (t : ℝ) :
    TPer (fun x => f (tx t x)) := by
  intro x k
  have := h (tx t x) (Fin.cons 0 k)
  simpa only [gridCons, ← txPlus, Int.cast_zero, add_zero] using this

section
variable {f : Hy (V (n + 1) → E)}

omit [Freq] in
theorem NiceAt.slice {t : Hy ℝ} {x : Hy (V n)} (h : NiceAt b p A f (tx t x)) :
    NiceAt b p A (fun y => f (tx t y)) x := by
  have h' : NiceAt b p A (fun y => f (tx t 0 + y)) (tx 0 x) :=
    (by simpa only [← txPlus, add_zero, zero_add] using h :
      NiceAt b p A f (tx t 0 + tx 0 x)).comp_add_left _
  let L := (txCLE n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V n))
  have h'' : NiceAt b p A (fun y => f (tx t 0 + tx 0 y)) x :=
    h'.comp_clm (x := x) L
  simpa only [← txPlus, add_zero, zero_add] using h''

omit [Freq] in
theorem Nice.slice (h : Nice b p A f) (t : Hy ℝ) : Nice b p A (fun x => f (tx t x)) :=
  fun x => (h (tx t x)).slice

theorem TReg.slice (h : TReg f) (t : Hy ℝ) : TReg (fun x => f (tx t x)) :=
  ⟨h.per.mono (fun h => slicePer h t), fun x => NiceAt.one_iff.mp (h.mod.nice.slice t x)⟩

theorem Speed.slice (h : Speed p f) (t : Hy ℝ) : Speed p (fun x => f (tx t x)) := by
  obtain ⟨A, h, hf⟩ := h
  exact ⟨A, h, hf.slice t⟩

end

/-! ## Finite-dimensional probes -/

omit [Freq] in
/-- A predicate on vectors stable under bounded linear combinations
just needs to be checked on fixed vectors. -/
theorem bounded_induction [FiniteDimensional ℝ E] {P : Hy E → Prop}
    (add : ∀ {x y : Hy E}, P x → P y → P (x + y))
    (smul : ∀ {r : Hy ℝ} {x : Hy E}, r ≲[b] 1 → P x → P (r • x))
    (base : ∀ v : E, P v)
    {x : Hy E} (hx : ‖x‖ ≲[b] 1) : P x := by
  classical
  let e := Module.finBasis ℝ E
  let I := Fin (Module.finrank ℝ E)
  have sum (s : Finset I) : P (∑ i ∈ s, e.repr x i • e i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using base 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine add (smul ?_ (base _)) ih
      let L := (e.coord i).toContinuousLinearMap
      have h : ‖L x‖ ≲[b] 1 := .trans
        (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x)))
        (.mul_left (.const _) hx)
      change |e.repr x i| ≲[b] 1 at h
      exact (b.of_bound (abs_same _).2).trans h
  exact (congrArg P (funext fun _ => e.sum_repr x)).mp (sum Finset.univ)

/-! ## Elementary algebra of spectra -/

variable {k l : Hy (Λ n)}

theorem not_spect_iff :
    ¬ Spect f k ↔ ∀ L : E →L[ℝ] ℂ, Tiny ‖analyze (L ∘ f) k‖ := by
  simp only [Spect, not_exists, not_not]

namespace Spect

theorem congr (h : Spect f k) (he : Ev (f = g)) : Spect g k := by
  obtain ⟨L, h⟩ := h
  exact ⟨L, fun h' => h (h'.of_eq (he.mono fun e =>
    congrArg (fun u => ‖analyze (L ∘ u) k‖) e.symm))⟩

theorem congr_freq (h : Spect f k) (he : Ev (k = l)) : Spect f l := by
  obtain ⟨L, h⟩ := h
  exact ⟨L, fun h' => h (h'.of_eq (he.mono fun e =>
    congrArg (fun u => ‖analyze (L ∘ f) u‖) e.symm))⟩

private theorem add_tiny {f g : Hy (V n → ℂ)}
    (hf : Tiny ‖analyze f k‖) (hg : Tiny ‖analyze g k‖) :
    Tiny ‖analyze (f + g) k‖ := by
  simp only [map_add, Pi.add_apply]
  exact (hf.add hg).of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))

private theorem smul_tiny {f : Hy (V n → ℂ)} {c : Hy ℝ} (hc : c ≲[poly] 1)
    (hf : Tiny ‖analyze f k‖) :
    Tiny ‖analyze (c • f) k‖ := by
  simp only [analyze.map_smul_of_tower, Pi.smul_apply, norm_smul]
  exact hf.mul_left hc.abs

theorem zero : ¬ Spect (0 : Hy (V n → E)) k := by
  rw [not_spect_iff]
  intro L
  exact Tiny.of_zero (.of_forall (by
    intro
    rw [show L ∘ (0 : V n → E) = 0 from funext fun _ => map_zero L,
      map_zero, Pi.zero_apply, norm_zero]))

theorem add (h : Spect (f + g) k) : Spect f k ∨ Spect g k := by
  obtain ⟨L, h⟩ := h
  by_contra! h'
  have hf := not_spect_iff.mp h'.1 L
  have hg := not_spect_iff.mp h'.2 L
  apply h
  simpa only [Function.comp_def, Pi.add_def, map_add L] using add_tiny hf hg

theorem const_smul {c : Hy ℝ} (h : Spect (c • f) k) (hc : c ≲[poly] 1) : Spect f k := by
  obtain ⟨L, h⟩ := h
  refine ⟨L, fun hf => h ?_⟩
  simpa only [Function.comp_def, Pi.smul_def, map_smul L] using smul_tiny hc hf

theorem map (L : E →L[ℝ] F) (h : Spect (fun x => L (f x)) k) : Spect f k := by
  obtain ⟨M, h⟩ := h
  exact ⟨M.comp L, h⟩

theorem neg (h : Spect (-f) k) : Spect f k :=
  map (-ContinuousLinearMap.id ℝ E) h

theorem sub (h : Spect (f - g) k) : Spect f k ∨ Spect g k := by
  simp only [sub_eq_add_neg] at h
  exact h.add.imp_right neg

theorem of_probe [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] ℂ)}
    (h : ¬ Tiny ‖analyze (L ∘ f) k‖) (hL : ‖L‖ ≲[poly] 1) : Spect f k := by
  by_contra h'
  refine h (bounded_induction (E := E →L[ℝ] ℂ)
    (P := fun M => Tiny ‖analyze (M ∘ f) k‖)
    ?_ ?_ (not_spect_iff.mp h') hL)
  · intro x y hx hy
    simpa only [Function.comp_def, add_apply, Pi.add_def]
      using add_tiny hx hy
  · intro r x hr hx
    simpa only [Function.comp_def, smul_apply, Pi.smul_def]
      using smul_tiny hr hx

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : Spect (fun x => L (f x)) k) (hL : ‖L‖ ≲[poly] 1) : Spect f k := by
  obtain ⟨M, h⟩ := h
  exact of_probe (L := M.comp L) h (.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (M.opNorm_comp_le L)))
    (.mul_left (.const _) hL))

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V n → E)}
    (h : Spect (∑ i ∈ s, f i) k) : ∃ i ∈ s, Spect (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact (zero h).elim
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h
    rcases h.add with h | h
    · exact ⟨i, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

theorem pi {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
    [∀ i, NormedSpace ℝ (W i)] {f : Hy (V n → ∀ i, W i)} (h : Spect f k) :
    ∃ i, Spect (fun x => f x i) k := by
  classical
  have h' : Spect (∑ i, fun x => Pi.single (M := W) i (f x i)) k := by
    refine h.congr (.of_forall ?_)
    intro
    funext x
    rw [Finset.sum_apply, Finset.univ_sum_single]
  obtain ⟨i, _, h⟩ := h'.sum
  exact ⟨i, map (.single ℝ W i) h⟩

end Spect

/-! ## Elementary packet operations -/

theorem Low.mono (h : Low p f) (hp : p ≲ₛ q) : Low q f :=
  ⟨h.reg, fun _ hk => (h.spect hk).trans hp⟩

theorem Packed.mono (h : Packed b p f) (hp : p ≐[b] q) : Packed b q f :=
  ⟨h.reg, fun _ hk => ⟨(h.spect hk).1.trans hp.1, hp.2.trans (h.spect hk).2⟩⟩

theorem Packed.mono_budget (h : Packed b p f) (hb : b ≤ c) : Packed c p f :=
  ⟨h.reg, fun _ hk => ⟨(h.spect hk).1.mono hb, (h.spect hk).2.mono hb⟩⟩

theorem Packed.packet (h : Packed b p f) (hb : b ≤ subpow) : Packet p f :=
  h.mono_budget hb

theorem Packed.low (h : Packed subpow p f) : Low p f :=
  ⟨h.reg, fun _ hk => (h.spect hk).1⟩

namespace Low

theorem congr (hf : Low p f) (he : Ev (f = g)) : Low p g :=
  ⟨hf.reg.congr he, fun _ hk => hf.spect (hk.congr (he.mono Eq.symm))⟩

theorem zero : Low p (0 : Hy (V n → E)) :=
  ⟨.zero, fun _ hk => (Spect.zero hk).elim⟩

theorem add (hf : Low p f) (hg : Low p g) : Low p (f + g) :=
  ⟨hf.reg.add hg.reg, fun _ hk => hk.add.elim (fun h => hf.spect h) (fun h => hg.spect h)⟩

theorem neg (hf : Low p f) : Low p (-f) :=
  ⟨hf.reg.neg, fun _ hk => hf.spect hk.neg⟩

theorem sub (hf : Low p f) (hg : Low p g) : Low p (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem map (L : E →L[ℝ] F) (hf : Low p f) : Low p (fun x => L (f x)) :=
  ⟨hf.reg.map L, fun _ hk => hf.spect (hk.map L)⟩

theorem const_smul {c : Hy ℝ} (hf : Low p f) (hc : c ≲[poly] 1) : Low p (c • f) :=
  ⟨hf.reg.const_smul hc, fun _ hk => hf.spect (hk.const_smul hc)⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (hf : Low p f) (hL : ‖L‖ ≲[poly] 1) : Low p (fun x => L (f x)) :=
  ⟨hf.reg.clm_comp hL, fun _ hk => hf.spect (hk.clm_comp hL)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V n → E)}
    (h : ∀ i ∈ s, Low p (f i)) : Low p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prodMk {g : Hy (V n → F)} (hf : Low p f) (hg : Low p g) :
    Low p (fun x => (f x, g x)) := by
  refine ((hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F))).congr (.of_forall ?_)
  intro
  exact funext fun _ => Prod.ext (add_zero _) (zero_add _)

section
variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (V n → ∀ i, W i)}

theorem apply (hf : Low p f) (i : ι) : Low p (fun x => f x i) :=
  hf.map (.proj (φ := W) i)

theorem pi (hf : ∀ i, Low p (fun x => f x i)) : Low p f := by
  classical
  have h : Low p (∑ i, fun x => Pi.single (M := W) i (f x i)) :=
    sum fun i _ => (hf i).map (.single ℝ W i)
  refine h.congr (.of_forall ?_)
  intro
  funext x
  rw [Finset.sum_apply, Finset.univ_sum_single]

end

end Low

namespace Packed

theorem congr (hf : Packed b p f) (he : Ev (f = g)) : Packed b p g :=
  ⟨hf.reg.congr he, fun _ hk => hf.spect (hk.congr (he.mono Eq.symm))⟩

theorem zero : Packed b p (0 : Hy (V n → E)) :=
  ⟨.zero, fun _ hk => (Spect.zero hk).elim⟩

theorem add (hf : Packed b p f) (hg : Packed b p g) : Packed b p (f + g) :=
  ⟨hf.reg.add hg.reg, fun _ hk => hk.add.elim (fun h => hf.spect h) (fun h => hg.spect h)⟩

theorem neg (hf : Packed b p f) : Packed b p (-f) :=
  ⟨hf.reg.neg, fun _ hk => hf.spect hk.neg⟩

theorem sub (hf : Packed b p f) (hg : Packed b p g) : Packed b p (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem map (L : E →L[ℝ] F) (hf : Packed b p f) : Packed b p (fun x => L (f x)) :=
  ⟨hf.reg.map L, fun _ hk => hf.spect (hk.map L)⟩

theorem const_smul {c : Hy ℝ} (hf : Packed b p f) (hc : c ≲[poly] 1) : Packed b p (c • f) :=
  ⟨hf.reg.const_smul hc, fun _ hk => hf.spect (hk.const_smul hc)⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (hf : Packed b p f) (hL : ‖L‖ ≲[poly] 1) : Packed b p (fun x => L (f x)) :=
  ⟨hf.reg.clm_comp hL, fun _ hk => hf.spect (hk.clm_comp hL)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V n → E)}
    (h : ∀ i ∈ s, Packed b p (f i)) : Packed b p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prodMk {g : Hy (V n → F)} (hf : Packed b p f) (hg : Packed b p g) :
    Packed b p (fun x => (f x, g x)) := by
  refine ((hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F))).congr (.of_forall ?_)
  intro
  exact funext fun _ => Prod.ext (add_zero _) (zero_add _)

section
variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (V n → ∀ i, W i)}

theorem apply (hf : Packed b p f) (i : ι) : Packed b p (fun x => f x i) :=
  hf.map (.proj (φ := W) i)

theorem pi (hf : ∀ i, Packed b p (fun x => f x i)) : Packed b p f := by
  classical
  have h : Packed b p (∑ i, fun x => Pi.single (M := W) i (f x i)) :=
    sum fun i _ => (hf i).map (.single ℝ W i)
  refine h.congr (.of_forall ?_)
  intro
  funext x
  rw [Finset.sum_apply, Finset.univ_sum_single]

end

end Packed

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
