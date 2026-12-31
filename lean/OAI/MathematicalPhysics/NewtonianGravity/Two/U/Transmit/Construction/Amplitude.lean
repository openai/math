module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction.Arm
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.CAt

/-!
# The amplitudes and the infinite passages

A sufficiently long arm on an infinite passage arrives on the axis.
In chart coordinates this gives exact exponential behavior with a
coefficient (the amplitude) depending analytically on parameters and
initial position. We also need a chart-independent way to recognize these
amplitudes; Taylor expansion, with the spectral pinching to control the
inverse powers on the second-order residual, identifies them with the
limits in the definition of `amp`.

This also finishes the existence and continuation argument starting from
a reference graph: solving the boundary problem for an arm with final
transverse coordinate zero supplies the infinite passage.

First some lemmas on rates.
`Tiny c x f` is the notation we use in the proof for a sequence
that is little-oh of `c^n` near `x`, with all derivatives.
We also record consequences of the norm hypothesis on the
contracting block, for powers of the block and its inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction

open Filter Set Symp Choice
open scoped ContDiff Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section Rates

/-! ## Exponentially small sequences -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Tiny (c : ℝ) (x : E) (f : ℕ → E → F) : Prop :=
  CConv ω atTop x (fun n y => (c ^ n)⁻¹ • f n y) (fun _ => 0)

lemma tiny_sq {c : ℝ} {x : E} {f : ℕ → E → F} :
    Tiny (c ^ 2) x f ↔
      CConv ω atTop x (fun n y => ((c ^ n) ^ 2)⁻¹ • f n y) (fun _ => 0) := by
  simp only [Tiny, sq, mul_pow]

variable {c : ℝ} {x : E} {y : F}

section
variable {ι : Type} {l : Filter ι} {f : ι → E → F} {g : ι → F → G} {p : E → F} {q : F → G}

lemma fixed (h : ContDiffAt ℝ ω p x) : CConv ω l x (fun _ => p) p :=
  cConv_fixed (aevent h)

lemma cc [FiniteDimensional ℝ E] (hg : CConv ω l y g q)
    (hf : CConv ω l x f p) (he : p x = y := by rfl) :
    CConv ω l x (fun i t => g i (f i t)) (fun t => q (p t)) :=
  hf.post (he.symm ▸ hg)

end

namespace Tiny

variable {f g : ℕ → E → F}

lemma conv (h : Tiny c x f) :
    CConv ω atTop x (fun n y => (c ^ n)⁻¹ • f n y) (fun _ => 0) := h

lemma eventually (h : Tiny c x f) : ∀ᶠ y in 𝓝 x, Tiny c y f :=
  h.conv.eventually

lemma congr (h : Tiny c x f) (he : ∀ᶠ z in atTop ×ˢ 𝓝 x, g z.1 z.2 = f z.1 z.2) :
    Tiny c x g :=
  h.conv.congr (he.mono fun _ t => congrArg (_ • ·) t) EventuallyEq.rfl

lemma add (hf : Tiny c x f) (hg : Tiny c x g) :
    Tiny c x (fun n t => f n t + g n t) :=
  (hf.conv.add hg.conv).congr (Eventually.of_forall fun _ => smul_add ..)
    (Eventually.of_forall fun _ => (zero_add _).symm)

variable [FiniteDimensional ℝ E]

lemma comp {g : ℕ → F → G} {p : E → F}
    (hg : Tiny c y g) (hf : CConv ω atTop x f p) (he : p x = y := by rfl) :
    Tiny c x (fun n t => g n (f n t)) :=
  (cc hg.conv hf he : _)

lemma weaken {d : ℝ} (hf : Tiny c x f) (hc : 0 < c) (hd : c < d) :
    Tiny d x f := by
  have dp := hc.trans hd
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc.le dp.le)
    ((div_lt_one dp).mpr hd)
  refine ((cConv_const h).smul hf.conv).congr
    (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun _ => (smul_zero _).symm)
  rw [div_pow, smul_smul, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]

lemma tends (hf : Tiny c x f) (hc : 0 < c) (hc' : c < 1) :
    CConv ω atTop x f (fun _ => 0) := by
  simpa only [one_pow, inv_one, one_smul] using (hf.weaken hc hc').conv

lemma of_sq (hf : Tiny (c ^ 2) x f) (hc : 0 < c) (hc' : c < 1) :
    Tiny c x f :=
  hf.weaken (pow_pos hc _) (by rw [sq]; exact mul_lt_of_lt_one_right hc hc')

variable {g : ℕ → E → F →L[ℝ] G}

lemma map (hf : Tiny c x f) {q : E → F →L[ℝ] G}
    (hg : CConv ω atTop x g q) :
    Tiny c x (fun n t => g n t (f n t)) :=
  (hg.clm_apply hf.conv).congr (Eventually.of_forall fun _ => (map_smul ..).symm)
    (Eventually.of_forall fun _ => (map_zero _).symm)

lemma app (hg : Tiny c x g) {p : E → F}
    (hf : CConv ω atTop x f p) :
    Tiny c x (fun n t => g n t (f n t)) :=
  (hg.conv.clm_apply hf : _)

lemma app_sq (hg : Tiny c x g) (hf : Tiny c x f) :
    Tiny (c ^ 2) x (fun n t => g n t (f n t)) := by
  refine tiny_sq.mpr ((hg.conv.clm_apply hf.conv).congr
    (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun _ => rfl))
  rw [smul_apply, map_smul, smul_smul, ← sq, inv_pow]

end Tiny

lemma tiny_self (c : ℝ) (x : E) (u : ℕ → E → F) :
    Tiny c x (fun n y => u n y - u n y) := by
  simp only [sub_self, Tiny, smul_zero]
  exact cConv_zero

variable [FiniteDimensional ℝ E] [CompleteSpace G]
  {u v : ℕ → E → F} {f : E × F → G}

/-- Increments preserve the exponential rate. -/
lemma Tiny.increment (hu : Tiny c x u) (hc : 0 < c) (hc' : c < 1)
    (hf : ContDiffAt ℝ ω f (x, 0)) :
    Tiny c x (fun n y => f (y, u n y) - f (y, 0)) :=
  let h := cConv_id.prodMk (hu.tends hc hc')
  (hu.map (h.post (fixed (ContDiffAt.hdmd hf le_top)))).congr
    ((h.tendsto.eventually (ContDiffAt.eventually_hdmd_apply hf (by simp))).mono fun _ h => h.symm)

/-- Subtract the leading term, getting the squared rate. One can already use
an approximation `v` to `u` (with the squared rate) in computing that term. -/
lemma Tiny.expand (hu : Tiny c x u) (hc : 0 < c) (hc' : c < 1)
    (hf : ContDiffAt ℝ ω f (x, 0))
    (he : Tiny (c ^ 2) x (fun n y => u n y - v n y)) :
    Tiny (c ^ 2) x (fun n y =>
      f (y, u n y) - f (y, 0) - dv (fun b => f (y, b)) 0 (v n y)) := by
  have hg : ContDiffAt ℝ ω (hdmd f) (x, 0) := ContDiffAt.hdmd hf le_top
  have h := cConv_id.prodMk (hu.tends hc hc')
  have h0 : CConv ω atTop x (fun (_ : ℕ) y => (y, (0 : F))) (fun y => (y, 0)) :=
    cConv_id.prodMk cConv_zero
  refine (((hu.increment hc hc' hg).app_sq hu).add
    (he.map (h0.post (fixed hg)))).congr ?_
  filter_upwards [h.tendsto.eventually (ContDiffAt.eventually_hdmd_apply hf (by simp)),
    h0.tendsto.eventually (aevent hf)] with z hz hd
  rw [← hz, sub_apply, map_sub, sub_add_sub_cancel]
  rw [dv, hdmd_zero, partial_right (adiff hd)]

end

lemma tiny_pow {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    {f : E → A} {x : E} (hf : ContDiffAt ℝ ω f x) {c : ℝ} (hc : ‖f x‖ < c) :
    Tiny c x (fun n p => f p ^ n) := by
  have hp := (norm_nonneg _).trans_lt hc
  have hnorm : ‖c⁻¹ • f x‖ < 1 := by
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_lt_iff₀ hp, mul_one]
  have hg : ContDiffAt ℝ ω (fun p => c⁻¹ • f p) x :=
    contDiffAt_const.fun_smul hf
  refine (cc (cconv_pow_zero _ hnorm) (fixed hg)).congr ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun _ => by rw [smul_pow, inv_pow]

/-! ## Block powers -/

variable {Z : Type} [NormedAddCommGroup Z]

section
variable [NormedSpace ℝ Z]

lemma op_mul (A B : Op Z) (x : Z) : (A * B) x = A (B x) := rfl

private lemma left_pow (A B : Op Z) (h : ∀ x, A (B x) = x)
    (n : ℕ) (x : Z) : (A ^ n) ((B ^ n) x) = x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ', op_mul, op_mul, h, ih]

lemma back_pow {A : Op Z} (h : A.IsInvertible) (n : ℕ) (x : Z) :
    (A.inverse ^ n) ((A ^ n) x) = x :=
  left_pow _ _ h.inverse_apply_self n x

lemma pow_back {A : Op Z} (h : A.IsInvertible) (n : ℕ) (x : Z) :
    (A ^ n) ((A.inverse ^ n) x) = x :=
  left_pow _ _ h.self_apply_inverse n x

lemma open_inv [CompleteSpace Z] {A : Op Z} (h : A.IsInvertible) :
    ∀ᶠ B in 𝓝 A, B.IsInvertible :=
  ContinuousLinearEquiv.isOpen.mem_nhds h

end

variable [InnerProductSpace ℝ Z] [CompleteSpace Z]

private lemma adj_right {A : Op Z} (h : A.IsInvertible) : adj A * adj A.inverse = 1 := by
  rw [← adj_mul, show A.inverse * A = 1 from h.inverse_comp_self, adj_one]

lemma inv_adj {A : Op Z} (h : A.IsInvertible) : (adj A).IsInvertible :=
  let hl : adj A.inverse * adj A = 1 := by
    rw [← adj_mul, show A * A.inverse = 1 from h.self_comp_inverse, adj_one]
  ContinuousLinearMap.IsInvertible.of_inverse (adj_right h) hl

lemma adj_inverse {A : Op Z} (h : A.IsInvertible) : (adj A).inverse = adj A.inverse :=
  ContinuousLinearMap.ext fun x => (inv_adj h).injective <|
    ((inv_adj h).self_apply_inverse x).trans ((congrArg (fun f => f x) (adj_right h)).symm)

namespace Chart

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Saddle P Z} (C : Chart S) (b : Bool)
include C

lemma smooth_D : ContDiffAt ℝ ω (blockD S b) S.p0 := by
  cases b
  · exact C.valid.smooth_d
  · exact (ccomp contDiff_adj.contDiffAt C.valid.smooth_d : _)

lemma norm_D : ‖blockD S b S.p0‖ ≤ S.r := by
  have h := (S.d S.p0).opNorm_le_bound C.valid.pos.le (fun x => (C.valid.scale x).le)
  cases b
  · exact h
  · exact (norm_adj _).trans_le h

lemma norm_lt_D : ‖blockD S b S.p0‖ < 1 := (C.norm_D b).trans_lt C.valid.lt

lemma tiny_D [FiniteDimensional ℝ P] {c : ℝ} (hc : S.r < c) :
    Tiny c S.p0 (fun n p => blockD S b p ^ n) := by
  exact tiny_pow (C.smooth_D b) ((C.norm_D b).trans_lt hc)

variable [FiniteDimensional ℝ Z]

lemma inv_D : (blockD S b S.p0).IsInvertible := by
  have h : (S.d S.p0).IsInvertible := by
    refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
    intro x hx
    have w := C.valid.scale x
    rw [hx, norm_zero] at w
    exact norm_eq_zero.mp ((mul_eq_zero.mp w.symm).resolve_left C.valid.pos.ne')
  cases b
  · exact h
  · exact inv_adj h

lemma inv_event_D : ∀ᶠ p in 𝓝 S.p0, (blockD S b p).IsInvertible :=
  (C.smooth_D b).continuousAt.eventually (open_inv (C.inv_D b))

lemma smooth_inv_D :
    ContDiffAt ℝ ω (fun p => (blockD S b p).inverse) S.p0 :=
  (ccomp (C.inv_D b).contDiffAt_map_inverse (C.smooth_D b) : _)

lemma norm_inverse : ‖(blockD S b S.p0).inverse‖ ≤ S.r⁻¹ := by
  have i : (S.d S.p0).IsInvertible := C.inv_D false
  have h : ‖(S.d S.p0).inverse‖ ≤ S.r⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr C.valid.pos.le) fun x => ?_
    rw [le_inv_mul_iff₀ C.valid.pos, ← C.valid.scale, i.self_apply_inverse]
  cases b
  · exact h
  · change ‖(adj (S.d S.p0)).inverse‖ ≤ _
    rwa [adj_inverse i, norm_adj]

lemma pinched {d : ℝ} (hd : 0 ≤ d) (hr : d < S.r) :
    ∀ᶠ p in 𝓝 S.p0, ‖d • (blockD S b p).inverse‖ < 1 := by
  simp only [norm_smul, Real.norm_of_nonneg hd]
  have t := (C.smooth_inv_D b).continuousAt.tendsto.norm
  refine (t.const_mul d).eventually_lt_const ?_
  refine (mul_le_mul_of_nonneg_left (C.norm_inverse b) hd).trans_lt ?_
  rwa [← div_eq_mul_inv, div_lt_one C.valid.pos]

end Chart

lemma rate {r : ℝ} (hp : 0 < r) (hr : r < 1) : ∃ c : ℝ, r < c ∧ c < 1 ∧ c ^ 2 < r := by
  have e : r ^ 2 < r := by rw [sq]; exact mul_lt_of_lt_one_right hp hr
  have h := (eventually_lt_nhds hr).and ((tendsto_id.pow 2).eventually_lt_const e)
  exact (eventually_mem_nhdsWithin.and
    (h.filter_mono (nhdsWithin_le_nhds (s := Ioi r)))).exists

end Rates

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {S : Saddle P Z}

/-! ## Exact flight -/

/-- An exact tail formula with coefficient `u` in linearizing coordinates. -/
structure Flight (C : Chart S) (b : Bool) (A : Station P Z) (x : Z)
    (u : P × Z → Z) : Prop where
  smooth : ContDiffAt ℝ ω u (S.p0, x)
  tail : ∀ᶠ z : ℕ × P × Z in atTop ×ˢ 𝓝 (S.p0, x),
    saddleOrbit S b A z.2.1 z.2.2 z.1 =
      C.w z.2.1 (axis b ((blockD S b z.2.1 ^ z.1) (u z.2)))

namespace Flight

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
  {C : Chart S} {b : Bool} {A : Station P Z} {x : Z} {u : P × Z → Z}

private def ray (S : Saddle P Z) (b : Bool) (u : P × Z → Z)
    (n : ℕ) (z : P × Z) : Z × Z :=
  axis b ((blockD S b z.1 ^ n) (u z))

private def residual (S : Saddle P Z) (b : Bool) (A : Station P Z)
    (u : P × Z → Z) (n : ℕ) (z : P × Z) : Z × Z :=
  saddleOrbit S b A z.1 z.2 n - S.o z.1 - S.L z.1 (ray S b u n z)

private lemma ray_tiny (h : Flight C b A x u) {c : ℝ} (hc : S.r < c) :
    Tiny c (S.p0, x) (ray S b u) := by
  have hm : Tiny c (S.p0, x) (fun n z => blockD S b z.1 ^ n) :=
    (C.tiny_D b hc).comp cConv_id.fst
  exact ((hm.app (fixed h.smooth)).map (cConv_const (tendsto_const_nhds (x := axL b))) : _)

private lemma residual_tiny (h : Flight C b A x u) {c : ℝ} (hc : S.r < c) (hc' : c < 1) :
    Tiny (c ^ 2) (S.p0, x) (residual S b A u) := by
  have hf : ContDiffAt ℝ ω (fun z => C.w z.1.1 z.2) ((S.p0, x), 0) :=
    ccomp C.ok.smooth_w (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  refine ((h.ray_tiny hc).expand (C.valid.pos.trans hc) hc' hf
    (tiny_self ..)).congr ?_
  filter_upwards [h.tail, tendsto_snd.fst_nhds.eventually C.ok.center] with z ht hw
  change _ = C.w z.2.1 _ - C.w z.2.1 0 - fderiv ℝ (C.w z.2.1) 0 _
  rw [residual, ht, hw.1, hw.2]
  rfl

lemma orbit (h : Flight C b A x u) :
    CConv ω atTop (S.p0, x) (fun n z => saddleOrbit S b A z.1 z.2 n)
      (fun z => S.o z.1) := by
  obtain ⟨_, hc, hc'⟩ := exists_between C.valid.lt
  have hr := (h.ray_tiny hc).tends (C.valid.pos.trans hc) hc'
  refine ((cConv_id.fst.prodMk hr).post (fixed C.ok.smooth_w)).congr h.tail ?_
  exact (continuousAt_fst.eventually C.ok.center).mono fun _ h => h.1.symm

/-- Extract the coefficient from the orbit, even though its observation
includes a residual. -/
private lemma extract {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : E → F) (p : F →L[ℝ] E) (h : ∀ x, p (i x) = x)
    {D : Op E} (hi : D.IsInvertible) {d : ℝ} (hd : d ≠ 0)
    (hn : ‖d • D.inverse‖ < 1) {z : ℕ → F} {x : E}
    (ht : Tendsto (fun n => (d ^ n)⁻¹ • (z n - i ((D ^ n) x))) atTop (𝓝 0)) :
    Tendsto (fun n => (D.inverse ^ n) (p (z n))) atTop (𝓝 x) := by
  have h₁ := p.continuous.continuousAt.tendsto.comp ht
  have h₂ := (continuousAt_fst.clm_apply continuousAt_snd).tendsto.comp
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).prodMk_nhds h₁)
  refine tendsto_sub_nhds_zero_iff.mp (h₂.congr fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [smul_pow, smul_apply, map_smul, map_smul,
    smul_inv_smul₀ (pow_ne_zero n hd), map_sub, h, map_sub, back_pow hi]

lemma limit (h : Flight C b A x u) :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, x), Tendsto
      (fun n => ((blockD S b z.1).inverse ^ n)
        (pr b ((S.L z.1).inverse (saddleOrbit S b A z.1 z.2 n - S.o z.1))))
      atTop (𝓝 (u z)) := by
  obtain ⟨c, h₁, h₂, h₃⟩ := rate C.valid.pos C.valid.lt
  have d := pow_pos (C.valid.pos.trans h₁) 2
  have ht := (h.residual_tiny h₁ h₂).conv.eventually
  have hp := (C.inv_event_D b).and ((C.pinched b d.le h₃).and C.valid.frame)
  refine (ht.and (continuousAt_fst.eventually hp)).mono ?_
  rintro ⟨p, q⟩ ⟨h, hi, hd, hf⟩
  have e (x : Z) : pr b ((S.L p).inverse (S.L p (axis b x))) = x := by
    rw [(hf.preserves.isInvertible (isSymp_canon Z)).inverse_apply_self]
    cases b <;> rfl
  exact (extract (fun y => S.L p (axis b y)) ((prL b).comp (S.L p).inverse) e hi d.ne' hd
    (x := u (p, q)) (z := fun n => saddleOrbit S b A p q n - S.o p)
    h.tendsto_center : _)

lemma amp_eq (h : Flight C b A x u) :
    Function.uncurry (amp S b A) =ᶠ[𝓝 (S.p0, x)] u :=
  h.limit.mono fun _ hw => by rw [Function.uncurry, amp]; exact hw.limUnder_eq

lemma canonical (h : Flight C b A x u) :
    Flight C b A x (Function.uncurry (amp S b A)) := by
  refine ⟨h.smooth.congr_of_eventuallyEq h.amp_eq, ?_⟩
  filter_upwards [h.tail, tendsto_snd.eventually h.amp_eq] with z h e
  rw [e, h]

lemma orbit_base (h : Flight C b A x u) (hd : S.d S.p0 = S.r • 1) :
    CConv ω atTop x
      (fun n y => (S.r ^ n)⁻¹ • (saddleOrbit S b A S.p0 y n - S.o S.p0))
      (fun y => S.L S.p0 (axis b (u (S.p0, y)))) := by
  obtain ⟨c, h₁, h₂, h₃⟩ := rate C.valid.pos C.valid.lt
  have d := pow_pos (C.valid.pos.trans h₁) 2
  have ct : CConv ω atTop x (fun (_ : ℕ) y => (S.p0, y)) (fun y => (S.p0, y)) :=
    (cConv_const tendsto_const_nhds).prodMk cConv_id
  have hc := ct.post ((h.residual_tiny h₁ h₂).weaken d h₃).conv
  have hc' := ((ct.post (fixed h.smooth)).clm (axL b)).clm (S.L S.p0)
  have hD : blockD S b S.p0 = S.r • 1 := by
    cases b
    · exact hd
    · change adj (S.d S.p0) = _
      rw [hd, adj_smul, adj_one]
  refine (hc.add hc').congr (Eventually.of_forall ?_)
    (Eventually.of_forall fun y => (zero_add _).symm)
  rintro ⟨n, y⟩
  have e : ray S b u n (S.p0, y) = S.r ^ n • axL b (u (S.p0, y)) := by
    dsimp only [ray]
    rw [hD, smul_pow, one_pow, smul_apply, ← map_smul (axL b)]
    rfl
  dsimp only [residual]
  rw [e, map_smul]
  conv_rhs => rw [smul_sub]
  rw [inv_smul_smul₀ (pow_ne_zero n C.valid.pos.ne'), sub_add_cancel]

lemma zero_iff (h : Flight C b A x u) :
    u (S.p0, x) = 0 ↔ A.point S.p0 x = S.o S.p0 := by
  have fix : Function.IsFixedPt (either b (S.f S.p0)) (S.o S.p0) := by
    have f := C.valid.frame.self_of_nhds.fixed
    cases b
    · exact f
    · exact (S.f S.p0).symm_apply_eq.mpr f.symm
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := h.tail.curry.exists
    have e : saddleOrbit S b A S.p0 x n = S.o S.p0 := by
      have k := hn.self_of_nhds
      dsimp only at k
      rw [k, hz, map_zero, axis_zero, C.w_zero]
    exact ((either b (S.f S.p0)).injective.iterate n) (e.trans (fix.iterate n).symm)
  · intro hx
    refine tendsto_nhds_unique h.limit.self_of_nhds (tendsto_const_nhds.congr fun n => ?_)
    have e : saddleOrbit S b A S.p0 x n = S.o S.p0 := by
      rw [saddleOrbit, hx]
      exact fix.iterate n
    dsimp only
    rw [e, sub_self, map_zero, pr_zero, map_zero]

lemma transport {B : Station P Z} {y : Z} {v : P × Z → Z}
    (ha : Flight C b A x u) (hb : Flight C b B y v)
    (n : ℕ) (he : saddleOrbit S b A S.p0 x n = B.point S.p0 y) :
    (blockD S b S.p0 ^ n) (u (S.p0, x)) = v (S.p0, y) := by
  have h := ((blockD S b S.p0 ^ n).continuous.tendsto _).comp
    (ha.limit.self_of_nhds.comp (tendsto_add_atTop_nat n))
  refine tendsto_nhds_unique (h.congr ?_) hb.limit.self_of_nhds
  intro j
  have w : saddleOrbit S b A S.p0 x (j + n) = saddleOrbit S b B S.p0 y j := by
    rw [saddleOrbit, saddleOrbit, ← he, Function.iterate_add_apply]
    rfl
  dsimp only [Function.comp_apply]
  rw [w, add_comm j n, pow_add, op_mul, pow_back (C.inv_D b)]

end Flight

/-! ## Building flights from the arms -/

variable {b : Bool}

private lemma Chart.axis_iter (C : Chart S) (b : Bool) :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, 0), ∀ n,
      (either b (S.f z.1))^[n] (C.w z.1 (axis b z.2)) =
        C.w z.1 (axis b ((blockD S b z.1 ^ n) z.2)) := by
  have h := C.ok.linear b
  rw [nhds_prod_eq] at h ⊢
  obtain ⟨_, hp, _, hu, hw⟩ := eventually_prod_iff.mp h
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hu
  have hd := (C.smooth_D b).continuousAt.tendsto.norm.eventually_lt_const (C.norm_lt_D b)
  have hb : ∀ᶠ y : Z in 𝓝 0, ‖y‖ < ε :=
    continuous_norm.continuousAt.tendsto.eventually_lt_const (by rwa [norm_zero])
  refine eventually_prod_iff.mpr ⟨_, hp.and hd, _, hb, ?_⟩
  rintro p ⟨hp, hd⟩ y hy n
  dsimp only
  induction n generalizing y with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    have hy' := ((blockD S b p).le_opNorm y).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hd.le).trans_lt hy)
    have hstep := hw hp (hs (show y ∈ Metric.ball _ _ by rwa [Metric.mem_ball, dist_zero_right]))
    dsimp only at hstep
    rw [Function.iterate_succ_apply, hstep, ih hy', pow_succ, op_mul]

def Arm.launch {C : Chart S} {T : Tip S b} {a : ℕ} (R : Arm C T a)
    (z : P × Z) : Z :=
  ((blockD S b z.1).inverse ^ a) (R.coord z.1 z.2)

namespace Chart

variable (C : Chart S) (T : Tip S b)

private lemma fly [FiniteDimensional ℝ Z] :
    ∀ᶠ a in atTop, ∀ (R : Arm C T a) (v : P → Z → Z),
      (∀ᶠ z : P × Z in 𝓝 (S.p0, T.x), v z.1 z.2 = R.graph z.1 z.2) →
      Flight C b ⟨T.A.g, v⟩ T.x R.launch := by
  have hs : Tendsto (fun a => (S.p0, C.seed T a)) atTop (𝓝 (S.p0, 0)) :=
    tendsto_const_nhds.prodMk_nhds (C.small T)
  refine (hs.eventually (C.axis_iter b).eventually_nhds).mono fun a ha R v hv => ?_
  refine ⟨?_, ?_⟩
  · have hm : ContDiffAt ℝ ω (fun z => (blockD S b z.1).inverse) (S.p0, T.x) :=
      (ccomp (C.smooth_inv_D b) contDiffAt_fst : _)
    exact ((hm.pow a).clm_apply R.smooth_coord : _)
  · have h : Tendsto (fun z : P × Z => (z.1, R.coord z.1 z.2))
        (𝓝 (S.p0, T.x)) (𝓝 (S.p0, C.seed T a)) :=
      tendsto_id.fst_nhds.prodMk_nhds
        (retarget R.smooth_coord.continuousAt R.entry_root)
    refine eventually_prod_iff.mpr ⟨_, eventually_ge_atTop a, _,
      (h.eventually ha).and ((hv.and R.on_axis).and
        (continuousAt_fst.eventually (C.inv_event_D b))), ?_⟩
    rintro n hn ⟨p, q⟩ ⟨ht, ⟨he, haxis⟩, hi⟩
    dsimp only at ht he haxis hi
    change T.walk n p (q, v p q) = C.w p
      (axis b ((blockD S b p ^ n) (((blockD S b p).inverse ^ a) (R.coord p q))))
    rw [he, ← Nat.sub_add_cancel hn, ← T.walk_add, haxis, ht,
      pow_add, op_mul, pow_back hi]

end Chart

/-! ## The amplitude and the arm jet -/

variable {C : Chart S} {T : Tip S b} {a : ℕ}

/-- Agreement of arm data at zero transverse coordinate with the infinite
passage and its amplitude. -/
structure MatchJet (R : Arm C T a) (p : P) (q : Z) : Prop where
  mom : R.mom (p, q, 0) = T.A.v p q
  entry : R.entry (p, q, 0) = (blockD S b p ^ a) (amp S b T.A p q)
  tangent (t : Z) : dv (fun v => R.mom (p, q, v)) 0 t =
    signed b (adj (ampD S b T.A p q) (adj (blockD S b p ^ a) t))
  invertible : (ampD S b T.A p q).IsInvertible
  symmetric : adj (fderiv ℝ (T.A.v p) q) = fderiv ℝ (T.A.v p) q

def MatchArm (R : Arm C T a) : Prop :=
  ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x), MatchJet R z.1 z.2

lemma slice_event {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {q : Y} {r : X × Y → Prop} (h : ∀ᶠ z in 𝓝 (p, q), r z) :
    ∀ᶠ z in 𝓝 (p, q), ∀ᶠ y in 𝓝 z.2, r (z.1, y) :=
  h.eventually_nhds.mono fun _ hy =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]

private lemma jet (R : Arm C T a) (hf : Flight C b T.A T.x R.launch)
    (h : ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x), T.A.v z.1 z.2 = R.graph z.1 z.2) :
    MatchArm R := by
  have hw : ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x),
      R.coord z.1 z.2 = (blockD S b z.1 ^ a) (amp S b T.A z.1 z.2) := by
    filter_upwards [hf.amp_eq, continuousAt_fst.eventually (C.inv_event_D b)] with z hz hi
    change amp S b T.A z.1 z.2 = R.launch z at hz
    rw [hz, Arm.launch, pow_back hi]
  unfold MatchArm
  refine (((slice_event h).and (slice_event hw)).and
    (R.pairing.and (aevent hf.canonical.smooth))).mono ?_
  rintro ⟨p, q⟩ ⟨⟨hg, he⟩, ⟨hs, hi, ht⟩, ha⟩
  let D := blockD S b p ^ a
  let g := amp S b T.A p
  change T.A.v p =ᶠ[𝓝 q] R.graph p at hg
  change R.coord p =ᶠ[𝓝 q] D ∘ g at he
  have dh : DifferentiableAt ℝ g q := (adiff (aslice ha) : _)
  have de : fderiv ℝ (R.coord p) q = D * ampD S b T.A p q :=
    ((D.hasFDerivAt.comp q dh.hasFDerivAt).congr_of_eventuallyEq he).fderiv
  dsimp only at hs hi ht
  rw [de] at hi ht
  rw [adj_mul] at ht
  exact
    { mom := hg.self_of_nhds.symm
      entry := he.self_of_nhds
      tangent := ht
      invertible := isInvertible_of_injective
        (fun _ _ e => hi.injective (congrArg D e)) rfl
      symmetric := by
        dsimp only
        rw [hg.fderiv_eq]
        exact hs }

namespace Chart

variable (C) (T)

private lemma arm_flight (h : Branch S b T.A T.x) :
    ∀ᶠ a in atTop, ∃ R : Arm C T a, MatchArm R ∧ Flight C b T.A T.x R.launch := by
  filter_upwards [C.arms T, C.fly T, C.branch_graph T h] with a ha hf hg
  obtain ⟨R⟩ := ha
  have f := hf R T.A.v (hg R)
  exact ⟨R, jet R f (hg R), f⟩

lemma match_arm (h : Branch S b T.A T.x) :
    ∀ᶠ a in atTop, ∃ R : Arm C T a, MatchArm R :=
  (C.arm_flight T h).mono fun _ ⟨R, hr, _⟩ => ⟨R, hr⟩

lemma flight {A : Station P Z} {x : Z} (h : Branch S b A x) :
    Flight C b A x (Function.uncurry (amp S b A)) :=
  let ⟨_, _, _, hf⟩ := (C.arm_flight (ofBranch h) h).exists
  hf.canonical

include C

lemma branch_info {A : Station P Z} {x : Z} (h : Branch S b A x) :
    BranchInfo S b A x := by
  have f := C.flight h
  obtain ⟨_, _, hm⟩ := (C.match_arm (ofBranch h) h).exists
  unfold MatchArm at hm
  refine
    { nearby := ?_
      amp_smooth := f.smooth
      amp_invertible := hm.self_of_nhds.invertible
      limit := f.limit
      amp_eq_zero := f.zero_iff
      symmetric := hm.mono fun _ mj => mj.symmetric
      orbit := f.orbit
      orbit_base := f.orbit_base
      unique := C.unique h }
  have i : Tendsto (fun y => (S.p0, y)) (𝓝 x) (𝓝 (S.p0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (i.eventually ((aevent h.smooth).and f.orbit.eventually)).mono fun _ hy =>
    ⟨h.family, hy.1, hy.2.tendsto⟩

lemma continue_tip :
    let B := continuation S b T.A.g (T.A.v S.p0)
    Branch S b B T.x ∧ B.v S.p0 =ᶠ[𝓝 T.x] T.A.v S.p0 := by
  obtain ⟨_, ⟨R⟩, hf, hg⟩ := ((C.arms T).and ((C.fly T).and (C.ref_graph T))).exists
  have f := hf R R.graph (Eventually.of_forall fun _ => rfl)
  have hb : Branch S b ⟨T.A.g, R.graph⟩ T.x :=
    ⟨T.family, R.smooth_graph, f.orbit.tendsto⟩
  have he := continuation_eq C T hb R.pin
  have i : Tendsto (fun y => (S.p0, y)) (𝓝 T.x) (𝓝 (S.p0, T.x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨branch_congr hb he,
    ((i.eventually he).and (hg R)).mono fun _ h => h.1.trans h.2.symm⟩

lemma continue_branch {g : P → M Z} {v : Z → Z} {x : Z} {K : ℝ}
    (hg : Family S.p0 g) (hl : ∀ᶠ y in 𝓝 x, dist (v y) (v x) ≤ K * dist y x)
    (ht : Tendsto (fun z : ℕ × Z =>
      (either b (S.f S.p0))^[z.1] (g S.p0 (z.2, v z.2)))
      (atTop ×ˢ 𝓝 x) (𝓝 (S.o S.p0))) :
    Branch S b (continuation S b g v) x ∧
      (continuation S b g v).v S.p0 =ᶠ[𝓝 x] v := by
  have hv : PointLip v x :=
    Asymptotics.isBigO_iff.mpr ⟨K, by simpa only [dist_eq_norm] using hl⟩
  exact (C.continue_tip (b := b) ⟨⟨g, fun _ => v⟩, x, hg, hv, ht⟩ : _)

end Chart

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction
