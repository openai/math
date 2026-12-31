module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.ShellProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Packets
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber

/-! # Pulse profiles annihilating linear observations -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Set Filter AP AP.Scri
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section

/-- Smooth positive scalar intensity on the sphere. -/
structure Chroma (x : Q → ℝ) : Prop where
  pos : ∀ u, u ≠ 0 → 0 < x u
  cd : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ x u
  spin : SpinZero x

lemma Chroma.one : Chroma (fun _ => 1) :=
  ⟨fun _ _ => one_pos, fun _ _ => contDiffAt_const, fun _ _ _ _ => rfl⟩

/-- Admissible lapse, level during the active window. -/
structure Pleasant (L : Tilt) : Prop where
  cd : ContDiff ℝ ∞ L
  pos : ∀ v u, u ≠ 0 → 0 < tilt L (v,u)
  start : ∀ v ≤ 0.2, L v = L 0
  finish : ∀ v ≥ 1 - 0.2, L v = L 1
  level : ∀ v ∈ Icc 0.4 0.6, L v = (1,0)

lemma pleasant_level : Pleasant level where
  cd := contDiff_const
  pos := by simp [tilt, level, aim]
  start _ _ := rfl
  finish _ _ := rfl
  level _ _ := rfl

/-- Two-channel family of pulses, with enough copies to annihilate arbitrary
`q` linear measurements simultaneously. `play c a b` mixes according to
selector `c` and amplitudes `a,b`. For `c` in a compactum, energy
depends only on amplitudes (orthogonal channels). A selector killing the
measurements independently of amplitudes exists in that compactum.
Selectors are parameters like the amplitudes; enough regularity is
provided to obtain solutions jointly and pass to converging selectors. -/
structure Duet (q : ℕ) (L : Tilt) (x y : Q → ℝ) where
  play : V (2*q+1) → ℝ → ℝ → Beam
  safe : Set (V (2*q+1))
  isCompact : IsCompact safe
  kill (T : Beam →ₗ[ℝ] V q) : ∃ c ∈ safe, ∀ a b, T (play c a b) = 0
  energy {c} : c ∈ safe → ∀ a b u, u ≠ 0 →
    Scri.energy L (play c a b) u = a^2 * x u + b^2 * y u
  affine (c a₀ a₁ b₀ b₁ t z) :
    play c (a₀+t*(a₁-a₀)) (b₀+t*(b₁-b₀)) z =
      play c a₀ b₀ z + t * (play c a₁ b₁ z - play c a₀ b₀ z)
  good {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
      {c : P → V (2*q+1)} {a b : P → ℝ} :
    (∀ᶠ p in 𝓝ˢ K, ContDiffAt ℝ ∞ c p ∧ ContDiffAt ℝ ∞ a p ∧ ContDiffAt ℝ ∞ b p) →
    (Cue.mk 1 L (fun p => play (c p) (a p) (b p))).Good K

end

/-- The ratio of intensities attains its extrema on the sphere. -/
lemma Chroma.extrema {x y : Q → ℝ} (hx : Chroma x) (hy : Chroma y) :
    ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ ∀ w, w ≠ 0 →
      y w / x w ∈ Icc (y u / x u) (y v / x v) := by
  have ne : {u | qsq u = 1}.Nonempty := by
    obtain ⟨_, h⟩ := exists_ne (0 : Q)
    obtain ⟨_, _, h⟩ := exists_smul_qsq h
    exact ⟨_, h⟩
  have cont : ContinuousOn (fun u => y u / x u) {u | qsq u = 1} := fun u hu => by
    have h := ne_zero_of_qsq hu
    exact ((hy.cd u h).continuousAt.div (hx.cd u h).continuousAt
      (hx.pos u h).ne').continuousWithinAt
  obtain ⟨u, hu, low⟩ := isCompact_qsq.exists_isMinOn ne cont
  obtain ⟨v, hv, high⟩ := isCompact_qsq.exists_isMaxOn ne cont
  refine ⟨u, v, ne_zero_of_qsq hu, ne_zero_of_qsq hv, fun w hw => ?_⟩
  obtain ⟨c, hc, h⟩ := exists_smul_qsq hw
  rw [← hx.spin c w hc hw, ← hy.spin c w hc hw]
  exact ⟨low h, high h⟩

/-- On a compact parameter set, a prescribed positive flux of the form
`α • x - β • y` with fixed angular intensities can be realized already by
two channels of a duet. -/
public theorem Chroma.split {x y : Q → ℝ} (hx : Chroma x) (hy : Chroma y)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K)
    {α β : P → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hpos : ∀ p ∈ K, ∀ u, u ≠ 0 → 0 < α p * x u - β p * y u) :
    ∃ x' y', Chroma x' ∧ Chroma y' ∧
    ∃ a b : P → ℝ,
      (∀ p q, α p = α q → β p = β q → a p = a q ∧ b p = b q) ∧
      ∀ᶠ p in 𝓝ˢ K, ContDiffAt ℝ ∞ a p ∧ ContDiffAt ℝ ∞ b p ∧
        ∀ u, u ≠ 0 →
          a p ^ 2 * x' u + b p ^ 2 * y' u = α p * x u - β p * y u := by
  -- Slightly enlarge the interval of intensity ratios; affine costs
  -- remain strictly positive at those new endpoints.
  have near (u : Q) (hu : u ≠ 0) :
      ∀ᶠ z in 𝓝 (y u / x u) ×ˢ 𝓝ˢ K, 0 < α z.2 - β z.2 * z.1 := by
    refine hK.mem_prod_nhdsSet_of_forall fun p hp => ?_
    rw [← nhds_prod_eq]
    refine ((hα.continuous.comp continuous_snd).sub
      ((hβ.continuous.comp continuous_snd).mul continuous_fst)).continuousAt.eventually
        (lt_mem_nhds ?_)
    change 0 < α p - β p * (y u / x u)
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (hx.pos u hu), ← sub_pos]
    exact hpos p hp u hu
  obtain ⟨u, v, hu, hv, span⟩ := hx.extrema hy
  obtain ⟨l, hl, nearL⟩ := ((frequently_lt_nhds _).and_eventually (near u hu).curry).exists
  obtain ⟨r, hr, nearR⟩ := ((frequently_gt_nhds _).and_eventually (near v hv).curry).exists
  have d := sub_pos.mpr (lt_of_lt_of_le hl ((span u hu).2.trans hr.le))
  refine ⟨fun w => r * x w - y w, fun w => y w - l * x w, ?_, ?_, ?_⟩
  · refine ⟨fun w hw => ?_, fun w hw =>
      (contDiffAt_const.mul (hx.cd w hw)).sub (hy.cd w hw), fun c w hc hw =>
        by rw [hx.spin c w hc hw, hy.spin c w hc hw]⟩
    rw [sub_pos, ← div_lt_iff₀ (hx.pos w hw)]
    exact lt_of_le_of_lt (span w hw).2 hr
  · refine ⟨fun w hw => ?_, fun w hw =>
      (hy.cd w hw).sub (contDiffAt_const.mul (hx.cd w hw)), fun c w hc hw =>
        by rw [hx.spin c w hc hw, hy.spin c w hc hw]⟩
    rw [sub_pos, ← lt_div_iff₀ (hx.pos w hw)]
    exact lt_of_lt_of_le hl (span w hw).1
  · refine ⟨fun p => √((α p - β p*l) / (r-l)), fun p => √((α p - β p*r) / (r-l)),
      fun _ _ e f => by dsimp only; rw [e, f]; exact ⟨rfl, rfl⟩, ?_⟩
    filter_upwards [nearL, nearR] with p h i
    have cd (t : ℝ) : ContDiff ℝ ∞ (fun p => (α p - β p*t) / (r-l)) :=
      (hα.sub (hβ.mul contDiff_const)).div_const _
    refine ⟨(cd l).contDiffAt.sqrt (div_pos h d).ne', (cd r).contDiffAt.sqrt
      (div_pos i d).ne', fun _ _ => ?_⟩
    rw [Real.sq_sqrt (div_pos h d).le, Real.sq_sqrt (div_pos i d).le]
    field_simp
    ring

/-- Joint regularity in any finite-dimensional linear family. -/
lemma family_good {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : Tilt} (h : Pleasant L) (F : E →ₗ[ℝ] Beam) (hF : ∀ x, Profile (F x))
    {K : Set P} {g : P → E} (hg : ∀ᶠ p in 𝓝ˢ K, ContDiffAt ℝ ∞ g p) :
    (Cue.mk 1 L (fun p => F (g p))).Good K where
  pos := one_pos
  cdL := h.cd
  tilt_pos := h.pos
  ends := by
    refine ⟨0.2, by norm_num, h.start, h.finish, Eventually.of_forall ?_⟩
    intro p v hv u _
    change v ≤ 0.2 ∨ 1 - 0.2 ≤ v at hv
    exact (hF _).quiet _ (by rintro ⟨_, _⟩; rcases hv with h|h <;> linarith) _
  weight := Eventually.of_forall fun _ => (hF _).weight
  cdS := by
    filter_upwards [hg] with p hp z hz
    let b := Module.finBasis ℝ E
    have eq : (fun y : P × Sky => F (g y.1) y.2) =
        fun y => ∑ i, b.coord i (g y.1) • F (b i) y.2 := by
      funext y
      conv_lhs => rw [← b.sum_repr (g y.1), map_sum, Finset.sum_apply]; simp only [map_smul]
      rfl
    change ContDiffAt ℝ ∞ (fun y : P × Sky => F (g y.1) y.2) _
    rw [eq]
    refine ContDiffAt.sum fun i _ => ?_
    exact (((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp p hp).comp
      (p,z) contDiffAt_fst).smul (((hF _).cd z hz).comp (p,z) contDiffAt_snd)

variable {n q : ℕ}

def selectors (n : ℕ) : Set (V n) :=
  (EuclideanSpace.equiv (Fin n) ℝ) '' Metric.sphere 0 1

lemma selectors_compact (n : ℕ) : IsCompact (selectors n) :=
  (isCompact_sphere ..).image (EuclideanSpace.equiv _ ℝ).continuous

lemma selectors_unit {c : V n} (hc : c ∈ selectors n) : ∑ i, c i ^ 2 = 1 := by
  obtain ⟨v, hv, rfl⟩ := hc
  change ∑ i, v.ofLp i ^ 2 = 1
  simpa only [mem_sphere_zero_iff_norm.mp hv, one_pow, Real.norm_eq_abs, sq_abs]
    using (EuclideanSpace.norm_sq_eq v).symm

lemma selectors_kernel (hn : 2*q < n) (T : V n →ₗ[ℝ] V q × V q) :
    ∃ c ∈ selectors n, T c = 0 := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let ker := (T.comp e.toLinearMap).ker
  have h : ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa [Module.finrank_prod, V, Module.finrank_pi, two_mul] using hn)
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨_, ⟨‖v‖⁻¹ • v, ?_, rfl⟩, ker.smul_mem _ hv⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

lemma silence (hn : 2*q < n) (T : (V n × V n) →ₗ[ℝ] V q) :
    ∃ c ∈ selectors n, ∀ a b : ℝ, T (a • c, b • c) = 0 := by
  obtain ⟨c, hc, eq⟩ := selectors_kernel hn
    ((T.comp (LinearMap.inl ..)).prod (T.comp (LinearMap.inr ..)))
  have h₁ : T (c,0) = 0 := congrArg Prod.fst eq
  have h₂ : T (0,c) = 0 := congrArg Prod.snd eq
  refine ⟨c, hc, fun a b => ?_⟩
  rw [show (a • c, b • c) = a • (c,0) + b • (0,c) by ext <;> simp,
    map_add, map_smul, map_smul, h₁, h₂, smul_zero, smul_zero, add_zero]

lemma mix_affine (F : (V n × V n) →ₗ[ℝ] Beam)
    (c : V n) (a₀ a₁ b₀ b₁ t : ℝ) :
    F ((a₀+t*(a₁-a₀)) • c, (b₀+t*(b₁-b₀)) • c) =
      F (a₀ • c, b₀ • c) + t • (F (a₁ • c, b₁ • c) - F (a₀ • c, b₀ • c)) := by
  rw [← map_sub, ← map_smul, ← map_add]
  apply congrArg F
  simp only [add_smul, mul_smul, sub_smul]
  rfl

def both (n : ℕ) : (V n × V n) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := funext (by rintro (_|_) <;> rfl)
  map_smul' _ _ := funext (by rintro (_|_) <;> rfl)

public theorem duet (q : ℕ) {L : Tilt} (h : Pleasant L) {x y : Q → ℝ}
    (hx : Chroma x) (hy : Chroma y) : Nonempty (Duet q L x y) := by
  let n := 2*q+1
  let z : Fin n ⊕ Fin n → Q → ℝ := Sum.elim (fun _ => x) (fun _ => y)
  have hz : ∀ i, Chroma (z i) := by
    rintro (_|_)
    · exact hx
    · exact hy
  obtain ⟨F, hF⟩ := Scri.Packets.channels z (fun i => (hz i).pos)
    (fun i => (hz i).cd) (fun i => (hz i).spin) L h.level
  let G := F.comp (both n)
  refine ⟨⟨fun c a b => G (a • c, b • c), selectors n, selectors_compact _,
    fun T => silence (Nat.lt_succ_self _) (T.comp G), ?_, ?_, ?_⟩⟩
  · intro c hc a b u hu
    refine ((hF _).2 u hu).trans ?_
    rw [Fintype.sum_sum_type]
    change (∑ i, (a * c i) ^ 2 * x u) + (∑ i, (b * c i) ^ 2 * y u) = _
    simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [selectors_unit hc, mul_one, mul_one]
  · intro c a₀ a₁ b₀ b₁ t w
    exact congrFun (mix_affine G c a₀ a₁ b₀ b₁ t) w
  · intro _ _ _ K c a b hp
    exact family_good h G (fun _ => (hF _).1)
      (hp.mono fun _ h => (h.2.1.smul h.1).prodMk (h.2.2.smul h.1))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
