module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Reverb

/-! Explicit law on a connected system. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

private lemma locally (r : refE.pts Ka) :
    IsLocallyConstant (fun g : G => (gal g)⁻¹ • r) := by
  have h : ∀ᶠ g : G in 𝓝 1, gal g • r = r :=
    (refE.bc (algebraMap ℚ K)).gal_eventually_smul r
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  have e : Tendsto (fun g' => g * g'⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := g)).mul
      (tendsto_id.inv : Tendsto (fun g' => g'⁻¹) (𝓝 g) (𝓝 g⁻¹))
  obtain ⟨U,hU,hopen,hg⟩ := mem_nhds_iff.mp (e.eventually h)
  exact ⟨U, hopen, hg, fun g' hg' =>
    (smul_eq_iff_eq_inv_smul (gal g)).mp
      ((mul_smul (gal g) (gal g')⁻¹ r).symm.trans (hU hg'))⟩

namespace Voice

variable {B : Rod p e} (V : Voice B)

def Reads (a : Beat B) (t h m n : ℕ) (w : QModZ) : Prop :=
  ∀ v, V.Notes (n-m) n t v →
    Echoes e (V.τ (n-m)) (fun i => V.val (n-m) i.val)
      (fun g i => a.key t h g (v i)) w

variable [NormedAlgebra ℚ_[p] K]

omit [Palette] in
private lemma lim_ulog {a r : ℕ → K} {b : K}
    (hb : Tendsto (fun n => (a n - 1) / r n) atTop (𝓝 b))
    (ha : Tendsto (fun n => a n - 1) atTop (𝓝 0)) :
    Tendsto (fun n => ulog p (a n) / r n) atTop (𝓝 b) := by
  have h : Tendsto (fun n => 2 * ‖a n - 1‖ * ‖(a n - 1) / r n‖) atTop (𝓝 0) := by
    simpa using (ha.norm.const_mul 2).mul hb.norm
  have h' : Tendsto (fun n => (ulog p (a n) - (a n - 1)) / r n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h
    filter_upwards [ha.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:K)‖ < 1/2))]
      with n hn
    rw [norm_div, norm_div, ← mul_div_assoc, mul_assoc, ← sq]
    exact div_le_div_of_nonneg_right (ulog_error p hn.le) (norm_nonneg _)
  rw [← add_zero b]
  refine (hb.add h').congr (fun n => ?_)
  rw [← add_div, add_sub_cancel]

local notation "b" => (p.val : ℚ_[p])
local notation "pK" => (p.val : K)

private def skip (m h n : ℕ) := (n-m) + (n-h)
omit [Palette] in
private lemma skips (m h : ℕ) : Tendsto (skip m h) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (m+i)] with n hn
  unfold skip
  omega

variable [FiniteDimensional ℚ_[p] K]
local notation "tr" => Algebra.trace ℚ_[p] K

private lemma octave (a : Beat B) (quiet : V.Quiet a) (t h m : ℕ) :
    ∀ᶠ n in atTop, V.Reads a t h m n
      (QModZ.ofPadic (-(b ^ (n+n))⁻¹ * tr (ulog p (V.telegram a (skip m h n))))) := by
  obtain ⟨ε,he,hroot⟩ := shift e (p.val^h)
  have sk : Tendsto (fun n => n-h) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (i+h)] with n hn
    omega
  filter_upwards [eventually_gt_atTop h, sk.eventually (quiet ε he)] with n hn hs
  let k := n-m
  let j := n-h
  intro v hv
  let := Fintype.ofFinite (V.S k)
  refine echoes_iff.mpr fun f root => ?_
  let x (i : V.S k) := i.val + a.move j

  have hx (i) : x i ∈ B.H := B.H.add_mem i.property.1 (a.move_mem j)
  have galx (g : G) (i) : gal g • x (V.τ k g i) = x i := by
    unfold x; rw [smul_add, B.hall.gal_echo (V.fixed g), a.fixed_move]
  have root' : HasRoot e (V.τ k) (fun i => V.val k (x i)) f :=
    hroot root
      (fun g i => (V.gal_eq g k (V.τ k g i).property.1).trans (congrArg _ (B.hall.gal_echo _ _)))
      (fun g i => (V.gal_eq g k (hx _)).trans (congrArg _ (galx g i)))
      (fun i => V.ne _ i.property.1) (fun i => hs k _ i.property.1)

  let J (i) := B.hall.Row n (x i)
  have : ∀ i, Nonempty (J i) := fun i => B.hall.nonempty_row _ (hx _)
  let := fun i => Fintype.ofFinite (J i)
  let π (g i) : J i ≃ J (V.τ k g i) := B.hall.echo n g (galx g i)
  let lab (l : Sigma J) := l.2.val
  have inj : Injective lab := by
    rintro ⟨i,r⟩ ⟨i',s⟩ (h : r.val = s.val)
    have : x i = x i' := by rw [← r.property.2, ← s.property.2, h]
    obtain rfl : i = i' := Subtype.ext (add_right_cancel this)
    exact congrArg (Sigma.mk i) (Subtype.ext h)
  let π' (g : G) := Equiv.sigmaCongr (V.τ k g) (π g)
  have labτ (g l) : lab (π' g l) = (gal g)⁻¹ • lab l := rfl

  refine rings root' _ (V.norm_telegram a (k+j)) ?_ π (fun _ r => V.val (k+n) r.val)
    (fun i => ?_) (fun g i r => ?_) _
    B.κ B.κ_cont B.κ_inertia (fun g i => a.key t h g (v i)) ?_ ?_ ?_ ?_
  · rw [← finprod_eq_prod_of_fintype]
    exact V.prod_shift a k j
  · rw [← finprod_eq_prod_of_fintype]
    exact V.dist k n (hx i)
  · rw [V.gal_eq g _ (π g i r).property.1]
    exact congrArg _ (B.hall.gal_echo _ _)
  · exact fun g _ i => a.key_mul t h (drop_lower hn.le (hv.act V g i))
  · intro g u l
    apply inj
    change lab (π' (g*u) l) = lab (π' u (π' g l))
    rw [labτ, labτ, labτ]
    change ((gal g) * (gal u))⁻¹ • lab l = _
    rw [mul_inv_rev, mul_smul]
  · intro l
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    obtain ⟨U,hU,hg,hg'⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp (locally (lab l)) g
    exact ⟨U,hU,hg,fun f hf => inj (hg' f hf)⟩
  · intro g l (hst : π' g l = l)
    refine a.key_stab hn (hv l.1) l.2.property.2 ?_
    have H := labτ g l
    rwa [hst, eq_inv_smul_iff] at H

/-- Explicit reciprocity on a connected system. The derivative controls
the Kummer invariant at arbitrarily high levels, to arbitrary precision.
Only uniform shift continuity and a derivative at level zero are needed. -/
lemma ger (a : Beat B) (quiet : V.Quiet a) {D : K}
    (hD : Tendsto (fun j =>
      (V.val 0 (V.s + a.move j) / V.val 0 V.s - 1) / (p.val : Ka) ^ j) atTop
      (𝓝 (algebraMap K Ka D)))
    (t h m : ℕ) :
    ∀ᶠ n in atTop, V.Reads a t h m n
      (QModZ.ofPadic (-tr D / b^m / b^h)) := by
  let r (j) := V.telegram a j / V.telegram 0 j
  have hl : Tendsto (fun j => (r j - 1) / pK ^ j) atTop (𝓝 D) := by
    have iso : Isometry (algebraMap K Ka) := Isometry.of_dist_eq fun x y => by
      rw [dist_eq_norm, ← map_sub, norm_algebraMap', ← dist_eq_norm]
    rw [iso.isEmbedding.tendsto_nhds_iff]
    refine hD.congr fun j => ?_
    simp only [comp_apply, r, map_div₀, map_sub, map_one, map_pow, map_natCast, telegram_up,
      Beat.move_zero, add_zero]
  have hp : Tendsto (fun n : ℕ => pK ^ n) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hu := lim_ulog (p := p) hl (by
    rw [← mul_zero D]
    exact (hl.mul hp).congr fun j => div_mul_cancel₀ _ (pow_ne_zero _ (NeZero.ne _)))
  have lim : Tendsto (fun n => -(b ^ (n+n))⁻¹ * tr (ulog p (r (skip m h n)))) atTop
      (𝓝 (-tr D / b^m / b^h)) := by
    have l := (((tr).continuous_of_finiteDimensional.tendsto _).comp
      (hu.comp (skips m h))).neg
    refine ((l.div_const _).div_const _).congr' ?_
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop h] with n h₁ h₂
    simp only [Function.comp_apply]
    have eq (s : K) : s / pK ^ skip m h n = (b ^ skip m h n)⁻¹ • s := by
      rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, inv_mul_eq_div]
    rw [eq, map_smul, smul_eq_mul,
      show n+n = skip m h n + m + h by unfold skip; omega, pow_add, pow_add]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hlc := lim.eventually ((IsLocallyConstant.iff_eventually_eq _).mp QModZ.ofPadic_lc _)
  filter_upwards [hlc, V.octave a quiet t h m, V.octave 0 V.quiet_zero t h m] with n hn full zero
  have hr (j) : ulog p (r j) = ulog p (V.telegram a j) - ulog p (V.telegram 0 j) := by
    have nr : ‖r j‖ = 1 := by simp [r, norm_telegram]
    have nz := V.norm_telegram 0 j
    rw [eq_sub_iff_add_eq, ← ulog_mul p (isLogUnit_of_norm_one nr) (isLogUnit_of_norm_one nz)]
    exact congrArg _ (div_mul_cancel₀ _ (norm_ne_zero_iff.mp (ne_zero_of_eq_one nz)))
  intro v hv f root
  change QModZ.ofPadic (-(b ^ (n+n))⁻¹ * tr (ulog p (r (skip m h n)))) = _ at hn
  rw [← hn, hr, map_sub, mul_sub, map_sub, ← full v hv f root, ← zero v hv f root]
  simp [Beat.key_zero, show Br.talk e (p.val ^ h) (fun _ _ => 0) = 0 from map_zero _]

end Voice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
