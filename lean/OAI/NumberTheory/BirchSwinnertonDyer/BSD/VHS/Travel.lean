module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Schwarz
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Gauge
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Metric distortion along a segment. At each point, through frames there
we have normal germs; their small forward steps have cost
(norm of frame change minus identity) controlled by Schwarz.
Propagate along a fixed finite segment by taking a maximal endpoint.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

lemma mat_one_le : ‖(1 : M)‖ ≤ 1 := by
  rw [← diagonal_one,linfty_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  simp

lemma mat_cost (A : M) : ‖A‖ ≤ 1 + ‖A - 1‖ := by
  simpa using (norm_add_le (1:M) (A-1)).trans (add_le_add_left mat_one_le _)

lemma mat_cost_mul (A B : M) :
    1 + ‖A * B - 1‖ ≤ (1 + ‖A - 1‖) * (1 + ‖B - 1‖) := by
  have e : A * B - 1 = A - 1 + A * (B - 1) := by rw [mul_sub,mul_one]; abel
  rw [e,mul_add,mul_one,add_assoc]
  gcongr
  exact (norm_add_le ..).trans (add_le_add_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (mat_cost A) (norm_nonneg _))) _)

lemma mat_adj_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : M, ‖Aᴴ‖ ≤ C * ‖A‖ := by
  let L : M →L[ℝ] M := LinearMap.toContinuousLinearMap
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := by intros; simp }
  exact ⟨_,L.opNorm_nonneg,L.le_opNorm⟩

lemma mat_unitary_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : M, Aᴴ * A = 1 → ‖A‖ ≤ C := by
  obtain ⟨c,hc,h⟩ := mass_bound (LinearMap.id : M →ₗ[ℝ] M)
  refine ⟨c * Fintype.card ι + 1, by positivity, fun A ha => ?_⟩
  have b : ‖A‖ ^ 2 ≤ c * Fintype.card ι := by
    have hb := h A
    rw [mass,trace_mul_comm,ha] at hb
    simpa using hb
  nlinarith

variable {w : ι → ℤ} {B : Matrix ι ι ℂ} {F : ℂ → Fil ι}

lemma ortho_limit {X : Type*} {l : Filter X} [l.NeBot]
    {z : ℂ} (h : HolFilAt w F z)
    {f : X → ℂ} (hf : Tendsto f l (𝓝 z))
    {g : M} {a : X → M} (ha : Tendsto a l (𝓝 g))
    (he : ∀ᶠ t in l, Ortho w B (F (f t)) (a t)) :
    Ortho w B (F z) g := by
  have hp : gᴴ * B * g = signature w :=
    tendsto_nhds_unique_of_eventuallyEq ((ha.star.mul tendsto_const_nhds).mul ha)
      tendsto_const_nhds (he.mono fun _ o => o.pairing)
  obtain ⟨b,hb,ob⟩ := h
  refine ⟨ob.self_of_nhds.change_of_tendsto (hb.continuousAt.tendsto.comp hf)
    (hf.eventually ob) ha ?_ (he.mono fun _ o => o.toFrames), hp⟩
  exact IsUnit.of_mul_eq_one_right (signature w * (gᴴ * B))
    (by rw [mul_assoc,hp,signature_sq])

open Metric

private lemma peak {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y)
    {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ t ∈ Icc 0 s, HolFilAt w F (f t))
    {g : M} (hg : Ortho w B (F (f 0)) g)
    (n : ℕ) :
    let S : Set (ℝ × M) := {p | p.1 ∈ Icc 0 s ∧ Ortho w B (F (f p.1)) (g * p.2) ∧
      1 + ‖p.2 - 1‖ ≤ ((y+p.1)/y) ^ n}
    ∃ p ∈ S, ∀ q ∈ S, q.1 ≤ p.1 := by
  intro S
  have closed : IsClosed S := by
    rw [isClosed_iff_forall_filter]
    intro p l ne hS hl
    have hp := (continuous_fst.tendsto p).mono_left hl
    have hp2 := (continuous_snd.tendsto p).mono_left hl
    have he : ∀ᶠ q in l, q ∈ S := le_principal_iff.mp hS
    have hm := isClosed_Icc.mem_of_tendsto hp (he.mono fun _ h => h.1)
    exact ⟨hm,ortho_limit (h _ hm) ((hf.tendsto _).comp hp)
      (tendsto_const_nhds.mul hp2) (he.mono fun _ h => h.2.1),
      le_of_tendsto_of_tendsto (tendsto_const_nhds.add
        (hp2.sub tendsto_const_nhds).norm)
        (((tendsto_const_nhds.add hp).div_const _).pow _) (he.mono fun _ h => h.2.2)⟩
  have compact : IsCompact S := by
    apply (isCompact_Icc.prod
      (isCompact_closedBall 0 (((y+s)/y)^n))).of_isClosed_subset closed
    rintro ⟨t,A⟩ ⟨ht,_,hA⟩
    refine ⟨ht, mem_closedBall_zero_iff.mpr (((mat_cost A).trans hA).trans ?_)⟩
    have h0 : 0 ≤ t := ht.1
    change ((y+t)/y)^n ≤ _
    gcongr; exact ht.2
  have mem : (0,1) ∈ S := by simp [S,hg,hs,hy.ne']
  obtain ⟨p,hp,hm⟩ := compact.exists_isMaxOn ⟨_,mem⟩ continuous_fst.continuousOn
  exact ⟨p,hp,fun q hq => hm hq⟩

private lemma tiny {zpath : ℝ → ℂ} {v : ℂ} {t r : ℝ} {g : ℂ → M} {R : M}
    (hp : HasDerivAt zpath v t)
    (h : NormalAt w B F (zpath t) g R)
    (hr : 0 < r) (n : ℕ)
    (hn : ‖v • R + conj v • Rᴴ‖ < (n:ℝ) / r) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ A, Ortho w B (F (zpath (t+u))) (g (zpath t) * A) ∧
      1 + ‖A - 1‖ ≤ ((r+u)/r) ^ n := by
  have hg := h.ortho.self_of_nhds
  let a := fun x => (g (zpath t))⁻¹ * g (zpath x)
  have e : a t = 1 := mat_inv_mul hg.isUnit
  have d : HasDerivAt a (v • R + conj v • Rᴴ) t := by
    have k := (h.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt t hp).const_mul
      (g (zpath t))⁻¹
    rw [← mat_inv_mul_cancel hg.isUnit (v • R + _),← h.derivative]
    exact k
  have ht : Tendsto (fun x => zpath (t+x)) (𝓝[>] (0:ℝ)) (𝓝 (zpath t)) :=
    hp.continuousAt.tendsto.comp (by simpa using
      (tendsto_const_nhds (x := t)).add (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds))
  filter_upwards [ht.eventually h.ortho,
    d.tendsto_slope_zero_right.norm.eventually (gt_mem_nhds hn), self_mem_nhdsWithin]
    with u ou (hu : ‖_‖ < _) (pu : 0 < u)
  refine ⟨a (t+u), ?_, ?_⟩
  · simpa [a,mat_mul_cancel hg.isUnit] using ou
  · rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u⁻¹),
        inv_mul_lt_iff₀ pu] at hu
    rw [add_div,div_self hr.ne']
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [div_pos pu hr] : -2 ≤ u / r) n)
    gcongr
    exact hu.le.trans (le_of_eq (by ring))

/-- Travel along any segment whose height and length fit prescribed
bounds: endpoint frame reached through a small multiplicative change
(or polynomial-sized for long travel). -/
theorem travel (a : ℝ) {Y : ℝ}
    (h : ∀ z : ℂ, Y ≤ z.im → GoodAt w B F z) :
    ∃ n : ℕ, ∀ {z z' : ℂ} {y s : ℝ}, 0 < y → 0 < s →
      Y + y ≤ z.im → Y + y + s ≤ z'.im → ‖z'-z‖ ≤ a * s →
      ∀ {g : M}, Ortho w B (F z) g →
        ∃ A : M, Ortho w B (F z') (g * A) ∧ 1 + ‖A - 1‖ ≤ ((y+s)/y)^n := by
  obtain ⟨C,hC,sch⟩ := schwarz w
  obtain ⟨D,hD,bD⟩ := mat_adj_bound (ι := ι)
  obtain ⟨n,hn⟩ := exists_nat_gt (a * (1+D) * C)
  refine ⟨n,?_⟩
  intro z z' y s hy hs hz hz' hdist g hg
  let v := s⁻¹ • (z'-z)
  let p := fun t : ℝ => z + t • v
  have dp (t) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have p0 : p 0 = z := by simp [p]
  have ps : p s = z' := by
    rw [show p s = z + s • s⁻¹ • (z'-z) from rfl, smul_inv_smul₀ hs.ne']
    abel
  have high (t) (ht : t ∈ Icc 0 s) : Y + (y+t) ≤ (p t).im := by
    rw [← ps, show p s = z + s • v from rfl,Complex.add_im,Complex.smul_im,
      smul_eq_mul] at hz'
    rw [show p t = z + t • v from rfl,Complex.add_im,Complex.smul_im,smul_eq_mul]
    apply le_of_mul_le_mul_left _ hs
    have hs' := sub_nonneg.mpr ht.2
    have ht' := ht.1
    linear_combination (s-t) * hz + t * hz'
  obtain ⟨⟨t,A⟩,⟨ht,oA,hA⟩,mx⟩ := peak hs.le hy
    (continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt)
    (fun t ht => (h _ (le_trans (by linarith [ht.1]) (high t ht))).hol)
    (show Ortho w B (F (p 0)) g by rwa [p0]) n
  change t ∈ Icc 0 s at ht
  change Ortho _ _ (F (p t)) (g * A) at oA
  change 1 + ‖A - 1‖ ≤ ((y+t)/y)^n at hA
  rcases ht.2.eq_or_lt with eq|lt
  · subst t; exact ⟨A,ps ▸ oA,hA⟩
  exfalso
  have rpos : 0 < y+t := add_pos_of_pos_of_nonneg hy ht.1
  obtain ⟨b,R,normal,hb,hR⟩ := sch rpos (by
    intro w hw
    rw [mem_ball,dist_comm,dist_eq_norm] at hw
    apply h
    linarith [high t ht, Complex.im_le_norm (p t - w), Complex.sub_im (p t) w]) oA
  have hv : ‖v‖ ≤ a := by
    dsimp only [v]
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,mul_comm]
  have speed : ‖v • R + conj v • Rᴴ‖ < (n:ℝ)/(y+t) := by
    refine (norm_add_le ..).trans_lt ?_
    rw [norm_smul,norm_smul _ Rᴴ,Complex.norm_conj,← mul_add]
    calc
      _ ≤ a * (C/(y+t) + D * (C/(y+t))) := by
        have ha := (norm_nonneg _).trans hv
        have b := (bD R).trans (mul_le_mul_of_nonneg_left hR hD)
        gcongr
      _ = a * (1+D) * C / (y+t) := by ring
      _ < _ := by gcongr
  obtain ⟨u,⟨A',o',h'⟩,hu,hu'⟩ := ((tiny (dp t) normal rpos n speed).and
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < s-t from Ioo_mem_nhdsGT (sub_pos.mpr lt))).exists
  rw [hb,mul_assoc] at o'
  apply (show t < t + u by linarith).not_ge
  apply mx (t+u,A*A')
  have tmem : t+u ∈ Icc 0 s := ⟨by linarith [ht.1],by linarith⟩
  refine ⟨tmem,o', (mat_cost_mul ..).trans
    ((mul_le_mul hA h' (by positivity) (by positivity)).trans ?_)⟩
  change _ ≤ ((y+(t+u))/y)^n
  rw [← mul_pow,mul_comm,div_mul_div_cancel₀ rpos.ne',add_assoc]

theorem travel_any (a : ℝ) {Y : ℝ}
    (h : ∀ z : ℂ, Y ≤ z.im → GoodAt w B F z) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {z z' : ℂ} {y s : ℝ}, 0 < y → 0 < s →
      Y + y ≤ z.im → Y + y + s ≤ z'.im → ‖z'-z‖ ≤ a * s →
      ∀ {g g' : M}, Ortho w B (F z) g → Ortho w B (F z') g' →
        ‖g⁻¹ * g'‖ ≤ ((y+s)/y)^n * C := by
  obtain ⟨n,hn⟩ := travel a h
  obtain ⟨C,hC,b⟩ := mat_unitary_bound (ι := ι)
  refine ⟨n,C,hC,?_⟩
  intro z z' y s hy hs hz hz' hd g g' hg hg'
  obtain ⟨A,oa,ba⟩ := hn hy hs hz hz' hd hg
  let u := (g*A)⁻¹ * g'
  have bu : ‖u‖ ≤ C := b _ (oa.transition_unitary hg')
  have eq : g⁻¹ * g' = A * u := by
    apply hg.isUnit.mul_left_cancel
    rw [mat_mul_cancel hg.isUnit,← mul_assoc]
    exact (mat_mul_cancel oa.isUnit g').symm
  rw [eq]
  exact (norm_mul_le ..).trans
    (mul_le_mul ((mat_cost A).trans ba) bu (norm_nonneg _) (by positivity))

lemma inverse_bound (w : ι → ℤ) (B : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Fil ι} {g : M}, Ortho w B F g →
      ‖g⁻¹‖ ≤ C * ‖g‖ := by
  obtain ⟨D,hD,b⟩ := mat_adj_bound (ι := ι)
  refine ⟨‖signature w‖ * D * ‖B‖,by positivity,?_⟩
  intro F g hg
  have eq : g⁻¹ = signature w * (gᴴ * B) := by
    apply hg.isUnit.mul_right_cancel
    rw [mat_inv_mul hg.isUnit,mul_assoc,hg.pairing,signature_sq]
  rw [eq]
  calc
    _ ≤ ‖signature w‖ * (‖gᴴ‖ * ‖B‖) :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _))
    _ ≤ ‖signature w‖ * (D * ‖g‖ * ‖B‖) := by gcongr; exact b _
    _ = _ := by ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
