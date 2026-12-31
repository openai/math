module

public import OAI.NumberTheory.Langlands.BlochKato.SR.BeamTransfer
public import OAI.NumberTheory.Langlands.BlochKato.SR.TailHull

/-! # From directional precision to directional response -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study

open Analysis.Langlands Probability.Langlands

open Filter Set Skew Spectrum
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace
open Ink (Mat)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Spectrum ι}
variable (S : Study R) {s r : ℝ}

def reachCoeff (s r : ℝ) := 4 * S.slope * vol (s+r)

lemma first_balance (hs : s < 0) (hr : r < 0)
    {D} (hd : FirstOrder S.l S.z s r D) {f} (hf : R.Tile f) :
    ∃ C e, 0 < e ∧ ∀ X : Mat ι, ‖J X‖^2 ≤ e →
      S.Small (focus s r (point X)) ∧
      Upper S.l (fun n => (S.z n).balance f ((S.z n).ob s r (point X)))
        (S.slope * R.beamMass s r 0 f + ⟪R.M.vec f,D X⟫ + C * ‖J X‖^2) := by
  obtain ⟨e,B,ep,_,mild⟩ := S.mild hs hr
  obtain ⟨a,ap,tay⟩ := hd
  obtain ⟨A,tay⟩ := tay f hf
  refine ⟨(Age.V f + Age.H f) * B + A, min a e, lt_min ap ep, ?_⟩
  intro X hx
  have slg : Cov.log (point X) = J X := Cov.log_exp _
  have sw : ∀ᶠ n in S.l, (S.z n).swell s r (point X) ≤ B * ‖J X‖^2 := by
    rw [← slg]
    exact mild.mono fun n hn => hn _ (open_point _) (slg.symm ▸ (le_min_iff.mp hx).2)
  constructor
  · have hs' := (S.dh_slide hs tendsto_const_nhds).eventually_le_const zero_lt_one
    have hr' := (S.dv_slide hr tendsto_const_nhds).eventually_le_const zero_lt_one
    let M := 32 * (1+1+B * ‖J X‖^2)+1
    have mem : ∀ᶠ n in S.l, (S.z n).reach ((S.z n).ob s r (point X)) ∈ Icc (-M) M := by
      filter_upwards [hs',hr',sw] with n h g l
      have re := (S.z n).ob_reach s r (open_point X)
      have bound (x y : ℝ) (h : x^2 ≤ y) : x ∈ Icc (-(y+1)) (y+1) := by
        constructor <;> linarith only [sq_nonneg (x-1/2), sq_nonneg (x+1/2), h]
      exact bound _ _ (re.trans (by gcongr))
    obtain ⟨c,-,hc⟩ := S.compact isCompact_Icc mem
    exact ⟨c,hc⟩
  have dih := (S.h_limit hs).add_const (B*‖J X‖^2)
  have div' := (S.v_slide hr tendsto_const_nhds).add_const (B*‖J X‖^2)
  rw [(S.line hs hr).1] at dih
  rw [(S.line hs hr).2] at div'
  have h := (Upper.lim ((dih.const_mul (Age.V f)).add (div'.const_mul (Age.H f)))).add
    ((Upper.const ⟪R.M.vec f,D X⟫).add (tay X (le_min_iff.mp hx).1))
  refine (h.cover ?_).mono (by rw [beamMass_def]; apply le_of_eq; ring)
  filter_upwards [sw] with n l
  obtain ⟨p,q⟩ := (S.z n).ob_floor s r (open_point X)
  unfold Shot.swell at l
  unfold Shot.balance Shot.pulse
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith) (Age.V_nonneg hf.nonneg))
    (mul_le_mul_of_nonneg_left (by linarith) (Age.H_nonneg hf.nonneg))) ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _

lemma first_seen (hs : s < 0) (hr : r < 0)
    {D} (hd : FirstOrder S.l S.z s r D) {f} (hf : R.Tile f)
    (Z : Mat ι) (d)
    (seen : ∀ᶠ t in 𝓝[>] (0:ℝ), S.Small (focus s r (point (t • Z))) →
      S.Seen s r (stop s r t d) (focus s r (point (t • Z))) f) :
    -⟪R.M.vec f,D Z⟫ ≤ S.reachCoeff s r * d * R.ray f := by
  obtain ⟨C,e,ep,b⟩ := S.first_balance hs hr hd hf
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t^2 * ‖J Z‖^2 ≤ e := by
    apply ((show ContinuousWithinAt (fun t : ℝ => t^2 * ‖J Z‖^2) (Ioi 0) 0 by fun_prop)
      (ge_mem_nhds (by simpa using ep)))
  let A := S.reachCoeff s r * d * R.ray f
  have lim : Tendsto (fun t : ℝ => A + C * t * ‖J Z‖^2) (𝓝[>] 0) (𝓝 A) := by
    have l : ContinuousWithinAt (fun t : ℝ => A + C * t * ‖J Z‖^2) (Ioi 0) 0 := by fun_prop
    simpa [ContinuousWithinAt] using l
  refine ge_of_tendsto lim ?_
  filter_upwards [seen, small, self_mem_nhdsWithin] with t h sm (ht : 0 < t)
  have e' : ‖J (t • Z)‖^2 = t^2 * ‖J Z‖^2 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  obtain ⟨hp,g⟩ := b (t • Z) (by rw [e']; exact sm)
  have p := g.add (h hp)
  unfold Shot.ob at p
  simp only [add_neg_cancel] at p
  have w := p.test tendsto_const_nhds
  rw [e', map_smul, real_inner_smul_right, beamMass_def, beamMass_def] at w
  unfold stop at w
  apply le_of_mul_le_mul_left _ ht
  unfold A reachCoeff
  linarith only [w]

omit [Nonempty ι] in
lemma high_slides (hs : s < 0) (r d : ℝ)
    {K L : Set R.Time} (cK : IsCompact K) (cL : IsCompact L) :
    ∀ᶠ w in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ K, ∀ v ∈ L,
      R.beam s r (stop s r t d) (R.shift w * (u*v)) ∈ Ioo 0 1 := by
  let l := (𝓝 (0:ℝ)) ×ˢ (atTop : Filter ℝ)
  have ex : Tendsto (fun x => Real.exp x.2) l atTop :=
    Real.tendsto_exp_atTop.comp tendsto_snd
  have vo : Tendsto (fun x => vol x.2) l atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_snd.atTop_div_const (by norm_num))
  have st : Tendsto (fun x => stop s r x.1 d) l (𝓝 (stop s r 0 d)) := by
    unfold stop
    exact ((tendsto_fst.const_mul _).mul_const _).mul_const _
  have lim := ((tendsto_const_nhds (x := Real.exp s)).add
    ((tendsto_const_nhds (x := Real.exp r)).div_atTop ex)).sub (st.div_atTop vo)
  rw [add_zero, sub_zero] at lim
  obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp
    (lim (Ioo_mem_nhds (Real.exp_pos _) (Real.exp_lt_one_iff.mpr hs)))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (show ∀ᶠ x in atTop, x ∈ B from hB)
  have c : Continuous (fun uv : R.Time × R.Time => (uv.1 * uv.2).1.toAdd) := by
    change Continuous (fun uv : R.Time × R.Time => (uv.1*uv.2).1)
    exact (continuous_fst.mul continuous_snd).fst
  obtain ⟨m,hm⟩ := ((cK.prod cL).image c).bddBelow
  filter_upwards [eventually_ge_atTop (b-m)] with w hw
  filter_upwards [mem_nhdsWithin_of_mem_nhds hA] with t ht u hu v hv
  have low : m ≤ (u*v).1.toAdd := hm ⟨(u,v), ⟨hu,hv⟩, rfl⟩
  exact @h (t,w + (u*v).1.toAdd) ⟨ht,hb _ (by linarith)⟩

theorem box_response (hs : s < 0) (hr : r < 0)
    {D} (hd : FirstOrder S.l S.z s r D)
    {a b} (x : Flame R a) (y : Flame R b)
    {K L : Set R.Time} (cK : IsCompact K) (cL : IsCompact L)
    (sa : Function.support (⇑a) ⊆ K) (sb : Function.support (⇑b) ⊆ L)
    {Z d} (lit : ∀ u ∈ K, ∀ v ∈ L, R.Lit Z (u*v).2 d) :
    -⟪R.M.fixed.starProjection (R.M.vec (a.convolve b)),D Z⟫ ≤
      S.reachCoeff s r * d * R.ray (a.convolve b) := by
  let c := S.reachCoeff s r * d * R.ray (a.convolve b)
  have cv : Convex ℝ {p | -⟪p,D Z⟫ ≤ c} := by
    rintro p (hp : -⟪p,D Z⟫ ≤ c) q (hq : -⟪q,D Z⟫ ≤ c) α β ha hb e
    simp only [mem_ofPred, inner_add_left, real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
      congrArg (fun x => x*c) e]
  refine fixedProjection_tail cv (isClosed_le (by fun_prop) continuous_const) ?_
  filter_upwards [high_slides hs r d cK cL] with w hw
  simp only [c]
  rw [← ray_slide (a.convolve b) w]
  apply S.first_seen hs hr hd ((x.tile y).slide w)
  filter_upwards [hw, self_mem_nhdsWithin] with t ht pos hp
  refine S.seen_slide hp x y cK cL sa sb w fun u hu v hv => ⟨ht u hu v hv, ?_⟩
  apply R.beam_gap _ _ _ pos
  rw [Prod.snd_mul, show (R.shift w).2 = 1 from rfl, one_mul]
  exact lit u hu v hv

end OAI.NumberTheory.Langlands.BlochKato.SR.Study
