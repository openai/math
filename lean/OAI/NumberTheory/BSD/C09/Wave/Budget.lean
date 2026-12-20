module
public import OAI.NumberTheory.BSD.C09.Wave.BandGap
public import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Budget functional
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.WaveBudget
open MeasureTheory Filter Set Topology Profile

variable {G : PhaseGroup}


def ambient (G : PhaseGroup) : Set (Z G) :=
  Z.t ⁻¹' Icc (-1) 1

abbrev Local (U : Profile G) := U.On (ambient G)

theorem zero_local : Local (0 : Profile G) := on_zero

theorem compact_ambient : IsCompact (ambient G) :=
  Z.isCompact_preimage_t isCompact_Icc

theorem volume_ambient : (κ G).real (ambient G) = 2 := by
  unfold Measure.real ambient
  rw [Z.measure_preimage_t, Real.volume_Icc, ENNReal.toReal_ofReal (by cash)]
  cash

theorem freq_le {z : Z G} (hz : z ∈ ambient G) : z.freq ≤ 3 :=
  (Real.exp_le_exp.mpr hz.2).trans Real.exp_one_lt_three.le

theorem freq_ge {z : Z G} (hz : z ∈ ambient G) : 1 / 3 ≤ z.freq := by
  apply le_trans _ (Real.exp_le_exp.mpr hz.1)
  rw [Real.exp_neg]
  cash [Real.exp_one_lt_three, Real.exp_pos 1]

variable {U V : Profile G} {a b : ℝ}

theorem mass_sq_le (h : Local U) : U.mass ^ 2 ≤ 2 * (U * U).mass := by
  have C : IsCompact (ambient G) := compact_ambient
  have e : U.mass • U ≤ U * U + box (ambient G) ((U.mass / 2)^2) := by
    intro z
    rw [smul_apply_of_nonneg _ _ U.mass_nonneg, add_apply, mul_apply]
    by_cases hz : z ∈ ambient G
    · rw [box_apply _ _ C.measurableSet C.isBounded, indicator_of_mem hz]
      cash [sq_nonneg (U.mass - 2*U z)]
    · simp [h.eq_zero hz]
  have m := mass_mono e
  rw [mass_smul, mass_add, mass_box _ C.measurableSet C.isBounded, volume_ambient] at m
  cash only [m, U.mass_nonneg]

theorem le_comass_sq (h : Local U) : U.mass * U.comass ≤ 100 * (U * U).comass := by
  have ub : U.comass ≤ 3 * U.mass :=
    U.comass_le fun z hz => freq_le (h hz.ne')
  have lb : (1/3) * (U*U).mass ≤ (U*U).comass := by
    apply le_comass
    intro z hz
    rw [mul_apply] at hz
    exact freq_ge (h (left_ne_zero_of_mul hz.ne'))
  cash [mass_sq_le h, U.mass_nonneg]

/-- Pointwise square root of a profile. -/
def rootOf (U : Profile G) : Profile G where
  toFun z := √(U z)
  nonneg _ := Real.sqrt_nonneg _
  measurable := U.measurable.sqrt
  bounded := ⟨√U.height, fun z => Real.sqrt_monotone (U.le_height z)⟩
  compact := U.compact.comp_left Real.sqrt_zero

theorem rootOf_sq (U : Profile G) : rootOf (U * U) = U :=
  ext fun z => Real.sqrt_mul_self (U.nonneg z)

theorem sq_rootOf (U : Profile G) : rootOf U * rootOf U = U :=
  ext fun z => Real.mul_self_sqrt (U.nonneg z)

theorem rootOf_zero : rootOf (0 : Profile G) = 0 :=
  ext fun _ => Real.sqrt_zero

theorem rootOf_sup : rootOf (U ⊔ V) = rootOf U ⊔ rootOf V :=
  ext fun _ => Real.sqrt_monotone.map_max

theorem rootOf_inf : rootOf (U ⊓ V) = rootOf U ⊓ rootOf V :=
  ext fun _ => Real.sqrt_monotone.map_min

theorem rootOf_apply (z : Z G) : rootOf U z = √(U z) := rfl

theorem rootOf_smul (ha : 0 ≤ a) : rootOf (a • U) = √a • rootOf U := by
  ext z
  rw [rootOf_apply, smul_apply_of_nonneg _ _ ha,
    smul_apply_of_nonneg _ _ (Real.sqrt_nonneg _), rootOf_apply]
  exact Real.sqrt_mul ha _

theorem rootOf_local (h : Local U) : Local (rootOf U) :=
  fun _ hz => h fun e => hz (by rw [rootOf_apply, e, Real.sqrt_zero])

theorem rootOf_lsc (h : U.Lsc) : (rootOf U).Lsc :=
  Real.continuous_sqrt.comp_lowerSemicontinuous h Real.sqrt_monotone

theorem dist_rootOf (h : Local U) (g : Local V) :
    dist (rootOf U) (rootOf V) ≤ √(2 * dist U V) := by
  apply Real.le_sqrt_of_sq_le
  rw [←mass_absDiff, ←mass_absDiff]
  apply (mass_sq_le ((rootOf_local h).absDiff (rootOf_local g))).trans
  apply mul_le_mul_of_nonneg_left _ (by cash)
  apply mass_mono
  intro z
  rw [mul_apply, absDiff_apply, absDiff_apply, rootOf_apply, rootOf_apply]
  cash only [U.nonneg z, V.nonneg z]

theorem tendsto_rootOf {F : ℕ → Profile G} (hf : ∀ n, Local (F n))
    (h : Local U) (ht : Tendsto F atTop (𝓝 U)) :
    Tendsto (fun n => rootOf (F n)) atTop (𝓝 (rootOf U)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_rootOf (hf n) h)
    (by simpa using (ht.const_mul 2).sqrt)

theorem tendsto_comass_local {F : ℕ → Profile G} (hf : ∀ n, Local (F n))
    (ht : Tendsto F atTop (𝓝 U)) :
    Tendsto (fun n => (F n).comass) atTop (𝓝 U.comass) :=
  tendsto_comass_of_freq_bound ht (.of_forall fun n =>
    (hf n).subset (show ambient G ⊆ {z | z.freq ≤ 3} from fun _ => freq_le))

variable (C : Cost G)

/-- Domain of the budget functional (on the ambient band). -/
structure Valid (U : Profile G) : Prop where
  support : Local U
  reg : C.Regular (rootOf U)

/-- Budget. Used on the ambient band for `Valid` profiles. -/
def A (U : Profile G) : ℝ :=
  C.price (rootOf U) + 100 * U.comass

/-- Validity and a budget bound. -/
structure Cheap (U : Profile G) (c : ℝ) : Prop where
  valid : Valid C U
  le : A C U ≤ c

variable {C}

theorem Valid.lsc (h : Valid C U) : U.Lsc := by
  rw [← sq_rootOf U]
  exact h.reg.lsc.mul h.reg.lsc

theorem Valid.cheap (h : Valid C U) : Cheap C U (A C U) := ⟨h,le_rfl⟩

theorem Cheap.mono (h : Cheap C U a) (hab : a ≤ b) : Cheap C U b :=
  ⟨h.valid,h.le.trans hab⟩

variable (g : C.Good)
include g

theorem Valid.nonneg (h : Valid C U) : 0 ≤ A C U := by
  have hle := le_comass_sq (rootOf_local h.support)
  rw [sq_rootOf] at hle
  unfold A
  cash only [hle, g.price_lower h.reg]

theorem cheap_zero : Cheap C 0 0 :=
  ⟨⟨zero_local, by rw [rootOf_zero]; exact g.regular_zero⟩, by simp [A, rootOf_zero, g.price_zero]⟩

theorem Valid.sup (h : Valid C U) (k : Valid C V) : Valid C (U ⊔ V) :=
  ⟨h.support.sup k.support, by rw [rootOf_sup]; exact g.regular_sup h.reg k.reg⟩

theorem Valid.inf (h : Valid C U) (k : Valid C V) : Valid C (U ⊓ V) :=
  ⟨h.support.mono inf_le_left, by rw [rootOf_inf]; exact g.regular_inf h.reg k.reg⟩

theorem Valid.submod (h : Valid C U) (k : Valid C V) :
    A C (U ⊔ V) + A C (U ⊓ V) ≤ A C U + A C V := by
  have m : (U ⊔ V).comass + (U ⊓ V).comass = U.comass + V.comass := by
    simp only [← mass_star, star_sup, star_inf, mass_sup_add_mass_inf]
  unfold A
  rw [rootOf_sup, rootOf_inf]
  cash only [m, g.price_submod h.reg k.reg]

theorem Cheap.inf (h : Cheap C U a) (k : Cheap C V b) : Cheap C (U ⊓ V) (a+b) :=
  ⟨h.valid.inf g k.valid, by
    cash only [h.valid.submod g k.valid, (h.valid.sup g k.valid).nonneg g, h.le, k.le]⟩

theorem Valid.smul (h : Valid C U) (ha : 0 ≤ a) : Valid C (a • U) :=
  ⟨h.support.smul a, by rw [rootOf_smul ha]; exact g.regular_smul h.reg _⟩

theorem Valid.A_smul (h : Valid C U) (ha : 0 ≤ a) :
    A C (a • U) = a * A C U := by
  rw [A, A, rootOf_smul ha, g.price_smul h.reg (Real.sqrt_nonneg _),
    Real.sq_sqrt ha, comass_smul, max_eq_left ha]
  ring

theorem Cheap.smul (h : Cheap C U b) (ha : 0 ≤ a) : Cheap C (a • U) (a*b) :=
  ⟨h.valid.smul g ha, by rw [h.valid.A_smul g ha]; exact mul_le_mul_of_nonneg_left h.le ha⟩

theorem Cheap.tr (h : Cheap C U a) {z : Z G} (hz : Local (U.tr z)) :
    Cheap C (U.tr z) (z.freq * a) := by
  refine ⟨⟨hz,g.regular_tr h.valid.reg _⟩, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h.le z.freq_nonneg)
  unfold A
  change C.price ((rootOf U).tr z) + _ ≤ _
  rw [g.price_tr h.valid.reg, comass_tr]
  exact le_of_eq (by ring)

theorem cheap_limit {F : ℕ → Profile G} {c : ℕ → ℝ} (h : ∀ n, Cheap C (F n) (c n))
    (hs : Local U) (hl : U.Lsc) (ht : Tendsto F atTop (𝓝 U))
    (hc : Tendsto c atTop (𝓝 a)) : Cheap C U a := by
  have hf n := (h n).valid.support
  have hr := tendsto_rootOf hf hs ht
  have hm := tendsto_comass_local (fun n => rootOf_local (hf n)) hr
  have hv := hc.sub ((tendsto_comass_local hf ht).const_mul 100)
  have p := g.price_lsc (rootOf_lsc hl) (fun n => (h n).valid.reg) hr hm hv
    (fun n => le_sub_iff_add_le.mpr (h n).le)
  exact ⟨⟨hs,p.1⟩, le_sub_iff_add_le.mp p.2⟩

end OAI.NumberTheory.BSD.WaveBudget
end
end

noncomputable section

namespace OAI.NumberTheory.BSD.WaveBudget
open Filter Set Topology Profile

/-!
### Harmonic sorting

To get subadditivity from submodularity, we implement the harmonic
sorting argument by telescoping along anti-diagonals.

For `U,V` valid and `k > 0`, take the maximum `W` of

    V/k,  min(U/i,V/(k-i)) (0<i<k),  U/k.

Each successive minimum as we form it is a middle term at the next
level. We keep the sum of budgets of middle terms as a reserve.
This gives

    A(W) + reserve(k+1) ≤ reserve(k) + (A(U)+A(V))/k.

Since the reserve is nonnegative and the harmonic series diverges,
this controls a subsequence of `A(k W)`. But `k W` tends to `U+V`.
-/

private structure Stage (u v k j p : ℝ) : Prop where
  hi : k*p ≤ u+v
  hi' : j*p ≤ v
  lo : u+v ≤ (k+1)*p ∨ v ≤ j*p

private theorem stage_start {u v k : ℝ} (hu : 0 ≤ u) (hk : 0 < k) :
    Stage u v k k (k⁻¹ * v) := by
  refine ⟨?_, ?_, .inr ?_⟩ <;> cash

private theorem Stage.clip {u v k i j p : ℝ}
    (h : Stage u v k j p) (hi : 0 < i) (hj : 0 < j) (he : i + j = k+1) :
    min p (i⁻¹ * u) = min (i⁻¹ * u) (j⁻¹ * v) := by
  rcases h.lo with h1 | h1 <;> cash [h.hi']

private theorem Stage.step {u v k i j j' p : ℝ}
    (h : Stage u v k j p) (hi : 0 < i) (hj' : 0 < j') (hj : j = j'+1)
    (he : i+j = k+1) (hp : 0 ≤ p) :
    min p (min (i⁻¹ * u) (j'⁻¹ * v)) = min (i⁻¹ * u) (j⁻¹ * v) ∧
    Stage u v k j' (max p (min (i⁻¹ * u) (j'⁻¹ * v))) := by
  have hv : j' * p ≤ v := by cash [h.hi']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h.clip hi (by cash) he, ← min_assoc]
    cash
  · cash [h.hi]
  · cash
  · rcases h.lo with h1 | h1
    · left; cash
    · rcases le_total (i⁻¹ * u) (j'⁻¹ * v) with h2|h2
      · left; cash
      · right; cash

private theorem Stage.stop {u v k j p : ℝ}
    (h : Stage u v k j p) (hk : 0 < k) (hj : j = 1) (hv : 0 ≤ v) :
    k * max p (k⁻¹ * u) ≤ u+v ∧
    u+v ≤ (k+1) * max p (k⁻¹ * u) := by
  constructor
  · cash [h.hi]
  · rcases h.lo with h1 | h1 <;> cash

variable {G : PhaseGroup}

private def link (U V : Profile G) (n i : ℕ) : Profile G :=
  ((i:ℝ)+1)⁻¹ • U ⊓ ((n:ℝ)-i)⁻¹ • V

private theorem link_apply {U V : Profile G} {n i : ℕ} (hi : i < n) (z : Z G) :
    link U V n i z = min (((i:ℝ)+1)⁻¹ * U z) (((n:ℝ)-i)⁻¹ * V z) := by
  have : (i:ℝ) < n := by exact_mod_cast hi
  rw [link, inf_apply, smul_apply_of_nonneg _ _ (by cash), smul_apply_of_nonneg _ _ (by cash)]

private def reserve (C : Cost G) (U V : Profile G) (n i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, A C (link U V n j)

private theorem reserve_step {C : Cost G} {U V : Profile G} {n i : ℕ} :
    reserve C U V n (i+1) = reserve C U V n i + A C (link U V n i) :=
  Finset.sum_range_succ _ _

variable {C : Cost G} (g : C.Good) {U V : Profile G}
  (h : Valid C U) (k : Valid C V)
include g h k

private theorem valid_link {n i : ℕ} (hi : i < n) : Valid C (link U V n i) := by
  have : (i:ℝ) < n := by exact_mod_cast hi
  exact (h.smul g (by cash)).inf g (k.smul g (by cash))

private theorem reserve_nonneg (n : ℕ) : 0 ≤ reserve C U V n n :=
  Finset.sum_nonneg fun _ hi => (valid_link g h k (Finset.mem_range.mp hi)).nonneg g

private theorem diagonal_partial (n i : ℕ) (hi : i ≤ n) :
    ∃ P : Profile G, Valid C P ∧
    (∀ z, Stage (U z) (V z) ((n:ℝ)+1) (((n+1:ℕ):ℝ)-i) (P z)) ∧
    A C P + reserve C U V (n+1) i ≤ ((n:ℝ)+1)⁻¹ * A C V + reserve C U V n i := by
  induction i with
  | zero =>
    refine ⟨((n:ℝ)+1)⁻¹ • V, k.smul g (by cash), fun z => ?_, ?_⟩
    · rw [smul_apply_of_nonneg _ _ (by cash), Nat.cast_zero, sub_zero, Nat.cast_add_one]
      exact stage_start (U.nonneg z) (by cash)
    · rw [k.A_smul g (by cash)]
      simp [reserve]
  | succ i ih =>
    obtain ⟨P,hP,hz,hA⟩ := ih (by omega)
    have hlt : i < n := by omega
    have hv := valid_link g h k hlt
    have hir : (i:ℝ) < n := by exact_mod_cast hlt
    have step (z : Z G) := (hz z).step (i := (i:ℝ)+1) (j' := (n:ℝ)-i)
      (by cash) (by cash) (by cash) (by cash) (P.nonneg z)
    have he : P ⊓ link U V n i = link U V (n+1) i := by
      ext z
      rw [inf_apply, link_apply hlt, link_apply (by omega)]
      exact (step z).1
    refine ⟨_, hP.sup g hv, fun z => ?_, ?_⟩
    · rw [sup_apply, link_apply hlt,
        show (((n+1:ℕ):ℝ)-(i+1:ℕ)) = (n:ℝ)-i by cash]
      exact (step z).2
    · have hm := hP.submod g hv
      rw [he] at hm
      rw [reserve_step, reserve_step (n := n)]
      cash only [hm,hA]

private theorem diagonal (n : ℕ) :
    ∃ W : Profile G,
      Cheap C W (A C U + A C V + ((n:ℝ)+1) *
        (reserve C U V n n - reserve C U V (n+1) (n+1))) ∧
      dist W (U+V) ≤ ((n:ℝ)+1)⁻¹ * (U+V).mass := by
  obtain ⟨P,hP,hz,hA⟩ := diagonal_partial g h k n n le_rfl
  let r : ℝ := n+1
  have hr : 0 < r := by unfold r; cash
  have hr' : 0 ≤ r⁻¹ := by cash only [hr]
  have hv := h.smul g hr'
  let Q := P ⊔ r⁻¹ • U
  have hQ : Valid C Q := hP.sup g hv
  refine ⟨r • Q, ⟨hQ.smul g hr.le, ?_⟩, ?_⟩
  · have he : P ⊓ (r⁻¹ • U) = link U V (n+1) n := by
      ext z
      rw [inf_apply, smul_apply_of_nonneg _ _ hr', link_apply (by omega)]
      exact (hz z).clip hr (by cash) (by unfold r; cash)
    have hm := hP.submod g hv
    rw [he,h.A_smul g hr'] at hm
    rw [hQ.A_smul g hr.le,reserve_step (n := n+1)]
    unfold Q r at *
    cash only [hm,hA,hr]
  · have stop (z : Z G) :
        r * Q z ≤ (U+V) z ∧ (U+V) z ≤ (r+1) * Q z := by
      rw [show Q z = max (P z) (r⁻¹ * U z) by
        rw [show Q z = _ from sup_apply .., smul_apply_of_nonneg _ _ hr']]
      exact (hz z).stop hr (by cash) (V.nonneg z)
    rw [← mass_absDiff]
    have m : (r • Q).absDiff (U + V) ≤ r⁻¹ • (U+V) := by
      intro z
      rw [absDiff_apply, smul_apply_of_nonneg _ _ hr.le, smul_apply_of_nonneg _ _ hr']
      cash only [hr,(stop z).1,(stop z).2]
    exact (mass_mono m).trans (by rw [mass_smul,max_eq_left hr'])

omit g h k in
private theorem pick (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n ≥ N, ((n:ℝ)+1) * (f n - f (n+1)) ≤ ε := by
  by_contra! bad
  let a (n : ℕ) := ε * ∑ i ∈ Finset.range n, (1 / (i+1) : ℝ)
  have ht : Tendsto a atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hε
  have step (n : ℕ) (hn : N ≤ n) : a n + f n ≤ a N + f N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply le_trans _ ih
      dsimp only [a]
      rw [Finset.sum_range_succ]
      cash only [bad n hn]
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (eventually_gt_atTop (a N + f N)))).exists
  exact not_lt_of_ge (step n hn) (lt_add_of_lt_of_nonneg hg (hf n))

public theorem Valid.cheap_add : Cheap C (U+V) (A C U + A C V) := by
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ex (N : ℕ) : ∃ W, Cheap C W (A C U + A C V + ε N) ∧
      dist W (U+V) ≤ ε N * (U+V).mass := by
    obtain ⟨n,hn,hb⟩ := pick (fun n => reserve C U V n n) (reserve_nonneg g h k) N
      (ε := ε N) (by unfold ε; cash)
    obtain ⟨W,hW,hd⟩ := diagonal g h k n
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨W,hW.mono (add_le_add le_rfl hb), hd.trans
      (mul_le_mul_of_nonneg_right (by unfold ε; cash only [hn']) (mass_nonneg _))⟩
  choose W hw hd using ex
  refine cheap_limit g hw (h.support.add k.support) (h.lsc.add k.lsc) ?_ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hd
      (by simpa using hε.mul_const (U+V).mass)
  · simpa using hε.const_add (A C U + A C V)

public theorem Valid.add : Valid C (U+V) := (h.cheap_add g k).valid

omit h k in
public theorem Cheap.add {a b : ℝ} (h : Cheap C U a) (k : Cheap C V b) :
    Cheap C (U+V) (a+b) :=
  (h.valid.cheap_add g k.valid).mono (add_le_add h.le k.le)

end OAI.NumberTheory.BSD.WaveBudget
