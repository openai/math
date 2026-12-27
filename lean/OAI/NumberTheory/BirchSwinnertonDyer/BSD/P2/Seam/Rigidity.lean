module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Shard.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Discrepancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
# Rigidity from guard inequalities
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Seam

def GuardInequalities (f : Seam → ℝ) : Prop :=
  ∀ r t : Seam, 0 ≤ r → 0 ≤ t → r.Compact → t.Compact → apart r t →
  ∀ p : Pole, Guards (.ofSeam r) (.ofSeam t) p →
  ∀ x, r.mu * t.nu + t.mu * r.nu -
    (f (x+r+t) - f (x+r) - f (x+t) + f x)
    ≤ r.mu * p.width

namespace Shard

open Filter Topology Set
open scoped Classical

variable {F : Level} {r : Seam}

open BSD.Common

private lemma peel {x : F.Time} {U : Set F.Time} (h : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∀ p : Seam, p.AtLevel F → 0 ≤ p →
    ∃ q : Seam, q.AtLevel F ∧ 0 ≤ q ∧ q ≤ p ∧
      Function.support (q.down F) ⊆ U ∧ EqOn (q.down F) (p.down F) W := by
  have ht : Tendsto (fun t => (⟨t,x.g⟩ : F.Time)) (𝓝 x.t) (𝓝 x) :=
    (by fun_prop : Continuous (fun t => (⟨t,x.g⟩ : F.Time))).continuousAt
  obtain ⟨a,d,⟨ha,hd⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht h)
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨c,hc,hcd⟩ := exists_between hd
  refine ⟨{z | z.t ∈ Icc b c ∧ z.g = x.g}, ?_, fun p hp hp0 => ?_⟩
  · exact inter_mem (TimeType.continuous_t.continuousAt (Icc_mem_nhds hb hc))
      (TimeType.continuous_g.continuousAt (by simp [nhds_discrete] : {x.g} ∈ 𝓝 x.g))
  let q := (p.color F x.g).win _ (P1.decay_trPlateau a b c d).1
  have val (z : F.Time) :
      q.down F z = trPlateau a b c d z.t * if z.g = x.g then p.down F z else 0 := by
    have e : F.res (F.liftTime z).g = z.g := congrArg TimeType.g (F.resTime_liftTime z)
    simp [Profile.down, q, e]
  refine ⟨q, atLevel_win (color_atLevel hp le_rfl) ..,
    fun z => mul_nonneg (trPlateau.nonneg ..) (color_nonneg hp0 F x.g z), ?_, ?_, ?_⟩
  · intro z
    simp only [q, win_apply, color_apply]
    split
    · exact mul_le_of_le_one_left (hp0 z) (trPlateau.le_one ..)
    · rw [mul_zero]; exact hp0 z
  · rintro ⟨t,g⟩ hq
    rw [Function.mem_support, val] at hq
    have hg : g = x.g := by by_contra h'; simp [h'] at hq
    subst g
    exact hu (trPlateau.support_subset (left_ne_zero_of_mul hq))
  · rintro z ⟨hz,e⟩
    simp [val,e,trPlateau.one hab hcd hz]

lemma localize (hr : r.AtLevel F) (hr0 : 0 ≤ r) (hK : r.Compact)
    (M : AddSubmonoid Seam)
    (h : ∀ x ∈ tsupport (r.down F), ∃ U ∈ 𝓝 x, ∀ p : Seam, p.AtLevel F → 0 ≤ p → p ≤ r →
      Function.support (p.down F) ⊆ U → p ∈ M) :
    r ∈ M := by
  have claim := (hK.hasCompactSupport_down F).induction_on
    (p := fun W => ∀ (p : Seam), p.AtLevel F → 0 ≤ p → p ≤ r →
      (∀ q : Seam, q.AtLevel F → 0 ≤ q → q ≤ p → (∀ z ∈ W, q.down F z = 0) → q ∈ M) →
      p ∈ M)
  refine claim ?_ ?_ ?_ ?_ r hr hr0 le_rfl ?_
  · intro p hp hp0 _ finish
    exact finish p hp hp0 le_rfl (by simp)
  · intro A B hAB ih p hp hp0 hr finish
    exact ih p hp hp0 hr fun q hq hq0 hqp e =>
      finish q hq hq0 hqp (fun z hz => e z (hAB hz))
  · intro A B ha hb p hp hp0 hr finish
    refine ha p hp hp0 hr fun q hq hq0 hqp e =>
      hb q hq hq0 (hqp.trans hr) fun t ht ht0 htq e' =>
        finish t ht ht0 (htq.trans hqp) ?_
    rintro z (hz | hz)
    · exact le_antisymm ((htq (F.liftTime z)).trans_eq (e z hz)) (ht0 _)
    exact e' z hz
  · intro x hx
    obtain ⟨U,hU,good⟩ := h x hx
    obtain ⟨W,hW,cut⟩ := peel hU
    refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, fun p hp hp0 hr finish => ?_⟩
    obtain ⟨q,hq,hq0,hqp,hs,e⟩ := cut p hp hp0
    rw [← sub_add_cancel p q]
    refine M.add_mem (finish _ (hp.sub hq) (sub_nonneg.mpr hqp) (sub_le_self _ hq0) ?_)
      (good q hq hq0 (hqp.trans hr) hs)
    intro z hz
    exact sub_eq_zero.mpr (e hz).symm
  · intro q hq hq0 hqr e
    have : q = 0 := by
      ext z
      change q z = 0
      by_cases hz : r z = 0
      · exact le_antisymm ((hqr z).trans_eq hz) (hq0 _)
      rw [← hr.down_resTime z] at hz
      rw [← hq.down_resTime z, e _ (subset_tsupport _ hz)]
    rw [this]
    exact M.zero_mem

end Shard

namespace Shard

open _root_.MeasureTheory MeasureTheory Topology Filter Set Rx
open scoped Classical

variable {F : Level} {r s : Seam} {f : Seam → ℝ} {η : ℝ} {A : Finset (Place F)}

private def gap (f : Seam → ℝ) (s x : Seam) : ℝ :=
  f (x+s) - (x+s).energy - (f x - x.energy)

/-- Increments giving the desired monotonicity, with a small linear error.
Principle: one may shard both by support and by small positive fractions. -/
private def good (f : Seam → ℝ) (s : Seam) (ε : ℝ) : AddSubmonoid Seam where
  carrier := {p | ∀ x, gap f s x - gap f s (x+p) ≤ p.mu * ε}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr x
    rw [← add_assoc, toProfile_add, Profile.mu_add, add_mul,
      ← sub_add_sub_cancel _ (gap f s (x+p))]
    exact add_le_add (hp x) (hr (x+p))

private lemma of_tiny (M : AddSubmonoid Seam) (h : ∀ᶠ a in 𝓝[>] (0:ℝ), a • r ∈ M) :
    r ∈ M := by
  have t : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => by rw [mem_Ioi]; positivity)
  obtain ⟨n,hn⟩ := (t.eventually h).exists
  have hh := M.nsmul_mem hn (n+1)
  rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, one_div,
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at hh

private lemma good_of_bound
    (hg : GuardInequalities f)
    (hr : r.Phase F) (hs : s.Phase F) (hd : apart r s)
    (ha : ∀ w ∉ A, cost F w (ofSeam r) (ofSeam s) = 0)
    (hη : 0 < η)
    (hb : ∀ w ∈ A, ∀ y, r.down F y ≠ 0 →
      cost F w (ofSeam r) (ofSeam s) ≤ ENNReal.ofReal (potential F w s y + η)) :
    r ∈ good f s (η * ∑ w ∈ A, F.mass w) := by
  let G := leastGuard F (ofSeam r) (ofSeam s)
  have gg : GuardsAt F _ _ G :=
    (finiteCosts_apart hr.nonneg hs.nonneg hd hr.compact hs.compact).guardsAt
      ((atLevel_ofSeam ..).mpr hr.level) ((atLevel_ofSeam ..).mpr hs.level)
  have width : G.width = ∑ w ∈ A, G.down F w * F.mass w := by
    conv_lhs => rw [← gg.pin.pin_eq, gg.level.width_pin]
    refine finsum_eq_sum_of_support_subset _ (fun w hw => ?_)
    by_contra h
    exact left_ne_zero_of_mul hw (leastGuard_zero (ha _ h))
  have hd' : ∀ᵐ z, r z * s z = 0 := ae_of_all _ fun z => mul_eq_zero.mpr (hd z)
  have bound :
      r.mu * (G.width - η * ∑ w ∈ A, F.mass w) ≤ r.contact s := by
    refine le_trans ?_ (sum_le_hasSum A (fun w _ => seamContact_nonneg hr.nonneg hs.nonneg w)
      (hr.hasSum_seamContact hs hd'))
    rw [width, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [← sub_mul, ← mul_assoc, mul_comm _ (F.mass w)]
    refine mul_le_mul_of_nonneg_left ?_ (F.mass_pos w).le
    rw [hr.level.mu_eq, ← integral_mul_const]
    refine integral_mono ((r.integrable_down F).mul_const _) (hr.integrable_potential hs hd' w)
      (fun y => ?_)
    by_cases hy : r.down F y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (hr.nonneg _)
    exact leastGuard_le (add_nonneg (potential_nonneg hs.nonneg w y) hη.le) (hb w hw y hy)
  intro x
  have rule := hg r s hr.nonneg hs.nonneg hr.compact hs.compact hd G gg.guards x
  have cross := x.bv.cross_add_left r.bv s.bv
  rw [Profile.contact, Profile.cross] at bound
  unfold Profile.cross at cross
  simp only [gap, toProfile_add]
  linarith only [rule, bound, cross]

/-- Partition of unity followed by division. -/
private lemma shatter (hr : r.Phase F) {d : ℝ} (hd : 0 < d) (M : AddSubmonoid Seam)
    (absorb : ∀ q : Seam, q.Phase F → q ≤ r → Tiny (tsupport (r.down F)) d q → q ∈ M) :
    r ∈ M := by
  refine localize hr.level hr.nonneg hr.compact M (fun x _ => ?_)
  have d2 := pow_pos hd 2
  let U := {y : F.Time | y.t ∈ Icc (x.t-d^2/2) (x.t+d^2/2) ∧ y.g = x.g}
  have u : U ∈ 𝓝 x :=
    inter_mem (TimeType.continuous_t.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
      (TimeType.continuous_g.continuousAt (by simp [nhds_discrete] : {x.g} ∈ 𝓝 x.g))
  have c : IsClosed U :=
    (isClosed_Icc.preimage TimeType.continuous_t).inter
      (isClosed_eq TimeType.continuous_g continuous_const)
  refine ⟨U, u, fun p hp p₀ pr loc => of_tiny _ ?_⟩
  have zero z (hz : r z = 0) : p z = 0 := le_antisymm ((pr z).trans_eq hz) (p₀ z)
  have phase : p.Phase F := ⟨p₀, hr.compact.mono zero, hp, p.bv⟩
  obtain ⟨B,hB⟩ := p.bounded
  have height : ∀ᶠ a in 𝓝[>] (0:ℝ), a*B ≤ d^2 :=
    (by fun_prop : Continuous (fun a => a*B)).continuousWithinAt
      (ge_mem_nhds (by simpa))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, height] with a ha h
  have supp : Function.support ((a • p).down F) ⊆ Function.support (p.down F) :=
    fun _ hy => right_ne_zero_of_mul hy
  have ph := phase.smul ha.1.le
  refine absorb _ ph ((smul_le_of_le_one_left p₀ ha.2.le).trans pr)
    ⟨ph.nonneg, fun y => ?_, closure_mono (supp.trans (fun _ hy => mt (zero _) hy)), ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_of_abs_le (hB (F.liftTime y))) ha.1.le).trans h
  · intro y z hy hz
    obtain ⟨⟨ly,uy⟩,ey⟩ := closure_minimal (supp.trans loc) c hy
    obtain ⟨⟨lz,uz⟩,ez⟩ := closure_minimal (supp.trans loc) c hz
    exact ⟨ey.trans ez.symm, abs_le.mpr (by constructor <;> linarith)⟩

/-- Shard `r` while controlling costs against a seam with disjoint closed support. -/
lemma reduce (hr : r.Phase F) (hs : s.Phase F)
    (dis : Disjoint (tsupport (r.down F)) (tsupport (s.down F)))
    (A : Finset (Place F)) (hη : 0 < η) (M : AddSubmonoid Seam)
    (absorb : ∀ q : Seam, q.Phase F → q ≤ r →
      (∀ w ∈ A, ∀ y, q.down F y ≠ 0 →
        cost F w (ofSeam q) (ofSeam s) ≤ ENNReal.ofReal (potential F w s y + η)) → q ∈ M) :
    r ∈ M := by
  have bound := (eventually_all_finset A).mpr fun w _ =>
    duration_bound (hr.compact.hasCompactSupport_down F) hs.nonneg hs.compact
      s.smooth.continuous dis w hη
  obtain ⟨d,b,d₀⟩ := (bound.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact shatter hr d₀ M (fun q hq qr tiny => absorb q hq qr
    (fun w hw y hy => b w hw q tiny y (subset_tsupport _ hy)))

private lemma positive (hg : GuardInequalities f) : PositiveMixed (fun p => f p - p.energy) := by
  rintro x r s hr hs kr ks ⟨δ,hδ,ds⟩
  obtain ⟨F,fr,fs⟩ := r.common_level s
  have hd : apart r s := by
    intro y
    by_contra! h
    simpa [hδ.not_ge] using ds y y h.1 h.2
  have dis : Disjoint (tsupport (r.down F)) (tsupport (s.down F)) := by
    have sep : tsupport (r.down F) ×ˢ tsupport (s.down F) ⊆
        {z | δ ≤ |z.1.t - z.2.t|} := by
      rw [tsupport, tsupport, ← closure_prod_eq]
      exact closure_minimal (fun _ hz => ds _ _ hz.1 hz.2) (isClosed_le continuous_const
        ((TimeType.continuous_t.comp' continuous_fst).sub
          (TimeType.continuous_t.comp' continuous_snd)).abs)
    refine disjoint_left.mpr (fun y hy hy' => ?_)
    simpa [hδ.not_ge] using sep (mk_mem_prod hy hy')
  have fin := (finiteCosts_apart (F := F) hr hs hd kr ks).finite
  have ha : ∀ w ∉ fin.toFinset, cost F w (ofSeam r) (ofSeam s) = 0 := by simp
  let C := ∑ w ∈ fin.toFinset, F.mass w
  have lim : Tendsto (fun η => r.mu * (η * C)) (𝓝[>] 0) (𝓝 (r.mu * (0 * C))) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds |>.mul_const _).const_mul _
  have h : gap f s x - gap f s (x+r) ≤ _ := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have u : r ∈ good f s (η * C) := by
      have s' : s.Phase F := ⟨hs,ks,fs,s.bv⟩
      refine reduce ⟨hr,kr,fr,r.bv⟩ s' dis fin.toFinset hη _ (fun p hp pr hb => ?_)
      refine good_of_bound hg hp s' ?_ ?_ hη hb
      · exact fun z => (hd z).imp_left (fun e => le_antisymm ((pr z).trans_eq e) (hp.nonneg z))
      exact fun w hw => nonpos_iff_eq_zero.mp
        ((cost_mono ((ofSeam_le_ofSeam ..).mpr pr) le_rfl).trans_eq (ha w hw))
    exact u x)
  unfold gap at h
  unfold mixed
  linarith

end Shard

theorem rigidity (f : Seam → ℝ)
    (h₀ : ∀ x, 0 ≤ f x)
    (hu : ∀ x a b, Allowance x a b → f x ≤ a*b)
    (hg : GuardInequalities f)
    (x : Seam) : f x = x.energy :=
  eliminate_discrepancy f h₀ hu (Shard.positive hg) x

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
