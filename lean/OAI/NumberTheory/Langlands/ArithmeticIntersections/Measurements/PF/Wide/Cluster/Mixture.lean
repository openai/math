module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.SimpleDisk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Tariffs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.ExponentialBid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Cauchy
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Mixed choice of plain and disk charges

Fix the eligible clusters first: same symbol, apartment, centers,
record sites, head site, and common geometric changes for measurement.
Allow gauge polynomials in all variables in the cluster; of course this
includes choices on any subgroups. The mixture data specifies plain
charges for some variables within the cluster, using identity gauge on
those. All disk sizes are specified by the mixture, enlargement/fee paid
using tariffs (zero tariffs and zero fee in the plain case). Thus,
for instance, if a plain variable is meant to be a singleton paying
P:charge instead of P:exp, one can use this specification. More
generally we don't require the plain variables unused in the other gauges.

* `cost`: P:charge plain charge plus mixed-disk P:exp charges on each
  remaining sensor, defining M by actual maximum on the disk. Quantile
  uses the tail formula.
* Result: these costs qualify for `Cluster.Pays`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster

open Meters Classical

variable {N L : Type}

structure Mixture (r : Cluster N L) where
  active : r.I → Finset r.J
  plain : Set r.I
  D : r.Logs
  g : Gauges r.I r.F
  L : r.I → ℝ
  G : r.I → ℝ

namespace Mixture

variable {r : Cluster N L} (u : r.Mixture)

structure Valid (E : Finset Nat.Primes) (v : r.Move) : Prop where
  live : r.m.Live u.active
  gauge : u.g.Valid r.m E v.γ
  permits : ∀ i ∉ u.plain, r.m.Permits i (u.L i) (u.G i)
  simple : ∀ i ∈ u.plain, u.g.Q i = MvPolynomial.X i ∧ u.g.n i = 1 ∧
    u.L i = max (1 : ℝ) (2 * (u.active i).card) ∧ u.G i = 0

def zone (σ : r.F →+* ℂ) (x : r.X) : Set (r.I → ℂ) :=
  {z | ∀ j, ‖z j - σ (r.y j x)‖ ≤ u.L j * Real.exp (u.D j σ)}

def value (i : r.I) (σ : r.F →+* ℂ) (z : r.I → ℂ) : ℝ :=
  ‖MvPolynomial.eval z ((u.g.Q i).map σ)‖

/-- Maximum absolute value on polydisk, before taking nth root. -/
def maximum (i) (σ) (x) := sSup (u.value i σ '' u.zone σ x)

/-- log(M / R). -/
def Y (i) (σ) (x) := Real.log (u.maximum i σ x) / u.g.n i - u.D i σ

def cost (d : r.Param) : ℝ :=
  ∑ i, if i ∈ u.plain then
    d.2 i * favg (u.D i) +
    2 * r.m.A i * (Real.log (5 + 2 * (u.active i).card) + favg (r.tailRMS d.1 u.D i))
  else
    u.G i + favg (fun σ => d.2 i * u.D i σ + r.m.A i * Psi.quantile d.1 (u.Y i σ))

-- Proof: one disk with exact y, log excess Y; plain bid upper bound via simple.
private def disk : r.Claim :=
  { toGauges := u.g, L := u.L, G := u.G, D := u.D, Y := u.Y }

private def c (i) := Real.log (5 + 2 * (u.active i).card)

variable {u} {E : Finset Nat.Primes} {v : r.Move}

namespace Valid

variable (hr : r.Valid) (h : u.Valid E v)

include h

include hr in
lemma permits_all (i) : r.m.Permits i (u.L i) (u.G i) := by
  by_cases hi : i ∈ u.plain
  · obtain ⟨_,_,hl,hg⟩ := h.simple i hi
    rw [hl,hg]
    exact Model.permits_zero (hr.model.h_neg i) h.live
  exact h.permits i hi

lemma one_le (i) : 1 ≤ u.L i := by
  by_cases hi : i ∈ u.plain
  · rw [(h.simple i hi).2.2.1]
    exact le_max_left ..
  exact (h.permits i hi).1

lemma radius_pos (i σ) : 0 < u.L i * Real.exp (u.D i σ) :=
  mul_pos (zero_lt_one.trans_le (h.one_le i)) (Real.exp_pos _)

lemma max_spec (i σ x) : IsGreatest (u.value i σ '' u.zone σ x) (u.maximum i σ x) := by
  have hc : IsCompact (u.zone σ x) := by
    rw [show u.zone σ x = Set.univ.pi (fun j =>
        Metric.closedBall (σ (r.y j x)) (u.L j * Real.exp (u.D j σ))) from by
      ext; simp [zone,Set.mem_pi,dist_eq_norm]]
    exact isCompact_univ_pi fun _ => isCompact_closedBall ..
  have hf : Continuous (u.value i σ) := (MvPolynomial.continuous_eval _).norm
  obtain ⟨z,hz,g⟩ := hc.exists_isMaxOn
    ⟨fun j => σ (r.y j x),fun j => by simpa using (h.radius_pos j σ).le⟩ hf.continuousOn
  have h' : IsGreatest (u.value i σ '' u.zone σ x) (u.value i σ z) :=
    ⟨⟨z,hz,rfl⟩, by rintro _ ⟨w,hw,rfl⟩; exact g hw⟩
  rwa [maximum,h'.csSup_eq]

include hr

lemma max_pos (i σ x) : 0 < u.maximum i σ x := by
  have top : ((u.g.Q i).map σ).coeff (u.g.topTerm i) = 1 := by
    rw [MvPolynomial.coeff_map,h.gauge.top,map_one]
  refine (pow_pos (h.radius_pos i σ) (u.g.n i)).trans_le
    (Cauchy.leading _ _ _ top (fun z hz hk => ?_)
      (fun j => σ (r.y j x)) _ (fun j => (h.radius_pos j σ).le) _
      (fun z hz => (h.max_spec i σ x).2 ⟨z,hz,rfl⟩))
  by_contra hn
  exact (h.gauge.lt hr.model ⟨hn,fun hc => hz (by rw [MvPolynomial.coeff_map,hc,map_zero])⟩).not_ge hk

private lemma valid_disk : u.disk.Valid r.m r.y E v.γ where
  gauges := h.gauge
  permits := h.permits_all hr
  bound σ x z hz i := by
    refine ((h.max_spec i σ x).2 ⟨z,hz,rfl⟩).trans_eq ?_
    change _ = Real.exp (u.g.n i * (u.D i σ + u.Y i σ x))
    have ne : (u.g.n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h.gauge.pos i).ne'
    rw [Y, add_sub_cancel, mul_div_cancel₀ _ ne, Real.exp_log (h.max_pos hr i σ x)]

lemma nonneg (i σ x) : 0 ≤ u.Y i σ x :=
  (h.valid_disk hr).nonneg hr.model i σ x

private lemma simple_le {i} (hi : i ∈ u.plain) (σ x) :
    u.Y i σ x ≤ (Disk.simple r.y u.active u.D).Y i σ x := by
  obtain ⟨z,hz,eq⟩ := (h.max_spec i σ x).1
  obtain ⟨hq,hd,hl,_⟩ := h.simple i hi
  rw [Y,hd,Nat.cast_one,div_one,sub_le_iff_le_add, Real.log_le_iff_le_exp (h.max_pos hr i σ x),
    ← eq,value,hq,MvPolynomial.map_X,MvPolynomial.eval_X, add_comm _ (u.D i σ)]
  let o := Disk.simple r.y u.active u.D
  have ho : o.Valid r.m r.y E v.γ := Disk.simple_valid hr.model h.live _
  let w := fun j => if j = i then z j else σ (r.y j x)
  have hw j : ‖w j - σ (r.y j x)‖ ≤ o.radius σ j := by
    unfold w
    split
    · subst j
      have h' := hz i
      rw [hl] at h'
      exact h'
    rw [sub_self,norm_zero]
    exact mul_nonneg (zero_le_one.trans (ho.permits j).1) (Real.exp_pos _).le
  simpa [w,o,Disk.simple,Gauges.id] using ho.bound σ x w hw i

theorem pays {d} (hd : r.Weights d) : r.Pays E v d (u.cost d) := by
  let T : r.Logs := fun i σ =>
    if i ∈ u.plain then 2 * (u.c i + r.tailRMS d.1 u.D i σ)
    else Psi.quantile d.1 (u.Y i σ)
  have eq : u.cost d = ∑ i, (u.G i + d.2 i * favg (u.D i) + r.m.A i * favg (T i)) :=
    Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ u.plain
      · simp [T,hi,c,(h.simple i hi).2.2.2,favg_mul,favg_add,favg_const]; ring
      · simp [T,hi,favg_add,favg_mul,add_assoc]
  rw [eq]
  have := Psi.quantileLaw
  refine Pays.via u.disk T (h.valid_disk hr) (fun i σ => ?_)
  unfold T
  split
  · exact Psi.simple_bid
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (u.active i).card]))
      hd.nonneg (h.simple_le hr ‹_› σ)
  · exact Psi.bid_quantile hd.nonneg (by rw [finsum_eq_sum_of_fintype,hd.sum]) (h.nonneg hr i σ)

end Valid
end Mixture
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster
