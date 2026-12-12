module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Polynomial

/-!
# Phase limits near a puncture
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean

open Filter
open scoped _root_.Topology

open Polynomial in
lemma cluster (p : ℂ[X]) (hp : 0 < p.natDegree) (g : ℂ → ℂ)
    (hc : ∀ᶠ z in high, ContinuousAt g z)
    {x : ℂ} (h : Tendsto (fun z => p.eval (g z)) high (𝓝 x)) :
    ∃ y, p.eval y = x ∧ Tendsto g high (𝓝 y) := by
  have fin : (p.eval ⁻¹' {x}).Finite := by
    have a : p - C x ≠ 0 := ne_zero_of_natDegree_gt (by rwa [natDegree_sub_C] : 0 < _)
    exact (finite_setOfPred_isRoot a).subset fun y e => by
      change eval y (p - C x) = 0
      rw [eval_sub, eval_C, sub_eq_zero]; exact e
  have prop := p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hp)
  have m : MapClusterPt x (map g high) p.eval := by
    rw [MapClusterPt, Filter.map_map]; exact h.mapClusterPt
  obtain ⟨y,yx,c⟩ := prop.clusterPt_of_mapClusterPt m
  refine ⟨y,yx,tendsto_nhds.mpr (fun W hW hy => ?_)⟩
  obtain ⟨U,V,hU,hV,sub,hyV,d⟩ :=
    (fin.sdiff (t := {y})).isCompact.separation_of_notMem (x := y) (fun a => a.2 rfl)
  have mem : U ∪ (V ∩ W) ∈ comap p.eval (𝓝 x) := prop.isClosedMap.comap_nhds_le
    ((hU.union (hV.inter hW)).mem_nhdsSet.mpr (by
      intro t ht
      by_cases e : t = y
      · exact .inr (e ▸ ⟨hyV,hy⟩)
      · exact .inl (sub ⟨ht,e⟩)))
  have ev : ∀ᶠ z in high, g z ∈ U ∪ (V ∩ W) :=
    (tendsto_comap_iff.mpr (show Tendsto (p.eval ∘ g) _ _ from h)) mem
  obtain ⟨T,large,_,ct,s⟩ := high_open (hc.and ev)
  have pc := isPreconnected_iff_preconnectedSpace.mpr (inferInstance : PreconnectedSpace T)
  have cg := pc.image g (fun z hz => (s z hz).1.continuousWithinAt)
  have freq : ∃ᶠ z in high, g z ∈ V ∩ W :=
    MapClusterPt.frequently c ((hV.inter hW).mem_nhds ⟨hyV,hy⟩)
  obtain ⟨z,hz,tz⟩ := (freq.and_eventually large).exists
  refine mem_of_superset large (fun w hw => ?_)
  rcases (s w hw).2 with u | v
  · obtain ⟨_,_,a,b,_⟩ := cg U (V ∩ W) hU (hV.inter hW)
      (by rintro _ ⟨r,hr,rfl⟩; exact (s _ hr).2)
      ⟨_,⟨_,hw,rfl⟩,u⟩ ⟨_,⟨_,tz,rfl⟩,hz⟩
    exact (Set.disjoint_left.mp d a b).elim
  · exact v.2

/-- Nonzero limit. -/
def Steady (f : ℂ → ℂ) := ∃ l, l ≠ (0 : ℂ) ∧ Tendsto f high (𝓝 l)

lemma Steady.congr {f g} (h : Steady f) (e : f =ᶠ[high] g) : Steady g := by
  obtain ⟨l,p,t⟩ := h; exact ⟨l,p,t.congr' e⟩

lemma Steady.mul {f g} (h : Steady f) (k : Steady g) : Steady (fun z => f z * g z) := by
  obtain ⟨_,p,t⟩ := h
  obtain ⟨_,u,v⟩ := k
  exact ⟨_,mul_ne_zero p u,t.mul v⟩

variable {n : ℕ}

def phase (n : ℕ) (z : ℂ) := q (z / n)

lemma phase_ne (z : ℂ) : phase n z ≠ 0 := q_ne _

lemma phase_pow (hn : 0 < n) (z : ℂ) : phase n z ^ n = q z := by
  rw [phase, q_eq_exp, q_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma phase_step (z : ℂ) : phase n (z+1) = phase n z * phase n 1 := by
  unfold phase
  rw [add_div, q_eq_exp, mul_add, Complex.exp_add, q_eq_exp, q_eq_exp]

lemma phase_primitive (hn : 0 < n) : IsPrimitiveRoot (phase n 1) n := by
  rw [phase, q_eq_exp, ← mul_div_assoc, mul_one]
  exact Complex.isPrimitiveRoot_exp _ hn.ne'

open Polynomial in
lemma phase_limit (hn : 0 < n) (f : ℂ → ℂ) (hc : ∀ᶠ z in high, ContinuousAt f z)
    (h : Steady (fun z => f z ^ n / q z)) :
    Steady (fun z => f z / phase n z) := by
  obtain ⟨x,hx,t⟩ := h
  have c : Continuous (phase n) := continuous_q.comp (continuous_id.div_const _)
  have l : Tendsto (fun z => eval (f z / phase n z) (X ^ n)) high (𝓝 x) := by
    simp_rw [eval_pow, eval_X, div_pow, phase_pow hn]
    exact t
  obtain ⟨y,yx,b⟩ := cluster _ (by rwa [natDegree_X_pow]) _
    (hc.mono fun z g => g.div c.continuousAt (phase_ne z)) l
  refine ⟨y, ?_, b⟩
  rintro rfl
  exact hx (by rw [← yx, eval_pow, eval_X, zero_pow hn.ne'])

lemma disk_step (x : ℂ → ℂ) (h : AnalyticAt ℂ x 0) (d : deriv x 0 ≠ 0) :
    Steady (fun z => (x (q z) - x 0) / q z) := by
  refine ⟨_,d,?_⟩
  have t := (hasDerivAt_iff_tendsto_slope.mp h.differentiableAt.hasDerivAt).comp tendsto_q
  simpa [Function.comp_def, slope_def_field] using t

end Clean
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
