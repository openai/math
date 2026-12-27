module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Signs

/-!
# Compact criterion via splitting into the two signs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open S Band
open scoped Fast

open Common

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

/-- compact sign after restricting to the opposite end -/
lemma Gauge.compact_op (u : Gauge c I) (e : J ≤ I) (f : S p I →L[ℚ_[p]] S p I)
    (h : IsCompactOperator (fun x => S.res e (f x))) :
    IsCompactOperator (fun x => c.res e (u.op f x)) := by
  simp_rw [op_eq,res_write]
  exact (compact_pi (fun i => h.comp_clm ((ContinuousLinearMap.proj i).comp u.read))).clm_comp _

namespace Stable

variable {u : Gauge c J} {s : Step p} {a : ℕ} {η : ℝ} (w : Stable u s a η)

def N := u.op w.ob

lemma idem (x) : w.N (w.N x)=w.N x := by
  simp only [N,Gauge.op_eq,Gauge.read_write,Wave.ob_idem _ (u.fixed_read _ _)]

lemma plus (x) : x-w.T x-w.N x=u.op w.ow x := by
  rw [T,high,N,Gauge.op_eq,Gauge.op_eq,Gauge.op_eq]
  nth_rw 1 [← u.write_read x]
  rw [← map_sub,← map_sub]
  rfl

lemma compact_lo (h : J.lo < J.hi) : IsCompactOperator (fun x => c.res J.pt_lo (w.N x)) :=
  u.compact_op _ _ (w.compact_ob h)

lemma compact_hi (h : J.lo < J.hi) :
    IsCompactOperator (fun x => c.res J.pt_hi (x-w.T x-w.N x)) := by
  simp_rw [plus]
  exact u.compact_op _ _ (w.compact_ow h)

/-- A commutator compact after restriction. -/
lemma compact_comm_aux (g : Gp p) (e : I ≤ J) (f : c.D J → c.D J)
    (hf : IsCompactOperator (fun x => c.res e (f x))) :
    IsCompactOperator (fun x => c.res e (f (c.gal g x)-c.gal g (f x))) := by
  simp_rw [map_sub,c.res_gal]
  exact (hf.comp_clm (c.gal g)).sub (hf.clm_comp (c.gal g))

lemma compact_comm (h : J.lo < J.hi) (g : Gp p) :
    IsCompactOperator (fun x => w.N (c.gal g x)-c.gal g (w.N x)) := by
  let f (x) := w.N (c.gal g x)-c.gal g (w.N x)
  let m (x) := x-w.T x-w.N x
  have cr : IsCompactOperator (fun x => c.res J.pt_hi (f x)) := by
    have i (x) : f x=-(m (c.gal g x)-c.gal g (m x)) := by
      unfold f m
      rw [map_sub,map_sub,T_gal]
      abel
    simp_rw [i,map_neg]
    exact (compact_comm_aux g _ m (w.compact_hi h)).neg
  exact compact_transfer (fun _ _ => by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm,ends]
    simp only [f,map_sub,le_refl]) (compact_prod (compact_comm_aux g _ _ (w.compact_lo h)) cr)

end Stable

open Filter Topology

/-- Criterion, for any coefficient ring and weight as in the application. -/
theorem criterion [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
    {w : R} (hw : ‖w‖ < 1) :
    CP.Criterion (c.phi (core_hi p)) (c.res (core_lo p)) (c.gal (gamma p))
      (c.v w (core p)) := by
  have e : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t ∧ t^4 < 2 ∧ t^3*‖w‖<1 :=
    Eventually.and self_mem_nhdsWithin (Eventually.filter_mono nhdsWithin_le_nhds
      ((((continuous_id'.pow 4).continuousAt).eventually (gt_mem_nhds (by norm_num))).and
        (((continuous_id'.pow 3).mul continuous_const).continuousAt.eventually
          (gt_mem_nhds (by simpa)))))
  obtain ⟨η,h₁,h₂,h₃⟩ := e.exists
  obtain ⟨_,_,f⟩ := stable_eventually hc (core p) η h₁ h₂.le
  obtain ⟨_,v⟩ := f.exists
  obtain ⟨K,b⟩ := v.v_part w h₃
  have t : (core p).lo < (core p).hi := by
    change (3/4:ℝ)<p.val*(3/4)
    linarith [Ready.p1 p]
  refine ⟨v.T,v.N,K,v.idem,v.compact_comm t _,v.compact_lo t,?_,b.left,b.right⟩
  exact compact_transfer (fun _ _ => by
    rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,phi_norm]
    exact le_rfl) (v.compact_hi t)

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
