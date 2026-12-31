module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Cloud
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-!
# Central packet near a prescribed point of the core
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

namespace Projection
open Cluster BLine Study

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)

structure Central (ρ B : ℝ) where
  point {k : ℕ} : Fin k → SheetDom A
  sep {k} (i : Fin k) : L.sep (point i) π.center ≤ ρ
  mem {k} (i : Fin k) : point i ∈ π.region
  over : ∀ᶠ E in stages p, ∀ {k} (i : Fin k), L.Coord E (point i)
  inj (k : ℕ) : Function.Injective (fun i : Fin k => L.z (point i))
  bound {k} (i : Fin k) (y) :
    ‖(cardPoly (fun j => L.z (point j)) i).eval (L.z y)‖ ≤ B ^ k

private lemma small_sep {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r, 0 < r ∧ r < π.d ∧ r ≤ ρ ∧
      ∀ x, L.sep x π.center ≤ r → x ∈ π.region := by
  obtain ⟨δ,hδ,h⟩ := L.reg_uniform π.reg _ π.s_pos
  obtain ⟨r,hr,h'⟩ := exists_between (lt_min π.d_pos (lt_min hρ hδ))
  obtain ⟨hd,h'⟩ := lt_min_iff.mp h'
  obtain ⟨hρ,hδ⟩ := lt_min_iff.mp h'
  refine ⟨r,hr,hd,hρ.le,fun x hx => ?_⟩
  obtain ⟨hz,hu⟩ := max_le_iff.mp (hx.trans hδ.le)
  exact Ultra.via (h x π.center hz hu) π.inner

private lemma near_alg {r : ℝ} (hr : 0 < r) :
    ∃ x, L.Coord (algField p) x ∧ L.sep x π.center ≤ r := by
  have h : Continuous (fun x => L.sep x π.center) :=
    (L.continuous_z.dist continuous_const).max (L.continuous_u.dist continuous_const)
  have hm : {x | L.sep x π.center ≤ r} ∈ 𝓝 π.center :=
    h.continuousAt (ge_mem_nhds (by simpa [Sheet.sep]))
  obtain ⟨x,hr,hx⟩ := mem_closure_iff_nhds.mp (L.dense_good π.center) _ hm
  exact ⟨x,hx,hr⟩

lemma central {ρ : ℝ} (hρ : 0 < ρ) : ∃ B, 1 ≤ B ∧ Nonempty (π.Central ρ B) := by
  obtain ⟨r,hr,rd,rρ,hm⟩ := π.small_sep hρ
  obtain ⟨x,hx,hd⟩ := π.near_alg hr
  have hmz : pt ⁻¹' L.base.set ∈ 𝓝 (L.z x) :=
    continuous_pt.continuousAt (mem_interior_iff_mem_nhds.mp
      (L.base.pt_mem_interior (L.maps x)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hmz
  obtain ⟨b,hb,pb,h⟩ := small_alg (p := p) (lt_min hδ (mul_pos hr π.d_pos))
  obtain ⟨bδ,bd⟩ := lt_min_iff.mp h
  have br := bd.le.trans (mul_le_of_le_one_right hr.le π.d_small)
  have b1 := br.trans (rd.le.trans π.d_small)
  let z {k} (i : Fin k) := node (L.z x) b i
  have dz {k} (i : Fin k) : dist (z i) (L.z x) ≤ ‖b‖ := close ..
  have start {k} (i : Fin k) := PolyBound₂.start L.coeff_le L.monic (L.norm_z x)
    (L.equation x) (π.d_le.trans (L.derivative x)) hr.le rd ((dz i).trans bd.le)
  choose y yes using fun k (i : Fin k) => L.surj
    (show pt (z i) ∈ L.base.set from hball ((dz i).trans_lt bδ)) (start i).equation
  have hd' k i : L.sep (y k i) π.center ≤ r := by
    rw [Sheet.sep,(yes k i).1,(yes k i).2]
    obtain ⟨hz,hu⟩ := max_le_iff.mp hd
    exact max_le (Ultra.trans ((dz i).trans br) hz) (Ultra.trans (start i).close hu)
  refine ⟨_,one_le_rate pb b1,⟨fun i => y _ i, fun i => (hd' _ i).trans rρ,
    fun i => hm _ (hd' _ i),?_,?_,?_⟩⟩
  · filter_upwards [π.ready,hx.stages,stages_mem hb] with E hE hx hb k i
    have hz : z i ∈ E := node_mem hx.1 hb i
    rw [Sheet.Coord,(yes k i).1,(yes k i).2]
    exact ⟨hz,(start i).mem hE.closed (coeff_baseEval_mem hE.coeffF hz) hx.2⟩
  · intro k
    simp only [(yes _ _).1]
    exact node_inj pb
  · intro k i w
    simp only [(yes _ _).1]
    exact node_bound (L.norm_z x) pb b1 i (L.norm_z w)

lemma packet_fixed {m r n : ℕ} (hm : n * π.speed < m)
    (e : Fin r ≃ Fin m × π.Index)
    {ρ B C H : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hb : B ≤ Real.exp H) (hc : C*π.cost ≤ Real.exp H)
    (Z : π.Central ρ B) (W : π.Cloud ρ C m) :
    Nonempty (Sheet.Packet π.core π.center π.collar ρ H n r) := by
  have hb' := zero_le_one.trans hB
  have hc' := zero_le_one.trans hC
  refine ⟨{
    anchor := fun a => W.anchor (e a).1 (e a).2
    anchor_in := fun _ => W.mem _ _
    center := Z.point
    center_in := Z.mem
    center_sep := Z.sep
    node := fun {k} a j => (W.grid k).x ((e a).1,j) (e a).2
    node_in := fun {k} _ _ => (W.grid k).mem _ _
    node_sep := fun _ _ => W.sep _ _ _ _
    decode := fun {k} i a j => (W.grid k).edge ((e a).1,j) (e a).2 (Z.point i)
    decode_bound := ?_
    recover := ?_
    port := fun i y => (cardPoly (fun j => L.z (Z.point j)) i).eval (L.z y)
    port_mem := fun i => π.z_poly_mem (by simpa using cardPoly_degree (Z.inj _) i)
    port_eval := fun i j => cardPoly_eval (Z.inj _) i j
    port_bound := ?_
    anchor_over := ?_
    center_over := Z.over
    node_over := ?_
    decode_over := ?_
    port_over := ?_
  }⟩
  · intro k i a j
    have hn : k ≠ 0 := by have := i.isLt; omega
    refine ((W.bound k).edge _ _ (Z.mem i)).trans ?_
    rw [mul_comm H,Real.exp_nat_mul]
    calc
      _ ≤ C^k * π.cost^k := mul_le_mul_of_nonneg_left
        (le_self_pow₀ π.one_le_cost hn) (pow_nonneg hc' k)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hc' (zero_le_one.trans π.one_le_cost)) hc _
  · intro k f hf i
    have hn : n*k*π.speed < Fintype.card (Fin m × Fin k) := by
      rw [mul_right_comm,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_right hm (by have := i.isLt; omega)
    let g (a : Fin m × π.Index) := ∑ j : Fin k,
      (W.grid k).edge (a.1,j) a.2 (Z.point i) * f ((W.grid k).x (a.1,j) a.2)
    refine Eq.trans ?_ (e.sum_comp g).symm
    rw [← (W.grid k).fixed hn hf (Z.point i), Grid.op]
    rw [Fintype.sum_prod_type g, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro _ _
    exact Finset.sum_comm
  · intro k i y
    rw [mul_comm H, Real.exp_nat_mul]
    exact (Z.bound i y).trans (pow_le_pow_left₀ hb' hb _)
  · filter_upwards [W.over] with E h a using h.1 _ _
  · filter_upwards [W.over] with E h k a j using (h.2 k).x _ _
  · filter_upwards [W.over,Z.over] with E h hz k i a j using (h.2 k).edge _ _ (hz i)
  · filter_upwards [Z.over] with E hz k i y hy
    exact eval_mem (cardPoly_mem (fun j => (hz j).1) i) hy.1

end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
