module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score
public import OAI.NumberTheory.Langlands.Wires.RunPort

import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Completeness of a score port

At any positive width the rank metric of active cuts is complete. The
fraction axiom means that every cut is the range of a scored column.
The rank distance has an ultralimit formula in terms of the two columns,
using the cost for their direct-sum input. Thus completeness follows
by countable incompleteness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score

open scoped Ac Topology
open Filter

private lemma complete_ul {I X : Type} {A : I → Type} [∀ i, Nonempty (A i)] [MetricSpace X]
    (U : UFrame I) [U.CI] (f : (∀ i, A i) → X) (hf : Function.Surjective f)
    (d : ∀ i, A i → A i → ℝ)
    (h : ∀ x y, Tendsto (fun i => d i (x i) (y i)) U.f (𝓝 (dist (f x) (f y)))) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨ε,-,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose N hN using fun i => Metric.cauchySeq_iff.mp hx (ε i) (hp i)
  choose a ha using fun i => hf (x i)
  obtain ⟨b,hb⟩ : ∃ b : ∀ i, A i, ∀ k, ∀ᶠ i in U.f, d i (a (N k) i) (b i) < ε k := by
    refine U.saturation_nat (P := fun i k z => d i (a (N k) i) z < ε k) fun n => ?_
    let m := (Finset.range n).sup N
    have he (k : Fin n) := (h (a (N k)) (a m)).eventually
        (gt_mem_nhds (by
          rw [ha,ha]
          exact hN k _ le_rfl m (Finset.le_sup (f := N) (Finset.mem_range.mpr k.isLt))))
    filter_upwards [eventually_all.mpr he] with i hi
    exact ⟨a m i,fun k hk => hi ⟨k,hk⟩⟩
  refine ⟨f b,Metric.tendsto_nhds.mpr fun e he => ?_⟩
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  have hb' := le_of_tendsto (h (a (N k)) b) ((hb k).mono fun _ hz => hz.le)
  rw [ha] at hb'
  filter_upwards [eventually_ge_atTop (N k)] with m hm
  exact (dist_triangle _ (x (N k)) _).trans_lt
    (by simpa using add_lt_add ((hN k _ hm _ le_rfl).trans hk) (hb'.trans_lt hk))

private lemma range {K C : Ac.{0}} [Abel C] (F : AF K C)
    {X : K} (f g : Mor (F X) (F X)) :
    (F.map bip.fst ≫ₐ f + F.map bip.snd ≫ₐ g).range = f.range ⊔ g.range := by
  apply le_antisymm
  · rw [Mor.range_le_iff]
    intro x
    rw [Mor.add_apply]
    exact Sb.add_mem _
      (Mor.range_le_iff.mp ((Mor.range_seq_le _ _).trans le_sup_left) x)
      (Mor.range_le_iff.mp ((Mor.range_seq_le _ _).trans le_sup_right) x)
  · have l := Mor.range_seq_le (F.map bip.inl) (F.map bip.fst ≫ₐ f + F.map bip.snd ≫ₐ g)
    have r := Mor.range_seq_le (F.map bip.inr) (F.map bip.fst ≫ₐ f + F.map bip.snd ≫ₐ g)
    rw [Mor.seq_add] at l r
    simp [← Mor.seq_assoc, ← AF.map_seq] at l r
    exact sup_le l r

variable [Wires.ExtensionKit.{0,0}] {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {σ : SpoolData K} {s : Stage σ S} {M : Motif σ S}

theorem port_complete (p : s.Score M) {d : ℝ} (hd : 0 < d) :
    (s.D.R.port hd).sys.Complete := by
  constructor
  intro X
  let P := s.D.R.port hd
  let play (Y : s.D.N) (a : s.Line M Y X) := s.D.W.coeff (p.play Y X a) d
  let cut (Y : s.D.N) (a : s.Line M Y X) := P.tag (play Y a).range
  have hcost (Y) (a : s.Line M Y X) :
      Tendsto (fun i => M.cost (a i) d / d) s.U.f (𝓝 (rk (cut Y a))) :=
    (p.crk Y X a d).div_const d
  let join (i) (f g : M.Word (s.atAngle i X) (s.atAngle i X)) :=
    M.add (M.seq (M.map ((s.atAngle i).map bip.fst)) f)
      (M.seq (M.map ((s.atAngle i).map bip.snd)) g)
  refine complete_ul s.U (cut X) ?_ (fun i f g =>
    2 * (M.cost (join i f g) d / d) - (M.cost f d / d + M.cost g d / d)) ?_
  · intro x
    obtain ⟨f,hf⟩ := s.D.W.column (t := d) (Y := X) x
    obtain ⟨a,b,ha,hb⟩ := p.fraction X X f
    refine ⟨b,?_⟩
    change (s.D.W.coeff (p.play X X b) d).range = _
    rw [← hb,Wires.coeff_seq]
    exact (((s.D.W.win d).map_isIso ha).epic.range_seq _).trans hf
  · intro a b
    let c : s.Line M (bip X X) X := fun i => join i (a i) (b i)
    have h : cut (bip X X) c = cut X a ⊔ cut X b := by
      change (s.D.W.coeff (p.play (bip X X) X c) d).range = (play X a).range ⊔ (play X b).range
      unfold c join
      rw [p.add, p.seq, p.seq, p.map, p.map, Wires.coeff_add, Wires.coeff_seq, Wires.coeff_seq,
        Wires.coeff_wire, Wires.coeff_wire]
      exact range ..
    have he : dist (cut X a) (cut X b) =
        2 * rk (cut (bip X X) c) - (rk (cut X a) + rk (cut X b)) := by
      change rdist (cut X a) (cut X b) = _
      rw [rdist_eq,h,← rk_sup_add_rk_inf, two_mul,add_sub_add_left_eq_sub]
    rw [he]
    exact ((hcost _ c).const_mul _).sub ((hcost X a).add (hcost X b))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score
