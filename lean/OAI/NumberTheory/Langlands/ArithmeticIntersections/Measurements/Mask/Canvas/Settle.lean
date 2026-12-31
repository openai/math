module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Valid.Jump
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Savings

/-!
# Settling the side arrears

One-at-a-time upgrades in presence of the masking relation, with
the telescoping potential of `Config.Arrears`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L I J W : Type}

namespace Canvas

variable [Engine] [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {w v : World D} {a : Apt N} {B : ℝ}
variable {r : Config I J W} {hr : r.Valid}
variable [Fintype J] {m : Canvas p L I J}

variable {i : I} {s : Bool}

omit [Fintype J] in
private lemma single {ι : Type} [Fintype ι] {q : Plane} {b : ℝ}
    {f : ι → D.model.A w 0} (hs : Layer a (∑ i, f i) q b)
    (i) (h : ∀ j, j ≠ i → Layer a (f j) q b) : Layer a (f i) q b := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)] at hs
  simpa using hs.sub (layer_sum (s := Finset.univ.erase i)
    (fun j hj => h j (Finset.mem_erase.mp hj).1))

open Classical in
private lemma rebate (h : m.Ready hr a B w) (hp : m.Paint r a B w) (T : Finset J) (j : J)
    (hs : ∀ k, k ≠ j → k ∉ T → w.High a (m.U i s k) (fun _ => 0)) :
    Layers a (w.el (m.U i s j)) (r.band s)
      (fun q => max (r.due B i s j q) (r.worst B i s T q)) := by
  have rest : ∀ᵐ q ∂volume, q ∈ r.band s → ∀ u, u ≠ s → ∀ k b,
      Layer a (w.el (m.U i u k)) q b := by
    filter_upwards [eventually_all.mpr fun u =>
      eventually_all.mpr fun k => layer_off (h.side i u k)]
      with q h hq u hu k
    exact h u k (fun hk => hu (hr.sign_unique ((hr.mem_wing _).mp hk) hq))
  filter_upwards [hp.2 i,eventually_all.mpr (hp.1 i s),rest,
    eventually_all.mpr fun k => eventually_all.mpr fun hk => eventually_all.mpr (hs k hk)]
    with q hv hu rest hs hq
  refine ((hu j).mono (min_le_right ..)).max ?_
  obtain ⟨hn,hh,hd⟩ := r.worst_spec B i s T q
  have hsum := ((layer_of_grade (h.gz i)).mono hn).sub (hv.mono hh)
  rw [h.eq_v,sub_sub_cancel] at hsum
  refine single (single hsum s (fun u h => layer_sum fun k _ => rest hq _ h k _))
    j fun k hk => ?_
  by_cases ht : k ∈ T
  · exact (hu k).mono (hd k ht)
  · exact (hs k hk ht).mono hn

variable [Fintype W]

private lemma pay (h : m.Ready hr a B w) (hp : m.Paint r a B w) (T : Finset J)
    (hs : ∀ k, k ∉ T → w.High a (m.U i s k) (fun _ => 0)) :
    w.Bid (r.balance B i s T)
      (fun v _ => ∀ j, v.High a (m.U i s j) (fun _ => 0)) := by
  classical
  induction T using Finset.induction generalizing w with
  | empty =>
    simp only [Config.balance, Config.debt_empty, integral_zero]
    exact Bid.pure (fun _ => hs _ (by simp))
  | insert j T hj ih =>
    rw [hr.balance_insert _ _ _ hj]
    have hl := rebate (i := i) (s := s) h hp T j (fun _ hk ht => hs _ (by simp [hk,ht]))
    refine (hr.jumping_on (hr.tConst 0) ((hr.tDue ..).max (hr.tWorst ..))
      (h.u ..) (h.side ..) hl).bid.bind fun v hv hu => ?_
    refine ih (h.extend hv) (hp.extend h hv) fun k hk => ?_
    by_cases he : k = j
    · exact he.symm ▸ hu
    · exact (hs k (by simp [he,hk])).extend (h.u ..) hv

lemma settle [Fintype I] (h : m.Ready hr a B w) (hp : m.Paint r a B w) :
    w.Bid (r.budget B)
      (fun v _ => ∀ i s j, v.High a (m.U i s j) (fun _ => 0)) := by
  refine Ladder.bid (ladder_sum fun i => ladder_sum fun s => ?_)
  constructor
  · exact fun hv hu k j => (k j).extend ((h.extend hv).u ..) hu
  · exact fun hv => pay (h.extend hv) (hp.extend h hv) _ (by simp)

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
