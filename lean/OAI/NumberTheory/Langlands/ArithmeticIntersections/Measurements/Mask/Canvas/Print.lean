module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas

/-!
# Printing

With side prices met, V at padded profile iff Z at padded profile.
Also, for Z the projection of an input with record-price floor,
comparison with the truncated profile of that input.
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

omit [Fintype J] in
lemma Tint.extend (ht : m.Tint r a B w) (h : m.Ready hr a B w) (hs : w ≤ v) :
    m.Tint r a B v := fun _ _ _ => (ht ..).extend (h.u ..) hs

lemma Paint.extend (hp : m.Paint r a B w) (h : m.Ready hr a B w) (hs : w ≤ v) :
    m.Paint r a B v :=
  ⟨hp.1.extend h hs,fun _ => (hp.2 _).extend (h.cv _) hs⟩

omit [Fintype J] in
lemma Print.extend (hp : m.Print r a w) (h : m.Ready hr a B w) (hs : w ≤ v) :
    m.Print r a v := fun _ => (hp _).extend (h.z _) hs

lemma Tint.print_iff (ht : m.Tint r a 0 w) (h : m.Ready hr a 0 w) :
    m.Print r a w ↔ ∀ i, w.High a (m.V i) (r.peak i) := by
  refine forall_congr' fun i => ?_
  have hu (s j) : w.High a (m.U i s j) (r.peak i) := by
    apply high_of_layers (h.side i s j)
    refine (ht i s j).layers.le fun q hq => ?_
    simpa using hr.peak_F i j ((hr.mem_wing s).mp hq)
  have hu : ∀ᵐ q ∂volume, Layer a (∑ s, ∑ j, w.el (m.U i s j)) q (r.peak i q) := by
    filter_upwards [eventually_all.mpr fun s => eventually_all.mpr (hu s)] with q hu
    exact layer_sum fun _ _ => layer_sum fun _ _ => hu _ _
  unfold High
  rw [h.eq_v]
  constructor
  · intro hz
    filter_upwards [hz,hu] with q hz hu
    exact hz.sub hu
  · intro hv
    filter_upwards [hv,hu] with q hv hu
    simpa using hv.add hu

lemma Paint.print (hp : m.Paint r a 0 w) (h : m.Ready hr a 0 w) : m.Print r a w :=
  (hp.1.print_iff h).mpr fun i => (hp.2 i).le fun q => by simpa using r.peak_le i q

lemma print_iff_trunc [Finite W] [Nonempty J]
    {x : I → D.model.A w 0}
    (hz : ∀ i, w.el (m.Z i) = (D.model.cuts w 0 a).proj hr.body (x i))
    (hg : ∀ i, ∀ᵐ q ∂volume, Layer a (x i) q (r.g q)) :
    m.Print r a w ↔ ∀ i, ∀ᵐ q ∂volume, Layer a (x i) q (r.trunc i q) := by
  refine forall_congr' fun i => ?_
  unfold High
  rw [hz]
  constructor
  · intro h
    filter_upwards [h,hg i,hr.peak_trunc i] with q h hg hq
    by_cases hb : q ∈ hr.body
    · exact ((layer_proj_iff hb).mp h).mono (hq hb).1
    · rw [r.trunc_eq_zero _ (fun h => hb (hr.mem_body.mpr (h.trans hr.near_lt)))
        (fun s h => hb (hr.mem_body.mpr (hr.near_far h).2))]
      exact hg.mono (hr.g_nonneg q)
  · intro h
    filter_upwards [h,hg i,hr.peak_trunc i,layer_off ((D.model.cuts w 0 a).on_proj hr.body (x i))]
      with q h hg hq ho
    by_cases hb : q ∈ hr.body
    · exact ((h.max hg).mono (hq hb).2).proj
    · exact ho hb _

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
