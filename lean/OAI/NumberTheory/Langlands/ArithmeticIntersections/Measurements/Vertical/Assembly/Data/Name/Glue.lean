module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Cuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaCells

/-!
# Gluing readings
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] [Nontrivial N] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

def Bid (a : Apt N) (X : d.Name w t) (f : Price) (r : ℝ) : Prop :=
  ∀ (u) (h : w ≤ u), ∀ ε : ℝ, r < ε →
    ∃ v, ∃ k : d.Cost u v ε, Sec a (map (h.trans k.le) X) f

variable {a : Apt N} {c e : Cell Plane} {f : Price} {b ε r s : ℝ}

omit [Nontrivial N] in
lemma Sec.bid (h : Sec a X f) (hr : 0 ≤ r) : Bid a X f r :=
  fun _ k _ he => ⟨_, cost_mono cost_refl (hr.trans he.le), h.extend k⟩

lemma Bid.add (h : Bid a X f r) (k : Bid a Y f s) : Bid a (X+Y) f (r+s) := by
  intro u g ε he
  obtain ⟨δ,hr,hs⟩ := exists_between (show r < ε-s by linarith)
  obtain ⟨v,i,hv⟩ := h u g δ hr
  obtain ⟨z,j,hz⟩ := k v (g.trans i.le) (ε-δ) (by linarith)
  refine ⟨z,cost_mono (cost_trans i j) (by linarith), ?_⟩
  have sec := hv.extend j.le
  rw [map_trans] at sec
  rw [map_add]
  exact sec.add hz

lemma Bid.reflect (h : Bid a X f 0) (hx : Bound X) : Sec a X f := by
  obtain ⟨u,k,x,xr⟩ := hx
  refine xr.sec k (read_reflect xr.1.live (fun ε he => ?_))
  obtain ⟨v,i,s⟩ := h u k.le ε he
  exact ⟨v,i, ((xr.extend i.le).image (k.le.trans i.le) le_rfl).of_sec s⟩

omit [Nontrivial N] in
lemma Bound.start (hx : Bound X) (a f) (he : 0 < ε) :
    ∃ u, ∃ k : d.Cost w u ε, ∃ b, 0 ≤ b ∧ Sec a (map k.le X) (lower f b) := by
  obtain ⟨u,k,x,xr⟩ := hx
  obtain ⟨v,i,b,hb,h⟩ := xr.2.start a f he
  exact ⟨v,k.free_trans i,b,hb, ((xr.extend i.le).image _ le_rfl).sec cost_refl h⟩

lemma price_lt (hc : ¬c.IsCentral) {r ε : ℝ}
    (h : max r 0 * (Λ Plane).real c < ε) :
    ENNReal.ofReal r * Λ Plane c < ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_toReal (Cell.Λ_lt_top hc).ne,
    ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  have nr : 0 ≤ max r 0 := le_max_right _ _
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_nonneg nr measureReal_nonneg).trans_lt h)).mpr
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg).trans_lt h)

lemma Supp.bid (hx : Supp a c X) (hc : ¬c.IsCentral) (hb : 0 ≤ b)
    (g : Sec a X (lower f b)) : Bid a X f (b * (Λ Plane).real c) := by
  intro u h ε he
  have pr := price_lt hc ((max_eq_left hb).symm ▸ he)
  obtain ⟨v,k,x,xr,g'⟩ := g.extend h
  have fence := (hx.extend h).fence.mono (fun _ => xr.of_beam)
  obtain ⟨z,i,hz⟩ := g'.increment_const xr.1.live fence (f := f)
    (fun h => (hc h).elim) (by simp) pr
  exact ⟨z,k.free_trans i, ((xr.preimage.extend i.le).image _ le_rfl).sec cost_refl hz⟩

lemma finite_bid (hc : ¬c.IsCentral) (hb : 0 ≤ b)
    (g : Sec a X (lower f b)) (s : Finset (Cell Plane))
    (hs : ∀ j ∈ s, Sec a (project a j X) f)
    (K : Set Plane) (cov : ∀ z ∈ K, ∃ j ∈ s, z ∈ j) :
    Bid a (project a c X) f (b * ((Λ Plane).restrict Kᶜ).real c) := by
  let μ := (Λ Plane).restrict Kᶜ
  have ac : μ ≪ volume := Measure.absolutelyContinuous_restrict.trans Λ_ac
  have fin (e : Cell Plane) (h : e ≤ c) : μ e ≠ ∞ :=
    ((Measure.restrict_le_self (μ := Λ Plane) (s := Kᶜ) e).trans_lt
      ((measure_mono h).trans_lt (Cell.Λ_lt_top hc))).ne
  refine Cell.induction_decide s (P := fun e => Bid a (project a e X) f (b * μ.real e)) ?_ ?_
  · intro e le dec
    by_cases good : ∃ j ∈ s, e ≤ j
    · obtain ⟨j,hj,le'⟩ := good
      rw [← project_of_le a le']
      exact ((hs j hj).project_sec e).bid (mul_nonneg hb measureReal_nonneg)
    have sub : (e : Set Plane) ⊆ Kᶜ := by
      intro z hz hk
      obtain ⟨j,hj,hz'⟩ := cov z hk
      have dis := (dec j hj).resolve_left (fun h => good ⟨j,hj,h⟩)
      have : z ∈ e ⊓ j := Cell.mem_inf.mpr ⟨hz,hz'⟩
      rw [dis.eq_bot] at this
      exact Cell.not_mem_bot z this
    have eq : μ.real e = (Λ Plane).real e := by
      simp [measureReal_def, μ, Measure.restrict_apply e.measurableSet,
        Set.inter_eq_self_of_subset_left sub]
    rw [eq]
    exact (g.bound.pr a e).bid (fun h => hc (le h)) hb (g.project_sec e)
  · intro e le v r cut h k
    have eq : μ e = μ (e.cut v r cut) + μ (e.cut (-v) (-r) cut.neg) := by
      simpa using (Cell.subdivision_cut cut).measure_eq_sum ac
    have l := fin _ ((Cell.cut_le cut).trans le)
    have r' := fin _ ((Cell.cut_le cut.neg).trans le)
    rw [← project_cut a cut, measureReal_def, eq, ENNReal.toReal_add l r', mul_add]
    exact h.add k

lemma tiny_cover (P : Cell Plane → Prop) (hc : ¬c.IsCentral)
    (ae : ∀ᵐ z : Plane ∂volume, z ∈ c → ∃ j : Cell Plane, z ∈ j ∧ P j)
    (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ s : Finset (Cell Plane), (∀ j ∈ s, P j) ∧
      ∃ K : Set Plane, (∀ z ∈ K, ∃ j ∈ s, z ∈ j) ∧
      b * ((Λ Plane).restrict Kᶜ).real c < ε := by
  classical
  let F := fun j : {j // P j} => (j.val : Set Plane)
  let U := ⋃ j, F j
  have hU : IsOpen U := isOpen_iUnion (fun j => j.val.isOpen)
  let μ := (Λ Plane).restrict c
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using Cell.Λ_lt_top hc⟩
  have full : ∀ᵐ z ∂μ, z ∈ U := by
    refine (ae_restrict_iff' c.measurableSet).mpr ?_
    rw [ae_Λ]
    filter_upwards [ae] with z hz
    intro hzc
    obtain ⟨j,hzj,hj⟩ := hz hzc
    exact Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hzj⟩
  have pos : 0 < b+1 := by positivity
  obtain ⟨K,hK,cp,lt⟩ := hU.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr (div_pos he pos)).ne'
  obtain ⟨s,cv⟩ := cp.elim_finite_subcover F (fun j => j.val.isOpen) hK
  refine ⟨s.image Subtype.val, Finset.forall_mem_image.mpr (fun j _ => j.property),
    K, fun z hz => ?_, ?_⟩
  · obtain ⟨j,hj,hzj⟩ := Set.mem_iUnion₂.mp (cv hz)
    exact ⟨_,Finset.mem_image_of_mem _ hj,hzj⟩
  · have eq : μ (U \ K) = μ Kᶜ := by
      apply measure_congr
      filter_upwards [full] with z hz
      exact propext (and_iff_right hz)
    rw [eq, ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _), lt_div_iff₀' pos] at lt
    have eq' : ((Λ Plane).restrict Kᶜ) c = μ Kᶜ := by
      rw [Measure.restrict_apply c.measurableSet, Set.inter_comm]
      exact (Measure.restrict_apply' c.measurableSet).symm
    rw [measureReal_def, eq']
    exact (mul_le_mul_of_nonneg_right (by linarith : b ≤ b+1) ENNReal.toReal_nonneg).trans_lt lt

lemma Bound.glue (hx : Bound X) (hc : ¬c.IsCentral)
    (ae : ∀ᵐ z : Plane ∂volume, z ∈ c →
      ∃ j : Cell Plane, z ∈ j ∧ Sec a (project a j X) f) :
    Sec a (project a c X) f := by
  refine Bid.reflect ?_ (hx.pr a c).bound
  intro u h ε he
  obtain ⟨v,k,b,hb,g⟩ := (hx.extend h).start a f (half_pos he)
  rw [map_trans] at g
  obtain ⟨s,hs,K,hK,lt⟩ := tiny_cover _ hc ae hb (half_pos he)
  have bid := finite_bid hc hb g s (fun j hj => by
    rw [← map_project]
    exact (hs j hj).extend _) K hK
  obtain ⟨z,i,sec⟩ := bid v le_rfl _ lt
  rw [← map_project, map_trans] at sec
  exact ⟨z,cost_mono (cost_trans k i) (by linarith), sec⟩

lemma Bound.glue_top (hx : Bound X)
    (cov : ∀ z : Plane, ∃ j : Cell Plane, z ∈ j ∧ Sec a (project a j X) f) :
    Sec a X f := by
  obtain ⟨e,he,g⟩ := cov 0
  rw [← project_top a X]
  refine Cell.induction_from (P := fun c => Sec a (project a c X) f) le_top g ?_
  intro c _ v r cut le sec
  have nc : ¬(c.cut (-v) (-r) cut.neg).IsCentral := by
    intro hz
    have h := Cell.mem_inf.mpr ⟨le he,hz⟩
    rw [(Cell.disjoint_cut cut).eq_bot] at h
    exact Cell.not_mem_bot _ h
  rw [← project_cut a cut]
  exact sec.add (hx.glue nc (Eventually.of_forall fun z _ => cov z))

lemma glue (hc : ¬c.IsCentral)
    (ae : ∀ᵐ z : Plane ∂volume, z ∈ c →
      ∃ j : Cell Plane, z ∈ j ∧ Grade (project a j X) r) :
    Grade (project a c X) r := by
  refine ((limits_trunc X).pr _ _).grade (Eventually.of_forall fun n => ?_)
  have hx := trunc_bound X n
  refine (hx.glue (a := a) (f := vert t r) hc ?_).grade
  filter_upwards [ae] with z hz
  intro h
  obtain ⟨j,hj,g⟩ := hz h
  refine ⟨j,hj,(hx.pr a j).bound.vertical a ?_⟩
  rw [project_trunc]
  exact trunc_grade n g

lemma upgrade (hc : ¬c.IsCentral)
    (hon : (cuts a).On c X) (g : Grade X b)
    (r) (he : max (r-b) 0 * (Λ Plane).real c < ε) :
    Close ε r X := by
  obtain ⟨δ,lo,hi⟩ := exists_between he
  obtain ⟨n,hn⟩ := (limits_trunc X _ (sub_pos.mpr hi) r).exists
  have supp := (trunc_bound X n).on_iff.mp (on_trunc.mp hon n)
  have h := close_fence supp.fence hc (trunc_grade n g) (price_lt hc lo)
  simpa using h.sub hn

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
