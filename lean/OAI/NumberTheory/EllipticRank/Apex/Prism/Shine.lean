module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Seek

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

lemma Chunk.Wet.divide {c : Chunk} {R : c.Slot → ℝ} {q d : ℝ}
    (w : c.Wet R q) (hd : 0 < d) :
    c.Wet (fun s => R s/d) q := by
  refine ⟨w.q_pos,w.q_le,fun s => div_pos (w.rate s) hd,fun h => ?_⟩
  rcases w.service h with ⟨l,m,e⟩ | ⟨x,y,xp,yp,xr,yr,n,le⟩
  · refine Or.inl ⟨l,m,fun i k => ?_⟩
    rw [← Finset.sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (e i k) hd.le
  · refine Or.inr ⟨_,_,div_pos xp hd,div_pos yp hd,by simp [xr],by simp [yr],n,?_⟩
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right le hd.le

lemma Grouping.coverZ_interior_scale (G : Grouping A) (z : G.Z)
    {p} (hp : p ∈ interior {r | G.CoverZ z r}) {c : ℝ} (hc : 0 < c) :
    c • p ∈ interior {r | G.CoverZ z r} := by
  rw [mem_interior_iff_mem_nhds] at *
  refine Filter.mem_of_superset
    ((((continuous_const (y := c⁻¹)).smul continuous_id').tendsto (c • p))
      (by rwa [inv_smul_smul₀ hc.ne'] :
        {r | G.CoverZ z r} ∈ nhds (c⁻¹ • c • p))) ?_
  rintro q ⟨i,e,h⟩
  change c⁻¹ • q ∈ _ at h
  exact ⟨i,e,by simpa [smul_inv_smul₀ hc.ne'] using Sector.smul hc.le h⟩

namespace Prism.Valid
open Laser

variable {P : Prism A} {r : ℝ} (g : P.Valid r)
include g

variable (a)

lemma good : (g.stencil a).Good where
  compact_slot s := compact_zone s.1.1 (g.bulb_good s)
  compact_out j := compact_zone j.1.1 (g.gz j).toGood
  kept_has := g.edge
  kept_sum := g.sum
  scores := g.scores
  high k := mul_pos (mul_pos (P.T.c_pos k.1) (show 0 < 1-2*P.T.q by cash [g.tint.tiny])) beat_pos
  wet k := (g.facet k.2).wet.divide (P.T.c_pos k.1)
  rate s := rate_zone (a := a) (X := P.bulb s) s.1.1 ((g.stencil a).slot s) (g.bulb_money s)

def beacon : Beacon A a :=
  ⟨P.T,P.G,P.fleet,g.stencil a,fun j => (P.screen j).tag⟩

lemma beacon_good : (g.beacon a).Good where
  tint := g.tint
  range := g.range
  groups := g.grouping
  bank := g.good a
  edge _ := rfl
  cover := g.cover
  low k := by
    change P.T.c k.1 * _ * _ ≤ _
    exact mul_le_mul_of_nonneg_right
      (by cash [g.tint.tiny,g.tint.left k.1,g.tint.right k.1]) beat_pos.le
  level j p hp := by
    change P.T.c j.1.1 * (1 - 2*P.T.q) * beat ≤ beat * (p : Space ι).fst
    erw [mul_comm _ beat, ← fst_u j.1.1 p]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by cash [(g.gz j).shell (u j.1.1 p) (interior_subset hp)])
      (P.T.c_pos _).le) beat_pos.le
  margin j p hp := by
    refine ⟨?_,g.z_ext j p hp⟩
    rw [← c_u j.1.1 p]
    exact P.G.coverZ_interior_scale _ ((g.gz j).cover
      (home _ (g.gz j).toGood hp)) (P.T.c_pos _)

lemma credit :
    (g.stencil a).credit =
      (beat * (1-2*P.T.q) * (1-20*P.T.q)) * (P.T.n * ∑ᶠ k, (P.F k).fuel) := by
  change (∑ k : P.fleet.I, P.h k *
    (P.F k.2).c.payoff (fun s => (P.F k.2).r s / P.T.c k.1) P.T.q) = _
  have e (k : P.fleet.I) :
      P.h k * (P.F k.2).c.payoff (fun s => (P.F k.2).r s / P.T.c k.1) P.T.q =
        (beat * (1-2*P.T.q) * (1-20*P.T.q)) * (P.F k.2).fuel := by
    simp only [h,Chunk.payoff,Facet.fuel,← Finset.sum_div]
    have := P.T.c_pos k.1
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype]
  change _ * (∑ᶠ k : P.T.Bin × P.K, (P.F k.2).fuel) = _
  let := Fintype.ofFinite P.K
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Tint.Bin]

lemma high : beat * r ≤ (g.stencil a).credit := by
  rw [g.credit]
  have t := g.tint.tiny
  have s : (1 - 1000*P.T.q) ≤
      (1-2*P.T.q) * (1-20*P.T.q) * (1-600*P.T.q) := by
    have h : 1-22*P.T.q ≤ (1-2*P.T.q)*(1-20*P.T.q) := by nlinarith
    exact le_trans (by nlinarith [g.tint.q_pos])
      (mul_le_mul_of_nonneg_right h (by cash))
  have nf : 0 ≤ ∑ᶠ k, (P.F k).fuel :=
    finsum_nonneg fun k => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ((g.facet k).wet.rate _).le
  rw [mul_assoc beat, mul_assoc beat]
  refine mul_le_mul_of_nonneg_left ?_ beat_pos.le
  apply le_of_mul_le_mul_right _ g.tint.h_pos
  refine g.payoff.trans ?_
  calc
    _ ≤ ((1-2*P.T.q) * (1-20*P.T.q)) * ((P.T.n*P.T.h) * ∑ᶠ k, (P.F k).fuel) := by
      rw [← mul_assoc _ (P.T.n*P.T.h)]
      gcongr ?_ * _
      refine (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ Real.log 2)).trans ?_
      rw [mul_assoc _ (1-600*P.T.q)]
      exact mul_le_mul_of_nonneg_left g.tint.count (by cash)
    _ = _ := by ring

end Prism.Valid

/-- Band expansion from `Light` to Beacon. -/
theorem Light.shine {r} (h : Light A r) (a : Chart S ι) :
    ∃ B : Beacon A a, B.Good ∧ beat * r ≤ B.J.credit := by
  obtain ⟨P,g⟩ := h
  exact ⟨g.beacon a,g.beacon_good a,g.high a⟩

end OAI.NumberTheory.EllipticRank.Apex
