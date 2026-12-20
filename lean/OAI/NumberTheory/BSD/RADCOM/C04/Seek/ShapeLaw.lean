module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Shape
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.SimLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Score

/-!
# Small simplex law and scan covariance

Offsets in (0,1); covariance computed in the age chart at an outer box spanning
the group.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {E : Curve} {g : ℕ} {s : Play E g}

namespace Ready
variable (h : s.Ready)
include h

lemma shape_prob (c : Cluster E g) (r : ℝ) :
    (s.shape c r).prob s.W = v s.n s.j 0 := by
  unfold Sim.prob
  rw [(h.shape c r).mass, ← sq, radius, ell_sq h.Wp.le h.dp.le]
  exact mul_div_cancel_left₀ _ (mul_pos h.Wp h.dp).ne'

private lemma shape_moment (c : Cluster E g) (r : ℝ) (d : ℕ) (pos : 0 < d) :
    (s.shape c r).prob s.W * Cube.moment d Finset.univ (s.shape c r).coeff 0 =
      d.factorial * (∏ i, v s.n s.j i) / (g+1+d).factorial := by
  rw [h.shape_prob, Cube.moment_exact pos]
  · simp only [Sim.coeff, Finset.card_univ, Axis, Fintype.card_fin, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Play.shape, one_mul, Finset.prod_inv_distrib,
      div_inv_eq_mul]
    ring
  · intro i _
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact (one_le_inv₀ (h.vp i.succ)).mpr (h.v_le_one i.succ)

private lemma shape_second (c : Cluster E g) (r : ℝ) :
    (s.shape c r).prob s.W * Cube.moment 2 Finset.univ (s.shape c r).coeff 0 =
      s.σ ^ 2 := by
  rw [h.shape_moment _ _ 2 (by decide), σ, sd_sq h.pos, mass,
    show Nat.factorial 2 = 2 from rfl, Nat.factorial_succ (g+2)]
  push_cast
  rw [← div_div]
  ring

variable {c : Cluster E g}

lemma small_len (hc : s.Legal c) (r : ℝ) :
    len (s.small c r) = s.m := by
  rw [small, h.sim_len (h.valid hc r), h.shape_moment _ _ 1 Nat.one_pos,
    Nat.factorial_one, Nat.cast_one, one_mul]
  rfl

lemma small_size (hc : s.Legal c) (r : ℝ) :
    size (s.small c r) = s.σ :=
  (sq_eq_sq₀ (size_nonneg _) h.σp.le).mp
    ((h.sim_size_sq (h.valid hc r)).trans (h.shape_second c r))

private lemma coords (hc : s.Legal c) :
    ∃ D : EventChart s.A.L (Age.law (s.span c.x) (fun _ : Fin g => s.R)),
      D.lo = ⊥ ∧ D.scale = (s.W * s.deg)⁻¹ ∧
        ∀ r ∈ Set.Icc (0:ℝ) 1, D.Score ((s.shape c r).score s.R) (s.small c r) := by
  obtain ⟨U,hu⟩ := h.charts
  obtain ⟨D,hd⟩ := hu.chart _ (h.span_mass c.x) (h.span_pos c.x) s.color h.depth_le _ _ hc hc
  exact ⟨D,hd.lo,hd.scale,fun r hr =>
    hd.score _ (h.valid hc r) rfl (h.le_span c hr) (fun _ _ => rfl)⟩

lemma flat (hc : s.Legal c) :
    ∃ A : Set (F s.A.L), ConeFlat A ∧
      ∀ r ∈ Set.Icc (0:ℝ) 1, canonical (s.small c r) ∈ A := by
  obtain ⟨D,lo,_,sc⟩ := h.coords hc
  refine ⟨_, EventChart.scores_flat (X := F s.A.L) lo, ?_⟩
  intro r hr
  have a := sc r hr
  refine ⟨_, lo, a.ae_nonneg, a.bounded, ?_, fun ht => ?_⟩
  · rw [← canonical_zero (X := s.A.X)]
    exact canonical_le_canonical.mpr a.nonneg
  · rw [cut_canonical]
    exact a.has_cut ht

open MeasureTheory

omit h in
private lemma score_inter (R : ℝ) (a b : Sim E g) (ht : a.box.h = b.box.h) (co : a.c = b.c)
    (I : Band) (meet : I.oc = a.box.oc ∩ b.box.oc) (r) :
    a.score R r * b.score R r =
      ({ a with box := a.box.withBand I } : Sim E g).score R r ^ 2 := by
  have eq : Age.rectangle (a.box.withBand I) (fun _ : Fin g => R) =
      Age.rectangle a.box (fun _ => R) ∩ Age.rectangle b.box (fun _ => R) := by
    ext
    simp only [Set.mem_inter_iff, Age.mem_rectangle, Box.band_withBand, meet,
      Box.h_withBand, ht]
    tauto
  simp only [Sim.score, Box.h_withBand, eq, ht, co, Set.indicator, Set.mem_inter_iff]
  split_ifs <;> simp_all [sq]

private lemma overlap (c : Cluster E g) {r t : ℝ} (hr : 0 < r) (ht : t ≤ 1) (rt : r ≤ t) :
    ∃ I : Band, I ≤ (s.shape c r).box.band ∧
      I.ell = (s.shape c r).box.ell * (1 - |r-t|) ∧
      I.oc = (s.shape c r).box.oc ∩ (s.shape c t).box.oc := by
  have l : (s.shape c r).box.lo ≤ (s.shape c t).box.lo := by
    rw [(h.shape c r).lo, (h.shape c t).lo]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right rt h.radp.le)
  have u : (s.shape c r).box.hi ≤ (s.shape c t).box.hi := by
    rw [(h.shape c r).hi, (h.shape c t).hi]
    rw [(h.shape c r).lo, (h.shape c t).lo] at l
    exact add_le_add l le_rfl
  have e : (s.shape c r).box.hi - (s.shape c t).box.lo =
      (s.shape c r).box.ell * (1 - |r-t|) := by
    rw [(h.shape c r).hi, (h.shape c t).lo, (h.shape c r).ell,
      abs_of_nonpos (sub_nonpos.mpr rt)]
    ring
  refine ⟨⟨_,_, ?_, (sub_le_sub le_rfl l).trans (s.shape c r).box.small⟩, ⟨l,le_rfl⟩, e, ?_⟩
  · rw [← sub_pos, e, abs_of_nonpos (sub_nonpos.mpr rt)]
    exact mul_pos (Band.ell_pos _) (by linarith)
  · simp only [Band.oc, Set.Ioc_inter_Ioc, max_eq_right l, min_eq_left u]

lemma small_pair (hc : s.Legal c) {r t : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    pair (s.small c r) (s.small c t) = s.σ ^ 2 * (1 - |r - t|) := by
  wlog rt : r ≤ t generalizing r t
  · rw [pair_comm, abs_sub_comm]
    exact this ht hr (le_of_not_ge rt)
  obtain ⟨D,_,scale,sc⟩ := h.coords hc
  have hr' := Set.Ioc_subset_Icc_self hr
  rw [(sc r hr').pair_eq (sc t (Set.Ioc_subset_Icc_self ht)), scale]
  obtain ⟨I, le, wid, inter⟩ := h.overlap c hr.1 ht.2 rt
  let a := s.shape c r
  let f := { a with box := a.box.withBand I }
  have prod : ∀ u, a.score s.R u * (s.shape c t).score s.R u = f.score s.R u ^ 2 :=
    score_inter s.R a (s.shape c t) ((h.shape c r).height.trans (h.shape c t).height.symm)
      rfl I inter
  have sub : f.box ≤ s.span c.x := (a.box.withBand_le le).trans (h.le_span c hr')
  rw [show s.shape c r = a from rfl]
  simp_rw [prod]
  rw [f.integral_square h.Rp _ sub, ← h.shape_second c r, Sim.prob]
  change _ * (f.box.mass * Cube.moment 2 _ a.coeff 0) =
    a.box.mass / (s.W * s.deg) * Cube.moment 2 _ a.coeff 0 * _
  have ratio : f.box.mass = a.box.mass * (1 - |r-t|) := by
    simp [Box.mass, f, a, wid, mul_assoc]
  rw [ratio]
  ring

lemma height (hc : s.Legal c) {P r : ℝ} (hp : 1 ≤ P)
    (hc' : s.principal c ≤ P * (1 + slack s.n / 8))
    (hr : r ≤ 1) :
    s.A.h (s.small c r) ≤ ↑(s.m * (Real.exp c.x * P) * (1 + slack s.n) : ℝ) := by
  refine (h.prices.sim_height _ (h.valid hc r)).trans (WithTop.coe_le_coe.mpr ?_)
  rw [← small, h.small_len hc r, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.rate c hp hc' hr) h.mp.le

variable {a : s.A.X} (ha : s.IsSmall a)
include ha

lemma mass_eq : len a = s.m := by
  obtain ⟨_,hc,_,rfl⟩ := ha
  exact h.small_len hc _

lemma norm_eq : size a = s.σ := by
  obtain ⟨_,hc,_,rfl⟩ := ha
  exact h.small_size hc _

lemma nonneg : 0 ≤ a := by
  obtain ⟨_,hc,_,rfl⟩ := ha
  rw [← anchor_zero]
  exact (h.small_cap hc _).1

lemma pred_lower {f : s.A.X} {x : ℝ} (hx : anchor x ≤ f) :
    x ≤ s.pred f a := by
  apply (le_div_iff₀ h.mp).mpr
  rw [← h.mass_eq ha, ← pair_anchor_left]
  exact pair_mono_left hx (h.nonneg ha)

lemma pred_upper {f : s.A.X} {x : ℝ} (hx : f ≤ anchor x) :
    s.pred f a ≤ x := by
  apply (div_le_iff₀ h.mp).mpr
  rw [← h.mass_eq ha, ← pair_anchor_left]
  exact pair_mono_left hx (h.nonneg ha)

end Ready
end OAI.NumberTheory.BSD.RADCOM.Find.Play
