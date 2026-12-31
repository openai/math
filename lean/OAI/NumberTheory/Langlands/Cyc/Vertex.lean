module

public import OAI.NumberTheory.Langlands.Cyc.Sample
public import OAI.NumberTheory.Langlands.BLine.Gauss
public import Mathlib.Topology.Algebra.Group.Units
import OAI.NumberTheory.Langlands.Cyc.Potential
import OAI.NumberTheory.Langlands.Cyc.Action
import OAI.NumberTheory.Langlands.Cyc.Branches
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BLine.Radius
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Diagonal calibration by terminal vertices

Contact q with orbit of a, q>v(a), is a closed disk of positive radius r and
its rotations. We allow arbitrary q and sample the vertex from inside,
contact ≥ q; calibration works also for the manuscript convention of
exact-contact approaches, since it is a comparison on the vertex value.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open BLine hiding Disk
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {a z : K p} {q : ℝ}

/-- Contact disk radius, characterizing contact up to unit rotations. -/
public structure Vertex (a : K p) (q : ℝ) where
  good : Good a
  deep : v a < q
  r : ℝ
  pos : 0 < r
  small : r < ‖a‖
  contact_iff (z : K p) : Disk z →
    (Contact q z a ↔ ∃ u : ℤ_[p]ˣ, dist (pow u z) a ≤ r)

private theorem pole_pow (ha : Disk a) (j : Fin (p-1)) (i : ℕ) :
    ∃ u : ℤ_[p]ˣ, pole a j i = pow u a := by
  let k := p * i + (j.val + 1)
  have hp := (Fact.out : p.Prime)
  have h : IsUnit (k : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
    intro hk
    have hd := (Nat.dvd_add_right (Nat.dvd_mul_right p i)).mp hk
    have := Nat.le_of_dvd (by omega) hd
    omega
  exact ⟨h.unit, (action_nat _ ha).symm⟩

private theorem nearest (z : K p) (ha : Disk a) :
    ∃ u : ℤ_[p]ˣ, ∀ j i, dist (pow u z) a ≤ dist (pow u z) (pole a j i) := by
  have hc : Continuous (fun u : ℤ_[p]ˣ => dist (pow u z) a) :=
    ((continuous_pow_pair p).comp (continuous_id.prodMk continuous_const)).dist continuous_const
  obtain ⟨u, -, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨u, fun j i => ?_⟩
  obtain ⟨w, he⟩ := pole_pow ha j i
  rw [he, ← dist_pow_eq w⁻¹ (pow u z) (pow w a), pow_inv_pow, ← pow_mul_apply]
  exact h (Set.mem_univ _)

public theorem vertex (ha : Good a) (hq : v a < q) :
    Nonempty (Vertex a q) := by
  obtain ⟨N, hN⟩ := exists_multiple q ha.vpos
  let P (i : Fin (p-1) × Fin (p^N)) := pole a i.1 i.2
  have hp : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  have P0 : P (0,0) = a := by simp [P, pole]
  let c := Real.exp (-q) ^ (p^N)
  have C {y : K p} (hy : Disk y) :
      Contact q y a ↔ ∏ i, dist y (P i) ≤ c := by
    rw [contact_iff_prod ha hy N hN, Fintype.prod_prod_type]
  let F (r : ℝ) := ∏ i, max r (dist a (P i))
  have Ft : Continuous F := by unfold F; fun_prop

  have F0 : F 0 < c := by
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ (0, 0)) (by simp [P0])]
    exact pow_pos (Real.exp_pos _) _
  have F1 : c < F ‖a‖ := by
    have hn : ¬Contact q 0 a := fun h => hq.not_ge (h.symm.le_v_center ha)
    apply (lt_of_not_ge (mt ((C (by simp [Disk] : Disk (0 : K p))).mpr) hn)).trans_le
    apply Finset.prod_le_prod₀ (fun _ _ => dist_nonneg)
    exact fun i _ => (dist_triangle_max 0 a _).trans_eq (by rw [dist_zero_left])
  obtain ⟨r, ⟨h0,h1⟩, he⟩ := intermediate_value_Ioo ha.norm_pos.le
    Ft.continuousOn (Set.mem_Ioo.mpr ⟨F0,F1⟩)
  refine ⟨ha, hq, r, h0, h1, fun y hy => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := nearest y ha.disk
    refine ⟨u, ?_⟩
    by_contra! hn
    apply not_lt_of_ge (((C (hy.pow _)).mp ((contact_pow hy u q).trans h)).trans_eq he.symm)
    refine Finset.prod_lt_prod₀ (fun _ _ => h0.trans_le (le_max_left ..)) ?_ ?_
    · intro i _
      have hi : dist (pow u y) a ≤ dist (pow u y) (P i) := hu _ _
      refine max_le (hn.le.trans hi) ((dist_triangle_max a (pow u y) _).trans ?_)
      rw [dist_comm a, max_eq_right hi]
    · refine ⟨(0,0), Finset.mem_univ _, ?_⟩
      rwa [P0, dist_self, max_eq_left h0.le]

  · rintro ⟨u, hu⟩
    apply (contact_pow hy u _).symm.trans
    apply (C (hy.pow _)).mpr
    rw [← he]
    exact Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) (fun i _ =>
      (dist_triangle_max (pow u y) a _).trans (max_le_max hu le_rfl))

public lemma mem_of_lt (ha : Good a) {x : BLine (K p)}
    (h : x a < ‖a‖) : x ∈ punct p := by
  have hx : x 0 = ‖a‖ := (eval_of_lt_dist (h.trans_eq (dist_zero_right _).symm)).trans
    (dist_zero_right _)
  exact ⟨ha.norm_pos.trans_eq hx.symm, hx.trans_lt ha.disk⟩

public section
namespace Vertex

variable (V : Vertex a q)

@[expose] def point : BLine (K p) := gauss a V.r

lemma mem : V.point ∈ punct p :=
  mem_of_lt V.good ((gauss_self _ V.pos.le).trans_lt V.small)

variable {f : K p → ℝ}

lemma peak_disk (hf : WPSHOn (punct p) f) (hz : dist z a ≤ V.r) :
    f z ≤ extend f V.point := by
  by_contra! hn
  have h : ∀ᶠ s in 𝓝 V.r, extend f (gauss a s) < f z ∧ s < ‖a‖ :=
    ((continuous_gauss a).continuousAt.eventually ((hf _ V.mem).upper _ hn)).and
      (eventually_lt_nhds V.small)
  obtain ⟨s, hs, hs'⟩ := exists_Ico_subset_of_mem_nhds h (exists_gt _)
  obtain ⟨d, he, hd, hd'⟩ := BLine.Disk.exists_between a V.pos.le hs
  obtain ⟨hu,hl⟩ := hs' ⟨hd.le,hd'⟩
  rw [← he] at hu
  have hin : pt z ∈ d.closed := by
    change dist z d.c ≤ _
    rw [he]; exact hz.trans hd.le

  have hf' : WPSHOn d.closed f := fun x hx =>
    hf x (mem_of_lt V.good (lt_of_le_of_lt (by rw [← he]; exact hx) hl))
  exact hu.not_ge (((hf' _ hin).extend_pt).symm.trans_le (hf'.disk_le hin))

lemma fog_contact :
    ∀ᶠ z in fog a V.r, Good z ∧ Contact q z a := by
  filter_upwards [(fog_dist a V.pos).eventually eventually_mem_nhdsWithin] with z hz
  have hz : dist z a < V.r := hz
  have h := pt_mem_punct.mp (mem_of_lt V.good (hz.trans V.small))
  exact ⟨h, (V.contact_iff _ h.disk).mpr ⟨1, by simpa using hz.le⟩⟩

lemma fog_tendsto (hf : WPSHOn (punct p) f)
    (hc : ∀ z, Good z → ContinuousAt f z) :
    Tendsto f (fog a V.r) (𝓝 (extend f V.point)) := by
  apply (hf _ V.mem).tendsto_fog
  filter_upwards [(tendsto_pt_cn V.point).eventually
    ((isOpen_punct p).mem_nhds V.mem)] with z hz using hc _ (pt_mem_punct.mp hz)

lemma peak_contact (hf : WPSHOn (punct p) f)
    (hi : ∀ z, Good z → ∀ u : ℤ_[p]ˣ, f (pow u z) = f z)
    (hz : Good z) (h : Contact q z a) :
    f z ≤ extend f V.point := by
  obtain ⟨u,hu⟩ := (V.contact_iff _ hz.disk).mp h
  exact (hi _ hz u).symm.trans_le (V.peak_disk hf hu)

/-- The calibration inequality. Use the depressed bound from the contact high
region, with potential cap L slightly above q. No need to subtract the
lower calibration slope: f itself (minus the cokernel length) is nonpositive. -/
lemma peak (hf : WPSHOn (punct p) f)
    (hi : ∀ z, Good z → ∀ u : ℤ_[p]ˣ, f (pow u z) = f z)
    (hn : ∀ z, Good z → f z ≤ 0) (hz : v a < v z) :
    q * f z ≤ v a * extend f V.point := by
  let b := extend f V.point
  have hp := V.good.vpos
  have gz := vpos_good (hp.trans hz)
  have hq := hp.trans V.deep
  rcases le_or_gt 0 b with hb|hb
  · exact (mul_nonpos_of_nonneg_of_nonpos hq.le (hn _ gz)).trans (mul_nonneg hp.le hb)
  have : PotentialLaw p := potentialLaw p
  apply le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi q) tendsto_id).mul_const (f z))
  filter_upwards [eventually_mem_nhdsWithin] with L hL
  have hL : q < L := hL
  have lp := hq.trans hL
  obtain ⟨U,hU⟩ := PotentialLaw.potential V.good (V.deep.trans hL).le
  have heq : (scale p).band 0 = punct p := band_zero
  have gz' : pt z ∈ (scale p).band 0 := heq.symm ▸ gz.mem
  have h : f z ≤ -(-b/L * U.u (pt z)) := by
    refine U.depression hp (div_pos (neg_pos.mpr hb) lp) ?_ ?_ ?_ gz'
    · exact heq.symm ▸ hf
    · exact fun y hy => hn y (pt_mem_punct.mp (heq ▸ hy))

    · intro x hx he
      rw [div_mul_cancel₀ _ lp.ne', neg_neg]
      filter_upwards [(tendsto_pt_cn x).eventually ((isOpen_punct p).mem_nhds (heq ▸ hx)),
        (tendsto_pt_cn x).eventually ((U.cont x hx).eventually
          (eventually_gt_nhds (hL.trans_eq he.symm)))] with y hy hy'
      have gy := pt_mem_punct.mp hy
      exact V.peak_contact hf hi gy ((hU gy.disk q hL.le).mp hy'.le)
  have hz' : v a < (scale p).v (pt z) := by simpa
  rw [U.off _ gz' hz'.ne', min_eq_right hz'.le, neg_div, neg_mul, neg_neg,
    mul_comm, ← mul_div_assoc] at h
  exact (le_div_iff₀' lp).mp h

end Vertex
end
end OAI.NumberTheory.Langlands.Cyc
