module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeBoundary
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeWeak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace

/-!
# Early slab: causal escape
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Two past sets: minus and the P lane

Minus requires the weak barrier lemma, since dx is nonnegative at
zeros but needn't be even nonnegative nearby.
-/

section
open Kerr

variable {b : Ferry} {z : V 4}
namespace Foot.Harbor

variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} {p : X.N} (h : r.Harbor d)
include h

private lemma omega_weak_near (hp : p ∈ r.M) :
    ∀ᶠ q in 𝓝 p, X.Ω q = 0 → WeakAt X.h X.Ω q := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← r.pp.map_nhds_eq (h.srcM hz), eventually_map]
  filter_upwards [h.past hz, r.pp.open_source.mem_nhds (h.srcM hz)]
    with y hw hy he
  rw [h.omegaP hy, div_eq_zero_iff, or_iff_left h.length.ne'] at he
  have hx : x y < 2 := he.le.trans_lt (by norm_num)
  refine (sendWeak h.isoP hy (omega_weak h.length hx (hw he).1)).congr ?_
  rw [← r.pp.map_nhds_eq hy]
  apply eventually_map.mpr
  filter_upwards [r.pp.open_source.mem_nhds hy] with u hu
  change X.Ω (r.pp u) = x (r.pp.symm (r.pp u)) / b.R
  rw [r.pp.left_inv hu, h.omegaP hu]

lemma clockM (hp : p ∈ r.M) : WeakAt X.h X.Ω p :=
  (h.omega_weak_near hp).self_of_nhds (h.omegaM hp)

omit h in
private lemma closed_past {N : Mfd 4} {g : Lor N} {U V : Set N}
    (hc : IsClosed V) (left : ∀ p ∈ V, ∀ᶠ q in g.before p, q ∈ U → q ∈ V) :
    g.PastSet U V :=
  Lor.pastSet_of_germs (fun p hp => left p hp.2)
    (fun _ hp => mem_of_superset (Lor.after_le (hc.isOpen_compl.mem_nhds hp.2))
      (fun _ h _ => h))

variable [Lor.PathTheory]

lemma minus_past [Lor.PushAPI] : X.h.PastSet r.S r.M := by
  refine closed_past h.closedM (fun p hp => ?_)
  obtain ⟨U, hs, ho, hu⟩ := mem_nhds_iff.mp ((h.omega_weak_near hp).and (h.m_near hp))
  have hh : X.h.PastSet U {q | X.Ω q ≤ 0} :=
    weak_past_nonpos (h.reg.mono ho (subset_univ _))
      (fun _ _ => (h.ok.cd _ trivial).continuousAt.continuousWithinAt)
      (fun _ hq => (hs hq).1)
  refine ⟨U, ho.mem_nhds hu, fun q hc hq => ((hs hc.left_mem).2 hq).mpr ?_⟩
  exact le_antisymm (hh hc (h.omegaM hp).le) (h.omegaS hq)

lemma port_past : X.h.PastSet r.S (r.portside d) := by
  apply closed_past h.closedPort
  rintro _ ⟨z, hz, rfl⟩
  have hu := h.srcLeft hz
  have ht := r.pp.map_source hu
  let f := seam d ∘ r.pp.symm
  have he : f (r.pp z) = seam d z := congrArg (seam d) (r.pp.left_inv hu)
  have ev : ∀ᶠ q in X.h.before (r.pp z), f q ≤ 1 := by
    rcases hz.2.eq_or_lt with e|lt
    · have hc := sendTemporal h.isoP hu (h.seam_now hz.1 e)
      filter_upwards [hc.before h.ok.good univ_mem] with q hq
      rw [← he.trans e]
      exact hq.elim (fun eq => (congrArg f eq).le) (fun h => h.le)
    · have hc : ContinuousAt f (r.pp z) :=
        (seam_cont d).continuousAt.comp (r.pp.symm.continuousAt ht)
      exact (hc.eventually (ge_mem_nhds (he.le.trans_lt lt))).filter_mono Lor.before_le
  filter_upwards [ev, Lor.before_le (r.pp.open_target.mem_nhds ht)] with q hq ht hs
  exact ⟨_, ⟨(h.sP (r.pp.map_target ht)).mp (by rwa [r.pp.right_inv ht]), hq⟩,
    r.pp.right_inv ht⟩

end Foot.Harbor

end

/-!
## Escape breakdown in either lane

Use v as a weak clock in P, wind as a clock in F. In either lane
only the spatial end needs to be controlled. Instead of compactifying
more, use the vanishing functions in the tail to rule out escape
starting from the physical region. The special powers here are
immaterial; what matters is a strict barrier which tends to zero by a
coarse width bound.

We treat a causal path in a single chart here, then transfer via
path isometry for the general statement.
-/

section
open Kerr

variable {b : Ferry} {z : V 4}

namespace Foot.Harbor
variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} (h : r.Harbor d)
include h

private lemma wVanF (hz : z ∈ b.laneF d) : b.hF.reverse.WTimeAt (vanF d) z := by
  rcases (x_earlyF hz.1).1.eq_or_lt with he|hp
  · have hx := (x_earlyF hz.1).2.trans six_two
    have hx' := (contDiffAt_x (k := 1) hx)
    have ht := ((contDiffAt_const (c := d)).sub (cd_time (z := z) (k := 1))).pow 3
    refine wTime_flat.mpr ⟨(hx'.pow 4).mul ht, fun v _ => ?_⟩
    unfold vanF
    rw [fderiv_fun_mul ((hx'.pow 4).differentiableAt one_ne_zero) (ht.differentiableAt one_ne_zero),
      fderiv_fun_pow _ (differentiableAt_x hx)]
    simp [← he]
  exact (h.vanishingF hz hp).wTimeAt

omit h in
private lemma van_bound {a x c m : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hw : a*x ≤ c)
    (hm : 0 < m) (hv : m ≤ x^4 * a^3) : a ≤ c^4 / m := by
  rw [le_div_iff₀ hm]
  calc
    a*m ≤ a*(x^4 * a^3) := mul_le_mul_of_nonneg_left hv ha
    _ = (a*x)^4 := by ring
    _ ≤ c^4 := pow_le_pow_left₀ (mul_nonneg ha hx) hw _

private lemma d_pos : 0 < d := (by norm_num : (0:ℝ) < 10).trans_le h.large

private lemma fdist (hz : z ∈ b.laneF d) : 0 < d - z 0 :=
  sub_pos.mpr (hz.1.1.trans_lt h.d_pos)

private lemma wf : b.hF.reverse.TemporalOn (windF d) (b.laneF d) := fun _ => h.deep

private lemma v_le {y} (hc : b.hP.Causal (b.laneP d) z y) : z 0 ≤ y 0 :=
  hc.test_le (M := flat 4) (f := fun z => z 0) (fun _ hz => ((h.inlet hz).weak (h.goodP hz.1)).1)

variable [Lor.LimitAPI] {q : ℝ → V 4}

private lemma strongP (a : ℝ) : b.hP.StronglyCausal {z ∈ b.laneP d | z 0 ≤ a} := by
  obtain ⟨_, hf⟩ := h.sharpenP (h.sliceP a) (fun _ hz => hz.1)
  exact hf.stronglyCausal (h.regularP.toGoodOn.mono (fun _ hz => h.srcLeft hz.1))

private lemma strongF : b.hF.reverse.StronglyCausal (b.laneF d) := by
  have hg : b.hF.Regular 1 r.ff.source :=
    ((h.isoF.of_le (by decide)).maps (mapsTo_univ ..)).regular h.reg reg_flat
  exact h.wf.stronglyCausal (hg.toGoodOn.reverse.mono h.srcRight)

lemma pastF (hq : b.hF.reverse.Ray (b.laneF d) q) : ¬ 0 < x (q 0) := by
  intro hx
  let m := vanF d (q 0)
  have hm : 0 < m := mul_pos (pow_pos hx _) (pow_pos (h.fdist hq.zero_mem) _)
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop 0).and (hq.escapes h.strongF
    (h.sliceF (d - 2^4/m)) (fun _ hz => hz.1))).exists
  have hz := hq.mapsTo ht
  have hv : m ≤ vanF d (q t) := (hq.causal le_rfl ht).test_le (fun _ => h.wVanF)
  exact hn ⟨hz, sub_le_comm.mp (van_bound (h.fdist hz).le (x_earlyF hz.1).1
    (h.widthF hz).le hm hv)⟩

private lemma highP (hq : b.hP.Ray (b.laneP d) q) (a : ℝ) : ∃ t, 0 ≤ t ∧ a < q t 0 := by
  by_contra! hn
  exact (h.strongP a).not_ray (h.sliceP a)
    (hq.mono (fun _ hz => hz.1) (fun t ht => ⟨hq.mapsTo ht, hn t ht⟩))

lemma futureP (hq : b.hP.Ray (b.laneP d) q)
    (hp : ∀ t, 0 ≤ t → 0 < x (q t)) : False := by
  obtain ⟨T, hT⟩ := h.vanishingP
  obtain ⟨t, ht, hv⟩ := h.highP hq (max T d)
  let m := vanP d (q t)
  have hd : 0 < q t 0 - d := sub_pos.mpr ((le_max_right ..).trans_lt hv)
  have hm : 0 < m := mul_pos (pow_pos (hp t ht) _) (pow_pos hd _)
  have high (v : ℝ) (hvv : t ≤ v) : max T d < q v 0 :=
    hv.trans_le (h.v_le (hq.causal ht hvv))
  obtain ⟨s, hs, hu⟩ := h.highP (hq.shift ht) (1^4 / m + d)
  have ts : t ≤ s+t := le_add_of_nonneg_left hs
  have hlow : m ≤ vanP d (q (s+t)) := by
    refine hq.causalOn.test_le (vanP d) ts (fun _ ha => ht.trans ha.1) (fun a ha => ?_)
    have ha0 := ht.trans ha.1
    exact (hT _ (hq.mapsTo ha0) ((le_max_left ..).trans_lt (high a ha.1)) (hp a ha0)).wTimeAt
  have hz := hq.mapsTo (ht.trans ts)
  have hd' : 0 ≤ q (s+t) 0 - d := sub_nonneg.mpr ((le_max_right ..).trans (high _ ts).le)
  exact hu.not_ge (sub_le_iff_le_add.mp (van_bound hd' (x_earlyP hz.1).1 hz.2 hm hlow))

variable [Lor.PathTheory]

lemma pastP (hq : b.hP.reverse.Ray (b.laneP d) q) : False :=
  (h.strongP (q 0 0)).reverse.not_ray (h.sliceP _)
    (hq.mono (fun _ hz => hz.1)
      (fun _ ht => ⟨hq.mapsTo ht, h.v_le (hq.causal le_rfl ht).of_reverse⟩))

lemma futureF (hq : b.hF.Ray (b.laneF d) q) : False := by
  have hs := h.strongF.reverse
  rw [Lor.reverse_reverse] at hs
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop 0).and (hq.escapes hs
    (h.sliceF (d - windF d (q 0))) (fun _ hz => hz.1))).exists
  have hz := hq.mapsTo ht
  have hd : d - q t 0 ≤ windF d (q t) :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (x_earlyF hz.1).1)
  exact hn ⟨hz, sub_le_comm.mp (hd.trans ((hq.causal le_rfl ht).reverse.temporal_le h.wf))⟩

end Foot.Harbor

end

/-!
## No lost futures; barriers against loss to the past

Here `future` excludes future-inextendible causal paths in the early
slab minus past Scri. Similarly `receive` excludes past-inextendible
paths starting from physical points, in the whole early slab.
-/

open Kerr

variable {b : Ferry} {z : V 4}

private lemma chart_ray [Lor.PathTheory]
    {M N : Mfd 4} {g : Lor M} {h : Lor N} {k} {e : OpenPartialHomeomorph M N}
    (hi : g.LocalIso h k e.source e.target e)
    {U : Set M} {V : Set N} (hs : U ⊆ e.source) (hv : e '' U ⊆ V)
    {q} (hq : h.Ray V q) (hm : MapsTo q (Ici 0) (e '' U)) :
    g.Ray U (e.symm ∘ q) := by
  have ht : MapsTo q (Ici 0) e.target := by
    refine hm.mono_right ?_
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hs hz)
  refine ⟨hi.symm.map_causalOn ht hq.causalOn, ?_, fun z hz hl => ?_⟩
  · intro t ha
    obtain ⟨z, hz, he⟩ := hm ha
    rwa [Function.comp_apply, ← he, e.left_inv (hs hz)]
  · refine hq.future _ (hv (mem_image_of_mem _ hz))
      (((e.continuousAt (hs hz)).tendsto.comp hl).congr' ?_)
    exact (eventually_ge_atTop 0).mono fun _ ha => e.right_inv (ht ha)

namespace Foot.Harbor
variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} (h : r.Harbor d)
  [Lor.PathTheory] [Lor.LimitAPI]
include h

omit h [Lor.PathTheory] [Lor.LimitAPI] in
private lemma right_sub : r.ff '' b.laneF d ⊆ r.S := by
  rintro _ ⟨z, hz, rfl⟩
  exact ff_mem hz.1

lemma receive (q) (hq : X.h.reverse.Ray r.S q) : ¬ 0 < X.Ω (q 0) := by
  have hm : MapsTo q (Ici 0) (r.ff '' b.laneF d) := by
    intro a ha
    refine (h.both_lanes (hq.mapsTo ha)).resolve_left (fun hleft => ?_)
    -- otherwise the tail is in P
    exact h.pastP (chart_ray h.isoP.reverse h.srcLeft port_sub (hq.shift ha)
      (fun _ ht => h.port_past (hq.causal ha (le_add_of_nonneg_left ht)).of_reverse hleft))
  intro ho
  refine h.pastF (chart_ray h.isoF.reverse h.srcRight right_sub hq hm) ?_
  obtain ⟨z, hz, he⟩ := hm self_mem_Ici
  rw [← he, h.omegaF (h.srcRight hz), lt_div_iff₀ h.length, zero_mul] at ho
  rwa [Function.comp_apply, ← he, r.ff.left_inv (h.srcRight hz)]

lemma future [Lor.PushAPI] (q) : ¬ X.h.Ray (r.S \ r.M) q := by
  intro hq
  -- the missing part of the slab cannot contain a future limit
  have hall : X.h.Ray r.S q := by
    have hm := hq.mapsTo.mono_right sdiff_subset
    refine ⟨hq.causalOn, hm, fun p hp hl => hq.future p ⟨hp, fun he => hq.zero_mem.2 ?_⟩ hl⟩
    exact h.minus_past (hq.causalOn.causal_upper ordConnected_Ici hm self_mem_Ici
      (by rwa [upperEnd_Ici]) hp) he
  have hm : MapsTo q (Ici 0) (r.portside d) := by
    intro a ha
    by_contra hout
    -- the tail is in F
    refine h.futureF (chart_ray h.isoF h.srcRight right_sub (hall.shift ha) ?_)
    intro t ht
    have hc := hall.causal ha (le_add_of_nonneg_left ht)
    exact (h.both_lanes hc.right_mem).resolve_left (fun hl => hout (h.port_past hc hl))
  refine h.futureP (chart_ray h.isoP h.srcLeft port_sub hall hm) (fun t ht => ?_)
  obtain ⟨z, hz, he⟩ := hm ht
  have hn := (hq.mapsTo ht).2
  rw [← he, h.mP_iff hz.1] at hn
  rw [Function.comp_apply, ← he, r.pp.left_inv (h.srcLeft hz)]
  exact lt_of_le_of_ne (x_earlyP hz.1).1 (Ne.symm hn)

end Foot.Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
