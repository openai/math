module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyIntrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

/-!
# Sky proof: implementation of Sky.API

## The last cut of the predictable region

In the Paint situation, the supremum on each generator gives the
last cut. By the corner lemma (an interior signal can continue
timelike if we increase its scri target time), everything strictly
above this cut lies outside the closure. Thus the cut is continuous.
And each point on it is reachable from a physical point of the horizon.
This readily gives the visibility criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky

set_option autoImplicit false

noncomputable section

open Filter Set Lor Cau
open scoped Topology

-- Work in a common context of contracts for these internal proofs.

set_option linter.unusedSectionVars false

variable {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N}
  [PathTheory] [RoughAPI]
  {x y : N} {θ : sph 2} {u v : ℝ}

namespace Pre

variable (H : F.Pre g h M B P D)
include H

theorem sub_B : M ⊆ B := H.eq ▸ inter_subset_left

theorem sub_P : M ⊆ P := H.eq ▸ inter_subset_right

theorem mem (hb : x ∈ B) (hp : x ∈ P) : x ∈ M := H.eq ▸ mem_inter hb hp

theorem open_M : IsOpen M := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [H.nhds _ (H.sub_B hx), H.ok.isOpen.mem_nhds (H.sub_P hx)] with y h hp
  exact H.mem (h (H.ok.sub hp)) hp

theorem reg_M : g.Regular 2 M := H.reg.mono H.open_M H.sub_P

omit [PathTheory] [RoughAPI] in
theorem reg₁ : g.Regular 1 P := H.reg.of_le (by decide)

omit [PathTheory] in
public theorem push : h.PushUp D := H.ok.pushUp H.reg₁

theorem good_B : h.GoodOn B := H.ok.good.mono H.sub

theorem phys (hxy : h.Chron B x y) : x ∈ M :=
  H.mem hxy.left_mem (H.ok.chron_initial (hxy.mono H.sub))

theorem closure_eq : closure M = closure B := by
  refine (closure_mono H.sub_B).antisymm (closure_minimal ?_ isClosed_closure)
  intro x hx
  rw [mem_closure_iff_frequently]
  exact ((mem_closure_iff_frequently.mp (H.ok.dense (H.sub hx))).and_eventually
    (H.nhds x hx)).mono fun _ h => H.mem (h.2 (H.ok.sub h.1)) h.1

theorem e_cont (hu : u < F.top) : ContinuousAt F.e (u, θ) :=
  H.ok.cont_e.continuousAt (F.isOpen_dom.mem_nhds hu)

theorem at_u (hu : u < F.top) (θ : sph 2) : ContinuousAt (fun u => F.e (u, θ)) u :=
  (H.e_cont hu).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

theorem at_angle (hu : u < F.top) (θ : sph 2) :
    ContinuousAt (fun θ => F.e (u, θ)) θ :=
  (H.e_cont hu).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)

theorem edge_mem (hu : u < F.top) : F.e (u, θ) ∈ D \ P := H.ok.e_mem hu

theorem param (hx : x ∈ D \ P) : ∃ u, u < F.top ∧ ∃ θ, F.e (u, θ) = x := by
  rw [← H.ok.image] at hx
  obtain ⟨⟨u, θ⟩, hu, rfl⟩ := hx
  exact ⟨u, hu, θ, rfl⟩

theorem along (huv : u ≤ v) (hv : v < F.top) :
    h.Causal D (F.e (u, θ)) (F.e (v, θ)) :=
  (H.ok.causal_face (p := (u, θ)) (q := (v, θ))
    (huv.trans_lt hv) hv).mpr ⟨rfl, huv⟩

theorem chron_B (hxy : h.Chron D x y) (hy : y ∈ B) : h.Chron B x y :=
  H.past.chron H.ok.good hxy hy

theorem chron_D (hxy : g.Chron P x y) : h.Chron D x y := by
  rw [← H.ok.same.chron]
  exact hxy.mono H.ok.sub

theorem chron_right (hxy : h.Chron D x y) :
    ∀ᶠ y in 𝓝 y, y ∈ D → h.Chron D x y := by
  have ht : Tendsto (fun z => (x, z)) (𝓝 y) (𝓝 (x, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually (eventually_nhdsWithin_iff.mp (H.ok.open_chron hxy))).mono
    fun _ h hy => h ⟨hxy.left_mem, hy⟩

theorem advance (hut : u < F.top) (hs : ∀ v < u, F.e (v, θ) ∈ B)
    (hi : h.Chron D x (F.e (u, θ))) :
    ∃ v < u, h.Chron B x (F.e (v, θ)) := by
  have ev := (H.at_u hut θ).eventually (H.chron_right hi)
  obtain ⟨v, hv, hi'⟩ := ((eventually_mem_nhdsWithin (a := u) (s := Iio u)).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  have hb := hs v hv
  exact ⟨v, hv, H.chron_B (hi' (H.sub hb)) hb⟩

omit [PathTheory] [RoughAPI] in
public theorem full : F.Pre g h P D P D :=
  ⟨H.ok, H.reg, (inter_eq_self_of_subset_right H.ok.sub).symm, Subset.rfl,
    fun _ _ => .of_forall fun _ => id, fun _ _ h _ => h.left_mem⟩

end Pre

namespace Paint

variable (H : F.Paint g h M B P D)
include H

theorem cut_upper (hn : F.e (u, θ) ∉ B) : F.cut B θ ≤ u := by
  apply csSup_le (H.bracket θ).1
  rintro v ⟨hv, hb⟩
  exact le_of_not_gt fun huv => hn (H.past (H.along huv.le hv) hb)

theorem cut_lt (θ : sph 2) : F.cut B θ < F.top := by
  obtain ⟨u, hu, hn⟩ := (H.bracket θ).2
  exact (H.cut_upper hn).trans_lt hu

theorem below_top (hu : u < F.cut B θ) : u < F.top :=
  hu.trans (H.cut_lt θ)

theorem below_mem (hu : u < F.cut B θ) : F.e (u, θ) ∈ B :=
  Classical.byContradiction fun hn => hu.not_ge (H.cut_upper hn)

theorem lt_cut (hu : u < F.top) (hb : F.e (u, θ) ∈ B) : u < F.cut B θ := by
  have ev : ∀ᶠ v in 𝓝[>] u, u < v ∧ v < F.top ∧ F.e (v, θ) ∈ B := by
    filter_upwards [Ioo_mem_nhdsGT hu,
      ((H.at_u hu θ).eventually (H.nhds _ hb)).filter_mono nhdsWithin_le_nhds]
      with v hv h
    exact ⟨hv.1, hv.2, h (H.edge_mem hv.2).1⟩
  obtain ⟨v, huv, hv⟩ := ev.exists
  exact huv.trans_le (le_csSup ⟨F.top, fun _ h => h.1.le⟩ hv)

theorem not_cut (θ : sph 2) : F.e (F.cut B θ, θ) ∉ B :=
  fun hb => lt_irrefl _ (H.lt_cut (H.cut_lt θ) hb)

theorem reaches_cut (θ : sph 2) : ∃ y ∈ P \ M, h.Causal D y (F.e (F.cut B θ, θ)) :=
  H.reaches _ (H.edge_mem (H.cut_lt θ)) (H.not_cut θ)

/-- Strictly above the cut we're in the chronological future of
physical paint (open condition), inconsistent with closure. -/
theorem corner (hu : u < F.top) :
    F.e (u, θ) ∈ closure B ↔ u ≤ F.cut B θ := by
  constructor
  · intro hb
    by_contra! hlt
    obtain ⟨y, hy, hyq⟩ := H.reaches_cut θ
    have hi := H.ok.corner H.reg₁ hlt hu hy.1 hyq
    obtain ⟨z, hz, h⟩ := ((mem_closure_iff_frequently.mp hb).and_eventually
      (H.chron_right hi)).exists
    exact hy.2 (H.phys (H.chron_B (h (H.sub hz)) hz))
  · intro hle
    exact isClosed_closure.mem_of_tendsto
      ((H.at_u hu θ).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun (v : ℝ) (hlt : v ∈ Iio u) =>
        subset_closure (H.below_mem (lt_of_lt_of_le hlt hle)))

theorem cut_closure (θ : sph 2) : F.e (F.cut B θ, θ) ∈ closure B :=
  (H.corner (H.cut_lt θ)).mpr le_rfl

theorem last_point : ∃ p ∈ D \ P, p ∈ closure B ∧ p ∉ B := by
  obtain ⟨θ⟩ := (inferInstance : Nonempty (sph 2))
  exact ⟨_, H.edge_mem (H.cut_lt θ), H.cut_closure θ, H.not_cut θ⟩

theorem cont_cut : Continuous (F.cut B) := by
  refine continuous_iff_continuousAt.mpr fun θ => tendsto_order.2 ⟨?_, ?_⟩
  · intro u hu
    have hut := H.below_top hu
    filter_upwards [(H.at_angle hut θ).eventually (H.nhds _ (H.below_mem hu))] with θ h
    exact H.lt_cut hut (h (H.edge_mem hut).1)
  · intro v hv
    obtain ⟨u, hu, huv⟩ := exists_between (lt_min (H.cut_lt θ) hv)
    obtain ⟨hut, huv⟩ := lt_min_iff.mp huv
    have ho : F.e (u, θ) ∈ (closure B)ᶜ :=
      fun h => hu.not_ge ((H.corner hut).mp h)
    filter_upwards [(H.at_angle hut θ).eventually
      (isClosed_closure.isOpen_compl.eventually_mem ho)] with θ hn
    exact (H.cut_upper (fun h => hn (subset_closure h))).trans_lt huv

theorem cont_last : Continuous (F.last B) :=
  H.ok.bondi_cont.comp_continuous (H.cont_cut.prodMk continuous_id) fun θ => H.cut_lt θ

theorem attaches (hx : x ∈ D) : x ∈ B ↔ ∀ᶠ y in 𝓝 x, y ∈ P → y ∈ M := by
  constructor
  · intro hb
    exact (H.nhds _ hb).mono fun _ h hp => H.mem (h (H.ok.sub hp)) hp
  · intro he
    by_cases hp : x ∈ P
    · exact H.sub_B (he.self_of_nhds hp)
    obtain ⟨u, hu, θ, rfl⟩ := H.param ⟨hx, hp⟩
    -- Were attachment possible here, points even a bit later along
    -- this generator would be in the closure, hence below or on the cut.
    have he' : ∀ᶠ y in 𝓝 (F.e (u, θ)), y ∈ D → y ∈ closure B := by
      filter_upwards [eventually_eventually_nhds.mpr he] with y hey hy
      exact mem_closure_iff_frequently.mpr (
        ((mem_closure_iff_frequently.mp (H.ok.dense hy)).and_eventually hey).mono
          fun _ h => H.sub_B (h.2 h.1))
    obtain ⟨v, hv, hv'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and
      (((H.at_u hu θ).eventually he').filter_mono nhdsWithin_le_nhds)).exists
    exact H.below_mem (hv.1.trans_le
      ((H.corner hv.2).mp (hv' (H.edge_mem hv.2).1)))

theorem is_end (gh : h.GH B) : F.End g h M B P D where
  frame := H.ok.toFrame
  sub := H.sub
  eq := H.eq
  attaches _ := H.attaches
  cut_lt := H.cut_lt
  continuous_cut := H.cont_cut
  continuous_last := H.cont_last
  face _ hu _ := ⟨H.lt_cut hu, H.below_mem⟩
  corner _ hu _ := by rw [H.closure_eq]; exact H.corner hu
  gh := gh
  phys _ _ := H.phys

/-- Perturb a timelike reception strictly earlier, into ordinary infinity. -/
public theorem earlier (hu : u ≤ F.cut B θ) (hi : h.Chron D x (F.e (u, θ))) :
    ∃ v < u, h.Chron B x (F.e (v, θ)) :=
  H.advance (hu.trans_lt (H.cut_lt θ)) (fun _ hv => H.below_mem (hv.trans_le hu)) hi

theorem visible_corner (hy : y ∈ D \ P) (hyb : y ∈ closure B)
    (hi : h.Chron D x y) : h.Visible M B x := by
  obtain ⟨u, hu, θ, rfl⟩ := H.param hy
  obtain ⟨v, hv, hi'⟩ := H.earlier ((H.corner hu).mp hyb) hi
  exact ⟨_, ⟨hi'.right_mem, fun hm => (H.edge_mem (hv.trans hu)).2 (H.sub_P hm)⟩, hi'⟩

/-- To see it's horizon paint reaching the corner: all physical points
chronologically before the paint point in question must be pre, since
they can signal timelike to the corner. -/
public theorem before_corner (hy : y ∈ P \ M) (hyq : h.Causal D y (F.e (F.cut B θ, θ))) :
    y ∈ P ∩ frontier M := by
  rw [H.open_M.frontier_eq]
  refine ⟨hy.1, ?_, hy.2⟩
  apply mem_closure_iff_frequently.mpr
  refine (H.reg.toGoodOn.frequent_chron (H.ok.isOpen.mem_nhds hy.1)).2.mono fun x hxy => ?_
  obtain ⟨_, _, hi⟩ := H.earlier le_rfl (H.push.left (H.chron_D hxy) hyq)
  exact H.phys hi

theorem received (hi : ∀ y ∈ P ∩ frontier M, g.Chron P x y) (θ : sph 2) :
    (F.receptions h B x θ).Nonempty := by
  obtain ⟨y, hy, hyq⟩ := H.reaches_cut θ
  obtain ⟨u, hu, hi⟩ := H.earlier le_rfl (H.push.left
    (H.chron_D (hi y (H.before_corner hy hyq))) hyq)
  exact ⟨u, hu, hi.causal H.good_B⟩

end Paint

namespace Closed

variable (H : F.Closed g h M B P D)
include H

theorem paints : F.Paint g h M B P D where
  toPre := H.toPre
  bracket θ := by
    obtain ⟨u, hu⟩ := exists_lt (0 : ℝ)
    have hut := hu.trans H.pos
    exact ⟨⟨u, hut, (H.face u hut θ).mpr hu⟩,
      0, H.pos, fun hb => lt_irrefl _ ((H.face 0 H.pos θ).mp hb)⟩
  reaches x hx hn := by
    obtain ⟨u, hu, θ, rfl⟩ := H.param hx
    have h0 : 0 ≤ u := le_of_not_gt ((H.face u hu θ).not.mp hn)
    obtain ⟨y, hy, hyq⟩ := H.reach θ
    exact ⟨y, hy, hyq.trans (H.along h0 hu)⟩

theorem cut_eq (θ : sph 2) : F.cut B θ = 0 := by
  apply le_antisymm
  · exact H.paints.cut_upper ((H.face 0 H.pos θ).not.mpr (lt_irrefl _))
  · exact le_of_not_gt ((H.face _ (H.paints.cut_lt θ) θ).not.mp (H.paints.not_cut θ))

theorem visible_of_horizon (hy : y ∈ P ∩ frontier M)
    (hi : g.Chron P x y) : h.Visible M B x := by
  obtain ⟨θ, hyq⟩ := H.escape y hy
  have hq := H.paints.cut_closure θ
  rw [H.cut_eq] at hq
  exact H.paints.visible_corner (H.edge_mem H.pos) hq
    (H.push.left (H.chron_D hi) hyq)

end Closed

/-!
## First causal arrival by light

Minimize the reception label using a compact diamond in B. Works
also minimizing over angles (provided a successful cap label is
admissible on all of them), and over sets of starting points.
We use this both when B is the completed predictable region
and when B is the full completion D.

A causal path from M to a first reception, stopped at first face
contact, consists (up to pauses) of a null geodesic in M ending
at the receiving point. This uses rough push-up
at infinity but only ordinary (interior) local geodesic theory to
produce the geodesic; then Edge results for affine completeness.
-/

namespace Pre

variable (H : F.Pre g h M B P D)
include H

theorem along_B (huv : u ≤ v) (hv : v < F.top) (hq : F.e (v, θ) ∈ B) :
    h.Causal B (F.e (u, θ)) (F.e (v, θ)) :=
  H.past.causal (H.along huv hv) hq

/-- Minimize label on a compactum (face part). -/
theorem min_compact {S : Set N} (hc : IsCompact S) (hs : S ⊆ D)
    (hne : (S \ P).Nonempty) :
    ∃ u, u < F.top ∧ ∃ θ, F.e (u, θ) ∈ S ∧
      ∀ ⦃v⦄, v < F.top → ∀ ⦃θ'⦄, F.e (v, θ') ∈ S → u ≤ v := by
  let T := (F.dom.domRestrict F.e) ⁻¹' (S \ P)
  have hr : S \ P ⊆ range (F.dom.domRestrict F.e) := by
    intro x hx
    obtain ⟨u, hu, θ, rfl⟩ := H.param ⟨hs hx.1, hx.2⟩
    exact ⟨⟨(u, θ), hu⟩, rfl⟩
  have ht : IsCompact T :=
    H.ok.emb.toIsInducing.isCompact_preimage' (hc.diff H.ok.isOpen) hr
  have hnt : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, rfl⟩ := hr hx
    exact ⟨p, hx⟩
  obtain ⟨⟨⟨u, θ⟩, hu⟩, hx, hmin⟩ :=
    ht.exists_isMinOn hnt continuous_subtype_val.fst.continuousOn
  exact ⟨u, hu, θ, hx.1, fun v hv θ' hy =>
    @hmin ⟨(v, θ'), hv⟩ ⟨hy, (H.edge_mem hv).2⟩⟩

/-- Given a reception (cap label v), find a minimum-label one. -/
theorem minimizes {K : Set N} {A : Set (sph 2)}
    (hx : x ∈ K) (hθ : θ ∈ A) (hvt : v < F.top)
    (cap : (fun θ => F.e (v, θ)) '' A ⊆ B) (hc : h.Causal B x (F.e (v, θ)))
    (hS : IsCompact (h.future B K ∩ h.past B ((fun θ => F.e (v, θ)) '' A))) :
    ∃ y ∈ K, ∃ φ ∈ A, ∃ u, u < F.top ∧ h.Causal B y (F.e (u, φ)) ∧
      ∀ z ∈ K, ∀ ψ ∈ A, ∀ w, h.Causal B z (F.e (w, ψ)) → u ≤ w := by
  let L := (fun θ => F.e (v, θ)) '' A
  let S := h.future B K ∩ h.past B L
  have hsD : S ⊆ D := by
    rintro _ ⟨⟨_, _, h⟩, _⟩
    exact H.sub h.right_mem
  have hne : (S \ P).Nonempty :=
    ⟨_, ⟨⟨x, hx, hc⟩, _, mem_image_of_mem _ hθ, Causal.refl hc.right_mem⟩,
      (H.edge_mem hvt).2⟩
  -- The diamond contains a reception (angle forced into A by face
  -- order); one minimizing within the diamond will do, since the
  -- diamond captures all receptions in A up through our cap.
  obtain ⟨u, hu, φ, ⟨⟨y, hy, hyu⟩, _, ⟨φ', hφ, rfl⟩, huv⟩, hmin⟩ :=
    H.min_compact hS hsD hne
  obtain ⟨rfl, huv'⟩ : φ = φ' ∧ u ≤ v :=
    (H.ok.causal_face (p := (u, φ)) (q := (v, φ')) hu hvt).mp (huv.mono H.sub)
  refine ⟨y, hy, φ, hφ, u, hu, hyu, ?_⟩
  intro z hz ψ hψ w hw
  rcases le_total v w with hvw | hwv
  · exact huv'.trans hvw
  · exact hmin (θ' := ψ) (hwv.trans_lt hvt)
      ⟨⟨z, hz, hw⟩, _, mem_image_of_mem _ hψ,
        H.along_B hwv hvt (cap (mem_image_of_mem _ hψ))⟩

end Pre

namespace Paint

variable (H : F.Paint g h M B P D)
include H

theorem least (gh : h.GH B) (hne : (F.receptions h B x θ).Nonempty) :
    IsLeast (F.receptions h B x θ) (F.first h B x θ) := by
  obtain ⟨v, hv, hc⟩ := hne
  have hS := gh.diamond isCompact_singleton (singleton_subset_iff.mpr hc.left_mem)
    isCompact_singleton (singleton_subset_iff.mpr hc.right_mem)
  obtain ⟨y, hy, φ, hφ, u, hu, recp, hmin⟩ :=
    H.minimizes (mem_singleton x) (mem_singleton θ) (H.below_top hv)
      (by rw [image_singleton]; exact singleton_subset_iff.mpr hc.right_mem)
      hc (by rw [image_singleton]; exact hS)
  rw [mem_singleton_iff] at hy hφ
  subst y
  subst φ
  have hl : IsLeast (F.receptions h B x θ) u := ⟨⟨H.lt_cut hu recp.right_mem, recp⟩,
    fun w hw => hmin _ rfl _ rfl w hw.2⟩
  rw [first, hl.csInf_eq]
  exact hl

end Paint

/-- The affine parameters s of our half-open path run out to the end
of the geodesic p (domain J); otherwise its limit is still physical. -/
theorem full_image {I J : Set ℝ} {s : ℝ → ℝ} {p : ℝ → N} {q : N}
    (hi : IsLeast I 0) (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hs : MapsTo s I J) (hs0 : s 0 = 0) (hc : ContinuousOn s I) (hm : MonotoneOn s I)
    (hp : ContinuousOn p J) (ht : Tendsto (p ∘ s) (upperEnd I) (𝓝 q))
    (hq : q ∉ p '' J) :
    s '' I = J ∩ Ici 0 := by
  have h0 : 0 ∈ s '' I := ⟨0, hi.1, hs0⟩
  have nn : s '' I ⊆ Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hs0.ge.trans (hm hi.1 ht (hi.2 ht))
  refine (subset_inter hs.image_subset nn).antisymm ?_
  rintro t ⟨htj, htn⟩
  by_contra n
  have bd : s '' I ⊆ Icc 0 t := by
    have hc' := (hI.isPreconnected.image s hc).ordConnected
    exact fun _ hx => ⟨nn hx, le_of_not_gt fun h => n (hc'.out h0 hx ⟨htn, h.le⟩)⟩
  have sub := hJ.out (hs.image_subset h0) htj
  have cp := (isCompact_Icc.image_of_continuousOn (hp.mono sub)).isClosed
  have := upperEnd_neBot ⟨0, hi.1⟩
  exact hq (image_mono sub (cp.mem_of_tendsto ht
    ((upperEnd_mem I).mono fun x hx => mem_image_of_mem _ (bd ⟨x, hx, rfl⟩))))

/-- Light to Scri. -/
public structure Beam (g h : Lor N) (M D : Set N) (p : Tangent N) (q : N) : Prop where
  ne : p.vec ≠ 0
  causal : g.IsCausal p
  null : g.normSq p = 0
  lives : Ici 0 ⊆ g.life M p
  tendsto : Tendsto (g.pos M p) atTop (𝓝 q)
  tail : ∀ t, 0 ≤ t → h.Causal D (g.pos M p t) q

variable [GeoAPI] [NormalAPI] [EdgeGeoAPI]

namespace Pre

variable (H : F.Pre g h M B P D)
include H

theorem edge_match {E : Edge h} (fit : F.Fitted g P D E) : E.Matches g M :=
  fun _ hx hm => fit.«matches» _ hx (H.sub_P hm)

/-- Extract affine light ray from a causal signal not permitting a
timelike shortcut. After reparameterizing by interior theory,
its future end is already at the endpoint q at Scri (`full_image`),
so we can invoke the affine completeness argument there. -/
theorem beam {I : Set ℝ} {r : ℝ → N} {q : N}
    (hi : IsLeast I 0) (hI : I.OrdConnected) (hc : h.CausalOn r I)
    (hm : MapsTo r I M) (ht : Tendsto r (upperEnd I) (𝓝 q))
    (hl : ∀ t ∈ I, h.Causal D (r t) q) (hq : q ∈ D \ P)
    (hn : ¬ h.Chron D (r 0) q) :
    ∃ p : Tangent N, p.base = r 0 ∧ Beam g h M D p q := by
  have hnc : ∀ t ∈ I, ¬ g.Chron M (r 0) (r t) := fun t hti h =>
    hn (H.push.left (H.chron_D (h.mono H.sub_P)) (hl t hti))
  have hne : ∃ t ∈ I, r 0 ≠ r t := by
    have := upperEnd_neBot ⟨0, hi.1⟩
    have h : q ∈ ({r 0} : Set _)ᶜ :=
      fun e => hq.2 ((show q = r 0 from e) ▸ H.sub_P (hm hi.1))
    obtain ⟨t, hti, ht'⟩ := ((upperEnd_mem I).and
      (ht.eventually (isClosed_singleton.isOpen_compl.eventually_mem h))).exists
    exact ⟨t, hti, fun e => ht' e.symm⟩
  rw [← H.ok.same.causalOn] at hc
  obtain ⟨p, s, he, hnz, hca, hnull, hs0, hsc, hsm, hs⟩ :=
    H.reg_M.null_param hI hi hc hm hnc hne
  have hs' : MapsTo s I (g.life M p) := fun t ht => (hs t ht).1
  have hz : 0 ∈ g.life M p := hs0 ▸ hs' hi.1
  have ht' : Tendsto (g.pos M p ∘ s) (upperEnd I) (𝓝 q) :=
    ht.congr' ((upperEnd_mem I).mono fun t hti => (hs t hti).2.symm)
  have full : s '' I = g.life M p ∩ Ici 0 := by
    refine full_image hi hI (g.life_ordConnected _ _) hs' hs0 hsc hsm
      (H.reg_M.causalOn_pos hca).continuousOn ht' ?_
    rintro ⟨t, hti, rfl⟩
    exact hq.2 (H.sub_P (Lives.pos_mem hti))
  have endpt : Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 q) := by
    rwa [← upperEnd_inter_Ici hz, ← full, upperEnd_image hsm, tendsto_map'_iff]
  obtain ⟨E, hE, h0, fit⟩ := H.ok.edge q hq
  have lives := (EdgeGeoAPI.exclusion H.reg_M H.ok.same (H.edge_match fit)
    hE h0 (he ▸ hm hi.1) hca endpt).1
  rw [← upperEnd_inter_Ici hz, inter_eq_self_of_subset_right lives, upperEnd_Ici] at endpt
  refine ⟨p, he, hnz, hca, hnull, lives, endpt, fun t ht => ?_⟩
  obtain ⟨a, ha, rfl⟩ : t ∈ s '' I := full ▸ mem_inter (lives ht) ht
  rw [(hs a ha).2]
  exact hl a ha

public theorem light (hx : x ∈ M) (hut : u < F.top) (hu : h.Causal B x (F.e (u, θ)))
    (lo : ∀ v, h.Causal B x (F.e (v, θ)) → u ≤ v) :
    ∃ p : Tangent N, p.base = x ∧ Beam g h M D p (F.e (u, θ)) := by
  have hq : F.e (u, θ) ∈ D \ P := H.edge_mem hut
  have hn : ¬ h.Chron D x (F.e (u, θ)) := by
    intro hi
    obtain ⟨v, hv, h⟩ := H.advance hut
      (fun _ hv => (H.along_B hv.le hut hu.right_mem).left_mem) hi
    exact hv.not_ge (lo v (h.causal H.good_B))
  obtain ⟨r, hc, hm, rfl, he⟩ := hu
  have tail (t) (ht : t ∈ Icc (0 : ℝ) 1) : h.Causal D (r t) (F.e (u, θ)) := by
    rw [← he]
    have sub := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
    exact ((hc.mono sub).causal ht.2 (hm.mono_left sub)).mono H.sub
  -- Stop at first face contact. It must be at the same face point.
  obtain ⟨b, hb, hf, hp⟩ := firstExit hc.continuousOn zero_le_one H.ok.isOpen
    (H.sub_P hx) (he ▸ hq.2)
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  have bs := Icc_subset_Icc (le_refl (0 : ℝ)) hb.2
  have sub := Ico_subset_Icc_self.trans bs
  have eq : r b = F.e (u, θ) := by
    rw [H.ok.isOpen.frontier_eq] at hf
    obtain ⟨v, hv, φ, eq⟩ := H.param ⟨H.sub (hm hb'), hf.2⟩
    have htv := tail b hb'
    have hcv := (hc.mono bs).causal hb.1.le (hm.mono_left bs)
    rw [← eq] at htv hcv ⊢
    have ord : φ = θ ∧ v ≤ u := (H.ok.causal_face hv hut).mp htv
    obtain ⟨rfl, hvu⟩ := ord
    have huv := lo v hcv
    rw [huv.antisymm hvu]
  refine H.beam ⟨left_mem_Ico.mpr hb.1, fun _ ht => ht.1⟩ ordConnected_Ico
    (hc.mono sub) (fun _ ht => H.mem (hm (sub ht)) (hp ht))
    ?_ (fun t ht => tail t (sub ht)) hq hn
  rw [upperEnd_Ico hb.1, ← eq]
  exact (hc.continuousOn _ hb').mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsLT hb.1) sub)

end Pre

theorem Paint.first_light (H : F.Paint g h M B P D) (hx : x ∈ M)
    (hu : IsLeast (F.receptions h B x θ) u) :
    ∃ p : Tangent N, p.base = x ∧ Beam g h M D p (F.e (u, θ)) := by
  refine H.light hx (H.below_top hu.1.1) hu.1.2 fun v hc => le_of_not_gt fun hv =>
    hv.not_ge (hu.2 ⟨hv.trans hu.1.1, hc⟩)

/-!
## Emissions on a singular geodesic

Suppose γ heads to a finite-affine end, leaves every compact subset of
the physical-plus-ordinary-Scri region, and can signal timelike from
each point to the whole horizon. We now have a first arrival by light
for every angle at every emission point.

* Arrivals are continuous: strictly earlier means no causal path,
  strictly later means a timelike path (rough corner lemma).
* They strictly advance: a tie makes the emitter continue along
  the received light ray by the no-corner principle, impossible
  as the emitter is future incomplete.
* They converge uniformly to the last cut: use compact diamonds
  with an earlier cut. This works in both A and C.

Compare Ij1 for the reception proof.
-/

variable {a s t : ℝ} {γ : ℝ → Tangent N}

structure Emissions (F : Sky N) (g h : Lor N) (M B P D : Set N) (a : ℝ)
    (γ : ℝ → Tangent N) : Prop extends F.Paint g h M B P D where
  gh : h.GH B
  neg : a < 0
  geo : g.GeoOn γ (Ioo a 0)
  mem_M : ∀ t ∈ Ioo a 0, (γ t).base ∈ M
  causal : ∀ t ∈ Ioo a 0, g.IsCausal (γ t)
  ne : ∀ t ∈ Ioo a 0, (γ t).vec ≠ 0
  horizon : ∀ t ∈ Ioo a 0, ∀ y ∈ P ∩ frontier M, g.Chron P (γ t).base y
  escapes : ∀ K, IsCompact K → K ⊆ P ∪ B → ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).base ∉ K

namespace Emissions

variable (H : F.Emissions g h M B P D a γ)
include H

theorem least_at (ht : t ∈ Ioo a 0) (θ : sph 2) :
    IsLeast (F.receptions h B (γ t).base θ) (F.first h B (γ t).base θ) :=
  H.least H.gh (H.received (H.horizon _ ht) θ)

theorem before_iff (ht : t ∈ Ioo a 0) {u} (hu : u < F.cut B θ) :
    u < F.first h B (γ t).base θ ↔ ¬ h.Causal B (γ t).base (F.e (u, θ)) := by
  have l := H.least_at ht θ
  refine ⟨fun h hc => h.not_ge (l.2 ⟨hu, hc⟩), fun n => lt_of_not_ge fun h => ?_⟩
  exact n (l.1.2.trans (H.along_B h (H.below_top hu) (H.below_mem hu)))

theorem after_iff (ht : t ∈ Ioo a 0) {u} (hu : u ≤ F.cut B θ) :
    F.first h B (γ t).base θ < u ↔ h.Chron D (γ t).base (F.e (u, θ)) := by
  have l := H.least_at ht θ
  constructor
  · intro h
    exact H.ok.corner H.reg₁ h (hu.trans_lt (H.cut_lt θ))
      (H.sub_P (H.mem_M _ ht)) (l.1.2.mono H.sub)
  · intro h
    obtain ⟨v, hv, hi⟩ := H.earlier hu h
    exact (l.2 ⟨hv.trans_le hu, hi.causal H.good_B⟩).trans_lt hv

theorem continuous :
    ContinuousOn (fun p : ℝ × sph 2 => F.first h B (γ p.1).base p.2)
      (Ioo a 0 ×ˢ univ) := by
  rintro ⟨t, θ⟩ ⟨ht, _⟩
  apply ContinuousAt.continuousWithinAt
  let l := 𝓝 (t, θ)
  have le := H.least_at ht θ
  have pair {u} (hu : u < F.cut B θ) :
      Tendsto (fun p => ((γ p.1).base, F.e (u, p.2))) l
        (𝓝 ((γ t).base, F.e (u, θ))) := by
    have c : ContinuousAt (fun t => (γ t).base) t :=
      (H.geo.causalOn H.causal).continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact (c.tendsto.comp (continuous_fst.tendsto (t, θ))).prodMk_nhds
      ((H.at_angle (H.below_top hu) θ).tendsto.comp (continuous_snd.tendsto (t, θ)))
  have time : ∀ᶠ p in l, p.1 ∈ Ioo a 0 :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem ht)
  have cut {u} (hu : u < F.cut B θ) : ∀ᶠ p in l, u < F.cut B p.2 :=
    tendsto_order.1 (H.cont_cut.comp continuous_snd).continuousAt |>.1 _ hu
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hv := hu.trans le.1.1
    have e := H.gh.eventually_not_causal
      (H.sub_B (H.mem_M _ ht)) (H.below_mem hv) ((H.before_iff ht hv).mp hu)
    filter_upwards [time, cut hv, (pair hv).eventually e] with p hp hv he
    exact (H.before_iff hp hv).mpr he
  · obtain ⟨v, hlt, hv⟩ := exists_between (lt_min le.1.1 hu)
    obtain ⟨hv, hvu⟩ := lt_min_iff.mp hv
    have e := eventually_nhdsWithin_iff.mp
      (H.ok.open_chron ((H.after_iff ht hv.le).mp hlt))
    filter_upwards [time, cut hv, (pair hv).eventually e] with p hp hv he
    exact lt_trans ((H.after_iff hp hv.le).mpr
      (he ⟨H.sub (H.sub_B (H.mem_M _ hp)), H.sub (H.below_mem hv)⟩)) hvu

theorem flows (hs : s ∈ Ioo a 0) (ht : t ∈ Ioo a 0) :
    g.Lives M (γ s) (t - s) ∧ g.flow M (γ s) (t - s) = γ t :=
  let sub := ordConnected_Ioo.uIcc_subset hs ht
  ⟨H.geo.lives (fun _ => H.mem_M _) sub,
    H.geo.flow_sub H.reg_M (fun _ => H.mem_M _) sub⟩

theorem earlier_base (hs : s ∈ Ioo a 0) (ht : t ∈ Ioo a 0) (hst : s ≤ t) :
    h.Causal B (γ s).base (γ t).base := by
  obtain ⟨hl, he⟩ := H.flows hs ht
  rw [← H.ok.same.causal_rel, ← he]
  exact (hl.causal H.reg_M (H.causal _ hs) (sub_nonneg.mpr hst)).mono H.sub_B

theorem incomplete (ht : t ∈ Ioo a 0) : ¬ g.Lives M (γ t) (-t) := by
  intro hl
  have sub : Icc 0 (-t) ⊆ g.life M (γ t) :=
    (g.life_ordConnected _ _).out hl.zero hl
  have k := isCompact_Icc.image_of_continuousOn
    ((H.reg_M.causalOn_pos (H.causal _ ht)).continuousOn.mono sub)
  have ev := H.escapes _ k (by
    rintro _ ⟨u, hu, rfl⟩
    exact Or.inl (H.sub_P (Lives.pos_mem (sub hu))))
  obtain ⟨u, hn, hu⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2))).exists
  have hu' : u ∈ Ioo a 0 := ⟨ht.1.trans hu.1, hu.2⟩
  exact hn ⟨u - t, ⟨sub_nonneg.mpr hu.1.le, by simpa using sub_le_sub hu.2.le (le_refl t)⟩,
    congrArg Tangent.base (H.flows ht hu').2⟩

/-- The emission at s can signal timelike even to t's *first* reception. -/
theorem strict (θ : sph 2) :
    StrictMonoOn (fun t => F.first h B (γ t).base θ) (Ioo a 0) := by
  intro s hs t ht hst
  have l := H.least_at ht θ
  -- Consider the escaping light ray from t.
  obtain ⟨p, he, b⟩ := H.first_light (H.mem_M _ ht) l
  suffices hi : g.Chron M (γ s).base (g.pos M p 1) from
    (H.after_iff hs l.1.1.le).mpr (H.push.left (H.chron_D (hi.mono H.sub_P))
      (b.tail 1 zero_le_one))
  -- If there's no shortcut, emitter and ray would have to align.
  by_contra hn
  obtain ⟨hl, hf⟩ := H.flows hs ht
  have hb : g.pos M (γ s) (t - s) = p.base := (congrArg Tangent.base hf).trans he.symm
  have hr := H.reg_M.no_corner (sub_pos.mpr hst) zero_lt_one (H.causal _ hs)
    b.causal hl (b.lives (zero_le_one (α := ℝ))) hb hn
  rw [hf] at hr
  obtain ⟨c, hc, hec⟩ := hr.exists_pos_right (H.ne _ ht) b.ne
  apply H.incomplete ht
  rw [show γ t = c • p from Tangent.ext he.symm hec]
  exact H.reg_M.lives_smul.mpr (b.lives (mul_nonneg hc.le (neg_nonneg.mpr ht.2.le)))

theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ θ, F.cut B θ - F.first h B (γ t).base θ < ε := by
  obtain ⟨s, hs⟩ : (Ioo a (0 : ℝ)).Nonempty := nonempty_Ioo.mpr H.neg
  let q := fun θ => F.e (F.cut B θ - ε, θ)
  have hl (θ) : F.cut B θ - ε < F.cut B θ := sub_lt_self _ hε
  have cq : Continuous q := H.ok.cont_e.comp_continuous
    ((H.cont_cut.sub continuous_const).prodMk continuous_id)
    fun θ => H.below_top (hl θ)
  have sub : range q ⊆ B := by
    rintro _ ⟨θ, rfl⟩
    exact H.below_mem (hl θ)
  have k := H.gh.diamond isCompact_singleton
    (singleton_subset_iff.mpr (H.sub_B (H.mem_M _ hs))) (isCompact_range cq) sub
  have ev := H.escapes _ k (by
    rintro _ ⟨⟨_, _, h⟩, _⟩
    exact Or.inr h.right_mem)
  -- The emitter point is eventually outside this diamond (from a
  -- fixed earlier emission to the compact set of cap points),
  -- thus can't signal to a cap point.
  filter_upwards [ev, Ioo_mem_nhdsLT hs.2] with t hn hst θ
  have ht : t ∈ Ioo a 0 := ⟨hs.1.trans hst.1, hst.2⟩
  exact sub_lt_comm.mp ((H.before_iff ht (hl θ)).mpr fun hc =>
    hn ⟨⟨_, rfl, H.earlier_base hs ht hst.1.le⟩, q θ, mem_range_self θ, hc⟩)

theorem arrivals : F.Arrivals g h M B a γ where
  mem := H.mem_M
  earlier t ht x hx θ := by
    rw [H.ok.same.causal_rel] at hx
    have r := (H.least_at ht θ).1
    have hne : (F.receptions h B x θ).Nonempty := ⟨_, r.1, (hx.mono H.sub_B).trans r.2⟩
    have l := H.least H.gh hne
    obtain ⟨p, hp, b⟩ := H.first_light hx.left_mem l
    exact ⟨l, p, hp, b.ne, b.causal, b.null, b.lives, b.tendsto⟩
  cont := H.continuous
  strictMono := H.strict
  uniform := H.uniform
  gap_pos t ht θ :=
    sub_pos.mpr (H.ok.bondi_lt (H.least_at ht θ).1.1 (H.cut_lt θ) θ)
  gap_cont t ht := by
    have c : Continuous (F.first h B (γ t).base) :=
      H.continuous.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨ht, mem_univ _⟩)
    exact H.cont_last.sub
      (H.ok.bondi_cont.comp_continuous (c.prodMk continuous_id)
        fun θ => H.below_top (H.least_at ht θ).1.1)
  gap_uniform ε hε := by
    obtain ⟨C, c, hC⟩ := H.ok.bondi_bounds
    filter_upwards [Ioo_mem_nhdsLT H.neg, H.uniform _ (div_pos hε c)] with t ht he θ
    exact (hC (H.least_at ht θ).1.1.le (H.cut_lt θ) θ).2.trans_lt
      ((lt_div_iff₀' c).mp (he θ))

end Emissions

/-!
## Excluding traps

If a trapped set in M reaches a cut of constant label in B and
the resulting diamond is compact, minimize reception over all angles.
Connect by a light ray as above. The optical label in the Edge chart
is locally bounded below by this minimum at physical points reachable
from the trap (`Pre.barrier`); hence the ray is locally minimizing the
label on its tail, giving a second variation contradiction.
-/

namespace Pre

variable (H : F.Pre g h M B P D) {E : Edge h}
include H

theorem tail_le {p : Tangent N} {q : N} (b : Beam g h M D p q)
    (hq : q ∈ E.chart.source) :
    ∀ᶠ t in atTop, E.chart (g.pos M p t) 0 ≤ E.chart q 0 := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (b.tendsto.eventually (E.chart.open_source.eventually_mem hq))
  have ht : Tendsto (fun t => E.chart (g.pos M p t) 0) atTop (𝓝 (E.chart q 0)) :=
    ((continuous_apply 0).continuousAt.comp (E.chart.continuousAt hq)).tendsto.comp b.tendsto
  have hc : h.CausalOn (g.pos M p) (g.life M p) := by
    rw [← H.ok.same.causalOn]
    exact H.reg_M.causalOn_pos b.causal
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with t ht₁ ht₂
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop t] with s hs
  have sub : Icc t s ⊆ g.life M p := fun _ hu => b.lives (ht₂.trans hu.1)
  exact (E.mono ((hc.mono sub).causal hs (fun u hu => ht₀ u (ht₁.trans hu.1)))).1

theorem barrier {K : Set N} {u : ℝ} (hu : u < F.top) (hqB : F.e (u, θ) ∈ B)
    (hq : F.e (u, θ) ∈ E.chart.source) (h0 : E.chart (F.e (u, θ)) 1 = 0)
    (fit : F.Fitted g P D E)
    (lo : ∀ x ∈ K, ∀ φ w, h.Causal B x (F.e (w, φ)) → u ≤ w) :
    ∀ᶠ z in 𝓝 (F.e (u, θ)), z ∈ g.future M K → E.chart (F.e (u, θ)) 0 ≤ E.chart z 0 := by
  have ha : ∀ᶠ z in 𝓝 (F.e (u, θ)), 0 ≤ E.chart z 1 → z ∈ B := by
    filter_upwards [H.nhds _ hqB, E.chart.open_source.mem_nhds hq]
      with z hb hz h0
    exact hb ((fit.mem_D _ hz).mpr h0)
  filter_upwards [E.future_face hq h0 ha, E.chart.open_source.mem_nhds hq]
    with z he hz
  rintro ⟨x, hx, hxz⟩
  rw [H.ok.same.causal_rel] at hxz
  have xz := hxz.mono H.sub_B
  obtain ⟨r, hr, hr0, eq, hzr⟩ := he ((fit.mem_D _ hz).mp (H.sub xz.right_mem))
  have xr := xz.trans hzr
  obtain ⟨w, hw, φ, rfl⟩ := H.param ((fit.mem_face hr).mpr hr0)
  rw [fit.u (u, θ) hu hq, ← eq, fit.u (w, φ) hw hr]
  exact lo _ hx φ w xr

end Pre

variable [EdgeTrapAPI]

open scoped ContDiff

public theorem Pre.trap_exclusion (H : F.Pre g h M B P D)
    {K : Set N} (vac : g.Vacuum ∞ M) (trap : g.OuterTrapSet M K) (hx : x ∈ K)
    (hv : v < F.top) (cap : range (fun θ => F.e (v, θ)) ⊆ B)
    (hc : h.Causal B x (F.e (v, θ)))
    (hcpt : IsCompact (h.future B K ∩ h.past B (range fun θ => F.e (v, θ)))) :
    False := by
  rw [← image_univ] at cap hcpt
  obtain ⟨y, hy, φ, _, u, hu, recp, lo⟩ := H.minimizes hx (mem_univ θ) hv cap hc hcpt
  have bar : ∀ z ∈ K, ∀ ψ w, h.Causal B z (F.e (w, ψ)) → u ≤ w :=
    fun z hz ψ => lo z hz ψ (mem_univ ψ)
  obtain ⟨t, he, b⟩ := H.light (trap.subset hy) hu recp (bar y hy φ)
  obtain ⟨E, hr, h0, fit⟩ := H.ok.edge (F.e (u, φ)) (H.edge_mem hu)
  refine EdgeTrapAPI.trap_arrival_false (p := t) vac H.ok.same trap hr h0
    (H.edge_match fit) (he ▸ hy) b.ne b.causal b.null b.lives b.tendsto ?_
  have ev := eventually_eventually_nhds.mpr (H.barrier hu recp.right_mem hr h0 fit bar)
  filter_upwards [H.tail_le b hr, b.tendsto.eventually ev] with s hs hs'
  exact hs'.mono fun _ hz hz' => hs.trans (hz hz')

variable [VarAPI]

theorem Closed.trap (H : F.Closed g h M B P D) (gh : h.GH B) (vac : g.Vacuum ∞ M)
    (vis : ∀ x ∈ M, h.Visible M B x) : g.NoWeakTrap M := by
  refine VarAPI.noWeakTrap vac ?_
  rintro ⟨K, trap⟩
  obtain ⟨x, hx⟩ := trap.nonempty
  obtain ⟨q, hq, hi⟩ := vis x (trap.subset hx)
  obtain ⟨v, hv, θ', rfl⟩ := H.param ⟨H.sub hq.1, fun hp => hq.2 (H.mem hq.1 hp)⟩
  have cap : range (fun θ => F.e (v, θ)) ⊆ B := by
    rintro _ ⟨φ, rfl⟩
    exact (H.face v hv φ).mpr ((H.face v hv θ').mp hq.1)
  exact H.trap_exclusion vac trap.outer hx hv cap (hi.causal H.good_B)
    (gh.diamond trap.compact (trap.subset.trans H.sub_B)
      (isCompact_range (continuous_iff_continuousAt.mpr (H.at_angle hv))) cap)

/-! ## Assembly -/

public theorem makeAPI : API where
  paint := Closed.paints
  cut_zero H := funext H.cut_eq
  exists_last := Paint.last_point
  visible_of_chron H _ _ := H.visible_corner
  end_spec := Paint.is_end
  visible H _ _ := H.visible_of_horizon
  noWeakTrap := Closed.trap
  arrivals H gh _ _ ha geo mem causal ne hor esc :=
    Emissions.arrivals ⟨H, gh, ha, geo, mem, causal, ne, hor, esc⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sky.makeAPI

omit [EdgeTrapAPI] [VarAPI] in
public theorem makeIntrinsicAPI [LimitAPI] : IntrinsicAPI where
  intrinsic {N F g h M B P D} H gh ex x hx := by
    constructor
    · rintro ⟨q, hq, hi⟩
      obtain ⟨y, hxy, hyq⟩ := hi.split_left (mem_nhdsWithin_of_mem_nhds
        (H.open_M.mem_nhds hx))
      obtain ⟨v, hv, θ, rfl⟩ := H.param ⟨H.sub hq.1, fun hp => hq.2 (H.mem hq.1 hp)⟩
      obtain ⟨p, rfl, b⟩ := H.first_light (H.phys hyq) (H.least gh
        ⟨v, H.lt_cut hv hq.1, hyq.causal H.good_B⟩)
      refine ⟨p, ?_, b.causal, b.ne, b.null, b.lives⟩
      rw [H.ok.same.chron]
      exact hxy.mono inter_subset_right
    · rintro ⟨p, hi, hc, hn, hz, hl⟩
      obtain ⟨q, hq, ht⟩ := ex p hi.right_mem hc hn hz hl
      apply H.visible_corner hq
      · exact mem_closure_of_tendsto ht ((eventually_ge_atTop 0).mono
          fun t h => H.sub_B (Lives.pos_mem (hl h)))
      apply H.push.left (H.chron_D (hi.mono H.sub_P))
      rw [← g.pos_zero M p]
      refine LimitAPI.causal_upper ?_ ordConnected_Ici
        (fun _ h => H.sub (H.sub_B (Lives.pos_mem (hl h)))) self_mem_Ici
        (by rwa [upperEnd_Ici]) hq.1
      rw [← H.ok.same.causalOn]
      exact (H.reg_M.causalOn_pos hc).mono hl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sky.makeIntrinsicAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky
