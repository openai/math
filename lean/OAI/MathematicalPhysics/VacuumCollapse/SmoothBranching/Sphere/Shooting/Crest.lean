module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Primary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical

/-!
# Through the first horizon

* A primary path of successful shots. On its final stretch the horizon
  rates stay small and have excursions to arbitrarily small values.
* Extending through this horizon and introducing a secondary pulse.

SB Xb1, V C5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

/-! ## Strip crossing and smooth excursions -/

def Walk (s : Set Plane) (a b : Plane) :=
  ∃ f : ℝ → Plane, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ s) ∧
    (∀ t ≤ 0, f t = a) ∧ (∀ t, 1 ≤ t → f t = b)

namespace Walk

variable {s : Set Plane} {a b c : Plane}

lemma refl (ha : a ∈ s) : Walk s a a :=
  ⟨_,contDiff_const, fun _ => ha,fun _ _ => rfl, fun _ _ => rfl⟩

lemma symm (h : Walk s a b) : Walk s b a := by
  obtain ⟨f,hf,hs,h0,h1⟩ := h
  exact ⟨fun t => f (1-t), hf.comp (contDiff_const.sub contDiff_id), fun _ => hs _,
    fun _ ht => h1 _ (by rarith [ht]), fun _ ht => h0 _ (by rarith [ht])⟩

lemma trans (h : Walk s a b) (h' : Walk s b c) : Walk s a c := by
  obtain ⟨f,hf,hs,h0,h1⟩ := h
  obtain ⟨g,hg,gs,g0,g1⟩ := h'
  have cd : ContDiff ℝ ∞ (fun t : ℝ => 2*t) := contDiff_const.mul contDiff_id
  refine ⟨fun t => f (2*t) - b + g (2*t-1),
    ((hf.comp cd).sub contDiff_const).add (hg.comp (cd.sub contDiff_const)),
    fun t => ?_, fun _ ht => ?_, fun _ ht => ?_⟩ <;> dsimp
  · rcases le_total (2*t) 1 with ht|ht
    · rw [g0 _ (by rarith [ht]),sub_add_cancel]
      exact hs _
    rw [h1 _ ht,sub_self,zero_add]
    exact gs _
  · rw [g0 _ (by rarith [ht]),sub_add_cancel,h0 _ (by rarith [ht])]
  · rw [h1 _ (by rarith [ht]),sub_self,zero_add,g1 _ (by rarith [ht])]

lemma near (ha : s ∈ 𝓝 a) : ∀ᶠ b in 𝓝 a, Walk s a b := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ha
  filter_upwards [Metric.ball_mem_nhds a hr] with b hb
  have cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun t => (1 - Real.smoothTransition t) • a + Real.smoothTransition t • b,
    ((contDiff_const.sub cd).smul contDiff_const).add (cd.smul contDiff_const),
    fun t => h (convex_ball a r (Metric.mem_ball_self hr) hb
      (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (sub_add_cancel _ _)),?_,?_⟩
  · intro _ ht; simp [Real.smoothTransition.zero_of_nonpos ht]
  · intro _ ht; simp [Real.smoothTransition.one_of_one_le ht]

def fromSet (s x : Set Plane) : Set Plane := {b | ∃ a ∈ x, Walk s a b}

lemma via {x : Set Plane} (h : a ∈ fromSet s x) (g : Walk s a b) : b ∈ fromSet s x := by
  obtain ⟨u,hx,h⟩ := h
  exact ⟨u,hx,h.trans g⟩

lemma via_closure {x : Set Plane} (ha : s ∈ 𝓝 a)
    (h : a ∈ closure (fromSet s x)) : a ∈ fromSet s x := by
  obtain ⟨_,hb,hg⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (near ha)).exists
  exact via hb hg.symm

lemma via_mem {x : Set Plane} (ha : s ∈ 𝓝 a)
    (h : a ∈ fromSet s x) : fromSet s x ∈ 𝓝 a :=
  (near ha).mono fun _ => via h

/-! ### Crossing -/

def edge (s : Set Plane) := closure s ∩ closure sᶜ

lemma edge_closed : IsClosed (edge s) := isClosed_closure.inter isClosed_closure

private lemma rectangle {l r : ℝ} {x y t : Set Plane}
    (hl : ∀ p : Plane, p.1 = l → p ∈ x)
    (hr : ∀ p : Plane, p.1 = r → p ∈ y)
    (hb : ∀ p : Plane, p.2 = 0 → p ∈ t)
    (ht : ∀ p : Plane, p.2 = 1 → p ∉ t)
    (hc : ∀ p, p ∈ x ∨ p ∈ y)
    (hle : l ≤ r) :
    ∃ p ∈ edge t, p.1 ∈ Icc l r ∧ p.2 ∈ Icc (0:ℝ) 1 ∧ p ∈ closure x ∧ p ∈ closure y := by
  let F := fun p : Bool → ℝ => (l+(r-l)*p false, p true)
  have cf : Continuous F := (continuous_const.add
    (continuous_const.mul (continuous_apply _))).prodMk (continuous_apply _)

  obtain ⟨p,hp,h⟩ := Cubical.crossing
    (fun i : Bool => F ⁻¹' (if i then t else x))
    (fun i => F ⁻¹' (if i then tᶜ else y))
    (fun i p _ e => by
      cases i
      · exact hl (F p) (by simp [F,e])
      · exact hb _ e)
    (fun i p _ e => by
      cases i
      · exact hr (F p) (by dsimp [F]; rarith [e * (r-l)])
      · exact ht _ e)
    (fun i p _ => by
      cases i
      · exact hc _
      · exact em (F p ∈ t))
  refine ⟨F p,⟨cf.closure_preimage_subset t (h true).1,cf.closure_preimage_subset tᶜ (h true).2⟩,
    ?_,⟨hp.1 true,hp.2 true⟩,
    cf.closure_preimage_subset x (h false).1,cf.closure_preimage_subset y (h false).2⟩
  have ha : 0 ≤ p false := hp.1 false
  have hb : p false ≤ 1 := hp.2 false
  dsimp [F]
  constructor
  · rarith [hle*ha]
  · rarith [hle*hb]

section
variable {t : Set Plane} {l : ℝ}
    (hb : ∀ p : Plane, p.2 = 0 → p ∈ t) (ht : ∀ p : Plane, p.2 = 1 → p ∉ t)
    (ho : ∀ p ∈ edge t, l ≤ p.1 → s ∈ 𝓝 p)
include hb ht ho

private lemma across {r : ℝ} (hr : l ≤ r) :
    ∃ a ∈ edge t, a.1 = l ∧ a.2 ∈ Icc (0:ℝ) 1 ∧ ∃ b, Walk s a b ∧ b.1 = r := by

  let Z := {p : Plane | p ∈ edge t ∧ p.1 = l ∧ p.2 ∈ Icc (0:ℝ) 1}
  obtain ⟨b,hb,hx,hy,hL,hR⟩ := rectangle
    (x := {p | p.1 = l} ∪ fromSet s Z)
    (y := {p | p.1 = r} ∪ (fromSet s Z)ᶜ)
    (fun _ => Or.inl) (fun _ => Or.inl) hb ht
    (fun p => (em (p ∈ fromSet s Z)).imp Or.inr Or.inr) hr
  rw [closure_union,(isClosed_eq continuous_fst continuous_const).closure_eq] at hL hR
  have hn := ho b hb hx.1
  have h : b ∈ fromSet s Z :=
    hL.elim (fun e => ⟨b,⟨hb,e,hy⟩, refl (mem_of_mem_nhds hn)⟩) (via_closure hn)
  have he : b.1 = r := by
    rcases hR with hr|hr
    · exact hr
    obtain ⟨_,hc,hc'⟩ := ((mem_closure_iff_frequently.mp hr).and_eventually (via_mem hn h)).exists
    exact (hc hc').elim
  obtain ⟨a,⟨ha,hx,hy⟩,hw⟩ := h
  exact ⟨a,ha,hx,hy,b,hw,he⟩

/-- If a frontier separates the bottom and top, and its part from
a vertical slice onward is interior to s, then from a single frontier
point on the slice one can walk in s to arbitrarily far verticals. -/
lemma unbounded :
    ∃ a ∈ edge t, a.1 = l ∧ ∀ R : ℝ, ∃ b, Walk s a b ∧ R ≤ b.1 := by
  have hc : IsCompact (({l} ×ˢ Icc (0:ℝ) 1) ∩ edge t) :=
    (isCompact_singleton.prod isCompact_Icc).inter_right edge_closed
  have h (n : ℕ) : ∃ p ∈ ({l} ×ˢ Icc (0:ℝ) 1) ∩ edge t, ∃ b, Walk s p b ∧ b.1 = l + n := by
    obtain ⟨p,hp,hx,hy,g⟩ := across hb ht ho (show l ≤ l+n from le_add_of_nonneg_right n.cast_nonneg)
    exact ⟨p, ⟨⟨hx,hy⟩,hp⟩,g⟩
  choose p hp hg using h
  obtain ⟨a,⟨⟨hx,_⟩,ha⟩,φ,hφ,g⟩ := hc.tendsto_subseq hp
  change a.1 = l at hx
  refine ⟨a,ha,hx,fun R => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (R-l)
  obtain ⟨n,hw,hn⟩ := ((g.eventually (near (ho a ha hx.ge))).and (eventually_ge_atTop m)).exists
  obtain ⟨b,hb,he⟩ := hg (φ n)
  exact ⟨b,hw.trans hb, by rarith [hm,he,Nat.cast_le (α := ℝ) |>.mpr (hn.trans (hφ.id_le n))]⟩

end

/-- Pack countably many excursions. -/
lemma tour (ha : a ∈ s) (h : ∀ R : ℝ, ∃ b, Walk s a b ∧ R ≤ b.1) :
    ∃ f : ℝ → Plane, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ s) ∧
      (∀ t ≤ 1, f t = a) ∧ ∀ R : ℝ, ∃ t, 3 ≤ t ∧ R ≤ (f t).1 := by
  classical
  let x (n : ℕ) : ℝ := 4*n+4
  have loops (n : ℕ) : ∃ g : ℝ → Plane, ContDiff ℝ ∞ g ∧ (∀ t, g t ∈ s) ∧
      (∀ t, 1 ≤ |t-x n| → g t = a) ∧ n ≤ (g (x n)).1 := by
    obtain ⟨b,⟨p,hp,hs,h0,h1⟩,hb⟩ := h n
    refine ⟨fun t => p (1-(t-x n)^2),
      hp.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)),
      fun _ => hs _,fun t ht => h0 _ ?_,?_⟩
    · rarith [pow_le_pow_left₀ zero_le_one ht 2,sq_abs (t-x n)]
    · simpa [h1] using hb
  choose g hg gs g0 g1 using loops
  let f := fun t => if e : ∃ n, |t-x n| < 2 then g e.choose t else a
  have eq (n : ℕ) (t : ℝ) (ht : |t-x n| < 2) : f t = g n t := by
    have e : ∃ n, |t-x n| < 2 := ⟨n,ht⟩
    rw [show f t = _ from dite_eq_left e]
    suffices e.choose = n by rw [this]
    obtain ⟨u,v⟩ := abs_lt.mp ht
    obtain ⟨u',v'⟩ := abs_lt.mp e.choose_spec
    generalize e.choose = m at *
    dsimp [x] at u v u' v'
    rcases lt_trichotomy m n with h|h|h
    · have : (m:ℝ)+1 ≤ n := by exact_mod_cast h
      exfalso; rarith [u,v',this]
    · exact h
    · have : (n:ℝ)+1 ≤ m := by exact_mod_cast h
      exfalso; rarith [v,u',this]
  have out (t : ℝ) (ht : ∀ n, 1 ≤ |t-x n|) : f t = a := by
    unfold f
    split
    · exact g0 _ _ (ht _)
    · rfl
  have hx (n : ℕ) : 3 ≤ x n := by unfold x; rarith [show (0:ℝ) ≤ n by positivity]
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun t => ?_),fun t => ?_,
    fun t ht => out t (fun n => by rarith [hx n,ht,neg_le_abs (t-x n)]),fun R => ?_⟩
  · by_cases e : ∃ n, |t-x n| < 2
    · obtain ⟨n,hn⟩ := e
      exact (hg n).contDiffAt.congr_of_eventuallyEq
        (((continuousAt_id.sub continuousAt_const).abs.eventually
          (gt_mem_nhds hn)).mono (eq n))
    · push Not at e
      refine (contDiffAt_const (c := a)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with u hu
      change dist u t < 1 at hu
      exact out u (fun n => by
        rw [← Real.dist_eq] at *
        rarith [dist_triangle t u (x n),dist_comm t u,e n,hu])
  · unfold f; split; exact gs _ _; exact ha
  · obtain ⟨n,hn⟩ := exists_nat_gt R
    refine ⟨x n,hx n,?_⟩
    rw [eq n (x n) (by simp)]
    exact hn.le.trans (g1 n)

end Walk

/-! ## Primary track -/

open Primary

/-- Primary selection parameter t. Successful throughout, narrow from
t = 1 on, and with arbitrarily small rates. -/
structure Track where
  L : Launch
  path : ℝ → Plane
  cd : ContDiff ℝ L.n path
  good : ∀ t, L.Success (path t)
  size : ∀ t, scale (path t) ≤ 2 * L.κ (path t)
  narrow : ∀ t, 1 ≤ t → L.κ (path t) < Wave.tiny L.n
  start : (path 0).2 = 0
  far : ∀ d : ℝ, 0 < d → ∃ t, 3 ≤ t ∧ L.κ (path t) < d

namespace Launch

open Walk

private def region (L : Launch) : Set Plane := {p | L.Success p ∧ scale p < 2 * L.κ p}
private def thin (L : Launch) (d : ℝ) : Set Plane :=
  {p | p ∈ L.region ∧ L.κ p < 2*scale p ∧ L.κ p < d}

-- Color the side above the target rate, restricted to those points
-- accessible from bottom through the larger open region.

private def foot : Set Plane := {p | p.2 = 0}

private def side (L : Launch) :=
  L.closedRegion ∩ fromSet L.region foot

variable {L : Launch} {p : Plane} {d : ℝ}

private lemma region_mem (hp : p ∈ L.region) : L.region ∈ 𝓝 p :=
  hp.1.ev.and ((scale_cont p).eventually_lt
    (continuousAt_const.mul hp.1.κ_cd.continuousAt) hp.2)

private lemma region_closed (hp : p ∈ L.closedRegion) : p ∈ L.region :=
  ⟨hp.1, by rarith [hp.1.κ_pos,hp.2]⟩

private lemma thin_mem (hp : p ∈ L.thin d) : L.thin d ∈ 𝓝 p :=
  have c := hp.1.1.κ_cd.continuousAt
  (show ∀ᶠ u in 𝓝 p, u ∈ L.region from region_mem hp.1).and
    ((c.eventually_lt (continuousAt_const.mul (scale_cont p)) hp.2.1).and
      (c.eventually (gt_mem_nhds hp.2.2)))

private lemma frontier_prop (hp : p ∈ edge L.side) :
    p ∈ L.side ∧ scale p = L.κ p := by
  have hx : p ∈ L.closedRegion :=
    closure_minimal (show L.side ⊆ _ from fun _ h => h.1) L.isClosed_region hp.1
  have hn := region_mem (region_closed hx)
  have hy : p ∈ fromSet L.region foot :=
    via_closure hn (closure_mono (show L.side ⊆ _ from fun _ h => h.2) hp.1)
  refine ⟨⟨hx,hy⟩,?_⟩
  by_contra hne
  have ev : ∀ᶠ u in 𝓝 p, u ∈ L.side := by
    filter_upwards [hx.1.ev,via_mem hn hy,
      (scale_cont p).eventually_lt hx.1.κ_cd.continuousAt (hx.2.lt_of_ne hne)] with u hu hw hh
    exact ⟨⟨hu,hh.le⟩,hw⟩
  obtain ⟨_,he,he'⟩ := ((mem_closure_iff_frequently.mp hp.2).and_eventually ev).exists
  exact he he'

private lemma side_bottom (L : Launch) (p : Plane) (he : p.2 = 0) : p ∈ L.side := by
  have h : p ∈ L.closedRegion := ⟨L.bottom he,by rw [L.κ_bottom he]; rarith [scale_lt p]⟩
  exact ⟨h, p, he, refl (region_closed h)⟩

private lemma side_top (L : Launch) (p : Plane) (he : p.2 = 1) : p ∉ L.side :=
  fun h => h.1.1.ceiling (region_closed h.1).2.le he

private lemma small (hd : 0 < d) : ∃ l, ∀ p : Plane, l ≤ p.1 → scale p < d := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (scale_tendsto.eventually (gt_mem_nhds hd))
  exact ⟨l,fun p => hl p.1⟩

private lemma journey (L : Launch) (hd : 0 < d) :
    ∃ f : ℝ → Plane, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ L.region) ∧ (f 0).2 = 0 ∧
      (∀ t, 1 ≤ t → f t ∈ L.thin d) ∧ ∀ R : ℝ, ∃ t, 3 ≤ t ∧ R ≤ (f t).1 := by
  obtain ⟨l,hl⟩ := small hd
  have ho (p) (hp : p ∈ edge L.side) (hx : l ≤ p.1) : L.thin d ∈ 𝓝 p := by
    obtain ⟨⟨hg,_⟩,he⟩ := frontier_prop hp
    exact thin_mem ⟨region_closed hg, by rarith [he,scale_pos p],he ▸ hl p hx⟩
  obtain ⟨a,ha,hx,h⟩ := unbounded L.side_bottom L.side_top ho
  obtain ⟨u,hu,f,cf,fr,f0,f1⟩ := (frontier_prop ha).1.2
  obtain ⟨g,cg,gr,g0,far⟩ := tour (mem_of_mem_nhds (ho a ha hx.ge)) h
  let P := fun t => f t - a + g t
  have e (t : ℝ) (ht : t ≤ 1) : P t = f t := by unfold P; rw [g0 t ht,sub_add_cancel]
  have e' (t : ℝ) (ht : 1 ≤ t) : P t = g t := by unfold P; rw [f1 t ht,sub_self,zero_add]
  refine ⟨P,(cf.sub contDiff_const).add cg,fun t => ?_,
    by rw [e _ zero_le_one,f0 _ le_rfl]; exact hu,
    fun t ht => (e' t ht).symm ▸ gr t,fun R => ?_⟩
  · rcases le_total t 1 with ht|ht
    · rw [e t ht]; exact fr t
    rw [e' t ht]; exact (gr t).1
  · obtain ⟨t,ht,hg⟩ := far R
    exact ⟨t,ht,by rwa [e' _ (by rarith [ht])]⟩

theorem track (L : Launch) (hd : 0 < d) :
    ∃ T : Track, T.L = L ∧ ∀ t, 1 ≤ t → T.L.κ (T.path t) < d := by
  obtain ⟨f,cf,h,hs,hn,hf⟩ := L.journey (lt_min hd (Wave.tiny_pos L.n))
  refine ⟨⟨L,f,cf.of_le (WithTop.coe_le_coe.mpr (show (L.n:ℕ∞) ≤ ⊤ from le_top)),fun t => (h t).1, fun t => (h t).2.le,
    fun t ht => (lt_min_iff.mp (hn t ht).2.2).2,hs,?_⟩,rfl,
    fun t ht => (lt_min_iff.mp (hn t ht).2.2).1⟩
  intro z hz
  obtain ⟨l,hl⟩ := small (half_pos hz)
  obtain ⟨t,ht,hx⟩ := hf l
  exact ⟨t,ht,by rarith [(hn t (by rarith [ht])).2.1,hl _ hx]⟩

end Launch

/-! ## Crest data -/

def shore := Ioo (1000:ℝ) 2000
def sea := pack 1000 2000

lemma shore_shelf : shore ⊆ shelf := fun _ h => ⟨by rarith [h.1],h.2.le⟩

lemma sea_occ : occ sea = shore := pack_occ shore_shelf
lemma sea_nice : Nice sea := pack_nice shore_shelf
lemma shore_nonempty : shore.Nonempty := nonempty_Ioo.mpr (by rarith)
lemma sea_ne : sea ≠ 0 := (occ_nonempty sea).mp (sea_occ.symm ▸ shore_nonempty)

def volumeFactor (p : Plane) := Real.smoothTransition (p.1 - 1) * p.2^2
def secondary (p : Plane) := volumeFactor p • sea
def sec (p : Plane) := occ (secondary p)

lemma volume_nn (p : Plane) : 0 ≤ volumeFactor p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)

lemma volume_cd {n : ℕ} : ContDiff ℝ n volumeFactor :=
  (step_cd.comp (contDiff_fst.sub contDiff_const)).mul (contDiff_snd.pow 2)

lemma volume_early {p : Plane} (h : p.1 ≤ 1) : volumeFactor p = 0 :=
  by rw [volumeFactor, Real.smoothTransition.zero_of_nonpos (by rarith [h]),zero_mul]

lemma volume_late {p : Plane} (h : 2 ≤ p.1) : volumeFactor p = p.2^2 :=
  by rw [volumeFactor, Real.smoothTransition.one_of_one_le (by rarith [h]),one_mul]

lemma volume_zero (t : ℝ) : volumeFactor (t,0) = 0 := by simp [volumeFactor]

lemma sec_eq {p : Plane} (h : volumeFactor p ≠ 0) : sec p = shore :=
  (occ_smul h sea).trans sea_occ

lemma sec_empty {p : Plane} (h : volumeFactor p = 0) : sec p = ∅ := by simp [sec,secondary,h]
lemma sec_sub (p : Plane) : sec p ⊆ shore := by
  by_cases h : volumeFactor p = 0
  · rw [sec_empty h]; exact empty_subset _
  · rw [sec_eq h]

namespace Track

abbrev n (T : Track) := T.L.n
lemma order (T : Track) : 2 ≤ T.n := T.L.order

variable (T : Track) (t : ℝ)

def c := T.L.c (T.path t)
def κ := T.L.κ (T.path t)
def peak := T.L.peak (T.path t)
def first := prim (T.path t)

lemma c_cd : ContDiffAt ℝ T.n T.c t := (T.good t).cd.comp t T.cd.contDiffAt
lemma κ_cd : ContDiffAt ℝ T.n T.κ t := (T.good t).κ_cd.comp t T.cd.contDiffAt
lemma κ_pos : 0 < T.κ t := (T.good t).κ_pos
lemma κ_le : T.κ t ≤ 1 := (T.good t).κ_le

lemma peak_high : State.High T.n T.peak t :=
  (T.good t).peak_high.comp T.cd.contDiffAt

lemma peak_q : (T.peak t).o.q = 0 := (T.good t).root
lemma peak_k : (T.peak t).o.k = -T.κ t := (neg_neg _).symm
lemma peak_b : (T.peak t).b = 0 := (T.good t).peak_b
lemma peak_a : occ (T.peak t).a = T.first t := (T.good t).peak_occ

/-! ### Outgoing weight -/

-- q raised to the outgoing power, with secondary volume. j extra
-- divisions available through the depth.

def weight (j : ℕ) (p : Plane) (q : ℝ) :=
  volumeFactor p * (if 0 < q then q ^ ((T.κ p.1)⁻¹ - j) else 0)

lemma weight_nonpos (j : ℕ) (p : Plane) {q : ℝ} (h : q ≤ 0) : T.weight j p q = 0 := by
  rw [weight,ite_eq_right h.not_gt,mul_zero]

lemma weight_nn (j : ℕ) (p : Plane) (q : ℝ) : 0 ≤ T.weight j p q := by
  unfold weight
  split
  · exact mul_nonneg (volume_nn p) (by positivity)
  · rw [mul_zero]

lemma weight_div (j : ℕ) (p : Plane) (q : ℝ) :
    (q^j)⁻¹ * T.weight 0 p q = T.weight j p q := by
  rcases le_or_gt q 0 with h|h
  · rw [T.weight_nonpos _ p h,T.weight_nonpos _ p h,mul_zero]
  rw [weight,ite_eq_left h,weight,ite_eq_left h,Nat.cast_zero,sub_zero,
    Real.rpow_sub h, Real.rpow_natCast, div_eq_mul_inv]
  rarith

lemma weight_cd (j : ℕ) (hj : j ≤ depth T.n) (x : Space) :
    ContDiffAt ℝ T.n (Function.uncurry (T.weight j)) x := by
  rcases lt_or_ge x.1.1 1 with ht|ht
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.fst.eventually (gt_mem_nhds ht)] with y hy
    rw [Function.uncurry,weight,volume_early (show y.1.1 ≤ 1 from hy.le),zero_mul]
  have hκ : T.κ x.1.1 < (2 + Damp.loss T.n + (depth T.n:ℝ))⁻¹ := T.narrow _ ht
  have hd : (Damp.loss T.n : ℝ) < (T.κ x.1.1)⁻¹ - j := by
    have e := inv_strictAnti₀ (T.κ_pos _) hκ
    rw [inv_inv] at e
    rarith [e,show (j:ℝ) ≤ depth T.n by exact_mod_cast hj]
  exact (volume_cd.comp_contDiffAt x contDiffAt_fst).mul
    ((Damp.cdPosPower (p := (x.2,(T.κ x.1.1)⁻¹ - j)) hd).comp
      (f := fun y => (y.2,(T.κ y.1.1)⁻¹ - j)) x
      (contDiffAt_snd.prodMk ((((T.κ_cd _).comp x contDiffAt_fst.fst).inv
        (T.κ_pos _).ne').sub contDiffAt_const)))

end Track

/-! ## Solver

The crest solver starts at the first root, extending in both directions,
always with vacuum *tail* on the pre-root side. (It is not the actual
interior solution; we match to the actual one later.) It uses the I radial
coordinate, translated so that flight time is zero at the horizon.

Use a regular part ω of the chart change w:
    w = (log q)/κ + ω.
Thus the secondary tail root acquires the factor
    volume · power(q,1/κ) · exp ω,
which also incorporates the cutoff when κ isn't small. ω' needs to be
(κ+k)/(κ q); in histories we replace (κ+k) divided by time by the
average k-velocity.
-/

namespace Hist

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (f : Hist P E → ℝ) (z : Hist P E) :=
  intI (fun u => f (z.pre u)) 1

lemma cd_avg {n : ℕ} {f : Hist P E → ℝ} {z : Hist P E}
    (h : ∀ u, ContDiffAt ℝ n f (z.pre u)) :
    ContDiffAt ℝ n (avg f) z :=
  cd_intI_path (γ := preL) (g := f) preL.contDiff.contDiffAt h

end Hist

namespace Track

open Hist

-- unknown k,l,ω

abbrev Data := Hist Plane (ℝ × ℝ × ℝ)

def v : Data → ℝ := avg (fun z => -z.last.1)
def q (z : Data) := z.1.2 * v z
def M : Data → Packet := accum (fun z => μ (q z))

structure Ok (z : Data) : Prop where
  pos : 0 < v z
  zone : q z ∈ zone

def Fair (z : Data) := ∀ u, Ok (z.pre u)

variable (T : Track)

def r (z : Data) :=
  (T.peak z.1.1.1).o.r + accum (fun w => -w.last.2.1) z

def a (z : Data) := (T.peak z.1.1.1).a * expPacket (M z)

def factor (j : ℕ) (z : Data) := T.weight j z.1.1 (q z) * Real.exp z.last.2.2

def b (j : ℕ) (z : Data) := T.factor j z • (sea * expPacket (-M z))

def view (z : Data) :=
  State.mk (q z) z.last.1 (T.r z) z.last.2.1 (T.a z) (T.b 0 z)

def force (z : Data) := (T.view z).o.dk
def velocity (z : Data) :=
  (T.force z, (T.view z).o.dl, avg T.force z / (T.κ z.1.1.1 * v z))

variable {z : Data}

lemma v_cd {m : ℕ} : ContDiffAt ℝ m v z :=
  cd_avg (fun _ => cdLast.fst.neg)

lemma q_cd {m : ℕ} : ContDiffAt ℝ m q z :=
  contDiffAt_fst.snd.mul v_cd

lemma Fair.ok (h : Fair z) : Ok z := by simpa only [pre_one] using h 1

lemma Fair.pre (h : Fair z) (u : I) : Fair (z.pre u) :=
  fun s => (pre_pre z u s).symm ▸ h (u*s)

lemma Ok.ev (h : Ok z) : ∀ᶠ w in 𝓝 z, Ok w :=
  (((v_cd (m := 0)).continuousAt.eventually (lt_mem_nhds h.pos)).and
    ((q_cd (m := 0)).continuousAt.eventually (zone_open.mem_nhds h.zone))).mono
    fun _ g => ⟨g.1,g.2⟩

lemma Fair.ev (h : Fair z) : ∀ᶠ w in 𝓝 z, Fair w := ev_pre (fun u => (h u).ev)

lemma proj (T : Track) (z : Data) : State.High T.n (fun w => T.peak w.1.1.1) z :=
  (T.peak_high z.1.1.1).comp (f := fun w => w.1.1.1) (y := z) contDiffAt_fst.fst.fst

lemma r_cd : ContDiffAt ℝ T.n T.r z :=
  (T.proj z).point.r.add
    (cdAccum (g := fun w => -w.last.2.1) (z := z) (fun _ => cdLast.snd.fst.neg))

lemma Ok.cdμ {m : ℕ} (h : Ok z) : ContDiffAt ℝ m (fun w => μ (q w)) z :=
  (μ_cd h.zone).comp z q_cd

lemma M_cd {m : ℕ} (h : Fair z) : ContDiffAt ℝ m M z :=
  cdAccum (fun u => (h u).cdμ)

lemma M_fiber {m : ℕ} (h : Fair z) : Fiber m M z :=
  fiberAccum (fun u => (h u).cdμ)
    (fun u => (μ_fiber (h u).zone).comp q_cd)

lemma factor_cd {j : ℕ} (hj : j ≤ depth T.n) : ContDiffAt ℝ T.n (T.factor j) z :=
  ((T.weight_cd j hj _).comp (f := fun w : Data => (w.1.1,q w)) z
    (contDiffAt_fst.fst.prodMk q_cd)).mul cdLast.snd.snd.exp

lemma a_nice (z : Data) : Nice (T.a z) :=
  (T.peak_high _).ok.a.mul (fun e => (expPacket_pos _ e).le)

lemma b_nice (j : ℕ) (z : Data) : Nice (T.b j z) :=
  (sea_nice.mul (fun e => (expPacket_pos _ e).le)).smul
    (mul_nonneg (T.weight_nn ..) (Real.exp_pos _).le)

lemma b_zero (j : ℕ) (h : q z ≤ 0) : T.b j z = 0 := by
  rw [b,factor,T.weight_nonpos _ _ h,zero_mul,zero_smul]

lemma a_fiber (h : Fair z) : Fiber T.n T.a z :=
  (T.proj z).a.mul (M_fiber h).exp

lemma b_fiber (h : Fair z) {j : ℕ} (hj : j ≤ depth T.n) :
    Fiber T.n (T.b j) z :=
  have c : Fiber T.n (fun _ => sea) z := pack_fiber contDiffAt_const contDiffAt_const
  (c.mul (M_fiber h).neg.exp).smul (T.factor_cd hj)

lemma view_tail (z : Data) : (T.view z).tail T.n = T.b (depth T.n) z := by
  change ((q z) ^ depth T.n)⁻¹ • T.b 0 z = T.b (depth T.n) z
  unfold b factor
  rw [smul_smul,← mul_assoc,T.weight_div]

lemma view_ok (h : Ok z) : (T.view z).Ok where
  zone := h.zone
  a := T.a_nice z
  b := T.b_nice 0 z
  zero hq := T.b_zero 0 hq.le

lemma view_high (h : Fair z) : State.High T.n T.view z where
  ev := h.ok.ev.mono fun _ => T.view_ok
  cd := State.cdMk q_cd cdLast.fst T.r_cd cdLast.snd.fst
    ((T.a_fiber h).cd (Eventually.of_forall fun z => (T.a_nice z).supp))
    ((T.b_fiber h (Nat.zero_le _)).cd (Eventually.of_forall fun z => (T.b_nice 0 z).supp))
  a := T.a_fiber h
  tail := (T.b_fiber h le_rfl).congr (Eventually.of_forall T.view_tail)

def initial (p : Plane) := (-T.κ p.1, (T.peak p.1).o.l, (0:ℝ))

lemma initial_cd (p : Plane) : ContDiffAt ℝ T.n T.initial p :=
  ((T.κ_cd p.1).comp (f := Prod.fst) p contDiffAt_fst).neg.prodMk
    (((T.peak_high p.1).point.l.comp (f := Prod.fst) p contDiffAt_fst).prodMk contDiffAt_const)

end Track

namespace Point

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ} {x : X} {g : X → Point}

lemma High.p (h : High n g x) : ContDiffAt ℝ n (fun y => (g y).p) x :=
  contDiffAt_const.sub (h.q.mul h.l)

lemma High.G (h : High n g x) : ContDiffAt ℝ n (fun y => (g y).G) x :=
  (contDiffAt_const.mul h.l).mul h.p

lemma High.dk (h : High n g x) (hn : 2 ≤ n) : ContDiffAt ℝ n (fun y => (g y).dk) x :=
  (contDiffAt_const.add (contDiffAt_const.mul h.G)).add (contDiffAt_const.mul (h.C hn))

lemma High.dl (h : High n g x) (hn : 2 ≤ n) : ContDiffAt ℝ n (fun y => (g y).dl) x :=
  (h.l.pow 2).sub (h.D hn)

end Point

namespace Track

open Hist

variable (T : Track) {z : Data}

lemma force_cd (h : Fair z) : ContDiffAt ℝ T.n T.force z :=
  (T.view_high h).point.dk T.order

lemma velocity_cd (h : Fair z) : ContDiffAt ℝ T.n T.velocity z :=
  (T.force_cd h).prodMk (((T.view_high h).point.dl T.order).prodMk
    ((cd_avg (fun u => T.force_cd (h.pre u))).div
      (((T.κ_cd z.1.1.1).comp (f := fun w : Data => w.1.1.1) z
        contDiffAt_fst.fst.fst).mul v_cd)
      (mul_pos (T.κ_pos _) h.ok.pos).ne'))

def solver : Volterra T.n Plane (ℝ × ℝ × ℝ) where
  velocity := T.velocity
  init := T.initial
  ok := Ok
  order := by have := T.order; omega
  cdVelocity := T.velocity_cd
  cdInit _ := T.initial_cd _
  evOk h := (Fair.ok h).ev

/-! ## Crest dynamics -/

abbrev Reach := T.solver.Reach
abbrev arg := T.solver.arg

def crest (p : Plane) (x : ℝ) := T.view (T.arg p x)
def ratio (p : Plane) (x : ℝ) := v (T.arg p x)
def omega (p : Plane) (x : ℝ) := (T.solver.value p x).2.2
def logM (p : Plane) (x : ℝ) := M (T.arg p x)
def w (p : Plane) (x : ℝ) := Real.log (T.crest p x).o.q / T.κ p.1 + T.omega p x

variable (p : Plane) (x : ℝ)

lemma q_crest : (T.crest p x).o.q = x * T.ratio p x := rfl

lemma a_crest : (T.crest p x).a = (T.peak p.1).a * expPacket (T.logM p x) := rfl

lemma logM_zero : T.logM p 0 = 0 := zero_smul ℝ _

lemma b_left (h : (T.crest p x).o.q ≤ 0) : (T.crest p x).b = 0 :=
  T.b_zero 0 h

lemma b_right (h : 0 < (T.crest p x).o.q) :
    (T.crest p x).b = Real.exp (T.w p x) • (secondary p * expPacket (-T.logM p x)) := by
  change (T.weight 0 p (T.crest p x).o.q * Real.exp (T.omega p x)) •
    (sea * expPacket (-T.logM p x)) = _
  rw [secondary,smul_mul_assoc,smul_smul,weight,ite_eq_left h,Nat.cast_zero,sub_zero,
    Real.rpow_def_of_pos h,w,div_eq_mul_inv,Real.exp_add,
    mul_comm (_ * _) (volumeFactor p),mul_assoc]

lemma occ_a : occ (T.crest p x).a = T.first p.1 := by
  rw [a_crest,occ_mul _ (fun _ => (expPacket_pos ..).ne'),T.peak_a]

lemma occ_b (h : 0 < (T.crest p x).o.q) : occ (T.crest p x).b = sec p := by
  rw [T.b_right p x h,occ_smul (Real.exp_pos _).ne',occ_mul _ (fun _ => (expPacket_pos ..).ne')]
  rfl

lemma start_v : v (T.solver.start p) = T.κ p.1 := by
  change intI (fun _ => - -T.κ p.1) 1 = _
  simp [intI]

lemma start_ok : Ok (T.solver.start p) where
  pos := by rw [T.start_v]; exact T.κ_pos _
  zone := by rw [q,show (T.solver.start p).1.2 = 0 from rfl,zero_mul]; constructor <;> rarith

lemma reach_zero : T.Reach p 0 := Volterra.reach_zero (T.start_ok p)

lemma ratio_zero : T.ratio p 0 = T.κ p.1 := by
  have h : T.arg p 0 = T.solver.start p :=
    (Volterra.sol_zero (v := T.solver) (T.start_ok p)).arg
  rw [ratio,h,T.start_v]

lemma omega_zero : T.omega p 0 = 0 :=
  congrArg (fun z => z.2.2) (T.reach_zero p).value_zero

lemma crest_zero : T.crest p 0 = T.peak p.1 := by
  have hq : (T.crest p 0).o.q = 0 := zero_mul _
  have h : T.solver.value p 0 = T.initial p := (T.reach_zero p).value_zero
  apply State.ext
  · rw [hq,T.peak_q]
  · rw [T.peak_k]
    exact congrArg Prod.fst h
  · exact (congrArg ((T.peak p.1).o.r + ·) (zero_smul ℝ _)).trans (add_zero _)
  · exact congrArg (fun z => z.2.1) h
  · rw [a_crest,logM_zero,expPacket_zero,mul_one]
  · rw [T.b_left p 0 hq.le,T.peak_b]

variable {T p x}

namespace Reach

lemma fair (h : T.Reach p x) : Fair (T.arg p x) := h.sol.good
lemma ratio_pos (h : T.Reach p x) : 0 < T.ratio p x := h.fair.ok.pos

lemma qpos (h : T.Reach p x) (hx : 0 < x) : 0 < (T.crest p x).o.q :=
  mul_pos hx h.ratio_pos

lemma b_zero (h : T.Reach p x) (hx : x ≤ 0) : (T.crest p x).b = 0 :=
  T.b_left p x (mul_nonpos_of_nonpos_of_nonneg hx h.ratio_pos.le)

lemma high (h : T.Reach p x) : State.High T.n (Function.uncurry T.crest) (p,x) :=
  (T.view_high h.fair).comp (f := Function.uncurry T.arg) (y := (p,x)) h.cdArg

lemma omega_cd (h : T.Reach p x) :
    ContDiffAt ℝ T.n (Function.uncurry T.omega) (p,x) := h.cdValue.snd.snd

lemma ratio_cd (h : T.Reach p x) :
    ContDiffAt ℝ T.n (Function.uncurry T.ratio) (p,x) :=
  v_cd.comp (f := Function.uncurry T.arg) (p,x) h.cdArg

lemma logM_cd (h : T.Reach p x) :
    ContDiffAt ℝ T.n (Function.uncurry T.logM) (p,x) :=
  (M_cd h.fair).comp (f := Function.uncurry T.arg) (p,x) h.cdArg

lemma w_cd (h : T.Reach p x) (hx : 0 < x) :
    ContDiffAt ℝ T.n (Function.uncurry T.w) (p,x) :=
  ((h.high.point.q.log (h.qpos hx).ne').div
    ((T.κ_cd _).comp (f := fun z : Space => z.1.1) (p,x) contDiffAt_fst.fst)
    (T.κ_pos _).ne').add h.omega_cd

lemma d_logM (h : T.Reach p x) :
    HasDerivAt (T.logM p) (μ (T.crest p x).o.q) x :=
  h.dAccum (g := fun z => μ (q z)) (fun u => (h.fair u).cdμ)

lemma dq (h : T.Reach p x) :
    HasDerivAt (fun y => (T.crest p y).o.q) (-(T.crest p x).o.k) x :=
  h.dAccum (g := fun z => -z.last.1) (fun _ => cdLast.fst.neg)

lemma dr (h : T.Reach p x) :
    HasDerivAt (fun y => (T.crest p y).o.r) (-(T.crest p x).o.l) x :=
  (h.dAccum (g := fun z => -z.last.2.1) (fun _ => cdLast.snd.fst.neg)).const_add (T.peak p.1).o.r

private lemma force_id (h : T.Reach p x) (hx : 0 < x) :
    x * avg T.force (T.arg p x) = (T.crest p x).o.k + T.κ p.1 := by
  let g := fun y => (T.crest p y).o.k - accum T.force (T.arg p y)
  have hd (y) (hy : y ∈ Icc 0 x) : HasDerivAt g 0 y := by
    have r : T.Reach p y := h.early hy.1 hy.2
    have dk : HasDerivAt (fun z => (T.crest p z).o.k) (T.force (T.arg p y)) y := r.deriv.fst
    have d := dk.sub (r.dAccum (g := T.force) (fun u => T.force_cd (r.fair.pre u)))
    rw [show T.arg p y = T.solver.arg p y from rfl, sub_self] at d
    exact d
  have hl := lower_slope g 0 hx.le (fun y hy => ⟨_,hd y hy,le_rfl⟩)
  have hu := upper_slope g 0 hx.le (fun y hy => ⟨_,hd y hy,le_rfl⟩)
  have e : g 0 = -T.κ p.1 := by
    unfold g
    rw [crest_zero,T.peak_k, show accum T.force (T.arg p 0) = 0 from zero_smul ℝ _,sub_zero]
  rw [e] at hl hu
  unfold g at hl hu
  change accum T.force (T.arg p x) = _
  rarith [hl,hu]

lemma d_omega (h : T.Reach p x) (hx : 0 < x) :
    HasDerivAt (T.omega p)
      (((T.crest p x).o.k + T.κ p.1)/(T.κ p.1 * (T.crest p x).o.q)) x := by
  rw [← h.force_id hx,T.q_crest,mul_left_comm (T.κ _) x _,mul_div_mul_left _ _ hx.ne']
  exact h.deriv.snd.snd

lemma d_w (h : T.Reach p x) (hx : 0 < x) :
    HasDerivAt (T.w p) (1/(T.crest p x).o.q) x := by
  have hq := (h.qpos hx).ne'
  have hk := (T.κ_pos p.1).ne'
  convert! ((h.dq.log hq).div_const (T.κ p.1)).add (h.d_omega hx) using 1
  field_simp
  rarith

lemma db (h : T.Reach p x) (hq : (T.crest p x).o.q ≠ 0) :
    HasDerivAt (fun y => (T.crest p y).b) (T.crest p x).db x := by
  rcases lt_trichotomy 0 x with hx|rfl|hx
  · refine packet_db (g := T.crest p) (b₀ := secondary p)
      (d := fun y => Real.exp (T.w p y)) ?_ h.d_logM ?_
    · filter_upwards [h.eventually_t,lt_mem_nhds hx] with y r hy
      exact T.b_right p y (Reach.qpos r hy)
    rw [mul_comm,← one_div]
    exact (h.d_w hx).exp
  · rw [crest_zero,T.peak_q] at hq; contradiction
  · have ev : ∀ᶠ y in 𝓝 x, (T.crest p y).b = 0 :=
      (h.eventually_t.and (gt_mem_nhds hx)).mono
        (fun _ g => Reach.b_zero g.1 g.2.le)
    rw [State.db,h.b_zero hx.le]
    simpa using (hasDerivAt_const x (0:Packet)).congr_of_eventuallyEq ev

lemma run (h : T.Reach p x) : State.Run (T.crest p) x :=
  State.High.run T.order
    (h.high.comp (f := fun y => (p,y)) (contDiffAt_const.prodMk contDiffAt_id))
    h.dq h.deriv.fst h.dr h.deriv.snd.fst
    (packet_da (g := T.crest p) (a₀ := (T.peak p.1).a) (Eventually.of_forall (T.a_crest p)) h.d_logM)
    h.db

lemma lock (h : T.Reach p x) : (T.crest p x).o.Lock := by
  have e : (T.crest p 0).o.Lock := by
    rw [crest_zero]; exact (T.good p.1).peak_lock
  exact Point.propagate (g := fun y => (T.crest p y).o)
    (convex_uIcc 0 x) (fun _ hy => (Reach.run (h.seg hy)).point)
    left_mem_uIcc e right_mem_uIcc

end Reach

lemma limit_deriv {b : ℝ} {f g : ℝ → ℝ} {d : ℝ}
    (hf : ∀ᶠ x in 𝓝[<] b, HasDerivAt f (g x) x)
    (hg : Tendsto g (𝓝[<] b) (𝓝 d)) : ∃ z, Tendsto f (𝓝[<] b) (𝓝 z) := by
  let C := |d| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : |d| < C := by unfold C; rarith
  obtain ⟨l,hl,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hf.and (hg.abs.eventually (gt_mem_nhds hd)))
  have he {x : ℝ} (hx : x ∈ Ioo l b) : HasDerivAt f (g x) x ∧ |g x| ≤ C :=
    ⟨(h hx).1,(h hx).2.le⟩
  obtain ⟨a,ha,hab⟩ := exists_between (show l < b from hl)
  apply limit_of_upper C (f a - C*(b-a)) hc
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  obtain ⟨hfx,hgx⟩ := he ⟨ha.trans hx.1,hx.2⟩
  refine ⟨?_,_,hfx,(abs_le.mp hgx).2⟩
  have hs := lower_slope f (-C) hx.1.le (fun y hy =>
    let e := he ⟨ha.trans_le hy.1,hy.2.trans_lt hx.2⟩
    ⟨_,e.1,(abs_le.mp e.2).1⟩)
  rarith [hs,hc*hx.2]

/-- Continue the crest with positive limiting q. -/
lemma reach_limit (hx : 0 < x) (hs : ∀ s ∈ Ico 0 x, T.Reach p s) {k l Q : ℝ}
    (hk : Tendsto (fun s => (T.crest p s).o.k) (𝓝[<] x) (𝓝 k))
    (hl : Tendsto (fun s => (T.crest p s).o.l) (𝓝[<] x) (𝓝 l))
    (hq : Tendsto (fun s => (T.crest p s).o.q) (𝓝[<] x) (𝓝 Q))
    (hp : 0 < Q) (hz : Q ∈ zone) :
    T.Reach p x := by
  have ht : ∀ᶠ s in 𝓝[<] x, s ∈ Ioo 0 x := Ioo_mem_nhdsLT hx
  obtain ⟨w,hw⟩ := limit_deriv
    (ht.mono fun s e => (hs s ⟨e.1.le,e.2⟩).d_omega e.1)
    ((hk.add_const _).div (tendsto_const_nhds.mul hq)
      (mul_ne_zero (T.κ_pos _).ne' hp.ne'))
  obtain ⟨z,h⟩ := Volterra.limit_value hx hs (e := (k,l,w)) (hk.prodMk_nhds (hl.prodMk_nhds hw))
  have he : q z = Q :=
    tendsto_nhds_unique ((q_cd (m := 0)).continuousAt.tendsto.comp h.tendsto) hq
  apply h.extend
  refine ⟨?_,he.symm ▸ hz⟩
  rw [q,h.fst] at he
  by_contra! hn
  change x * v z = _ at he
  rarith [he,hp,hx*hn]

end Track

/-! ## Joining the interior to the crest

Across the first horizon add profiles *by inclusion-exclusion*. Locally,
the crest with zero secondary coincides with the incoming wave on the
right, and with the actual crest on the left. (Zero-tail ODE uniqueness.)
Thus, for any observable, the joined profile equals

    incoming + crest − zero-secondary crest.

This proves smoothness across the knot at the small rates. At larger rates
the secondary is shut off locally, so there is simply the incoming wave.
-/

def Blend {X : Type} (u a b c : X) : Prop :=
  (u = a ∧ b = c) ∨ (u = b ∧ a = c)

namespace Blend

variable {X : Type} {u a b c : X}

lemma add (h : Blend u a b c) (f : X → ℝ) : f u = f a + f b - f c := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rarith

lemma prop (h : Blend u a b c) {P : X → Prop} (ha : P a) (hb : P b) : P u := by
  rcases h with (⟨rfl,_⟩|⟨rfl,_⟩) <;> assumption

end Blend

namespace Point

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {u a b c : X → Point} {x : X}

lemma High.blend (ha : High n a x) (hb : High n b x) (hc : High n c x)
    (h : ∀ᶠ y in 𝓝 x, Blend (u y) (a y) (b y) (c y)) : High n u x where
  gas := ((h.and ha.gas).and hb.gas).mono (fun _ e => e.1.1.prop e.1.2 e.2)
  q := ((ha.q.add hb.q).sub hc.q).congr_of_eventuallyEq (h.mono fun _ e => e.add Point.q)
  k := ((ha.k.add hb.k).sub hc.k).congr_of_eventuallyEq (h.mono fun _ e => e.add Point.k)
  r := ((ha.r.add hb.r).sub hc.r).congr_of_eventuallyEq (h.mono fun _ e => e.add Point.r)
  l := ((ha.l.add hb.l).sub hc.l).congr_of_eventuallyEq (h.mono fun _ e => e.add Point.l)
  rad i hi z := by
    refine (((ha.rad i hi z).add (hb.rad i hi z)).sub (hc.rad i hi z)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually h] with y e
    exact e.add (fun s => s.f (√y.2) / √y.2 ^ i)

end

lemma High.run_right {n : ℕ} (hn : 2 ≤ n) {u v : ℝ → Point} {x : ℝ}
    (h : High n u x) (hv : High n v x) (r : Run v x) (he : EqOn u v (Ici x)) :
    Run u x := by
  have hp : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx := he (show x ∈ Ici x from self_mem_Ici)
  have d (f g : Point → ℝ)
      (cu : ContDiffAt ℝ n (fun t => f (u t)) x)
      (dv : HasDerivAt (fun t => f (v t)) (g (v x)) x) :
      HasDerivAt (fun t => f (u t)) (g (u x)) x := by
    have du := (cu.differentiableAt hp).hasDerivAt
    rw [hx, ← (uniqueDiffWithinAt_Ici x).eq_deriv _ du.hasDerivWithinAt
      (dv.hasDerivWithinAt.congr (fun _ ht => congrArg f (he ht)) (congrArg f hx))]
    exact du
  have dl' := d Point.l Point.dl h.l (r.focus_cont (hv.D hn).continuousAt)
  refine h.run hn ?_ ⟨d Point.q (fun s => -s.k) h.q r.dq,d Point.k Point.dk h.k r.dk,
    d Point.r (fun s => -s.l) h.r r.dr,h.l.continuousAt,fun _ => dl'⟩ dl'
  refine ⟨fun z _ => (h.f z).differentiableAt hp,fun z hz => ?_⟩
  have eq : EqOn (fun r => (u r.1).f r.2) (fun r => (v r.1).f r.2) (Ici x ×ˢ univ) :=
    fun y ht => congrArg (fun s : Point => s.f y.2) (he ht.1)
  have hd : UniqueDiffWithinAt ℝ (Ici x ×ˢ univ) (x,z) :=
    (uniqueDiffWithinAt_Ici x).prod uniqueDiffWithinAt_univ
  rw [← fderivWithin_eq_fderiv hd ((h.f z).differentiableAt hp),
    fderivWithin_congr eq (eq ⟨self_mem_Ici,trivial⟩),
    fderivWithin_eq_fderiv hd (r.ray.diff z hz),hx,r.ray.trans z hz]

end Point

lemma State.Run.shift {g : ℝ → State} {x y : ℝ} (h : State.Run g (x-y)) :
    State.Run (fun t => g (t-y)) x :=
  ⟨h.ok,h.cont.comp (f := fun t => t-y) (continuousAt_id.sub continuousAt_const),
    h.point.shift,shift_deriv h.da,fun hn => shift_deriv (h.db hn)⟩

lemma State.silent {g h : ℝ → State} {u v : ℝ} (he : g u = h u)
    (hg : ∀ t ∈ uIcc u v, State.Run g t ∧ (g t).b = 0)
    (hh : ∀ t ∈ uIcc u v, State.Run h t ∧ (h t).b = 0) :
    g v = h v :=
  State.unique_cut (fun _ ht => (hg _ ht).1) (fun _ ht => (hh _ ht).1) he
    (fun _ hx _ _ ht => (hg _ (uIcc_subset_uIcc hx right_mem_uIcc (uIoo_subset_uIcc_self ht))).2)
    (fun _ hx _ _ ht => (hh _ (uIcc_subset_uIcc hx right_mem_uIcc (uIoo_subset_uIcc_self ht))).2)

namespace Track

variable (T : Track)

def interior (p : Plane) := T.L.incoming (T.path p.1)

def post (p : Plane) (y : ℝ) := T.crest p (y - T.c p.1)

/-- Joined profile in the I chart. -/
def main (p : Plane) (y : ℝ) :=
  if y ≤ T.c p.1 then T.interior p y else (T.post p y).o

variable {T} {p : Plane} {y : ℝ}

lemma main_left (hy : y ≤ T.c p.1) : T.main p y = T.interior p y := ite_eq_left hy

lemma post_base (T : Track) (p : Plane) : T.post p (T.c p.1) = T.peak p.1 := by
  rw [post,sub_self,T.crest_zero]

lemma main_base (T : Track) (p : Plane) : T.main p (T.c p.1) = (T.peak p.1).o :=
  (main_left le_rfl).trans (T.good p.1).peak_eq

lemma main_right (hy : T.c p.1 ≤ y) : T.main p y = (T.post p y).o := by
  rcases hy.eq_or_lt with rfl|h
  · rw [main_base,post_base]
  · exact ite_eq_right h.not_ge

lemma interior_low (hy : y ≤ T.c p.1) :
    Point.Low T.n (Function.uncurry T.interior) (p,y) :=
  ((T.good p.1).low hy).comp (f := fun r : Space => (T.path r.1.1,r.2)) (y := (p,y))
    ((T.cd.comp_contDiffAt _ contDiffAt_fst.fst).prodMk contDiffAt_snd)

lemma interior_high (hy : y ≤ T.c p.1) (hk : T.κ p.1 < Wave.tiny T.n) :
    Point.High T.n (Function.uncurry T.interior) (p,y) :=
  ((T.good p.1).high hy (fun _ => hk)).comp
    (f := fun r : Space => (T.path r.1.1,r.2)) (y := (p,y))
    ((T.cd.comp_contDiffAt _ contDiffAt_fst.fst).prodMk contDiffAt_snd)

lemma c_space (T : Track) (z : Space) : ContDiffAt ℝ T.n (fun r => T.c r.1.1) z :=
  (T.c_cd z.1.1).comp (f := fun r : Space => r.1.1) z contDiffAt_fst.fst

def Over (T : Track) (p : Plane) (y : ℝ) := T.Reach p (y-T.c p.1)

lemma over_base (T : Track) (p : Plane) : T.Over p (T.c p.1) := by
  rw [Over, sub_self]; exact T.reach_zero p

namespace Over

lemma reach (h : T.Over p y) : T.Reach p (y-T.c p.1) := h

lemma ev (h : T.Over p y) : ∀ᶠ r in 𝓝 (p,y), T.Over r.1 r.2 := by
  have g := (T.c_space (p,y)).continuousAt
  exact (continuousAt_fst.prodMk (continuousAt_snd.sub g)).eventually h.reach.eventually

lemma high (h : T.Over p y) :
    State.High T.n (Function.uncurry T.post) (p,y) :=
  h.reach.high.comp (f := fun r : Space => (r.1,r.2-T.c r.1.1)) (y := (p,y))
    (contDiffAt_fst.prodMk (contDiffAt_snd.sub (T.c_space _)))

lemma run (h : T.Over p y) : State.Run (T.post p) y := h.reach.run.shift

lemma silent (h : T.Over p y) (hy : y ≤ T.c p.1) : (T.post p y).b = 0 :=
  h.reach.b_zero (sub_nonpos.mpr hy)

end Over

lemma silent (h : volumeFactor p = 0) : (T.post p y).b = 0 := by
  change T.b 0 (T.arg p (y - T.c p.1)) = 0
  rw [b,factor,weight]
  rw [show (T.arg p _).1.1 = p from rfl,h,zero_mul,zero_mul,zero_smul]

/-- Agreement on the right with the interior continuation when the
secondary is off. -/
private lemma silent_right (hy : T.c p.1 ≤ y)
    (hv : volumeFactor p = 0)
    (hp : ∀ x ∈ uIcc (T.c p.1) y, T.Over p x ∧ T.L.tip.Here (T.path p.1) x) :
    (T.post p y).o = T.interior p y := by
  have hl : T.L.base (T.path p.1) ≤ T.c p.1 := (T.good p.1).lt.le
  have e : T.post p y = T.L.tip.front (T.path p.1) y := by
    refine State.silent (u := T.c p.1) (T.post_base p)
      (fun x hx => ⟨(hp x hx).1.run,silent hv⟩)
      (fun x hx => ⟨(hp x hx).2.run_pos rfl, (hp x hx).2.b_zero ?_ (T.peak_q p.1)⟩)
    rw [uIcc_of_le hy] at hx
    exact Icc_subset_uIcc ⟨hl,hx.1⟩
  rw [e]
  exact ((T.good p.1).point_eq (hl.trans hy)).symm

lemma tube {P : Plane → ℝ → Prop}
    (h : ∀ᶠ r in 𝓝 (p,T.c p.1), P r.1 r.2) :
    ∀ᶠ r in 𝓝 (p,T.c p.1), ∀ x ∈ uIcc (T.c r.1.1) r.2, P r.1 x := by
  refine ev_seg (T.c_space _).continuousAt continuousAt_snd ?_
  intro s hs
  have : s = T.c p.1 := by simpa using hs
  subst s
  exact ev_fst_snd _ h

private lemma ev_silent (T : Track) (p : Plane) :
    ∀ᶠ r in 𝓝 (p,T.c p.1), T.c r.1.1 ≤ r.2 → volumeFactor r.1 = 0 →
      (T.post r.1 r.2).o = T.interior r.1 r.2 := by
  have ht : ∀ᶠ r in 𝓝 (p,T.c p.1), T.L.tip.Here (T.path r.1.1) r.2 :=
    (((T.cd.continuous.comp continuous_fst.fst).prodMk continuous_snd).continuousAt (x := (p,T.c p.1))).eventually
      (T.good p.1).hit.here.eventually

  filter_upwards [tube (P := fun q y => T.Over q y ∧ T.L.tip.Here (T.path q.1) y)
    ((T.over_base p).ev.and ht)] with r hr
  exact fun hy hv => silent_right hy hv hr

private def reset (p : Plane) := (p.1,(0:ℝ))
private def resetY (r : Space) := (reset r.1,r.2)

private lemma resetY_cd (T : Track) : ContDiff ℝ T.n resetY :=
  (contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd

private lemma ev_blend (T : Track) (p : Plane) :
    ∀ᶠ r in 𝓝 (p,T.c p.1),
      Blend (T.main r.1 r.2) (T.interior r.1 r.2) (T.post r.1 r.2).o
        (T.post (reset r.1) r.2).o := by
  have c := T.resetY_cd.continuous.continuousAt (x := (p,T.c p.1))
  filter_upwards [tube (T.over_base p).ev,
      c.eventually (tube (T.over_base (reset p)).ev),
      c.eventually (T.ev_silent (reset p))] with r hp hz hs
  rcases le_total r.2 (T.c r.1.1) with hy|hy
  · refine .inl ⟨main_left hy,congrArg State.o ?_⟩
    refine State.silent (g := T.post r.1) (h := T.post (reset r.1)) (u := T.c r.1.1)
      ((T.post_base r.1).trans (T.post_base (reset r.1)).symm) ?_
      (fun x hx => ⟨(hz x hx).run,silent (volume_zero _)⟩)
    exact fun x hx => ⟨(hp x hx).run,(hp x hx).silent (by rw [uIcc_of_ge hy] at hx; exact hx.2)⟩
  · exact .inr ⟨main_right hy,(hs hy (volume_zero _)).symm⟩

lemma high_base (hk : T.κ p.1 < Wave.tiny T.n) :
    Point.High T.n (Function.uncurry T.main) (p,T.c p.1) :=
  (interior_high le_rfl hk).blend (T.over_base p).high.point
    ((T.over_base (reset p)).high.point.comp (f := resetY) (y := (p,T.c p.1))
      T.resetY_cd.contDiffAt) (T.ev_blend p)

private lemma ev_same (hy : y ≤ T.c p.1) (he : y = T.c p.1 → ¬ T.κ p.1 < Wave.tiny T.n) :
    Function.uncurry T.main =ᶠ[𝓝 (p,y)] Function.uncurry T.interior := by
  rcases hy.eq_or_lt with rfl|h
  · have hs : p.1 < 1 := lt_of_not_ge fun hn => he rfl (T.narrow _ hn)
    filter_upwards [continuousAt_fst.fst.eventually (gt_mem_nhds hs),T.ev_silent p] with r hr g
    rcases le_total r.2 (T.c r.1.1) with h|h
    · exact main_left h
    · exact (main_right h).trans (g h (volume_early hr.le))
  exact (continuousAt_snd.eventually_lt (T.c_space (p,y)).continuousAt h).mono
    (fun _ g => main_left g.le)

private lemma ev_post (hy : T.c p.1 < y) :
    Function.uncurry T.main =ᶠ[𝓝 (p,y)] Function.uncurry (fun u x => (T.post u x).o) :=
  ((T.c_space (p,y)).continuousAt.eventually_lt continuousAt_snd hy).mono
    (fun _ g => main_right g.le)

/-! ### Joined domain in chart I -/

def HereI (T : Track) (p : Plane) (y : ℝ) := T.c p.1 < y → T.Over p y

namespace HereI

lemma high (h : T.HereI p y) (hk : T.κ p.1 < Wave.tiny T.n) :
    Point.High T.n (Function.uncurry T.main) (p,y) := by
  rcases lt_trichotomy y (T.c p.1) with hy|rfl|hy
  · exact (interior_high hy.le hk).congr (ev_same hy.le (fun e => (hy.ne e).elim))
  · exact high_base hk
  · exact (h hy).high.point.congr (ev_post hy)

lemma low (h : T.HereI p y) : Point.Low T.n (Function.uncurry T.main) (p,y) := by
  by_cases hk : T.κ p.1 < Wave.tiny T.n
  · exact (h.high hk).low T.order
  rcases le_or_gt y (T.c p.1) with hy|hy
  · exact (interior_low hy).congr (ev_same hy (fun _ => hk))
  · exact ((h hy).high.point.low T.order).congr (ev_post hy)

lemma run (h : T.HereI p y) : Point.Run (T.main p) y := by
  rcases lt_or_ge (T.c p.1) y with hy|hy
  · exact (h hy).run.point.congr (section_eq (ev_post hy))
  by_cases e : y = T.c p.1 → ¬ T.κ p.1 < Wave.tiny T.n
  · have g : Point.Run (T.interior p) y := (T.good p.1).run hy
    exact g.congr (section_eq (ev_same hy e))
  obtain ⟨rfl,hk⟩ := Classical.not_imp.mp e
  have g := T.over_base p
  have c : ContDiffAt ℝ T.n (fun y => (p,y)) (T.c p.1) := contDiffAt_const.prodMk contDiffAt_id
  exact ((h.high (not_not.mp hk)).comp (f := fun y => (p,y)) c).run_right T.order
    (g.high.point.comp (f := fun y => (p,y)) c) g.run.point (fun _ => main_right)

lemma lock (h : T.HereI p y) : (T.main p y).Lock := by
  rcases le_or_gt y (T.c p.1) with hy|hy
  · rw [main_left hy]
    exact ((T.good p.1).point hy).lock
  rw [main_right hy.le]
  exact (h hy).reach.lock

lemma q_pos (h : T.HereI p y) (hy : T.c p.1 < y) : 0 < (T.main p y).q := by
  rw [main_right hy.le]
  exact (h hy).reach.qpos (sub_pos.mpr hy)

lemma q_bound (h : T.HereI p y) (hy : -4 ≤ y) : |(T.main p y).q| ≤ 20 := by
  rcases le_or_gt y (T.c p.1) with hc|hc
  · rw [main_left hc,interior]
    have g := (T.good p.1).inbound.interior ⟨hy,hc⟩
    rw [abs_of_nonpos g.q]
    rarith [g.q_lower]
  rw [abs_of_pos (h.q_pos hc),main_right hc.le]
  exact (h hc).run.ok.zone.2.le

open Radial in
lemma gas (h : T.HereI p y) {z : ℝ} (hz : 0 < z) :
    0 < (T.main p y).f z ↔ energy (T.main p y).q z ∈ T.first p.1 ∨
      - energy (T.main p y).q z ∈ sec p := by
  rcases le_or_gt y (T.c p.1) with hc|hc
  · rw [main_left hc,interior,(T.good p.1).gas hc hz]
    have hp := energy_pos ((T.good p.1).q hc) hz
    exact (or_iff_left (fun hn => by rarith [hp,(sec_sub p hn).1])).symm
  rw [main_right hc.le,post]
  have hp := (h hc).reach.qpos (sub_pos.mpr hc)
  rw [(h hc).reach.run.ok.gas_positive hp.le hz,occ_a,occ_b _ _ _ hp]

end HereI
end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
