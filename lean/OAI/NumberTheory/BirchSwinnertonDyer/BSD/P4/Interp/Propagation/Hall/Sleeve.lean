module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hall

/-!
Cusps over punctures, with bounded safe base and moves around the collar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic
open BasisRatio Metric
namespace Propagation
variable {T : Tower} {S U : DivTable T} {τ : Emb}
namespace Hall
variable (H : Hall T τ)


structure Sleeve (S : DivTable T) where
  v : ℂ → T.C.pt τ
  κ : ℂ → H.D
  plot : IsPlot H.p κ half
  eqn : ∀ z ∈ half, H.foot (κ z) = v (Complex.exp z)
  off : v 0 ∉ range (T.j.app τ)
  an : ∀ z ∈ ball 0 (Real.exp 1), T.C.AnalyticPtAt v z
  spread : ∀ z ∈ ball 0 (Real.exp 1), map v (𝓝 z) = 𝓝 (v z)
  clear : ∀ z ∈ ball 0 (Real.exp 1), On S.low (v z)

lemma convex_half : Convex ℝ half := convex_halfSpace_lt Complex.reLm.isLinear 1
lemma zero_half : (0:ℂ) ∈ half := (zero_lt_one (α:=ℝ))

lemma exp_mem {z} (hz : z ∈ half) : Complex.exp z ∈ ball 0 (Real.exp 1) :=
  mem_ball_zero_iff.mpr ((mem_half z).mp hz)

lemma sleeve (S : DivTable T) {x} (hx : x ∉ range (T.j.app τ)) :
    ∃ l : H.Sleeve S, l.v 0 = x := by
  have := T.hausC τ
  have hg := S.on_low (x:=x) (fun a e => hx ⟨_,((S.here_eq τ a).symm.trans e.symm)⟩)
  obtain ⟨v,h0,hv⟩ := chart (inter_mem ((on_open S.low τ).mem_nhds hg)
    ((H.finite_compl.sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds
      (by simp))) (Real.exp_pos 1)
  have hm (z : ℂ) (hz : z ∈ half) : v (Complex.exp z) ∈ range (T.j.app τ) := by
    obtain ⟨-,⟨-,he⟩,hn,-⟩ := hv _ (exp_mem hz)
    by_contra h
    exact he ⟨h,fun e => Complex.exp_ne_zero _ (hn e)⟩
  obtain ⟨y,hy⟩ := H.below (hm _ zero_half)
  obtain ⟨κ,hp,_,he⟩ := H.via (fun z hz => (hv _ (exp_mem hz)).1.comp
    (analyticAt_id.cexp)) convex_half hm isOpen_half zero_half hy.symm
  exact ⟨⟨v,κ,hp,fun _ hz => he hz,h0.symm ▸ hx,
    fun z hz => (hv z hz).1,fun z hz => (hv z hz).2.2.2,fun z hz => (hv z hz).2.1.1⟩,h0⟩

namespace Sleeve
variable {H} (l : H.Sleeve S)

def safe := l.v '' closedBall 0 1

lemma safe_compact : IsCompact l.safe :=
  (isCompact_closedBall ..).image_of_continuousOn
    fun z hz => (l.an z (closedBall_subset_ball (Real.one_lt_exp_iff.mpr one_pos) hz))
      |>.continuousAt.continuousWithinAt

lemma safe_clear : ∀ x ∈ l.safe, On S.low x := by
  rintro _ ⟨z,hz,rfl⟩
  exact l.clear z (closedBall_subset_ball (Real.one_lt_exp_iff.mpr one_pos) hz)

lemma safe_mem (z : ℂ) (h : z.re ≤ 0) : H.foot (l.κ z) ∈ l.safe := by
  rw [l.eqn z (show z.re < 1 from h.trans_lt one_pos)]
  exact ⟨_,by simpa [Complex.norm_exp] using h,rfl⟩

def mouth := interior (l.v '' ball 0 1)

lemma center : l.v 0 ∈ l.mouth := by
  rw [mouth,mem_interior_iff_mem_nhds,← l.spread _ (mem_ball_self (Real.exp_pos 1))]
  exact image_mem_map (ball_mem_nhds _ one_pos)

lemma through {y} (h : H.foot y ∈ l.mouth) :
    ∃ g : H.Move, ∃ X, g.val '' (l.κ '' halfDisk X) ∈ 𝓝 y := by
  obtain ⟨w,hw,e⟩ := interior_subset h
  have hw' : w ≠ 0 := by
    rintro rfl; exact l.off ⟨_,e.symm⟩
  let z := Complex.log w
  have hn : z.re < 0 := by
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr hw') (mem_ball_zero_iff.mp hw)
  have hz : z ∈ half := hn.trans one_pos
  obtain ⟨g,hg⟩ := H.thru (x:=l.κ z) (y:=y)
    (by rw [l.eqn z hz,Complex.exp_log hw',e])
  have hm := isOpen_half.mem_nhds hz
  have hκ := H.reflect (l.plot.cont.continuousAt hm) (g:=l.v ∘ Complex.exp)
    ((isOpen_half.eventually_mem hz).mono fun x hx => l.eqn x hx) (by
      rw [← map_map,(Complex.hasStrictDerivAt_exp z).map_nhds_eq (Complex.exp_ne_zero _)]
      exact l.spread _ (exp_mem hz))
  refine ⟨g,‖z‖+1,?_⟩
  rw [← hg,← g.map_nhds,← hκ]
  refine image_mem_map (image_mem_map ?_)
  filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hn),
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖z‖))]
    with x hx hx' using mem_halfDisk.mpr ⟨hx.le,hx'.le⟩

def base := l.κ '' halfDisk 10

lemma base_compact : IsCompact l.base := by
  have h : IsCompact (halfDisk 10) := (isCompact_closedBall ..).inter_left
    (isClosed_le Complex.continuous_re continuous_const)
  exact h.image_of_continuousOn (l.plot.cont.mono fun _ hz =>
    (mem_halfDisk.mp hz).1.trans_lt one_pos)

lemma shift (p : ℂ) (hp : p.re = 0) (he : Complex.exp p = 1) :
    ∃ g : H.Move, ∀ z ∈ half, g.val (l.κ (z - p)) = l.κ z := by
  have hm {z} (hz : z ∈ half) : z-p ∈ half := by
    change (z-p).re < 1
    rw [Complex.sub_re,hp,sub_zero]; exact hz
  have comm {z} (hz : z ∈ half) : H.foot (l.κ (z-p)) = H.foot (l.κ z) := by
    rw [l.eqn z hz,l.eqn _ (hm hz),Complex.exp_sub,he,div_one]
  obtain ⟨g,hg⟩ := H.thru (comm zero_half)
  have cx := l.plot.cont.comp (continuousOn_id.sub continuousOn_const)
    (show MapsTo (fun z => z-p) half half from fun _ => hm)
  have hu := H.cov.eqOn_of_comp_eqOn convex_half.isPreconnected
    (g.cont.comp_continuousOn cx) l.plot.cont
    (fun z hz => (g.fix _).trans (j_open.injective (comm hz))) zero_half hg
  exact ⟨g,fun _ hz => hu hz⟩

lemma norm_im {z : ℂ} (hz : z.re = 0) : ‖z‖ = |z.im| := by
  conv_lhs => rw [← z.re_add_im,hz]
  simp

lemma step : ∃ G : Set H.Move, G.Finite ∧ ∀ z : ℂ, z.re = 0 →
    l.κ z ∈ l.base ∨ ∃ g ∈ G, ∃ w : ℂ, w.re = 0 ∧ ‖w‖ + 1 ≤ ‖z‖ ∧ g.val (l.κ w) = l.κ z := by
  let p := 2 * Real.pi * Complex.I
  have hp : p.re = 0 := by simp [p]
  have hi : p.im = 2 * Real.pi := by simp [p]
  have he : Complex.exp p = 1 := Complex.exp_two_pi_mul_I
  obtain ⟨g,hg⟩ := l.shift p hp he
  obtain ⟨k,hk⟩ := l.shift (-p) (by simp [hp]) (by simp [Complex.exp_neg,he])
  refine ⟨{g,k},(finite_singleton k).insert _,fun z hz => ?_⟩
  rcases le_or_gt ‖z‖ 10 with h | h
  · exact Or.inl ⟨z,mem_halfDisk.mpr ⟨hz.le,h⟩,rfl⟩
  right
  have h' : z ∈ half := hz.trans_lt one_pos
  rcases le_total 0 z.im with hx|hx
  · have hy : (z-p).re = 0 := by simp [hz,hp]
    refine ⟨g,by simp,_,hy,?_,hg z h'⟩
    rw [norm_im hz,abs_of_nonneg hx] at h ⊢
    rw [norm_im hy,Complex.sub_im,hi]
    cases abs_cases (z.im - 2*Real.pi) <;> linarith [Real.two_le_pi,Real.pi_le_four]
  · have hy : (z - -p).re = 0 := by simp [hz,hp]
    refine ⟨k,by simp,_,hy,?_,hk z h'⟩
    rw [norm_im hz,abs_of_nonpos hx] at h ⊢
    rw [norm_im hy,Complex.sub_im,Complex.neg_im,hi]
    cases abs_cases (z.im - -(2*Real.pi)) <;> linarith [Real.two_le_pi,Real.pi_le_four]

end Sleeve

structure Apron (S : DivTable T) where
  sleeves : Set (H.Sleeve S)
  fin : sleeves.Finite
  bench : Set H.D
  compact : IsCompact bench
  turns : Set H.Move
  finite : turns.Finite
  local_cover : ∀ y : H.D, ∃ g : H.Move, ∃ X,
    g.val '' (bench ∪ ⋃ l ∈ sleeves, l.κ '' halfDisk X) ∈ 𝓝 y
  step : ∀ l ∈ sleeves, ∀ z : ℂ, z.re = 0 →
    l.κ z ∈ bench ∨ ∃ g ∈ turns, ∃ w : ℂ, w.re = 0 ∧ ‖w‖ + 1 ≤ ‖z‖ ∧ g.val (l.κ w) = l.κ z

lemma shield {K} (hk : IsCompact K) (h : K ⊆ range (T.j.app τ)) :
    ∃ B : Set H.D, IsCompact B ∧ K ⊆ H.foot '' interior B := by
  choose L hL hc using H.compact_mem
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x => H.foot '' interior (L x))
    (fun _ => H.local_foot.isOpenMap _ isOpen_interior) (by
      intro x hx
      obtain ⟨y,rfl⟩ := H.below (h hx)
      exact mem_iUnion.mpr ⟨y,y,mem_interior_iff_mem_nhds.mpr (hL y),rfl⟩)
  refine ⟨_,(t.finite_toSet.isCompact_biUnion fun y _ => hc y), ht.trans ?_⟩
  exact iUnion₂_subset fun y hy =>
    image_mono (interior_mono (subset_biUnion_of_mem hy))

lemma apron (S : DivTable T) {B} (hb : IsCompact B) : ∃ A : H.Apron S, B ⊆ A.bench := by
  have := T.compactC τ
  have := H.finite_compl.to_subtype
  choose k hk using fun x : ↥(range (T.j.app τ))ᶜ => H.sleeve S x.prop
  let s := range k
  have hs : s.Finite := finite_range k
  have ho : IsOpen (⋃ l ∈ s, l.mouth) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  obtain ⟨B',hb',he⟩ := H.shield ho.isClosed_compl.isCompact (by
    intro x hx
    by_contra h
    exact hx (mem_iUnion₂.mpr ⟨_,⟨⟨x,h⟩,rfl⟩,by simpa [hk] using (k ⟨x,h⟩).center⟩))
  choose G hg step using fun l : H.Sleeve S => l.step
  refine ⟨{
    sleeves := s
    fin := hs
    bench := B ∪ B' ∪ ⋃ l ∈ s, l.base
    compact := (hb.union hb').union (hs.isCompact_biUnion fun l _ => l.base_compact)
    turns := ⋃ l ∈ s, G l
    finite := hs.biUnion (fun l _ => hg l)
    local_cover := ?_
    step := fun l hl z hz => (step l z hz).imp
      (fun h => Or.inr (mem_iUnion₂.mpr ⟨l,hl,h⟩))
      (fun ⟨g,hg,h⟩ => ⟨g,mem_iUnion₂.mpr ⟨l,hl,hg⟩,h⟩)
  },fun _ h => Or.inl (Or.inl h)⟩
  intro y
  by_cases h : H.foot y ∈ ⋃ l ∈ s, l.mouth
  · obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp h
    obtain ⟨g,X,hx⟩ := l.through h
    exact ⟨g,X,mem_of_superset hx (image_mono fun a ha =>
      Or.inr (mem_iUnion₂.mpr ⟨l,hl,ha⟩))⟩
  · obtain ⟨x,hx,e⟩ := he h
    obtain ⟨g,rfl⟩ := H.thru e
    refine ⟨g,1,?_⟩
    rw [← g.map_nhds]
    exact image_mem_map (mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      fun z hz => Or.inl (Or.inl (Or.inr hz)))

variable {H}

lemma Apron.cover (A : H.Apron S) {K} (hk : IsCompact K) :
    ∃ G : Set H.Move, G.Finite ∧ ∃ X : ℝ, 1 ≤ X ∧ ∀ y ∈ K,
      ∃ g ∈ G, ∃ x, g.val x = y ∧ (x ∈ A.bench ∨
        ∃ l ∈ A.sleeves, ∃ z ∈ halfDisk X, l.κ z = x) := by
  choose g f h using A.local_cover
  obtain ⟨t,_,ht⟩ := hk.elim_nhds_subcover _ (fun x _ => h x)
  obtain ⟨b,hb⟩ := (t.finite_toSet.image f).bddAbove
  refine ⟨_,t.finite_toSet.image g,_,le_max_left 1 b,fun y hy => ?_⟩
  obtain ⟨z,hz,x,hx,rfl⟩ := mem_iUnion₂.mp (ht hy)
  refine ⟨_,⟨z,hz,rfl⟩,x,rfl,hx.imp id ?_⟩
  intro hx'
  obtain ⟨l,hl,w,hw,rfl⟩ := mem_iUnion₂.mp hx'
  exact ⟨l,hl,w,halfDisk_mono (le_max_of_le_right (hb ⟨z,hz,rfl⟩)) hw,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hall
