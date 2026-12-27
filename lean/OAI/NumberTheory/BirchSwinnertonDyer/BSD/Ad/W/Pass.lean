module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.DiskBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk

/-!
# Passing the W system through ultralimits

We use uniform constants on each fixed surface. Solutions on moving
hole data converge also at moving points. For continuous real-valued surface functions,
moving-point convergence implies uniform convergence on compacta
and continuity of the limit, so passes through circle averages
and through subharmonicity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

variable {I : Type*} (l : Ultrafilter I)
local notation "ℓ" => (l : Filter I)

section
variable {R : Type*} [MetricSpace R]
variable {u : Set R} {f : R → ℝ} {g : I → R → ℝ}

/-- Equicontinuity from a moving-point limit. Indeed, for almost all i,
continuity gives a positive radius of control at x. The moving-point
limit upgrades this to a common positive radius. -/
lemma uniform_radius {x : R} {b : ℝ}
    (hc : ∀ i, ContinuousAt (g i) x)
    (hm : ∀ y : I → R, Tendsto y ℓ (𝓝 x) →
      Tendsto (fun i => g i (y i)) ℓ (𝓝 b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ᶠ i in ℓ, ∀ z, dist z x < r → dist (g i z) b < ε := by
  by_contra! h
  let : Nonempty R := ⟨x⟩
  have hgood := (hm (fun _ => x) tendsto_const_nhds).eventually (ball_mem_nhds b hε)
  have choose_y (i : I) (hx : g i x ∈ ball b ε)
      (hne : ∃ z, ε ≤ dist (g i z) b) :
      ∃ y, ε ≤ dist (g i y) b ∧ ∀ z, ε ≤ dist (g i z) b →
        dist y x < 2 * dist z x := by
    let s := (dist · x) '' {z | ε ≤ dist (g i z) b}
    have hs : s.Nonempty := image_nonempty.mpr hne
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((hc i).preimage_mem_nhds
      (isOpen_ball.mem_nhds hx))
    have low : r ∈ lowerBounds s := by
      rintro _ ⟨z,hz,rfl⟩
      exact le_of_not_gt fun h => not_lt_of_ge (show ε ≤ _ from hz) (hr' h)
    obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := exists_lt_of_csInf_lt hs
      (show sInf s < 2*sInf s by linarith [le_csInf hs low])
    exact ⟨y,hy,fun z hz => hy'.trans_le <|
      mul_le_mul_of_nonneg_left (csInf_le ⟨r,low⟩ ⟨z,hz,rfl⟩) (by norm_num)⟩
  choose! y hy hy' using choose_y
  have tend : Tendsto y ℓ (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [h (r/2) (by positivity), hgood] with i hi hx
    obtain ⟨z,hz,hz'⟩ := hi
    linarith [hy' i hx ⟨z,hz'⟩ z hz']
  obtain ⟨i,hi,hx,hb⟩ := ((h 1 one_pos).and (hgood.and
    ((hm _ tend).eventually (ball_mem_nhds b hε)))).exists
  obtain ⟨z,_,hz⟩ := hi
  exact not_lt_of_ge (hy i hx ⟨z,hz⟩) hb

lemma continuousOfMoving (hc : ∀ i, ∀ x ∈ u, ContinuousAt (g i) x)
    (hm : ∀ x ∈ u, ∀ y : I → R, Tendsto y ℓ (𝓝 x) →
      Tendsto (fun i => g i (y i)) ℓ (𝓝 (f x))) :
    ContinuousOn f u := by
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨r,hr,h⟩ := uniform_radius l (fun i => hc i x hx) (hm x hx) (ε/2) (by positivity)
  refine ⟨r,hr,fun {z} hz hz' => ?_⟩
  have ht := (hm z hz (fun _ => z) tendsto_const_nhds).dist tendsto_const_nhds (b:=f x)
  exact lt_of_le_of_lt (le_of_tendsto ht (h.mono fun _ hi => (hi z hz').le)) (by linarith)

lemma uniformOfMoving (hu : IsCompact u)
    (hc : ∀ i, ∀ x ∈ u, ContinuousAt (g i) x)
    (hm : ∀ x ∈ u, ∀ y : I → R, Tendsto y ℓ (𝓝 x) →
      Tendsto (fun i => g i (y i)) ℓ (𝓝 (f x))) :
    TendstoUniformlyOn g f ℓ u := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra! h
  obtain ⟨y,hy⟩ := h.choice
  obtain ⟨x,hx,ht⟩ := hu.ultrafilter_le_nhds' (l.map y) (eventually_and.mp hy).1
  change Tendsto y ℓ (𝓝 x) at ht
  have hf := (continuousOfMoving l hc hm x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,(eventually_and.mp hy).1⟩)
  have := ge_of_tendsto (hf.dist (hm x hx _ ht)) (eventually_and.mp hy).2
  simp [not_le.mpr hε] at this

end

namespace Pass

variable {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, CAT0 (X i)] [∀ i, CompleteSpace (X i)] [∀ i, WSpace (X i)]
  (o : ∀ i, X i)
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

/-- `coord x i` occurs at pointed stage i. -/
def coord {l : Ultrafilter I} {o : ∀ i, X i} (x : ι → UL l o) (i : I) : ι → X i :=
  fun a => (x a).repr i

variable (H : Config S ι)

/-- Raw limit solver. -/
def play (x : ι → UL l o) (z : S) : UL l o :=
  UL.mk l o fun i => solve H (coord x i) z

def cost (x : ι → UL l o) : ℝ :=
  limUnder ℓ fun i => j H (coord x i)

lemma budget {κ : Type*} [Finite κ] {d : ℝ} {v : κ → I → ℝ} {a : κ → ℝ}
    (h : ∀ k, Tendsto (v k) ℓ (𝓝 (a k))) (ha : ∀ k, a k ≤ d) :
    ∃ b : I → ℝ, Tendsto b ℓ (𝓝 d) ∧ ∀ i k, v k i ≤ b i := by
  classical
  let := Fintype.ofFinite κ
  refine ⟨fun i => d + ∑ k, |v k i - a k|, ?_, ?_⟩
  · simpa using ((tendsto_const_nhds (x:=d)).add (tendsto_finsetSum Finset.univ fun k _ =>
      ((h k).sub_const (a k)).abs))
  · intro i k
    have := Finset.single_le_sum (f := fun k => |v k i - a k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [le_abs_self (v k i - a k), ha k]

variable {l o}
variable {x : ι → UL l o} {y : ∀ i, ι → X i}

local notation "base" => (0 : UL l o)

omit [∀ i, CAT0 (X i)] [∀ i, CompleteSpace (X i)] [∀ i, WSpace (X i)] [Nonempty ι] in
lemma bounded (hy : ∀ a, (x a).Rep (fun i => y i a)) :
    ∃ D, ∀ᶠ i in ℓ, ∀ a, dist (y i a) (o i) ≤ D := by
  obtain ⟨d,hd⟩ := (finite_range (fun a => dist (x a) base)).bddAbove
  exact ⟨d+1,eventually_all.mpr fun a =>
    ((hy a).dist_lim UL.rep_zero).eventually (ge_mem_nhds
      ((hd (mem_range_self a)).trans_lt (lt_add_one _)))⟩

lemma rep_play (hy : ∀ a, (x a).Rep (fun i => y i a)) (z : S) :
    (play l o H x z).Rep (fun i => solve H (y i) z) := by
  have hbd : UL.Bd l o (fun i => solve H (coord x i) z) := by
    obtain ⟨D,hD⟩ := bounded (y:=coord x) (fun a => (x a).rep)
    refine ⟨D, hD.mono fun i hi => ?_⟩
    simpa using solve_close H (y:=fun _ => o i) hi z
  obtain ⟨d,hd,h⟩ := budget l (fun a => (hy a).dist_lim (x a).rep)
    (d:=0) (fun a => by simp)
  exact hbd.rep.of_le hd (Eventually.of_forall fun i => solve_close H (h i) z)

variable {H}
variable {C δ : ℝ} (hr : ∀ i, Regular (X i) H C δ)
include hr

lemma rep_move (hy : ∀ a, (x a).Rep (fun i => y i a))
    {z : S} {p : I → S} (hp : Tendsto p ℓ (𝓝 z)) :
    (play l o H x z).Rep (fun i => solve H (y i) (p i)) := by
  obtain ⟨D,hD⟩ := bounded hy
  exact (rep_play H hy z).of_le
    (r := fun i => C * D * dist (p i) z)
    (by simpa using (hp.dist (tendsto_const_nhds (x:=z))).const_mul (C*D))
    (hD.mono fun i hi => (hr i).lip _ _ _ hi _ _)

lemma lim_cost (hy : ∀ a, (x a).Rep (fun i => y i a)) :
    Tendsto (fun i => j H (y i)) ℓ (𝓝 (cost l o H x)) := by
  obtain ⟨D₁,hD₁⟩ := bounded (y:=coord x) (fun a => (x a).rep)
  have h : Tendsto (fun i => j H (coord x i)) ℓ (𝓝 (cost l o H x)) := by
    apply tendsto_nhds_limUnder
    obtain ⟨p,_,hp⟩ := (isCompact_closedBall (0:ℝ) (feeConstant H C δ * D₁^2))
      |>.ultrafilter_le_nhds' (l.map (fun i => j H (coord x i)))
        (hD₁.mono (q:=fun i => j H (coord x i) ∈ closedBall (0:ℝ) (feeConstant H C δ * D₁^2))
          (fun i hi => by simpa [mem_closedBall,Real.dist_eq] using abs_j_le (hr i) hi))
    exact ⟨p,hp⟩
  obtain ⟨D₂,hD₂⟩ := bounded hy
  obtain ⟨d,hd,h'⟩ := budget l (fun a => (x a).rep.dist_lim (hy a))
    (d:=0) (fun a => by simp)
  have hd' : Tendsto (fun i => feeConstant H C δ * max D₁ D₂ * d i) ℓ (𝓝 0) := by
    simpa using hd.const_mul (feeConstant H C δ * max D₁ D₂)
  apply h.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd'
  filter_upwards [hD₁,hD₂] with i h₁ h₂
  exact dist_j_le (hr i) (fun a => (h₁ a).trans (le_max_left ..))
    (fun a => (h₂ a).trans (le_max_right ..)) (h' i)

omit hr in
lemma mean_move {c : ℂ} {r : ℝ} {f : ℂ → ℝ} {g : I → ℂ → ℝ}
    (hc : ∀ i, ∀ z ∈ sphere c |r|, ContinuousAt (g i) z)
    (hm : ∀ z ∈ sphere c |r|, ∀ p : I → ℂ, Tendsto p ℓ (𝓝 z) →
      Tendsto (fun i => g i (p i)) ℓ (𝓝 (f z))) :
    Tendsto (fun i => Real.circleAverage (g i) c r) ℓ (𝓝 (Real.circleAverage f c r)) :=
  (Mean.mk' (continuousOfMoving l hc hm)).tendsto
    (.of_forall fun i => Mean.mk' fun z hz => (hc i z hz).continuousWithinAt)
    (uniformOfMoving l (isCompact_sphere ..) hc hm)

lemma frozen_move (x x' : ι → UL l o) {t} (ht : t ∈ Ioo 0 δ) (a) :
    Tendsto (fun i => frozen H (coord x i) (coord x' i) (solve H (coord x i)) t a) ℓ
      (𝓝 (frozen H x x' (play l o H x) t a)) := by
  have hm (z) (hz : z ∈ sphere (0:ℂ) |Real.exp t|) :
      ContinuousAt (H.hole a).map z := by
    rw [abs_of_pos (Real.exp_pos _)] at hz
    obtain ⟨i,_⟩ := (Eventually.of_forall (f:=ℓ) fun _ => True.intro).exists
    exact (H.hole a).map.continuousAt
      (((hr i).room.mono (Real.exp_le_exp.mpr ht.2.le)).domain a (sphere_subset_closedBall hz))
  refine Tendsto.const_mul _ (mean_move ?_ ?_)
  · intro i z hz
    have hc := (solve_lip H (coord x i)).choose_spec.continuous.continuousAt.comp (hm z hz)
    exact ((continuousAt_const.dist hc).pow 2).sub ((continuousAt_const.dist hc).pow 2)
  · intro z hz p hp
    have h := rep_move hr (y:=coord x) (fun a => (x a).rep) ((hm z hz).tendsto.comp hp)
    exact (((x' a).rep.dist_lim h).pow 2).sub (((x a).rep.dist_lim h).pow 2)

variable (l o)

def solver : Solver (UL l o) H where
  solve := play l o H
  j := cost l o H
  eq_disk x a z hz :=
    (rep_play H (y:=coord x) (fun a => (x a).rep) z).unique
      ((x a).rep.congr (Eventually.of_forall fun i => (solve_disk H (coord x i) a hz).symm))
  solve_const x := funext fun z =>
    (rep_play H (y:=fun i _ => x.repr i) (fun _ => x.rep) z).unique
      (x.rep.congr (Eventually.of_forall fun i => by simp))
  j_const x := by
    have h := lim_cost hr (y:=fun i _ => x.repr i) (x:=fun _ => x) (fun _ => x.rep)
    simpa using (tendsto_nhds_unique h (by simp : Tendsto _ ℓ (𝓝 (0:ℝ))))

lemma regular : (solver l o hr).Regular C δ := by
  let := Fintype.ofFinite ι
  obtain ⟨i,_⟩ := (Eventually.of_forall (f:=ℓ) fun _ => True.intro).exists
  refine ⟨(hr i).c_pos,(hr i).pos,(hr i).room,?_,?_⟩
  · intro x p D hx s t
    obtain ⟨b,hb,h⟩ := budget l (fun a => (x a).rep.dist_lim p.rep) hx
    exact le_of_tendsto_of_tendsto'
      ((rep_play H (y:=coord x) (fun a => (x a).rep) s).dist_lim
        (rep_play H (y:=coord x) (fun a => (x a).rep) t))
      ((hb.const_mul C).mul_const _) (fun i => (hr i).lip _ _ _ (h i) s t)
  · intro x y p D d hx hy hd t ht
    obtain ⟨b₁,hb₁,h₁⟩ := budget l (fun a => (x a).rep.dist_lim p.rep) hx
    obtain ⟨b₂,hb₂,h₂⟩ := budget l (fun a => (y a).rep.dist_lim p.rep) hy
    obtain ⟨b,hb,h⟩ := budget l (fun a => (x a).rep.dist_lim (y a).rep) hd
    have hD : Tendsto (fun i => max (b₁ i) (b₂ i)) ℓ (𝓝 D) := by simpa using hb₁.max hb₂
    have hc (x : ι → UL l o) := lim_cost hr (y:=coord x) (fun a => (x a).rep)
    rw [finsum_eq_sum_of_fintype]
    refine le_of_tendsto_of_tendsto' ((hc y).sub (hc x))
      ((tendsto_finsetSum Finset.univ fun a _ => frozen_move hr x y ht a).add
        ((((hb.mul hD).mul_const t).add ((hb.pow 2).div_const t)).const_mul C)) ?_
    intro i
    have hh := (hr i).cost (coord x i) (coord y i) (p.repr i) _ _
      (fun a => (h₁ i a).trans (le_max_left _ (b₂ i)))
      (fun a => (h₂ i a).trans (le_max_right ..))
      (h i) t ht
    rw [finsum_eq_sum_of_fintype] at hh
    exact hh

omit hr

private lemma disk_mean {z : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : SubOn f (closedBall z r)) :
    f z ≤ Real.circleAverage f z r :=
  (hf.mono ball_subset_closedBall).le_average hf.continuousOn hr

lemma subOfMoving {R : Type} [MetricSpace R] [Surface R] {z : R}
    {f : R → ℝ} {g : I → R → ℝ}
    (h : ∀ᶠ x in 𝓝 z, ∀ i, SubAt (g i) x)
    (hm : ∀ᶠ x in 𝓝 z, ∀ y : I → R, Tendsto y ℓ (𝓝 x) →
      Tendsto (fun i => g i (y i)) ℓ (𝓝 (f x))) :
    SubAt f z := by
  obtain ⟨u,huz,hh⟩ := eventually_iff_exists_mem.mp (h.and hm)
  have hc := continuousOfMoving l
    (fun i x hx => ((hh x hx).1 i).continuousAt) (fun x hx => (hh x hx).2)
  filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr huz)] with x hx
  refine ⟨hc.continuousAt hx, ?_⟩
  rintro p w hp rfl
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hp.eventually.and (hp.continuousAt.eventually hx))
  have hs (i) : SubOn (g i ∘ p) (ball w δ) := fun _ hw =>
    (((hh _ (hd hw).2).1 i).comp (hd hw).1)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hsub := closedBall_subset_ball hr.2 (α:=ℂ) (x:=w)
  have hsph : sphere w |r| ⊆ ball w δ :=
    (by rw [abs_of_pos hr.1]; exact sphere_subset_closedBall :
      sphere w |r| ⊆ closedBall w r).trans hsub
  exact le_of_tendsto_of_tendsto'
    ((hh _ hx.self_of_nhds).2 (fun _ => p w) tendsto_const_nhds)
    (mean_move
      (fun i z hz => (hs i _ (hsph hz)).continuousAt)
      (fun z hz y hy => (hh _ (hd (hsph hz)).2).2
        (p ∘ y) ((hd (hsph hz)).1.continuousAt.tendsto.comp hy)))
    (fun i => disk_mean hr.1 ((hs i).mono hsub))


variable (unif : ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config S ι), ∃ C δ, ∀ i, Regular (X i) H C δ)

include unif

def unifC (H : Config S ι) : ℝ := (unif H).choose
def unifD (H : Config S ι) : ℝ := (unif H).choose_spec.choose
lemma reg (H : Config S ι) : ∀ i, Regular (X i) H (unifC unif H) (unifD unif H) :=
  (unif H).choose_spec.choose_spec

@[instance_reducible] def system : WSpace (UL l o) where
  solver H := solver l o (reg unif H)
  regular H := ⟨_,_,regular l o (reg unif H)⟩
  insertion H _ _ _ e x :=
    le_of_tendsto_of_tendsto'
      (lim_cost (reg unif (H.reindex e)) (x:=x ∘ e) (y:=fun i => coord x i ∘ e)
        (fun b => (x (e b)).rep))
      (lim_cost (reg unif H) (y:=coord x) (fun a => (x a).rep))
      (fun _ => j_reindex_le _ _ _)
  comparison := by
    intro S _ _ _ _ _ _ _ _ H T _ _ _ _ _ _ _ _ G x y p q z hp hfp hq hfq
    refine subOfMoving l
      (g:=fun i w => dist (solve H (coord x i) (p w)) (solve G (coord y i) (q w))) ?_ ?_
    · filter_upwards [hp.eventually, hp.continuousAt.eventually (H.open_free.mem_nhds hfp),
        hq.eventually, hq.continuousAt.eventually (G.open_free.mem_nhds hfq)]
        with w hp hfp hq hfq i
      exact WSpace.comparison H G _ _ p q w hp hfp hq hfq
    · filter_upwards [hp.eventually,hq.eventually] with w hp hq b hb
      exact (rep_move (reg unif H) (y:=coord x) (fun a => (x a).rep)
        (hp.continuousAt.tendsto.comp hb)).dist_lim
        (rep_move (reg unif G) (y:=coord y) (fun a => (y a).rep)
          (hq.continuousAt.tendsto.comp hb))
  jensen := by
    intro S _ _ _ _ _ _ _ _ H T _ _ _ _ _ _ _ _ G x z hz
    refine subOfMoving l
      (g:=fun i w => j H (fun a => solve G (coord (x a) i) w)) ?_ ?_
    · filter_upwards [G.open_free.mem_nhds hz] with w hw i
      exact WSpace.jensen H G _ _ hw
    · exact .of_forall fun _ _ hb => lim_cost (reg unif H) (fun a =>
        rep_move (reg unif G) (y:=coord (x a)) (fun k => (x a k).rep) hb)

lemma exists_ul :
    ∃ _ : WSpace (UL l o), ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι]
      (H : Config S ι) (x : ι → UL l o) (y : ∀ i, ι → X i),
      (∀ a, (x a).Rep (fun i => y i a)) →
        (∀ z, (solve H x z).Rep (fun i => solve H (y i) z)) ∧
        Tendsto (fun i => j H (y i)) ℓ (𝓝 (j H x)) :=
  ⟨system l o unif, fun H _ _ hy => ⟨rep_play H hy, lim_cost (reg unif H) hy⟩⟩

end Pass

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
