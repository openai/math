module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell.Visits
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Sparse shell bounds

Mn1, energy and shell hypotheses in the strong and weak placements.
We can estimate the summed jets using sparse overlap. Also the time
charge for the complementary piece (even without sparsity).
Also optical inputs: frozen polarization and grazing.
Then matching estimates, completing the ShellAPI provider.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
section
open scoped SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shell

open Set Filter SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Dome Matrix
open SmoothBranching.Cyl hiding back
open SmoothBranching.Rig.Flight hiding age Cone
open Branching.Rig.Flight hiding age Cone
open SmoothBranching.Bichar hiding mom
open Optic SmoothBranching.Rig.Spaces MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

-- Bundle the scale hypotheses for all lemmas.

set_option linter.unusedSectionVars false

local notation "T₀" => EAlg.Ten ℝ
variable [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep] [TrailTheory]
variable {x y z : Hy (V 4)} {i j : Hy Lift} {n : Hy ℤ}
variable {A : Hy ℝ} {f : Hy (Fans T₀)}

section

open Classical in
def live : Hy (Fans T₀ → V 4 → Finset Lift) :=
  fun f x => (roster kit x).filter fun i => ¬f i =ᶠ[𝓝 x] 0

lemma live_prop (h : Ev (i ∈ live f x)) : Ev (View kit i x) ∧ ¬ Ev (f i =ᶠ[𝓝 x] 0) := by
  simp only [live, Finset.mem_filter,ev_and,ev_not] at h
  exact ⟨venue.mem_roster.mp h.1,h.2⟩

lemma live_seat (h : Ev (i ∈ live f x)) : Seat i x :=
  window (view_window (live_prop h).1)

lemma live_chorus (hf : Mold kit A f) (hx : Ev (x ≠ 0)) :
    Ev (chorus f =ᶠ[𝓝 x] fun y => ∑ i ∈ live f x, f i y) := by
  classical
  filter_upwards [hf.support.local_chorus venue hx] with _ h
  filter_upwards [h,((roster kit x).eventually_all
    (p := fun i y => f i y ≠ 0 → ¬f i =ᶠ[𝓝 x] 0)).mpr (fun i _ => by
      by_cases p : f i =ᶠ[𝓝 x] 0
      · exact p.mono fun _ q a _ => a q
      · exact .of_forall fun _ _ => p)] with y e p
  rw [e,live,Finset.sum_apply]
  exact (Finset.sum_filter_of_ne p).symm

structure Sparse (A : Hy ℝ) (f : Hy (Fans T₀)) : Prop where
  mold : Mold kit A f
  width : weak = false → ∀ {x : Hy (V 4)} {i : Hy Lift},
    Ev (i ∈ live f x) → d i x ≲[subp] slitWidth

lemma sparse_weak (hw : weak = true) (hf : Mold kit A f) : Sparse A f :=
  ⟨hf,fun h => by simp [hw] at h⟩

lemma sparse_slit (hf : Mold kit A f) : Sparse A (slit kit slitWidth f) := by
  refine ⟨hf.slit venue slit_tick.1 slit_tick.2.2, fun _ x i h => ?_⟩
  have s := live_seat h
  by_contra g
  exact (live_prop h).2 (slit_zero s.toSight f slit_tick.1 (by ugrow [g,s.ticks]))

lemma count_sub {α : Type} {s t : Hy (Finset α)}
    (h : ∀ i : Hy α, Ev (i ∈ s) → Ev (i ∈ t)) :
    s.card ≲ t.card := by
  cases isEmpty_or_nonempty α
  · simp only [Finset.eq_empty_of_isEmpty]; exact .refl _
  have e : Ev (s ⊆ t) := ev_forall.mpr fun i => ev_imp.mpr (h i)
  have g : Ev (0 ≤ (s.card:ℝ) ∧ (s.card:ℝ) ≤ t.card) :=
    e.mono fun e => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_card e)⟩
  ugrow [g]

namespace Sparse

variable (a : Sparse A f)
include a

lemma near (hw : weak = false) (h : Ev (i ∈ live f x))
    (g : ‖y-x‖ ≺[poly] rad x) : Ev (i ∈ nearby y) :=
  nearby_cover (view_window (live_prop h).1)
    (by ugrow [a.width hw h,width_eq,clear_tick]) (by ugrow [g,clear_tick,subp_poly])

lemma count (x : Hy (V 4)) : (live f x).card ≲[subp] 1 := by
  cases hw : weak
  · have e (i : Hy Lift) (h : Ev (i ∈ live f x)) : Ev (i ∈ nearby x) :=
      a.near hw h (by simp only [sub_self,norm_zero]; ugrow [(live_seat h).ticks])
    ugrow [count_sub e,nearby_count x]
  · ugrow [count_sub (s := live f x) (fun _ h => venue.mem_roster.mpr (live_prop h).1),
      venue.card_roster x,weak_cost hw]

lemma sum {B l : Hy ℝ} (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (i ∈ live f x) → Solo subp B l (f i) x) :
    Solo subp B l (chorus f) x :=
  Joint.solo (u := fun _ => chorus f) (Joint.congr ((Joint.hsum (w := fun i _ => f i)
    (fun i g => (h i g).joint)).mono
    (by ugrow [a.count x])) ((live_chorus a.mold hx).mono fun e => e.comp_tendsto
      (continuous_snd.tendsto ((0 : V 2),x))))

end Sparse

/-! ## Jets of the sum -/

lemma site_cd (hf : Mold kit A f) (h : Ev (i ∈ live f x)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (f i) x) :=
  (hf.size_at (live_prop h).1).cd (live_seat h).thinMeter.nz k

/-- A slot paying for a nonzero summed jet. -/
def Champ : Hy (Fans T₀ → ℤ → ℕ → Lift → V 4 → Prop) :=
  fun f n k i x => i ∈ live f (dy n x) ∧
    jnorm k (recenter n (chorus f)) x ≤
      (live f (dy n x)).card * jnorm k (recenter n (f i)) x

lemma not_zero (n : Hy ℤ) (hx : Ev (x ∈ ringSet)) : Ev (dy n x ≠ 0) :=
  (scale n hx).1.right.mono rad_pos_iff.mp

section
variable {k : ℕ}

lemma champ (hf : Mold kit A f) (hx : Ev (x ∈ ringSet))
    (h : Ev (jnorm k (recenter n (chorus f)) x ≠ 0)) :
    ∃ i : Hy Lift, Ev (Champ f n k i x) := by
  have d : Ev (∀ i ∈ live f (dy n x), ContDiffAt ℝ k (f i) (dy n x)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun b => site_cd hf b k
  suffices b : Ev (∃ i, Champ f n k i x) from ev_exists.mp b
  filter_upwards [h,d,live_chorus hf (not_zero n hx)] with _ h d e
  have c : ContDiffAt ℝ k (dy n) x := (contDiff_dy n).contDiffAt
  let s i := jnorm k (recenter n (f i)) x
  have b : jnorm k (recenter n (chorus f)) x ≤ ∑ i ∈ live f (dy n x), s i :=
    (jnorm_congr (e.comp_tendsto c.continuousAt)).trans_le
      (jnorm_fun_sum (fun i hi => (d i hi).comp x c))
  obtain z|z := (live f (dy n x)).eq_empty_or_nonempty
  · rw [z,Finset.sum_empty] at b
    exact (h (b.antisymm (jnorm_nonneg ..))).elim
  obtain ⟨i,hi,a⟩ := Finset.exists_max_image _ s z
  exact ⟨i,hi,b.trans (by rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ a)⟩

lemma recost (n : ℤ) (k : ℕ) (h : Fabric) (x : V 4) (l : ℝ)
    (hl : 0 < l) (hc : ContDiffAt ℝ k (fun y => h (dy n x + l • y)) 0) :
    jnorm k (recenter n h) x ≤ max 1 (2^n/l) ^k * jnorm k (fun y => h (dy n x + l • y)) 0 := by
  let L := (2^n/l) • ContinuousLinearMap.id ℝ (V 4)
  have nl : ‖L‖ = 2^n/l := by
    simp [L,norm_smul,abs_of_pos hl]
  let g y := h (dy n x + l • y)
  have c := jnorm_comp_clm L (show ContDiffAt ℝ k g (L 0) by simpa)
  have e : (fun y => g (L y)) = (fun y => recenter n h (x+y)) := by
    funext y
    change h (dy n x + l • (2^n/l) • y) = h (dy n (x+y))
    rw [smul_smul,mul_div_cancel₀ _ hl.ne',dy,dy,smul_add]
  rwa [nl,map_zero,e,jnorm_comp_add_left,add_zero] at c

variable {D L : Hy ℝ}

lemma Sparse.pays (a : Sparse A f) (h : Ev (Champ f n k i x)) (g : Grain n i D L x) :
    jnorm k (recenter n (chorus f)) x ≲[subp] A*r/(L * D^k) := by
  have j := a.mold.size_at (live_prop h.left).1 k
  let l : Hy ℝ := d i (dy n x) * rad (dy n x)
  have p : Ev (0 < l) ∧ max 1 (2^n/l) ≲[subp] D⁻¹ := by
    have m : Ev (max 1 (2^n/l) = 1 ∨ max 1 (2^n/l) = 2^n/l) :=
      .of_forall (max_choice ..)
    unfold l at *
    rcases ev_or.mp m with m | m <;> ugrow [m,g.ticks,g.seat.ticks,g.width,scale n g.annulus]
  have e : Ev (jnorm k (recenter n (f i)) x ≤ max 1 (2^n/l)^k *
      jnorm k (fun y => f i (dy n x + l • y)) 0) :=
    (p.1.and j.cd).mono fun b => recost _ _ _ _ _ b.1 b.2
  have c : Ev (0 ≤ jnorm k (recenter n (chorus f)) x ∧ 0 ≤ jnorm k (recenter n (f i)) x) :=
    .of_forall ⟨jnorm_nonneg ..,jnorm_nonneg ..⟩
  have w := p.2.pow k
  simp only [inv_pow] at w
  ugrow [j.bound,c,w,e,h.right,g.age,a.count (dy n x)]

/-! ## Shield by shell unions

Use open neighborhoods to avoid measurability assumptions. -/

section
variable {K : Set (V 4)} {g : Hy Fabric}

def fuzz : Hy (Set (V 4) → Fans T₀ → ℤ → ℝ → ℝ → Set (V 4)) :=
  fun K f n D L => {x | ∃ i, ∃ y ∈ K,
    i ∈ live f (dy n y) ∧ SlotBin i D L (dy n y) ∧ dist x y < r^2}

lemma fuzz_meas : Ev (MeasurableSet (fuzz K f n D L)) := .of_forall <| by
  intro
  apply IsOpen.measurableSet
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨i,y,k,l,b,p⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr p)] with z h
    using ⟨i,y,k,l,b,h⟩

lemma Sparse.unions (a : Sparse A f) (hg : Like kit g)
    (hc : IsCompact K) (hs : K ⊆ interior ringSet)
    {U : Hy (Set (V 4))} (eq : Ev (U = fuzz K f n D L))
    (h : Ev (fuzz K f n D L).Nonempty) :
    IsShell (torus g n) D L U ∧ r ≲[subp] D := by
  obtain ⟨tag,j⟩ := tickets (fuzz K f n D L)
    (fun x i => ∃ y ∈ K, i ∈ live f (dy n y) ∧ SlotBin i D L (dy n y) ∧ dist x y < r^2)
    (fun _ hx => hx)
  have point (x : Hy (V 4)) (hx : Ev (x ∈ fuzz K f n D L))
      (i : Hy Lift) (e : Ev (tag x = i)) :
      Inside x ∧ Grain n i D L x ∧
      (weak = false → D ≲[subp] slitWidth ∧
        ∀ z : Hy (V 4), ‖z-x‖ ≺[poly] 1 → Ev (i ∈ nearby (dy n z))) := by
    specialize j x hx i e
    simp only [dist_eq_norm,ev_exists,ev_and] at j
    obtain ⟨y,k,l,b,d⟩ := j
    have v := inside hc hs k
    have u := v.move (y := x) (by tempo [d])
    have w := rack_grain v.ann (live_seat l) b
    refine ⟨u,w.near u.ann (by tempo [d]),fun hw =>
      ⟨by ugrow [a.width hw l,w.width], fun z g => a.near hw l ?_⟩⟩
    tempo [d,g,tri z x y,scale n v.ann,dy_gap n z y]
  obtain ⟨x,hx⟩ := ev_exists.mp h
  obtain ⟨_,w,k⟩ := point x hx _ (.of_forall rfl)
  obtain ⟨p,q,l,m,b⟩ := w.ticks
  have c : Cloth n D L (fuzz K f n D L) tag :=
    ⟨fuzz_meas,⟨p,q,l,m⟩,fun e i eq => (point _ e i eq).2.1,
     fun e => (point _ e _ (.of_forall rfl)).1,
     fun hw => (k hw).1,
     fun hw _ _ e d => ((point _ e _ (.of_forall rfl)).2.2 hw).2 _ d⟩
  have sub : U ⊏ fuzz K f n D L := Part.of (eq.mono Eq.subset)
  have c' : Cloth n D L U tag :=
    ⟨by filter_upwards [eq,c.meas] with _ e p; rwa [e],
     c.size,fun e => c.grain (sub e),fun e => c.safe (sub e),c.narrow,
     fun hw _ _ e => c.loc hw (sub e)⟩
  exact ⟨c'.shell hg,b⟩

lemma Sparse.shield (a : Sparse A f) (hg : Like kit g) :
    Shield (met g) (chorus f) A := by
  classical
  intro K hc hs n
  let φ : Hy (ℝ × ℝ → ShellData) := fun p => ⟨p.1,p.2,fuzz K f n p.1 p.2⟩
  let S : Hy (Finset ShellData) := (racks.image φ).filter (fun s => s.A.Nonempty)
  refine ⟨A,S,?_,fun s h => ?_,fun x hx k hj => ?_⟩
  · have c := count_sub (s := S) (fun _ h => h.mono fun g => (Finset.mem_filter.mp g).1)
    ugrow [c,count_image racks φ,rack_count]
  · have t : Ev (s.A = fuzz K f n s.d s.R ∧ (fuzz K f n s.d s.R).Nonempty) := by
      filter_upwards [h] with _ h
      obtain ⟨m,e⟩ := Finset.mem_filter.mp h
      obtain ⟨p,_,u⟩ := Finset.mem_image.mp m
      rw [←u] at e ⊢
      exact ⟨rfl,e⟩
    exact a.unions hg hc hs t.left t.right
  · have h := (inside hc hs hx).ann
    obtain ⟨i,c⟩ := champ a.mold h hj
    have w := live_seat c.left
    obtain ⟨p,m,b⟩ := rack_cover w
    have z : Ev (x ∈ (φ p).A) := by
      filter_upwards [hx,c.left,b,r_pos] with _ k l b r0
      exact ⟨i,x,k,l,b,by rw [dist_self]; positivity⟩
    exact ⟨φ p,(z.and m).mono (fun ⟨z,m⟩ =>
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,m,rfl⟩,x,z⟩),z,
      a.pays c (rack_grain h w b)⟩

end

lemma toll_one {u : Hy Fabric} {U : Hy (Set (V 4))} {p : Hy ℝ}
    (hu : U ⊏ ringSet) (h : ∀ x : Hy (V 4), Ev (x ∈ U) → jnorm 1 u x ≲[subp] p) :
    Toll (fun x => ‖fderiv ℝ u x‖ ^ 4) U ≲[subp] p^4 * volume.real U :=
  piece_size (t := .one) (finite hu) (fun x hx => by
    have e : Ev (‖fderiv ℝ u x‖ ≤ jnorm 1 u x) := .of_forall (fderiv_le_jnorm le_rfl)
    ugrow [e,h x hx])

lemma Sparse.integral (a : Sparse A f) (n : Hy ℤ) :
    intGrad ringSet (recenter n (chorus f)) ≲[subp] countCost * A^4 := by
  refine integral_of_heavy (.of_forall ring_compact.measurableSet) fun h => ?_
  obtain ⟨W,w,g,e|e⟩ := h.either (fun x => jnorm 1 (recenter n (chorus f)) x = 0)
  · apply g.false
    exact (toll_one (p := 0) w (fun _ hx => by ugrow [e hx])).trans (by ugrow [])
  obtain ⟨i,U,_,uw,c,k⟩ := g.take (slots n) (fun i => {x | Champ f n 1 i x})
    (fun x hx =>
      let ⟨i,v⟩ := champ a.mold (w hx) (e hx)
      ⟨i,slot (w hx) (live_seat v.left),v⟩)
  obtain ⟨D,L,V,vu,d,s⟩ := (k (A^4) (by ugrow [g.high,slot_count n])).swatch
    le_rfl (uw.trans w) (fun hx => live_seat (c hx).left)

  obtain ⟨x,hx⟩ := d.point
  apply d.false
  exact (toll_one (vu.trans (uw.trans w))
    (fun _ h => a.pays (c (vu h)) (s.at_mem h))).trans
    (by ugrow [s.vol,(s.at_mem hx).ticks])

end

/-! ## Time majorants -/

lemma kernel (t : Hy ℝ) :
    (∫ q in Icc (-1:ℝ) 1, (r+|q-t|)⁻¹) ≲[subp] 1 := by
  refine integral_of_heavy (.of_forall measurableSet_Icc) fun h => ?_
  let u : Hy (ℝ → ℝ) := fun q => (r+|q-t|)/(1+|t|)
  obtain ⟨D,W,_,w,g,k⟩ := h.pick bins bin_count (fun d => {q | InBin d (u q)})
    (fun q e => bin_cover (a := u q) (by
      change Ev (-1 ≤ q ∧ q ≤ 1) at e
      unfold u; tempo [e]))
  let l : Hy ℝ := D*(1+|t|)
  have s (q : Hy ℝ) (e : Ev (q ∈ W)) : (r+|q-t|) ≐ l := by
    have c := bin_same (a := u q) (k e)
    unfold u at c; unfold l; ugrow [c]
  have v : volume.real W ≲[subp] l :=
    volume_span (x := t) fun q e => by ugrow [s q e,r_pos]
  apply g.false
  exact (piece_size (R := l⁻¹)
    (w.sub.mono fun g => (measure_mono g).trans_lt isCompact_Icc.measure_lt_top)
    (fun q e => by ugrow [s q e])).trans (by change l⁻¹*volume.real W ≲[subp] 1; ugrow [v])

def clockCost : Hy (ℤ → Lift → ℝ → ℝ) :=
  fun n i q => (r+|q-dy (-n) (site i) 0|)⁻¹

lemma clock_charge (hf : Mold kit A f) (h : Ev (i ∈ live f (dy n x))) (hx : Ev (x ∈ ringSet)) :
    ‖f i (dy n x)‖ ≲[subp] A*r * clockCost n i (x 0) := by
  have s := live_seat h
  obtain ⟨p,_,e⟩ := rack_cover s
  have g := rack_grain hx s e
  unfold clockCost
  ugrow [g.dur,g.age,s.ticks,(hf.size_at (live_prop h).1).val]

lemma clock_bill (hf : Mold kit A f) (n : Hy ℤ) :
    ∃ B : Hy ℝ, B ≲[subp] A*r ∧ Ev (0 ≤ B ∧ ∀ x ∈ ringSet,
      ‖chorus f (dy n x)‖ ≤ B * ∑ i ∈ slots n, clockCost n i (x 0)) := by
  obtain ⟨C,c,p,g⟩ := subp.uniform (fun z : V 4 × Lift => z.1 ∈ ringSet ∧
      z.2 ∈ live f (dy n z.1))
    (fun z => ‖f z.2 (dy n z.1)‖)
    (fun z => A*r * clockCost n z.2 (z.1 0)) (fun _ h => clock_charge hf h.right h.left)
  refine ⟨C*|A*r|,by ugrow [c],ev_and.mpr ⟨p.mono (fun e => by positivity),
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩⟩
  have e : Ev (live f (dy n x) ⊆ slots n) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => slot hx (live_seat h)

  filter_upwards [live_chorus hf (not_zero n hx),hx,p,g,e,r_pos] with _ eq h p g e rp
  rw [eq.self_of_nhds,Finset.mul_sum]
  have v (i : Lift) : 0 ≤ clockCost n i (x 0) := by unfold clockCost; positivity
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg e (fun i _ _ => mul_nonneg (by positivity) (v i))))
  intro i hi
  specialize g (x,i) ⟨h,hi⟩
  dsimp only at g
  rwa [abs_norm,abs_mul,abs_of_nonneg (v i),←mul_assoc] at g

lemma chorus_dose (hf : Mold kit A f) :
    Dose subp .one (A*r*countCost) (fun j z => ‖chorus f (dy j z)‖) := by
  intro n
  obtain ⟨B,c,h⟩ := clock_bill hf n
  have reg : Ev (∀ i, Continuous (clockCost n i) ∧ ∀ q, 0 ≤ clockCost n i q) := by
    filter_upwards [r_pos] with _ p i
    unfold clockCost
    exact ⟨by fun_prop (disch := intro; positivity), fun _ => by positivity⟩
  refine ⟨fun q => B * ∑ i ∈ slots n, clockCost n i q,?_,?_⟩
  · filter_upwards [reg,h] with _ g h using
      ⟨continuous_const.mul (continuous_finsetSum _ (fun i _ => (g i).1)),h.2⟩
  obtain ⟨C,k,_,w⟩ := subp.uniform (· ∈ slots n)
    (fun i => (∫ q in Icc (-1:ℝ) 1, clockCost n i q)) (fun _ => 1)
    (fun _ _ => kernel _)

  simp only [abs_one,mul_one] at w
  refine (GBound.of_ball (r := B * ((slots n).card * C)) ?_).trans
    (by ugrow [k,c,slot_count n])
  filter_upwards [reg,w,h.left] with _ g w p
  have d (i : Lift) (_ : i ∈ slots n) : IntegrableOn (clockCost n i) (Icc (-1) 1) :=
    (g i).1.continuousOn.integrableOn_compact isCompact_Icc
  refine Gauge.L_valid.mono (.lof_integrable (((integrable_finsetSum _ d).const_mul B).norm)) ?_
  simp only [Real.norm_of_nonneg (mul_nonneg p (Finset.sum_nonneg (fun i _ => (g i).2 _)))]
  rw [integral_const_mul,integral_finsetSum _ d,←nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul _ _ _ (fun i hi => (le_abs_self _).trans (w i hi))) p

lemma skirt_dose (hf : Mold kit √b f) :
    Dose subp .one (r/b^(1.1 : ℝ)) (fun j z => ‖skirt kit slitWidth f (dy j z)‖) :=
  (((chorus_dose hf).add (chorus_dose (sparse_slit hf).mold)).of_le
    (.of_forall (fun _ _ _ => norm_sub_le ..))).mono (by tempo [count_tick])

/-! ## Size around the sites -/

abbrev ρ : Hy (V 4 → ℝ) := kit.rel r

lemma Seat.range (s : Seat i x) (hi : Ev (kit.big i)) :
    Ev (0 < ρ x) ∧ ρ x ≲[subp] R i x := by
  have c : Ev (0 ≤ kit.distTo x ∧ kit.distTo x ≤ ‖x-site i‖) :=
    hi.mono fun h => ⟨kit.distTo_nonneg x,kit.distTo_le_vertex h x⟩
  unfold ρ Kit.rel
  ugrow [c,s.loc,s.ticks,r_pos]

lemma Seat.rel (s : Seat i x) (hw : weak = false) :
    Ev (0 < ρ x) ∧ ρ x ≲[subp] R i x := s.range (good.big s.has hw)

lemma Sparse.raw (a : Sparse A f) (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (i ∈ live f x) → Ev (kit.big i)) :
    RawJet subp (A*r/ρ x) r (chorus f) x := by
  refine a.sum hx fun i e => ?_
  have s := live_seat e
  exact (s.thin_boost le_rfl (a.mold.fluted i x).size).solo.mono
    (by ugrow [s.range (h i e)])

lemma raw_weak (hw : weak = true) (hf : WeakMold kit f) (hx : Ev (x ≠ 0)) :
    RawJet poly (r^(1.495:ℝ)/ρ x) r (chorus (largeSlots kit f)) x := by
  refine (((sparse_weak hw hf.large).raw hx ?_).mono_budget subp_poly).mono (by tempo [])
  intro i e
  refine (live_seat e).has.and (ev_not.mpr fun h => (live_prop e).2 ?_)
  filter_upwards [h] with _ g
  simp only [largeSlots,sectionOf,g,decide_true,Bool.true_eq_false,↓reduceIte]
  exact .rfl

/-! ## First derivative estimates -/

open SmoothBranching.EAlg
variable {v w k : Hy (V 4)} {m : Hy (Mat 4 4)}

abbrev fd (f : Fabric) (x : V 4) := fderiv ℝ f x

lemma site_jet (hf : Mold kit √b f) (_ : Seat i y) :
    Solo subp (√b*r/R i y) (d i y * rad y) (f i) y :=
  (hf.fluted i y).size.solo

lemma site_fd (hf : Mold kit √b f) (s : Seat i y) :
    ‖fd (f i) y‖ ≲[subp] √b*r/R i y/(d i y*rad y) :=
  (solo_der (site_jet hf s) s.thinMeter.nz).val

abbrev rateFD : Hy (Lift → V 4 → ℝ) :=
  fun i y => 1/(R i y * rad y)

lemma cold (hf : Mold kit √b f) (s : Seat i y) (h : r ≺[poly] d i y) :
    ‖fd (f i) y‖ ≺[poly] rateFD i y := by
  unfold rateFD
  tempo [site_fd hf s,h,s.ticks]

lemma fe (F : Hy (V 4 →L[ℝ] T₀)) (v : Hy (V 4)) : ‖F v‖ ≲ ‖F‖*‖v‖ := by vgrow []

lemma pm (a : Hy T₀) (w : Hy (V 4)) : ‖mat a *ᵥ w‖ ≲ ‖a‖*‖w‖ := by
  vgrow [mv (mat a) w]

lemma slope_fd (g : Hy Fabric) (y v k : Hy (V 4)) (a : Hy T₀) :
    ‖rad y • fd g y v - (k ⬝ᵥ v) • a‖ ≲ ‖v‖ * ‖slope g y - quill k a‖ := by
  have h : Ev (‖rad y • fd g y v - (k ⬝ᵥ v) • a‖ ≤
      (Finset.univ (α := Fin 4)).card * (‖v‖ * ‖slope g y - quill k a‖)) := by
    refine .of_forall ?_
    intro
    rw [fd,fderiv_apply_eq_sum_pd,Finset.smul_sum,dotProduct,Finset.sum_smul,
      ← Finset.sum_sub_distrib,←nsmul_eq_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
    rw [smul_comm (rad y),mul_comm (k j),mul_smul,←smul_sub,norm_smul]
    exact mul_le_mul (norm_le_pi_norm v j)
      (norm_le_pi_norm (slope g y-quill k a) j) (norm_nonneg _) (norm_nonneg _)
  ugrow [h]

lemma mten (P : Hy (Mat 10 10)) (a : Hy T₀) : ‖P *ᵥ a‖ ≲ ‖P‖ * ‖a‖ := mv P a

abbrev raised (m : Mat 4 4) (k : V 4) := m⁻¹ *ᵥ k

variable {h : Hy Half} {c : Hy ℝ}

/-- Away from the vertex, a singular gradient is polarized with
respect to the cone label. -/
lemma polarized (hf : Mold kit √b f) (s : Strike i h y) (far : r ≺[poly] R i y)
    (hv : ‖v‖ ≲[poly] 1) (hc : c ≲[poly] 1)
    (hw : ‖w - c • raised (gph y) (κ i h y)‖ ≺[poly] 1) :
    ‖mat (fd (f i) y v) *ᵥ w‖ ≺[poly] rateFD i y ∧
    (κ i h y ⬝ᵥ v ≺[poly] 1 → ‖fd (f i) y v‖ ≺[poly] rateFD i y) := by
  obtain ⟨a,_,q⟩ := (hf.fluted i y).onCone s.toSight s.cone
  let P : Hy T₀ := projectTT kit i h y *ᵥ a 0 y
  let t : Hy ℝ := κ i h y ⬝ᵥ v
  let l : Hy (V 4) := raised (gph y) (κ i h y)
  let e : Hy T₀ := rad y • fd (f i) y v - t • P
  have he : ‖e‖ ≺[poly] 1/R i y := by
    tempo [q.slope_err.solo.val,slope_fd (f i) y v (κ i h y) P,hv,s.ticks,far]
  have hl : ‖l‖ ≲[poly] 1 := by tempo [(temp s.ne).raise (κ i h y),s.arrow.size]
  unfold rateFD
  constructor
  · have p : Ev (mat P *ᵥ l = 0) := (s.project_polar s.Lpos s.cone).mono fun g => g _
    let F : Hy T₀ := fd (f i) y v
    have z : Ev (rad y • (mat F *ᵥ w) =
        rad y • (mat F *ᵥ (w-c • l)) + c • (mat e *ᵥ l)) := by
      filter_upwards [p] with _ p
      rw [show e = rad y • F - t • P from rfl,map_sub,map_smul,map_smul,
        sub_mulVec,smul_mulVec,smul_mulVec,p,smul_zero,sub_zero,mulVec_sub,mulVec_smul,
        smul_sub,smul_comm (rad y) c,sub_add_cancel]
    have b : ‖F‖ ≲[poly] rateFD i y := by
      unfold rateFD
      tempo [site_fd hf s.toSeat,s.ticks,fe (fd (f i) y) v,hv]
    unfold rateFD at b
    vgrow [z,he,s.ticks,b,hw,hc,hl,pm e l,pm F (w-c • l)]
  · intro ht
    have p : ‖P‖ ≲[poly] 1/R i y := by
      tempo [q.first.solo.val,s.ticks,mten (projectTT kit i h y) (a 0 y),
        (s.solo_projectTT s.cone).val]
    have z : Ev (rad y • fd (f i) y v = e + t • P) :=
      .of_forall (sub_add_cancel ..).symm
    vgrow [he,p,ht,s.ticks,z]

lemma cold_pair (hf : Mold kit √b f) (s : Seat i y) (low : r ≺[poly] d i y)
    (hv : ‖v‖ ≲[poly] 1) (hw : ‖w‖ ≲[poly] 1) :
    ‖mat (fd (f i) y v) *ᵥ w‖ ≺[poly] rateFD i y ∧
      ‖fd (f i) y v‖ ≺[poly] rateFD i y := by
  ugrow [cold hf s low,fe (fd (f i) y) v,hv,hw,pm (fd (f i) y v) w]

/-! ## Labels on a patch -/

def Mark : Hy (Lift → V 4 → Prop) :=
  fun i z => d i z ≤ b * R i z

open Classical in
def note : Hy (V 4 → Lift → Half) :=
  fun z i => Classical.epsilon fun h => Dome.Cone kit i h z

/-- The patch centered at z, with a nearby site i, both beyond core scale. -/
structure Patch (i : Hy Lift) (z y : Hy (V 4)) : Prop where
  center : Seat i z
  move : ‖y-z‖ ≺[poly] R i z * rad z
  outer : r ≺[poly] R i z

lemma near_seat (e : Ev (i ∈ nearby z)) : Seat i z := by
  classical
  exact seat_of (t := 15/4) (by norm_num) (by norm_num)
    (e.mono fun g => (Finset.mem_filter.mp g).2.1)

lemma patch (hw : weak = false) (e : Ev (i ∈ nearby z)) (far : r ≺[poly] ρ z)
    (g : ‖y-z‖ ≺[poly] ρ z * rad z) :
    Patch i z y :=
  let s := near_seat e
  ⟨s,by ugrow [s.rel hw,g,subp_poly],by ugrow [far,s.rel hw,subp_poly]⟩

lemma Seat.thin (s : Seat i z) (h : Ev (Mark i z)) : d i z ≺ R i z := by
  unfold Mark at h; tempo [s.ticks,h]

lemma Seat.label (s : Seat i z) (h : Ev (Mark i z)) :
    Strike i (note z i) z :=
  let ⟨_,j⟩ := s.strike (s.thin h)
  ⟨s,j.cone.mono fun g => Classical.epsilon_spec (p := fun h => Dome.Cone kit i h z) ⟨_,g⟩⟩

namespace Patch

variable (p : Patch i z y)
include p

lemma close : ‖y-z‖ ≺[subp] rad z := by ugrow [p.move,p.center.ticks,subp_poly]
lemma gap : ‖y-z‖ ≺[subp] R i z * rad z := by ugrow [p.move,subp_poly]

lemma seat : Seat i y := p.center.shift p.close
lemma sizes : rad y ≐[subp] rad z ∧ R i y ≐[subp] R i z := p.center.reloc p.gap

lemma far : r ≺[poly] R i y := by ugrow [p.outer,p.sizes,subp_poly]

lemma strike (h : Ev (Mark i z)) : Strike i (note z i) y :=
  (p.center.label h).local_strike (p.center.thin h) p.gap

lemma mark (h : d i y ≲[poly] r) : Ev (Mark i z) := by
  unfold Mark
  tempo [p.center.sizes p.close,h,p.move,p.outer,p.center.ticks]

end Patch

/-! ## Frozen polarization on the outer patches -/

lemma ph_move (h : ‖y-z‖ ≺[poly] rad z) :
    ‖gph y-gph z‖ ≺[poly] 1 := by
  have j : HaloJet mac 1 (rad z) gph z := by
    refine ⟨by ugrow [h], fun {w} d => ?_⟩
    have c := radius_near d
    exact Solo.narrow ((cd_iff_raw.mp good.fair.norm).2 _ (c.1.right.mono rad_pos_iff.mp))
      (by ugrow [c]) (by ugrow [c])
  tempo [h,j.lip (y := y) (by tempo [h])]

lemma raise_move {l : Hy (V 4)} (h : ‖y-z‖ ≺[poly] rad z)
    (hz : Arrow (gph z) k) (hy : Arrow (gph y) l)
    (d : ‖l-k‖ ≺[poly] 1) :
    ‖raised (gph z) k - raised (gph y) l‖ ≺[poly] 1 := by
  let w : Hy (V 4) := raised (gph z) k - raised (gph y) l
  have e : Ev (w = raised (gph y) ((gph y-gph z) *ᵥ raised (gph z) k - (l-k))) := by
    filter_upwards [hz.field_ok.sliced,hy.field_ok.sliced] with _ a b
    unfold raised
    rw [sub_mulVec,mulVec_inv_mulVec₀ a.det_ne,sub_sub_sub_cancel_right,mulVec_sub,
      inv_mulVec_mulVec₀ b.det_ne]
  vgrow [e,hy.field_ok.raise ((gph y-gph z) *ᵥ raised (gph z) k - (l-k)),ph_move h,d,
    hz.field_ok.raise k,mv (gph y-gph z) (raised (gph z) k),hz.size,mac_subp,subp_poly]

lemma frozen (hf : Mold kit √b f) (s : Seat i z) :
    ∃ k : Hy (V 4), Arrow (gph z) k ∧ ∀ y v : Hy (V 4), Patch i z y → ‖v‖ ≲[subp] 1 →
      ‖mat (fd (f i) y v) *ᵥ raised (gph z) k‖ ≺[poly] rateFD i y ∧
        (Ev (k ⬝ᵥ v = 0) → ‖fd (f i) y v‖ ≺[poly] rateFD i y) := by
  by_cases h : Ev (Mark i z)
  · have c := s.label h
    let k : Hy (V 4) := κ i (note z i) z
    refine ⟨k,c.arrow,fun y v p hv => ?_⟩
    let l : Hy (V 4) := κ i (note z i) y
    have d : ‖l-k‖ ≺[poly] 1 := by
      ugrow [c.reed_change (s.thin h) p.gap,p.move,s.ticks,subp_poly]
    have g := polarized hf (p.strike h) p.far (hv.mono subp_poly) (.refl 1)
      (w := raised (gph z) k) (by
        simp only [one_smul]
        exact raise_move (by tempo [p.move,s.ticks]) c.arrow (p.strike h).arrow d)
    refine ⟨g.1, fun e => g.2 ?_⟩
    have b := dp (l-k) v
    simp only [sub_dotProduct] at b
    ugrow [d,hv,e,b,subp_poly]
  · have a := Arrow.of_wav (temp s.ne) (p := 1) (by simp; ugrow [])
    refine ⟨_,a,fun y v p hv => ?_⟩
    have g := cold_pair hf p.seat (mt p.mark h) (hv.mono subp_poly)
      (w := raised (gph z) (wav (gph z) 1))
      (by tempo [a.size,a.field_ok.raise (wav (gph z) 1)])
    exact ⟨g.1,fun _ => g.2⟩

lemma live_nonzero (hf : Mold kit A f) (h : Ev (f i y ≠ 0)) :
    Ev (i ∈ live f y) := by
  have b : Ev (Lit kit i y) := by
    filter_upwards [hf.support.point,h] with _ e g using by_contra fun n => g (e i y n)
  unfold live
  simp only [Finset.mem_filter,ev_and]
  exact ⟨venue.mem_roster.mpr (lit_view b),h.mono fun g n => g n.self_of_nhds⟩

lemma Sparse.list (a : Sparse A f) (hw : weak = false) (g : ‖y-z‖ ≺[poly] rad z) :
    Ev (chorus f y = ∑ i ∈ nearby z, f i y) := by
  have h : Ev (∀ i, f i y ≠ 0 → i ∈ nearby z) :=
    ev_forall.mpr fun i => ev_imp.mpr fun e =>
      a.near hw (live_nonzero a.mold e) (by ugrow [g,swapn z y,radius_near g])
  exact h.mono fun h => chorus_eq fun i e => by_contra fun k => e (h i k)

lemma dy_fd (f : Hy Fabric) (n : Hy ℤ) (y : Hy (V 4)) :
    Ev (fd (recenter n f) y = (2:ℝ)^n • fd f (dy n y)) :=
  .of_forall (fderiv_comp_smul _)

lemma Sparse.outer (a : Sparse √b f) (hw : weak = false) :
    Exit.Refracts kit (chorus f) := by
  intro n x hx far
  let z : Hy (V 4) := dy n x
  let Ω : Hy (Set (V 4)) := Exit.Outer.neighborhood x
  have sc := scale n hx
  have move (y : Hy (V 4)) (e : Ev (y ∈ Ω)) :
      ‖dy n y-z‖ ≺[poly] rad z ∧ ‖dy n y-z‖ ≺[poly] ρ z * rad z := by
    change Ev (dist y x < r/b^6) at e
    simp only [dist_eq_norm] at e
    tempo [sc,e,far,dy_gap n y x]
  refine ⟨Lift,nearby z,fun i => recenter n (f i),inferInstance,nearby_count z,
    ev_forall.mpr (fun y => ev_imp.mpr fun e => a.list hw (move y e).1),fun i hi => ?_⟩
  have s := near_seat hi
  have rel := s.rel hw
  have p {y : Hy (V 4)} (e : Ev (y ∈ Ω)) : Patch i z (dy n y) :=
    patch hw hi far (move y e).2
  have g {y : Hy (V 4)} (e : Ev (y ∈ Ω)) :
      (2:ℝ)^n * rateFD i (dy n y) ≲[subp] (ρ z)⁻¹ := by
    unfold rateFD
    ugrow [sc,(p e).sizes,rel]
  obtain ⟨k,l,u⟩ := frozen a.mold s
  refine ⟨ev_forall.mpr (fun y => ev_imp.mpr fun e => ?_), .inr ⟨k,
    l.size,l.good.mono Wav.null,?_,?_,?_,?_⟩⟩

  · have d := (site_jet a.mold (p e).seat).cd (p e).seat.thinMeter.nz 1
    simp only [Nat.cast_one] at d
    exact d.mono fun c => c.comp y (contDiff_dy n).contDiffAt
  · intro y e
    change ‖f i (dy n y)‖ ≲[subp] _
    ugrow [(site_jet a.mold (p e).seat).val,(p e).sizes,rel]
  · intro y e
    have c := (p e).seat
    vgrow [dy_fd (f i) n y,site_fd a.mold c,c.ticks,(p e).sizes,sc,rel]
  · intro y v e hv t
    have d : Ev (fd (recenter n (f i)) y v = (2:ℝ)^n • fd (f i) (dy n y) v) :=
      (dy_fd (f i) n y).mono fun h => by rw [h]; rfl
    vgrow [d,(u _ _ (p e) hv).2 t,g e,sc,rel,b_pos,b_poly,subp_poly]
  · intro y v e hv
    let l : Hy (V 4) := raised (gph z) k
    have d : Ev (mat (fd (recenter n (f i)) y v) *ᵥ l =
        (2:ℝ)^n • (mat (fd (f i) (dy n y) v) *ᵥ l)) :=
      (dy_fd (f i) n y).mono fun h => by rw [h,_root_.smul_apply,map_smul,smul_mulVec]
    change ‖mat (fd (recenter n (f i)) y v) *ᵥ l‖ ≲[subp] _
    vgrow [d,(u _ _ (p e) hv).1,g e,sc,rel,b_pos,b_poly,subp_poly]

/-! ## Grazing -/

lemma Arrow.parallel (a : Arrow m k)
    (n : Ev (w 0 = 1 ∧ bil m w w = 0)) (g : k ⬝ᵥ w ≺[poly] 1) :
    ∃ c : Hy ℝ, c ≲[poly] 1 ∧ ‖w-c • raised m k‖ ≺[poly] 1 ∧
      ∀ v : Hy (V 4), ‖v‖ ≲[poly] 1 → bil m w v ≺[poly] 1 → k ⬝ᵥ v ≺[poly] 1 := by
  let c : Hy ℝ := (-rate m k)⁻¹
  have hc : c ≐[poly] 1 := by unfold c; tempo [a.positive]
  let u : Hy (V 4) := w-c • raised m k
  have e : Ev (u 0 = 0 ∧ bil m u u = -2*c*(k ⬝ᵥ w)) := by
    filter_upwards [a.good,a.field_ok.sliced,n] with _ b s h
    unfold u raised
    constructor
    · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.1]
      unfold c rate
      rw [neg_neg,inv_mul_cancel₀ b.neg.ne,sub_self]
    · rw [bil_sub_left,bil_sub_right,h.2,bil_smul_left,bil_smul_right,
        bil_comm s.isSymm w,bil_sub_right,bil_smul_right,s.bil_raise_left,
        s.bil_raise_left,show k ⬝ᵥ (m⁻¹ *ᵥ k) = 0 from b.null]
      ring
  have d : ‖u‖ ≺[poly] 1 := by tempo [a.field_ok.coercive u,e,g,hc]
  refine ⟨c,hc.1,d,fun v hv hv' => ?_⟩
  have b : Ev (bil m u v = bil m w v - c*(k ⬝ᵥ v)) :=
    a.field_ok.sliced.mono fun s => by rw [bil_sub_left,bil_smul_left,s.bil_raise_left]
  tempo [hv',hv,hc,b,d,bl m u v,a.field_ok.sizes]

lemma Strike.labelled (s : Strike i h y)
    (u : R i y ≐[poly] 1) (v : rad y ≐[poly] 1) :
    AllJetAt poly 1 (σ i h) y ∧ ‖grad (σ i h) y‖ ≐[poly] 1 ∧
      Ev (Wav (gph y) (grad (σ i h) y)) := by
  have j := Solo.narrow ((s.solo_label s.cone).mono_budget subp_poly)
    (by ugrow [s.ticks]) (show 1 ≲[poly] _ by ugrow [u,v])
  have b := AllJetAt.comp_add_left (-y) (x := y)
    ((j.mono u.1).congr_point (.of_forall (by intro; simp)))
  have e : Ev (grad (σ i h) y = (rad y)⁻¹ • κ i h y) :=
    s.rad_pos.mono fun p =>
      (inv_smul_smul₀ p.ne' (grad (σ i h) y)).symm
  refine ⟨by simpa using b,by vgrow [e,s.arrow.size,v,subp_poly],?_⟩
  filter_upwards [e,s.rad_pos,s.arrow.good] with _ e p g
  rw [e]; exact g.smul (by positivity)

/-- Transfer negligible estimates through an additive observation of
the gradient. -/
lemma Sparse.test (a : Sparse A f) (hy : Ev (y ≠ 0))
    {E : Type} [NormedAddCommGroup E] (T : Hy ((V 4 →L[ℝ] Mat 4 4) → E))
    (add : Ev (∀ F G, T (F+G) = T F + T G))
    (test : ∀ i : Hy Lift, Ev (i ∈ live f y) → ‖T (mat.comp (fd (f i) y))‖ ≺[poly] 1) :
    ‖T (fderiv ℝ (met (chorus f)) y)‖ ≺[poly] 1 := by
  have d : Ev (∀ i ∈ live f y, DifferentiableAt ℝ (f i) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun e =>
      (site_cd a.mold e 1).mono fun g => g.differentiableAt (by simp)
  let g : Hy (Lift → E) := fun i => T (mat.comp (fd (f i) y))
  have h : Ev (T (fderiv ℝ (met (chorus f)) y) = ∑ i ∈ live f y, g i) := by
    filter_upwards [add,d,live_chorus a.mold hy] with _ p d e
    change T (fderiv ℝ (mat ∘ chorus f) y) = _
    rw [(e.fun_comp mat).fderiv_eq,fderiv_comp _ mat.differentiableAt
      (DifferentiableAt.fun_sum d), mat.fderiv, fderiv_fun_sum d]
    let l := AddMonoidHom.mk' (fun F : V 4 →L[ℝ] T₀ => T (mat.comp F))
      (fun F G => by simp [p])
    exact map_sum l _ _
  by_cases m : Ev ((live f y).Nonempty)
  · obtain ⟨i,k⟩ := ev_exists.mp (m.mono fun m =>
      Finset.exists_max_image _ (fun i => ‖g i‖) m)
    have b : Ev (‖T (fderiv ℝ (met (chorus f)) y)‖ ≤ (live f y).card * ‖g i‖) := by
      filter_upwards [h,k] with _ e p
      rw [e,←nsmul_eq_mul]
      exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ p.2)
    ugrow [b,test i k.left,a.count y,subp_poly]
  · have b : Ev (T (fderiv ℝ (met (chorus f)) y) = 0) := by
      filter_upwards [h,ev_not.mpr m] with _ e p
      rw [e,Finset.not_nonempty_iff_eq_empty.mp p,Finset.sum_empty]
    vgrow [b]

open Classical in
def tags : Hy (V 4 → Finset Lift) :=
  fun z => (nearby z).filter fun i => Mark i z

lemma tag_iff : Ev (i ∈ tags z) ↔ Ev (i ∈ nearby z) ∧ Ev (Mark i z) := by
  simp only [tags,Finset.mem_filter,ev_and]

abbrev song : Hy (V 4 → Lift → V 4 → ℝ) :=
  fun z i => σ i (note z i)

lemma marked_hot (near : Ev (i ∈ nearby z))
    (p : Patch i z y) (hot : d i y ≲[poly] r) :
    Ev (i ∈ tags z) ∧ Strike i (note z i) y ∧ song z i y ≲[poly] r :=
  let e := p.mark hot
  ⟨tag_iff.mpr ⟨near,e⟩,p.strike e,by ugrow [(p.strike e).label_size,hot]⟩

lemma Sparse.graze (a : Sparse √b f) (hw : weak = false) :
    StrongGraze kit (chorus f) := by
  intro z zr rel
  refine ⟨tags z,song z,?_,fun y g => ?_⟩
  · ugrow [nearby_count z,count_sub (s := tags z) (fun _ h => (tag_iff.mp h).1),subp_poly]
  have q : ‖y-z‖ ≺[poly] rad z := by tempo [zr,g]
  have yr : rad y ≐[poly] 1 := by tempo [radius_near q,zr]
  have hy : Ev (y ≠ 0) := (radius_near q).1.right.mono rad_pos_iff.mp
  have near {i : Hy Lift} (e : Ev (i ∈ live f y)) : Ev (i ∈ nearby z) :=
    a.near hw e (by ugrow [g,yr,swapn z y])
  have p {i : Hy Lift} (e : Ev (i ∈ nearby z)) : Patch i z y :=
    patch hw e (by tempo [rel]) (by ugrow [rel,q])
  have u {i : Hy Lift} (e : Ev (i ∈ nearby z)) : R i y ≐[poly] 1 := by
    tempo [(p e).center.rel hw,(p e).center.ticks,(p e).sizes,rel]
  have b {i : Hy Lift} (e : Ev (i ∈ nearby z)) : rateFD i y ≐[poly] 1 := by
    unfold rateFD; ugrow [u e,yr]
  constructor
  · intro i h
    obtain ⟨e,m⟩ := tag_iff.mp h
    exact ((p e).strike m).labelled (u e) yr
  · intro off
    refine a.test hy id (.of_forall (fun _ _ => rfl)) (fun i h => ?_)
    have e := near h

    have low : r ≺[poly] d i y := fun hot =>
      let ⟨t,_,m⟩ := marked_hot e (p e) hot; off i t m
    have c : Ev (‖mat.comp (fd (f i) y)‖ ≤ ‖mat‖ * ‖fd (f i) y‖) :=
      .of_forall (mat.opNorm_comp_le _)
    simp only [id_eq]
    ugrow [c,cold a.mold (p e).seat low,b e]
  · intro w n l v hv
    have nw : ‖w‖ ≲[poly] 1 := by tempo [n,(temp hy).coercive w]
    have s (i : Hy Lift) (h : Ev (i ∈ live f y)) :
        ‖mat (fd (f i) y v) *ᵥ w‖ ≺[poly] 1 ∧
        (bil (gph y) w v ≺[poly] 1 → ‖fd (f i) y v‖ ≺[poly] 1) := by
      have e := near h
      by_cases hot : d i y ≲[poly] r
      · obtain ⟨t,s,m⟩ := marked_hot e (p e) hot
        have j := (l i t).resolve_left (fun k => k m)
        obtain ⟨c,hc,hw,hv'⟩ := s.arrow.parallel n (by ugrow [j,s.dot w,yr])
        obtain ⟨a,d⟩ := polarized a.mold s (p e).far hv hc hw
        exact ⟨by ugrow [a,b e],fun g => by ugrow [d (hv' v hv g),b e]⟩
      · obtain ⟨a,d⟩ := cold_pair a.mold (p e).seat hot hv nw
        exact ⟨by ugrow [a,b e],fun _ => by ugrow [d,b e]⟩
    refine ⟨a.test hy (fun F => F v *ᵥ w) ?_ (fun i h => (s i h).1),
      fun g => a.test hy (fun F => F v) (.of_forall (fun _ _ => rfl)) (fun i h => ?_)⟩
    · exact .of_forall (fun _ _ => add_mulVec ..)
    change ‖mat (fd (f i) y v)‖ ≺[poly] 1
    vgrow [(s i h).2 g]

end

/-!
# Matching to the site models

For r-sized charts (strong; tiny sites in weak), we compare in the
vertex's affine coordinates to the model given in synthetic coordinates.
For the larger weak matching region the coordinates are the actual
chart coordinates; we compare to the metric pulled by that chart.

This proves the matching hypotheses on the shells, and we finish
the shell API.
-/

abbrev Jt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Hy (V 4)) (A : Hy ℝ) (f : Hy (V 4 → E)) :=
  AllJetAt poly A f y

abbrev vtx : Hy (Lift → Vertex) := kit.vertex
abbrev len : Hy (Lift → ℝ) := fun i => (vtx i).L
abbrev frm : Hy (Lift → Mat 4 4) := fun i => (vtx i).E

open SmoothBranching.EAlg
open SmoothBranching.Rig.Pulse (action bg)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B l : Hy ℝ}

lemma adjust {u u' : Hy (V 4 → E)} {β : Budget} (h : Solo β A l u x)
    (e : Ev (u' =ᶠ[𝓝 x] u)) :
    Solo β A l u' x :=
  (h.joint.congr (v := fun _ => u') (e.mono fun e =>
    e.comp_tendsto (continuous_snd.tendsto ((0 : V 2),x)))).solo

lemma chord_jet [CompleteSpace F] {h : Hy (E → F)} {u v : Hy (V 4 → E)}
    (hu : Jt y 1 u) (hv : Jt y 1 v) (hg : Jt y A (fun x => u x - v x))
    (hh : ∀ w : Hy E, ‖w‖ ≲[poly] 1 → AllJetAt poly B h w) :
    Jt y (B*A) (fun x => h (u x) - h (v x)) := by
  refine hg.comp_sub hu hv fun w e => hh w ?_
  have b : Ev (‖w‖ ≤ ‖u y‖+‖v y‖) := by
    filter_upwards [e] with _ g
    rw [← mem_closedBall_zero_iff]
    exact (convex_closedBall _ _).segment_subset
      (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right (norm_nonneg _)))
      (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_left (norm_nonneg _))) g
  ugrow [b,hu.val,hv.val]

lemma act_gap {u v : Hy (V 4 → Mat 4 4)}
    (hu : Jt y 1 u) (hv : Jt y 1 v) (hg : Jt y A (fun x => u x - v x)) :
    Jt y A (fun x => action (u x) - action (v x)) :=
  (chord_jet hu hv hg (fun _ h => action_all (.id h))).mono (by ugrow [])

lemma act {u : Hy (V 4 → Mat 4 4)} (hu : Jt y 1 u) :
    Jt y 1 (fun x => action (u x)) :=
  (action_all hu).mono (by ugrow [])

lemma scale_plot (hy : ‖y‖ ≲[poly] 1) {u : Hy (V 4 → E)}
    (h : Solo poly A r u (r • y)) :
    Jt y A (fun w => u (r • w)) :=
  h.plot (by ugrow [r_pos]) (by simp only [← smul_sub]; pjet [hy]) (.of_forall rfl)

end

/-! ## Matching at the r scale -/

abbrev target : Hy (Lift → V 4 → V 4) :=
  fun i y => (chart kit i).ψ (r • y)

abbrev localRead : Hy (Lift → Fabric → Fabric) :=
  fun i u w => u (site i + (r*len i) • w)

structure Focus (i : Hy Lift) (y : Hy (V 4)) : Prop where
  has : Ev (kit.has i)
  fit : ‖y‖ ≲[poly] 1

structure Hub (i : Hy Lift) (x : Hy (V 4)) : Prop where
  view : Ev (View kit i x)
  small : R i x ≺[poly] 1

namespace Hub

variable (p : Hub i x)
include p

lemma seat : Seat i x := window (view_window p.view)

lemma has : Ev (kit.has i) := p.seat.has

lemma size : rad x ≐[poly] len i := by
  tempo [p.seat.ticks,p.seat.loc,p.small,radius_diff x (site i),swapn x (site i),
    good.length_tick p.has]

omit p in
lemma of_gap (hi : Ev (kit.has i)) (h : ‖x-site i‖ ≺[poly] len i) : Hub i x := by
  have g : ‖x-site i‖ ≺[subp] rad (site i) := by tempo [h,good.length_tick hi]
  have v := lit_view (venue.near_vertex hi g)
  have s := venue.sight v
  exact ⟨v,by tempo [s.displacement_age,s.ticks,h,radius_near g,good.length_tick hi]⟩

lemma center : Ev (back kit i x ∈ center kit i) :=
  p.seat.mem.and (by tempo [R_tick r (back kit i x),p.small,δ_tick])

end Hub

structure Inner (i : Hy Lift) (x : Hy (V 4)) : Prop extends Hub i x where
  inner : R i x ≲[poly] r

lemma frames {i : Hy Lift} (hi : Ev (kit.has i)) :
    Ev (∀ z ∈ Ω kit i, DifferentiableAt ℝ (chart kit i).ψ z ∧
      ((chart kit i).M z).det ≠ 0 ∧ (jacmat (chart kit i).ψ z).det ≠ 0 ∧
      pull (met kit.g ((chart kit i).ψ z)) ((chart kit i).M z) = eta 4) :=
  let p := venue.prism hi
  ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
    let f := p.here hz
    ((ψ_reg_at p hz 1).mono fun c => c.differentiableAt (by simp)).and
      (f.mdet.and (f.jdet.and f.pull))

lemma reg_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Budget}
    {u : Hy (V 4 → E)} (h : Pulse.Reg β r A u z) (hb : β ≤ poly) :
    Solo poly A (Pulse.R r z) u z := h.mono_budget hb

namespace Focus

variable (p : Focus i y)
include p

lemma length : Ev (0 < len i) := venue.lift_length p.has

lemma localPt : Inner i (site i + (r*len i) • y) := by
  let x : Hy (V 4) := site i + (r*len i) • y
  have d : ‖x-site i‖ ≲[poly] r*len i := by
    simp only [x,add_sub_cancel_left]; vgrow [p.fit]
  have g : Hub i x := Hub.of_gap p.has (by tempo [d,p.length])
  exact ⟨g,by tempo [d,g.seat.displacement_age,g.size]⟩

lemma small : rad (r • y) ≲[poly] r := by vgrow [radius_tick (r • y),p.fit]

lemma tick : Pulse.R r (r • y) ≐[poly] r := by
  tempo [p.small,R_tick r (r • y),radius_tick (r • y)]

lemma prism : Prism kit i := venue.prism p.has

lemma center : Ev (r • y ∈ center kit i) := by
  have h : Ev (rad (r • y) < 4*δ ∧ rad (r • y) < 20*δ) := by tempo [p.small,δ_tick]
  filter_upwards [Ω_ball,h] with _ g h using ⟨g _ _ _ h.1,h.2⟩

lemma close : Prism.Close kit i (r • y) := p.prism.close p.center

lemma identity : Ev (∀ᶠ w in 𝓝 y, back kit i (target i w) = r • w) := by
  filter_upwards [p.center,Ω_open,back_chart p.prism] with _ e o g
  exact ((continuous_const_smul r).continuousAt.eventually ((o _ _).mem_nhds e.1)).mono
    fun _ h => g h

lemma forward :
    Jt y (len i*r^2) (fun w => target i w - (vtx i).z (r • w)) :=
  scale_plot p.fit <| solo_mono
    (Solo.narrow (reg_poly p.close.quadratic (mac_subp.trans subp_poly))
      (by tempo [p.tick]) (by ugrow [p.tick])) (by ugrow [p.tick])

lemma displacement : Jt y (r*len i) (fun w => target i w - site i) := by
  have a : Jt y (r*len i) (fun w => (vtx i).z (r • w) - site i) := by
    have c : ‖frm i‖ ≲[poly] 1 := by tempo [good.frame p.has]
    simp only [Vertex.z,site,vtx,add_sub_cancel_left]
    pjet [p.fit,c]
  simpa only [sub_add_sub_cancel] using
    (p.forward.mono (by tempo [])).add a

lemma hub : Inner i (target i y) := by
  have g : Hub i (target i y) := Hub.of_gap p.has (by tempo [p.displacement.val,p.length])
  exact ⟨g,by tempo [p.displacement.val,g.seat.displacement_age,g.size]⟩

lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (V 4 → E)} (h : RawJet poly A r u (target i y)) :
    Jt y A (fun w => u (target i w)) :=
  Solo.plot (g := target i) h (by ugrow [p.hub.seat.ticks])
    (by
      simpa only [sub_sub_sub_cancel_right] using
        (p.displacement.sub (.const p.displacement.val)).mono
          (show _ ≲[poly] r*rad (target i y) by ugrow [p.hub.size]))
    (.of_forall rfl)

lemma read {u : Hy Fabric}
    (h : RawJet poly A r u (site i + (r*len i) • y)) :
    Jt y A (localRead i u) :=
  let g := p.localPt
  Solo.plot (g := fun w => site i + (r*len i) • w) h (by ugrow [g.seat.ticks]) (by
    simp only [add_sub_add_left_eq_sub, ← smul_sub]
    pjet [g.size,p.fit]) (.of_forall rfl)

lemma frame : ‖frm i‖ ≲[poly] 1 := by tempo [good.frame p.has]

lemma frm_jet : Jt y 1 (fun _ => frm i) := .const p.frame

lemma mount_jet :
    Jt y 1 (fun w => mount kit i (target i w)) :=
  let s := p.hub.seat
  p.plot (s.solo_mount.narrow (by ugrow [s.ticks]) (by ugrow [s.ticks]) |>.mono_budget subp_poly)

lemma recoil_jet :
    Jt y r (fun w => Prism.tensor kit i (r • w) - 1) := by
  refine scale_plot p.fit (solo_mono
    ((reg_poly p.close.compare (mac_subp.trans subp_poly)).narrow
      (by tempo [p.tick]) (by ugrow [p.tick])) ?_)
  cases h : weak <;> simp only [recoil,h,Bool.false_eq_true,↓reduceIte] <;> tempo [p.tick]

lemma jac_gap : Jt y (len i*r)
    (fun w => jacmat (chart kit i).ψ (r • w) - len i • frm i) := by
  let d := solo_der (reg_poly p.close.quadratic (mac_subp.trans subp_poly)) (by tempo [p.tick])
  have j := scale_plot p.fit (d.narrow (by tempo [p.tick]) (by ugrow [p.tick]))
  refine (((j.map (matCL 4 4).symm.toContinuousLinearMap).mono (by tempo [p.tick]))).congr ?_
  filter_upwards [frames p.has,Ω_open,p.center] with _ f o e
  filter_upwards [(continuous_const_smul r).continuousAt.eventually ((o _ _).mem_nhds e.1)]
    with w hw
  apply (matCL 4 4).injective
  simp only [map_sub,map_smul,matCL_jacmat,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact ((f _ hw).1.hasFDerivAt.sub
    ((((matCL 4 4) (frm i)).hasFDerivAt.const_smul (len i)).const_add (site i))).fderiv.symm

lemma mount_gap :
    Jt y r (fun w => mount kit i (target i w) - frm i) := by
  have j : Jt y r (fun w =>
      (len i)⁻¹ • (jacmat (chart kit i).ψ (r • w) - len i • frm i) -
        mount kit i (target i w) * (Prism.tensor kit i (r • w)-1)) := by
    pjet [p.mount_jet,p.recoil_jet,p.jac_gap,p.length]
  apply j.congr
  filter_upwards [frames p.has,Ω_open,p.center,p.length,p.identity] with _ f o e l b
  filter_upwards [b,
    (continuous_const_smul r).continuousAt.eventually ((o _ _).mem_nhds e.1)] with w b h
  unfold mount Prism.tensor Prism.compare
  rw [b,mul_sub,mul_one,mul_smul_comm,←Matrix.mul_assoc,mat_mul_inv (f _ h).2.1,
    one_mul,smul_sub,inv_smul_smul₀ l.ne']
  abel

/-- Match to model k if the inset and size estimates hold on the inner chart. -/
lemma agree {u v : Hy Fabric} {B : Hy ℝ}
    (size : ∀ x : Hy (V 4), Inner i x → RawJet poly A r u x)
    (ins : ∀ x : Hy (V 4), Inner i x → RawJet poly B r (inset kit i u v) x)
    (cost : A*r ≲[poly] B) :
    Jt y B (inFrame r (vtx i) u - v) := by
  let c : Hy (V 4 → V 4) := fun w => (r*len i)⁻¹ • (target i w - site i)
  have hc : Jt y 1 c := by unfold c; pjet [p.displacement]
  have hf : Jt y 1 (fun w => frm i *ᵥ w) := by pjet [p.fit,p.frame]
  have d : Jt y r (fun w => c w - frm i *ᵥ w) := by
    refine ((p.forward.const_smul (.refl (r*len i)⁻¹)).mono (by ugrow [])).congr ?_
    filter_upwards [r_pos,p.length] with _ rp l
    refine .of_forall fun w => ?_
    change _ = (r*len i)⁻¹ • (_ - (site i + len i • (frm i *ᵥ (r • w))))
    rw [mulVec_smul,smul_smul,mul_comm (len i) r,←sub_sub,smul_sub,
      inv_smul_smul₀ (mul_pos rp l).ne']
  have du := chord_jet hc hf d (h := localRead i u) fun z hz =>
    let g : Focus i z := ⟨p.has,hz⟩
    g.read (size _ g.localPt)
  have j := p.plot (size _ p.hub)
  have s : Jt y B (fun w =>
      inset kit i u v (target i w) -
        (readout kit i (target i w) - action (frm i)) *ᵥ u (target i w) -
        action (frm i) *ᵥ (localRead i u (c w)-localRead i u (frm i *ᵥ w))) := by
    unfold readout
    pjet [p.plot (ins _ p.hub), act_gap p.mount_jet p.frm_jet p.mount_gap,
          act p.frm_jet,du,j,cost]
  apply s.congr
  filter_upwards [p.identity,p.length,r_pos] with _ e l rp
  filter_upwards [e] with w hw
  rw [Pi.sub_apply,inFrame,inset,hw,inv_smul_smul₀ rp.ne',
    sub_mulVec,mulVec_sub,localRead,smul_inv_smul₀ (mul_pos rp l).ne',add_sub_cancel]
  rw [localRead,mul_comm r]
  unfold site frm len vtx
  abel

end Focus

variable {w : Hy (ℕ → Fabric)}

/-! ## Strong inner estimates -/

lemma back_solo {u : Hy Fabric} {l : Hy ℝ} (j : RawJet poly A l u x) :
    Solo poly A (l*rad x) u x := j

lemma others (hf : Mold kit √b f) (p : Hub i x) :
    RawJet poly r r (chorus f - f i) x := by
  refine ((hf.plays.less_one venue p.seat.ne subp_poly p.view (s := r*rad x) (A := r)
    (fun j h e => ?_)).mono (by tempo [count_tick])).solo
  have s := venue.sight h
  exact (s.thin_boost subp_poly (hf.slot h).size_poly).mono
    (by tempo [venue.repel_age h p.view e,p.small])

lemma strong_in (hf : Mold kit √b f) (ins : StrongInset kit f w) (p : Inner i x) :
    RawJet poly r r (inset kit i (core kit slitWidth f) (w i.1)) x := by
  let u : Hy Fabric := core kit slitWidth f
  have j : RawJet poly r r (u - f i) x := by
    refine adjust (others (sparse_slit hf).mold p.toHub) ?_
    filter_upwards [slit_full p.seat.toSight f slit_tick.1
      (by tempo [slit_tick,p.inner,p.seat.ticks])] with _ e
    exact (EventuallyEq.refl _ u).sub e.symm
  have g := (p.seat.solo_readout.narrow p.seat.ageMeter.nz
    (show r*rad x ≲[subp] _ by ugrow [p.seat.ticks])).mono_budget subp_poly
  have a : Solo poly r (r*rad x) (fun y =>
      readout kit i y *ᵥ (u-f i) y + inset kit i (f i) (w i.1) y) x := by
    pjet [g,back_solo j,back_solo (ins p.view p.inner)]
  simpa only [Pi.sub_apply,mulVec_sub,inset,sub_add_sub_cancel] using! a

lemma strong (hw : weak = false) (hf : Mold kit √b f) (ins : StrongInset kit f w) :
    StrongArms kit slitWidth f w :=
  let s := sparse_slit hf
  { shell := {
      size := fun _ e => s.raw e (fun _ h => good.big (live_seat h).has hw)
      inner := fun _ e _ hy => Focus.agree ⟨e.left,hy⟩
        (fun _ p => (s.mold.size venue p.seat.ne).solo.mono_budget subp_poly)
        (fun _ => strong_in hf ins) (by tempo []) }
    graze := s.graze hw
    outer := s.outer hw
    shield := fun hg => (s.shield hg).mono (by tempo [])
    grad := fun n => (s.integral n).trans (by tempo [count_tick])
    dose := skirt_dose hf }

/-! ## Weak matching -/

lemma soloist (p : Hub i x) (hw : weak = true) (hf : Mold kit A f) :
    Ev (chorus f =ᶠ[𝓝 x] f i) := by
  have e : Ev (∀ j ∈ roster kit x, ¬ i ≠ j) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_not.mpr fun b =>
      p.small ((venue.clear_age hw p.view (venue.mem_roster.mp h) b).2.mono subp_poly)
  filter_upwards [e,hf.support.local_chorus venue p.seat.ne,venue.mem_roster.mpr p.view]
    with _ e h k
  have g : roster kit x = {i} :=
    Finset.ext fun j => by
      rw [Finset.mem_singleton]
      exact ⟨fun m => (of_not_not (e j m)).symm, fun r => r.symm ▸ k⟩
  simpa [g] using h

lemma tiny (hw : weak = true) (hf : WeakMold kit f) (ins : WeakInset kit f w)
    (hi : Ev (i.1 ∈ kit.tiny)) (hy : ‖y‖ ≲[poly] 1) :
    Jt y (r^2) (inFrame r (vtx i) (chorus f) - tinyKey kit i.1) := by
  refine Focus.agree (A := r^(1.463:ℝ)) ⟨(good.tiny.and hi).mono (fun h => h.1 h.2),hy⟩
    (fun x p => adjust ((hf.small.size_slot venue i x).solo.mono_budget subp_poly) ?_)
    (fun x p => adjust (ins.tiny hi p.view p.inner) ?_) (by tempo [])
  · filter_upwards [soloist p.toHub hw hf.mold,hi] with _ e h
    simpa [smallSlots,sectionOf,h] using e
  · exact (soloist p.toHub hw hf.mold).mono fun e =>
      e.mono fun _ g => by unfold inset; rw [g]

abbrev lj : Hy (Lift → V 4 → Mat 4 4) :=
  fun i x => len i • jacmat (back kit i) x

abbrev unframe : Hy (Lift → V 4 → Mat 4 4) :=
  fun i x => (mount kit i x)⁻¹

abbrev weight : Hy (Lift → V 4 → ℝ) :=
  fun i x => R i x * rad x

namespace Hub

variable (p : Hub i x)
include p

lemma tick :
    Ev (0 < rad x ∧ 0 < R i x ∧ 0 < len i ∧ 0 < weight i x) ∧
      r ≲[poly] R i x ∧ rad x ≐[poly] len i := by
  unfold weight
  tempo [p.seat.ticks,p.size,venue.lift_length p.has]

lemma einv : Ev ((frm i).det ≠ 0) ∧ ‖(frm i)⁻¹‖ ≲[poly] 1 := by
  have e := p.seat.prism.M_zero
  have g := p.seat.prism.here (z := 0) (Ω_zero.mono fun h => h _ _)
  refine ⟨?_,?_⟩
  · filter_upwards [e,g.mdet] with _ e h
    rwa [e] at h
  · tempo [g.minv,e.mono (fun h => congrArg (fun m => ‖m⁻¹‖) h)]

lemma thru {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (V 4 → E)} (h : Solo poly A (R i x) u (back kit i x)) :
    Solo poly A (weight i x) (fun y => u (back kit i y)) x :=
  (h.joint.comp (w := fun _ => back kit i) (by ugrow [p.tick])
    ((p.seat.back_diff (.refl _)).joint.mono_budget subp_poly) (.of_forall rfl)).solo

lemma close : Prism.Close kit i (back kit i x) :=
  p.seat.prism.close p.center

lemma inverse_gap :
    Solo poly (R i x ^ 2) (weight i x)
      (fun y => back kit i y - (len i)⁻¹ • ((frm i)⁻¹ *ᵥ (y-site i))) x := by
  have g := p.thru (reg_poly p.close.quadratic (mac_subp.trans subp_poly))
  have h : Solo poly (R i x ^ 2) (weight i x)
      (fun y => -((len i)⁻¹ • ((frm i)⁻¹ *ᵥ
        ((chart kit i).ψ (back kit i y) - (vtx i).z (back kit i y))))) x := by
    pjet [g,p.einv]
  apply adjust h
  filter_upwards [p.seat.eventually_right,p.einv.1,p.seat.Lpos] with _ e d l
  filter_upwards [e] with y hy
  rw [hy,Vertex.z,←sub_sub,mulVec_sub _ (_-_),mulVec_smul]
  change 0 < len i at l
  change _ = -(_ • (_ - len i • ((frm i)⁻¹ *ᵥ ((frm i)*ᵥ _))))
  rw [inv_mulVec_mulVec₀ d,smul_sub,inv_smul_smul₀ l.ne',neg_sub]

lemma back_jac :
    Ev (∀ᶠ y in 𝓝 x, jacmat (back kit i) y =
      (jacmat (chart kit i).ψ (back kit i y))⁻¹) :=
  p.seat.eventually_der.mono fun e => e.mono fun _ h => by
    apply (matCL 4 4).injective
    rw [matCL_jacmat,h.fderiv]
    rfl

lemma lj_size :
    Solo poly 1 (weight i x) (lj i) x := by
  have g : Solo poly 1 (weight i x)
      (fun y => len i • (jacmat (chart kit i).ψ (back kit i y))⁻¹) x := by
    have h := (p.seat.solo_reg p.seat.jinv).mono_budget subp_poly
    pjet [h,p.tick]
  exact adjust g (p.back_jac.mono fun e => e.mono fun _ h => by unfold lj; rw [h])

lemma unframe_gap (hw : weak = true) :
    Solo poly (R i x ^ 2) (weight i x) (fun y => unframe i y - lj i y) x := by
  have g := p.thru (reg_poly p.close.compare (mac_subp.trans subp_poly))
  simp only [recoil,hw,↓reduceIte] at g
  have h : Solo poly (R i x ^ 2) (weight i x)
      (fun y => (Prism.tensor kit i (back kit i y)-1)*lj i y) x := by
    pjet [g,p.lj_size]
  apply adjust h
  filter_upwards [p.back_jac,p.seat.eventually_full,p.seat.Lpos,frames p.has]
    with _ e s l f
  filter_upwards [e,s] with y e s
  have d := (f _ s.2.2.1).2.2.1
  rw [sub_mul,one_mul]
  congr 1
  rw [lj,e,Prism.tensor,Prism.compare,smul_mul_assoc,mul_smul_comm,
    inv_smul_smul₀ l.ne',Matrix.mul_assoc,mat_mul_inv d,mul_one]

lemma project_gap (hw : weak = true) :
    Solo poly (R i x ^ 2) (weight i x)
      (fun y => project kit i y - action (lj i y)) x :=
  act_gap (p.seat.solo_minv.mono_budget subp_poly) p.lj_size (p.unframe_gap hw)

lemma bg :
    Ev (∀ᶠ y in 𝓝 x, kit.g y = bg (unframe i y) ∧ project kit i y * readout kit i y = 1) := by
  filter_upwards [p.seat.eventually_full,frames p.has] with _ e f
  filter_upwards [e] with y g
  obtain ⟨_,d,_,h⟩ := f _ g.2.2.1
  rw [g.2.2.2.2] at h
  constructor
  · have k : mat (Pulse.bg (unframe i y)) = mat (kit.g y) := by
      rw [Pulse.mat_bg,←h,←pull_mul,unframe,mount,mat_mul_inv d,pull_one]
      rfl
    rw [← ten_mat (kit.g y),←k,ten_mat]
  · rw [project,readout,←Pulse.action_mul,mount,mat_mul_inv d,Pulse.action_one]

lemma base (hw : weak = true) :
    Solo poly (R i x ^ 2) (weight i x) (fun y => kit.g y - Pulse.bg (lj i y)) x := by
  have g : Solo poly (R i x ^ 2) (weight i x)
      (fun y => (project kit i y-action (lj i y)) *ᵥ Pulse.mink) x := by
    pjet [p.project_gap hw]
  exact adjust g (p.bg.mono fun e => e.mono fun _ h => by dsimp only; rw [h.1,sub_mulVec]; rfl)

lemma narrow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (V 4 → E)} (h : Solo poly A (weight i x) u x) :
    Solo poly A (r*rad x) u x :=
  h.narrow (by ugrow [p.tick]) (by unfold weight; ugrow [p.tick])

lemma incr (hw : weak = true) (hb : Ev (kit.big i)) (hf : WeakMold kit f)
    (ins : WeakInset kit f w) (hx : R i x ≲[poly] r^(0.30:ℝ)) :
    Solo poly (r^(1.5:ℝ) * R i x + r^2) (r*rad x)
      (fun y => chorus (largeSlots kit f) y - action (lj i y) *ᵥ
        w i.1 (r⁻¹ • back kit i y)) x := by
  have j : Solo poly (r^(1.5:ℝ) * R i x + r^2) (r*rad x)
      (fun y => (project kit i y-action (lj i y)) *ᵥ (readout kit i y *ᵥ f i y)
        + action (lj i y) *ᵥ inset kit i (f i) (w i.1) y) x := by
    have u : Solo poly 1 (weight i x) (readout kit i) x :=
      p.seat.solo_readout.mono_budget subp_poly
    pjet [p.narrow (p.project_gap hw),act (p.narrow p.lj_size),
      p.narrow u,(p.seat.thin_boost subp_poly (hf.mold.slot p.view).size_poly).solo,
      back_solo (ins.big hb p.view hx),p.tick]
  apply adjust j
  filter_upwards [p.bg,hb,soloist p hw hf.large] with _ e b g
  filter_upwards [e,g] with y e g
  have q : largeSlots kit f i = f i := by simp [largeSlots,sectionOf,b.2]
  rw [g,q,inset,sub_mulVec,mulVec_mulVec,e.2,one_mulVec,mulVec_sub]
  abel

end Hub

lemma flat (hw : weak = true) (hb : Ev (kit.big i))
    (hr : rad (site i) ≐[mac] 1)
    (hf : WeakMold kit f) (ins : WeakInset kit f w)
    (hx : ‖x-site i‖ ≲[poly] r^(0.30:ℝ)) :
    Flattened kit.g (chorus (largeSlots kit f)) (vtx i) (w i.1) (back kit i)
      x (r+‖x-site i‖) := by
  have l : len i ≐[poly] 1 := by tempo [hr,good.length_tick hb.left]
  have p := Hub.of_gap (x := x) hb.left (by tempo [l,hx])
  have t : (r + ‖x-site i‖) ≐[poly] R i x := by
    tempo [p.seat.displacement_age,p.tick,l]
  have hp : Ev (weight i x ≠ 0) := by ugrow [p.tick]
  have e : (r + ‖x-site i‖)*rad x ≲[poly] weight i x := by unfold weight; ugrow [t]
  exact ⟨(p.inverse_gap.narrow hp e).mono (by ugrow [t]),
    ((p.base hw).narrow hp e).mono (by ugrow [t]),
    (p.incr hw hb hf ins (by tempo [t,hx])).mono (by tempo [t,p.tick])⟩

lemma weak_arms (hw : weak = true) (hf : WeakMold kit f) (ins : WeakInset kit f w) :
    WeakArms kit f w :=
  let s := sparse_weak hw hf.mold
  { shell := ⟨fun _ => raw_weak hw hf,
      fun _ b h => ⟨_,fun _ => flat hw b h hf ins⟩⟩
    tiny := fun {i} hi {y} hy => tiny (i := i) (y := y) hw hf ins hi hy
    shield := (s.shield good.like).mono (by tempo [])
    grad := fun n => (s.integral n).trans (by tempo [weak_cost hw]) }

omit [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep] in
theorem shellAPI [WaveAPI] [CylAPI] : ShellAPI where
  costs hd :=
    letI : Scene := ⟨_,hd⟩
    costs
  strong hw := by
    refine ⟨slitWidth,?_,?_,fun hd _ _ hf ins => ?_⟩
    · unfold slitWidth; ugrow [clear_tick]
    · unfold slitWidth; ugrow [clear_tick]
    let : Scene := ⟨_,hd⟩
    exact strong hw hf ins
  weakArms hw _ hd _ _ hf ins :=
    letI : Scene := ⟨_,hd⟩
    weak_arms hw hf ins

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Shell.shellAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell
