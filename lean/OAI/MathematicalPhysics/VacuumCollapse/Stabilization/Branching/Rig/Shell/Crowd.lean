module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell.Chords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Shell.Mass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesMetric
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.ArrayShellAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Crowding and volume bounds

Ml3, finite-stop version, and geometry for Ml4.

* `Busy`, `overlap`: subpower count at a point (d sufficiently small).
* `Swatch` on a recentered annulus: one site's shell set at fixed scales.
  Volume bounds using a label coordinate if needed. Sky-cap refinement.
* `JointCut`: intersection for a nonadjacent pair when both widths
  negligible. Stronger volume bounds; temporal slab for norm tests.
* `racks` for dyadic discretization of shell scales.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shell

open Set Filter SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Dome Matrix
open SmoothBranching.Cyl hiding back
open Branching.Rig.Flight hiding age Cone
open SmoothBranching.Rig.Flight hiding age Cone
open SmoothBranching.Bichar hiding mom
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

-- Bundle through all-depth hypotheses for geometry

set_option linter.unusedSectionVars false

/-! ## Overlap -/

lemma Heavy.two {α : Type} {β : Budget} {A : Hy (Set α)}
    (h : Heavy β (fun s => s.ncard) 1 A) :
    ∃ i j : Hy α, Ev (i ∈ A) ∧ Ev (j ∈ A) ∧ Ev (i ≠ j) := by
  have c : Ev (1 < A.ncard) := by
    have : Ev ((1:ℝ) < A.ncard) := by ugrow [h.pos,h.high]
    exact this.mono (by intro _ h; exact_mod_cast h)
  have g : Ev (∃ i j, i ∈ A ∧ j ∈ A ∧ i ≠ j) := by
    filter_upwards [c] with _ h
    by_contra! n
    have u : A.Subsingleton := fun i hi j hj => n i j hi hj
    exact h.not_ge ((ncard_le_one u.finite).mpr (fun _ h _ h' => u h h'))
  simpa only [ev_exists,ev_and] using g

variable [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep]
variable {i j : Hy Lift} {x y : Hy (V 4)} {h k : Hy Half}

abbrev sep : Hy ℝ := Kit.clearance b
abbrev baseLift (i : Lift) : Lift := (i.1,0)

structure Busy (i : Hy Lift) (x : Hy (V 4)) : Prop extends Seat i x where
  narrow : d i x ≺[subp] sep

lemma coincident (s : Busy i x) (t : Busy j x)
    (u : R i x ≲ d i x) (v : R j x ≲ d j x) :
    Ev (i = j) := by
  by_contra n
  have a : ‖site j-site i‖ ≺[subp] sep * rad x := by
    ugrow [tri (site j) x (site i),s.loc,t.loc,s.narrow,t.narrow,s.ticks,u,v]
  have c : Ev (sep * rad (site i) ≤ ‖site j-site i‖) := by
    filter_upwards [ev_not.mpr n,s.has,t.has,venue.spaced] with _ n f g h using h _ f _ g n
  apply a
  ugrow [a,c,s.ticks,clear_tick,radius_diff (site i) x,s.narrow,u,s.loc,s.spos]

def Ordered : Hy ((ℕ → ℕ) → Prop) :=
  fun c =>
    ∀ i ∈ kit.slots, ∀ j ∈ kit.slots, i ≠ j → c i = c j →
      (kit.v i).x 0 ≤ (kit.v j).x 0 → Around budget⁻¹ (kit.v i).x (kit.v j).x →
      ∀ x, Around sep (kit.v i).x x →
        ∀ y, Around sep (kit.v j).x y →
          (Lor.ofSlice gph).Chron X x y

lemma groups (hw : weak = false) :
    ∃ (c : Hy (ℕ → ℕ)) (n : Hy ℕ), Ev (Ordered c) ∧
      n ≲[mac] 1 ∧ Ev (∀ i ∈ kit.slots, c i < n) := by
  obtain ⟨n,h⟩ := ev_exists.mp ((good.strongTests hw).mono fun h => h.groups)
  obtain ⟨c,e⟩ := ev_exists.mp h.right
  refine ⟨c,n,e.right,?_,e.left⟩
  ugrow [h.left,budget_tick,show Ev (0 ≤ (n:ℝ)) from .of_forall (Nat.cast_nonneg _)]

lemma birth_small (s : Busy i x) (hc : Ev (Dome.Cone kit i h x)) :
    rad (birth i h x) ≐[mac] rad (site i) ∧
    ‖birth i h x-site i‖ ≺[subp] sep*rad (site i) ∧
    Ev (Around sep (site i) (birth i h x)) := by
  have e : Strike i h x := ⟨s.toSeat,hc⟩
  unfold Around
  tempoB [e.emit (by tempoB [s.narrow,clear_tick]),s.narrow,s.spos,clear_tick]

lemma repr_tick (hi : Ev (kit.has i)) :
    rad (site (baseLift i)) ≐[mac] 1 := by
  simp only [site,baseLift,Kit.vertex_zero]
  exact (venue.rep_rad hi).2

lemma cron (hw : weak = false) (s : Busy (baseLift i) x) (t : Busy (baseLift j) x)
    {c : Hy (ℕ → ℕ)} (ho : Ev (Ordered c)) (same : Ev (c i.1 = c j.1))
    (cs : Ev (Dome.Cone kit (baseLift i) h x))
    (ct : Ev (Dome.Cone kit (baseLift j) h x))
    (close : ‖site (baseLift j)-site (baseLift i)‖ ≺[subp] 1)
    (time : Ev (site (baseLift i) 0 ≤ site (baseLift j) 0)) :
    Ev (i.1 = j.1) := by
  let v : Hy (V 4) := site (baseLift i)
  let w : Hy (V 4) := site (baseLift j)
  let a : Hy (V 4) := birth (baseLift i) h x
  let b' : Hy (V 4) := birth (baseLift j) h x
  have m := repr_tick (i := i) s.has
  have n := repr_tick (i := j) t.has
  have aa := birth_small s cs
  have bb := birth_small t ct
  have ab : ‖b'-a‖ ≺[subp] rad a := by
    ugrow [tri b' w v,tri b' v a,m,n,aa.1,aa.2.1,bb.2.1,close,mac_subp,clear_tick]
  have ar : Ev (Around δ a b' ∧ Around budget⁻¹ v w) := by
    unfold Around
    ugrow [ab,radius_tick a,close,m,s.spos,δ_tick,budget_tick,mac_subp]
  have e := Strike.sees ⟨s.toSeat,cs⟩
  have f := Strike.sees ⟨t.toSeat,ct⟩
  filter_upwards [e,f,ar,s.has,t.has,good.ribbon.same,ho,same,time,aa.2.2,bb.2.2,
    good.fake_eq hw] with _ e f ar si tj no ho same time x y st
  by_contra h
  apply no _ _ _ _ e _ _ f ar.1
  rw [st]
  simp only [v,w,site,baseLift,Kit.vertex_zero] at time ar x y
  exact ho _ si _ tj h same time ar.2 _ x _ y

def Bucket : Hy (V 4 → Option Half → Set Lift) :=
  fun x =>
    let f := fun h i => Dome.Cone kit (baseLift i) h x
    fun
    | .none => {i | ∀ h, ¬ f h i}
    | .some h => {i | f h i}

lemma absence (s : Busy (baseLift i) x) (p : Ev (i ∈ Bucket x none)) :
    R (baseLift i) x ≲ d (baseLift i) x := by
  by_contra n
  obtain ⟨h,e⟩ := s.strike n
  exact ev_not.mp (p.mono fun p => p h) e.cone

lemma one_bucket (hw : weak = false) (s : Busy (baseLift i) x) (t : Busy (baseLift j) x)
    {c : Hy (ℕ → ℕ)} (ho : Ev (Ordered c)) (same : Ev (c i.1 = c j.1))
    {b : Hy (Option Half)} (bi : Ev (i ∈ Bucket x b)) (bj : Ev (j ∈ Bucket x b))
    (close : ‖site (baseLift j)-site (baseLift i)‖ ≺[subp] 1)
    (e : Ev (i.2 = j.2)) :
    Ev (i = j) := by
  suffices f : Ev (i.1 = j.1) from (f.and e).mono fun ⟨f,e⟩ => Prod.ext f e
  have c : Ev ((i ∈ Bucket x none ∧ j ∈ Bucket x none) ∨
      ∃ h, Dome.Cone kit (baseLift i) h x ∧ Dome.Cone kit (baseLift j) h x) := by
    filter_upwards [bi,bj] with _ u v
    cases eq : b with
    | none =>
      rw [eq] at u v
      exact .inl ⟨u,v⟩
    | some h =>
      rw [eq] at u v
      exact .inr ⟨h,u,v⟩
  rcases ev_or.mp c with g|g
  · exact (coincident s t (absence s g.left) (absence t g.right)).mono fun h =>
      show (baseLift i).1 = (baseLift j).1 from congrArg Prod.fst h
  obtain ⟨h,ch⟩ := ev_exists.mp g
  by_cases tm : Ev (site (baseLift i) 0 ≤ site (baseLift j) 0)
  · exact cron hw s t ho same ch.left ch.right close tm
  · refine (cron hw t s ho (same.mono Eq.symm) ch.right ch.left ?_
      ((ev_not.mpr tm).mono fun h => (not_le.mp h).le)).mono Eq.symm
    ugrow [close,swapn (site (baseLift i)) (site (baseLift j))]

lemma rep (s : Busy i x) {k : Hy ℤ} (e : Ev (i.2 = k)) :
    Busy (baseLift i) (dy (-k * period) x) := by
  obtain ⟨t,ht,ht',v⟩ := s.room
  have ci : Ev ((i.1,i.2 + -k) = baseLift i) :=
    e.mono fun e => by rw [←e,add_neg_cancel]
  have sc : Ev (Screen t kit (baseLift i) (dy (-k * period) x)) := by
    filter_upwards [ci,screen_echo s.prism,v] with _ ci eq v
    rwa [←ci,eq]
  refine ⟨seat_of ht ht' sc,?_⟩
  have eq : Ev (d (baseLift i) (dy (-k * period) x) = d i x) := by
    filter_upwards [ci,back_echo s.prism] with _ ci eq
    unfold d thin
    rw [←ci,eq]
  ugrow [eq,s.narrow]

lemma fixed_echo {A : Hy (Set Lift)} (hw : weak = false) {k : Hy ℤ}
    (spec : ∀ i : Hy Lift, Ev (i ∈ A) → Ev (i.2 = k) ∧ Busy (baseLift i) x)
    (high : Heavy subp (fun s => s.ncard) 1 A) : False := by
  obtain ⟨c,n,ho,cn,ci⟩ := groups hw
  obtain ⟨_,B,_,ba,hb,col⟩ := high.label (Finset.range n)
    (by simp only [Finset.card_range]; ugrow [cn,mac_subp])
    (fun i => c i.1)
    (fun i hi => (ci.and (spec i hi).2.has).mono fun ⟨e,h⟩ => Finset.mem_range.mpr (e _ h))
  let S : Finset (Option Half) := {none,some .past,some .future}
  have all (u : Option Half) : u ∈ S := by
    rcases u with _|(_|_) <;> simp [S]
  have ins (i : Hy Lift) : ∃ b : Hy (Option Half), Ev (b ∈ S) ∧ Ev (i ∈ Bucket x b) := by
    have g : Ev (∃ b, i ∈ Bucket x b) :=
      .of_forall (by
        intro
        by_cases h : ∃ h, Dome.Cone kit (baseLift i) h x
        · obtain ⟨h,e⟩ := h
          exact ⟨some h,e⟩
        · exact ⟨none,fun _ e => h ⟨_,e⟩⟩)
    obtain ⟨b,bx⟩ := ev_exists.mp g
    exact ⟨b,.of_forall (all b),bx⟩
  obtain ⟨bucket,C,_,cb,hc,bu⟩ := hb.pick S (by ugrow []) (Bucket x) (fun i _ => ins i)
  have bound (i : Hy Lift) (hi : Ev (i ∈ C)) : ‖site (baseLift i)‖ ≲[mac] 1 := by
    ugrow [radius_tick (site (baseLift i)),repr_tick (i := i) (spec i (ba (cb hi))).2.has]
  obtain ⟨F,fc,hf,close⟩ := hc.focus (fun i => site (baseLift i))
    (.of_forall (by intro; exact zero_lt_one)) (fun i j hi hj =>
      by vgrow [bound i hi,bound j hj,mac_subp])
  obtain ⟨i,j,fi,fj,ne⟩ := hf.two
  have si := spec i (ba (cb (fc fi)))
  have sj := spec j (ba (cb (fc fj)))
  exact ev_not.mp ne (one_bucket hw si.2 sj.2 ho
    (((col i (cb (fc fi))).and (col j (cb (fc fj)))).mono fun h => h.1.trans h.2.symm)
    (bu (fc fi)) (bu (fc fj)) (close j i fj fi)
    ((si.1.and sj.1).mono fun h => h.1.trans h.2.symm))

lemma overlap {S : Hy (Finset Lift)}
    (spec : ∀ i : Hy Lift, Ev (i ∈ S) → Busy i x) :
    S.card ≲[subp] 1 := by
  have m (i : Hy Lift) (hi : Ev (i ∈ S)) : Ev (i ∈ roll kit.slots x) :=
    venue.in_roll (by ugrow [T_tick]) (spec i hi).screen
  cases wk : weak with
  | true =>
    have sub : Ev (S ⊆ roll kit.slots x) := ev_forall.mpr (fun i => ev_imp.mpr (m i))
    have c : Ev (0 ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ (roll kit.slots x).card) :=
      sub.mono fun h => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_card h)⟩
    ugrow [venue.card_roll x,weak_cost wk,c]
  | false =>
    by_contra hn
    have high : Heavy subp (fun s => s.ncard) 1 (fun [u : UIdx] => (S : Set Lift)) := by
      refine ⟨.of_forall (Mass.count S.finite_toSet),?_⟩
      simpa only [ncard_coe_finset] using (show 1 ≺[subp] ↑S.card from hn)
    have ca : (roll {0} x).card ≲[subp] 1 := by
      have h : Ev (0 ≤ ((roll {0} x).card:ℝ) ∧
          ((roll {0} x).card:ℝ) ≤ ((2*(18*T))/Real.log 2 + 1)) := by
        filter_upwards [period_pos,T_tick.1] with _ p t
        have e := card_rollCall {0} p (ell x) (show 0 ≤ 18*T by positivity)
        exact ⟨Nat.cast_nonneg _,by simpa [roll] using e⟩
      ugrow [h,T_tick]
    obtain ⟨z,B,_,ba,hb,label⟩ := high.label _ ca (fun i => (0,i.2))
      (fun i hi => (m i hi).mono fun e => Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _,(Finset.mem_product.mp e).2⟩)
    refine fixed_echo (k := z.2) (x := dy (-z.2 * period) x) wk (fun i hi => ?_) hb
    have e : Ev (i.2 = z.2) := (label i hi).mono fun h => (Prod.ext_iff.mp h).2
    exact ⟨e,rep (spec i (ba hi)) e⟩

open Classical in
def nearby : Hy (V 4 → Finset Lift) :=
  fun x => (roll kit.slots x).filter fun i =>
    Screen (15/4) kit i x ∧ d i x ≤ sep ^ 2

lemma nearby_count (x : Hy (V 4)) : (nearby x).card ≲[subp] 1 := by
  classical
  apply overlap (x := x)
  intro i hx
  have p := hx.mono fun e => (Finset.mem_filter.mp e).2
  have s := seat_of (by norm_num) (by norm_num) p.left
  exact ⟨s,by ugrow [p.right,clear_tick,s.ticks]⟩

lemma nearby_cover (win : Ev (Window kit i y))
    (thin : d i y ≺[subp] sep ^ 2)
    (gap : ‖x-y‖ ≺[subp] sep ^ 2 * rad y) :
    Ev (i ∈ nearby x) := by
  have s := window win
  have hy : ‖x-y‖ ≺[subp] rad y := by ugrow [gap,clear_tick]
  have v : Ev (Screen (15/4) kit i x) :=
    s.margin (by norm_num) (by norm_num) (by norm_num) win hy
  unfold nearby
  simp only [Finset.mem_filter, ev_and]
  exact ⟨venue.in_roll (by ugrow [T_tick]) v, v,
    by ugrow [(s.sizes hy).2, s.ticks, thin, gap]⟩

/-! ## Volume estimates on a recentered annulus -/

open SmoothBranching.Rig.Spaces MeasureTheory

variable {n : Hy ℤ}

lemma pow2 (n : Hy ℤ) : Ev (0 < (2:ℝ)^n) := .of_forall (by intro; positivity)

lemma ann (hx : Ev (x ∈ ringSet)) : Ev (0 < rad x) ∧ rad x ≐ 1 := by
  ugrow [show Ev (1/128 ≤ rad x ∧ rad x ≤ 1/5) from hx]

lemma scale (n : Hy ℤ) (hx : Ev (x ∈ ringSet)) :
    Ev (0 < (2:ℝ)^n ∧ 0 < rad (dy n x)) ∧ rad (dy n x) ≐ 2^n := by
  simp only [rad_dy]
  ugrow [pow2 n,ann hx]

lemma dy_gap (n : Hy ℤ) (x y : Hy (V 4)) :
    Ev (‖dy n x - dy n y‖ = 2^n * ‖x-y‖) := .of_forall <| by
  intro
  rw [dy, dy, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma vol_contra {β : Budget} {U : Hy (Set (V 4))} (hu : U ⊏ ringSet) {p : Hy ℝ}
    (h : Heavy β volume.real p U → False) :
    volume.real U ≲[β] p :=
  by_contra fun ne => h
    ⟨hu.sub.mono (fun g => Mass.measure ((measure_mono g).trans_lt ring_compact.measure_lt_top)), ne⟩

lemma in_closure {U : Hy (Set (V 4))} (hu : U ⊏ ringSet) :
    closure U ⊏ ringSet :=
  Part.of (hu.sub.mono fun g => closure_minimal g ring_compact.isClosed)

lemma cl_approx {U : Hy (Set (V 4))} (hx : Ev (x ∈ closure U)) :
    ∃ y : Hy (V 4), Ev (y ∈ U) ∧ ‖x-y‖ ≺[subp] r := by
  have h : Ev (∃ y ∈ U, dist x y < r^2) := (hx.and r_pos).mono fun ⟨g,p⟩ =>
    Metric.mem_closure_iff.mp g _ (pow_pos p _)
  simp only [dist_eq_norm,ev_exists,ev_and] at h
  obtain ⟨y,hy,g⟩ := h
  exact ⟨y, hy, by tempoR [g]⟩

def Units (D L : Hy ℝ) : Prop :=
  Ev (0 < D) ∧ Ev (0 < L) ∧ D ≲[subp] L ∧ L ≲[subp] 1 ∧ r ≲[subp] D

/-- Localization at scales D,L. -/
structure Grain (n : Hy ℤ) (i : Hy Lift) (D L : Hy ℝ) (x : Hy (V 4)) : Prop where
  annulus : Ev (x ∈ ringSet)
  seat : Seat i (dy n x)
  unit : Units D L
  age : R i (dy n x) ≐[subp] L
  width : d i (dy n x) ≐[subp] D

variable {D L : Hy ℝ}
namespace Grain

variable (s : Grain n i D L x)
include s

lemma ticks : Ev (0 < D) ∧ Ev (0 < L) ∧ D ≲[subp] L ∧ L ≲[subp] 1 ∧ r ≲[subp] D := s.unit

lemma loc : ‖x - dy (-n) (site i)‖ ≲[subp] L := by
  have g := dy_gap n x (dy (-n) (site i))
  simp only [dy_dy_neg] at g
  ugrow [g,s.seat.loc,s.age,scale n s.annulus]

lemma dur : x 0 - dy (-n) (site i) 0 ≲[subp] L := by ugrow [s.loc,c0 x (dy (-n) (site i))]

lemma gap (t : Grain n i D L y) : ‖x-y‖ ≲[subp] L := by
  ugrow [s.loc,t.loc,tri x (dy (-n) (site i)) y]

lemma near (hy : Ev (y ∈ ringSet)) (e : ‖y-x‖ ≺[subp] r) :
    Grain n i D L y := by
  have sc := scale n s.annulus
  have g := dy_gap n y x
  have f : ‖dy n y-dy n x‖ ≺[subp] rad (dy n x) := by ugrow [sc,g,e,r_pos,r_lt]
  have z := s.seat.sizes f
  exact ⟨hy, s.seat.shift f, s.unit, by ugrow [s.ticks, s.age, sc,g,e,z],
    by ugrow [s.ticks, s.width, sc,g,e,z]⟩

lemma slim (lo : D ≺[subp] L) : d i (dy n x) ≺ R i (dy n x) := by
  ugrow [s.width, s.age, lo]

lemma shift (hy : ‖y-x‖ ≺[subp] L) :
    ‖dy n y-dy n x‖ ≺[subp] R i (dy n x)*rad (dy n x) := by
  ugrow [hy,dy_gap n y x,s.age,scale n s.annulus]

end Grain

variable {U V' : Hy (Set (V 4))}

/-- A set constrained to one site's shell. -/
structure Swatch (n : Hy ℤ) (i : Hy Lift) (D L : Hy ℝ) (U : Hy (Set (V 4))) : Prop where
  size : Ev (0 < D) ∧ Ev (0 < L) ∧ D ≲[subp] L ∧ L ≲[subp] 1
  at_mem {x : Hy (V 4)} : Ev (x ∈ U) → Grain n i D L x

def dual (v : V 4) : V 4 →ₗ[ℝ] ℝ where
  toFun x := v ⬝ᵥ x
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

lemma cuts (x y : Hy ℝ) :
    Ev (x ≤ y ∧ min x y = x ∨ y ≤ x ∧ min x y = y) :=
  .of_forall (Or.imp (fun h => ⟨h,min_eq_left h⟩) (fun h => ⟨h,min_eq_right h⟩) (le_total ..))

namespace Swatch

variable (s : Swatch n i D L U)
include s

lemma sub : U ⊏ ringSet := fun hx => (s.at_mem hx).annulus

lemma subset (h : V' ⊏ U) : Swatch n i D L V' := ⟨s.size, fun hx => s.at_mem (h hx)⟩

lemma close : Swatch n i D L (closure U) where
  size := s.size
  at_mem hx := by
    obtain ⟨y,hy,g⟩ := cl_approx hx
    exact (s.at_mem hy).near (in_closure s.sub hx) g

section
variable {β : Budget} (hb : subp ≤ β)
  (slim : D ≺[subp] L)
  (hx : Ev (x ∈ U)) (a : Strike i h (dy n x))
  (focus : ∀ {y : Hy (V 4)}, Ev (y ∈ U) → ‖y-x‖ ≺[β] L)
include hb slim hx a focus

lemma push {m : ℕ} {w : Hy (V m)} {T : Hy (V 4 →ₗ[ℝ] V m)}
    (t : Tray β U w T)
    {v : Hy (V 4)} (hv : ‖v‖ ≲[β] 1) (ht : Ev (T v = 0))
    (hp : 1 ≲[β] κ i h (dy n x) ⬝ᵥ v) :
    Tray β U (vecCons D w) (Tray.push (dual (κ i h (dy n x))) T) := by
  let k : Hy (V 4) := κ i h (dy n x)
  let c : Hy ℝ := rad (dy n x)
  have b := s.at_mem hx
  have sc := scale n b.annulus
  have sl := b.slim slim
  refine t.add hv ht hp ?_ (fun y => (c / 2^n) * σ i h (dy n y)) ?_ ?_
  · intro u
    change k ⬝ᵥ u ≲[β] ‖u‖
    ugrow [dp k u,hb,a.arrow.size]
  · intro y hy
    have st := a.local_strike sl (b.shift (y := y) (by ugrow [focus hy, hb]))
    ugrow [st.label_size, sc,hb,(s.at_mem hy).width]
  · intro y z hy hz
    have g := a.chord sl (b.shift (y := z) (by ugrow [focus hz,hb]))
      (b.shift (y := y) (by ugrow [focus hy,hb]))
    have e : Ev (c / 2^n * σ i h (dy n y) - c / 2^n * σ i h (dy n z) - k ⬝ᵥ (y-z) =
        c / 2^n * (σ i h (dy n y) - σ i h (dy n z) -
          k ⬝ᵥ (dy n y - dy n z) / c)) := by
      filter_upwards [sc.1] with _ s
      have j : k ⬝ᵥ (dy n y - dy n z) = 2^n * (k ⬝ᵥ (y-z)) := by
        rw [dy, dy, ← smul_sub, dotProduct_smul, smul_eq_mul]
      rw [j,mul_sub (c / _),mul_sub (c / _),mul_div_assoc', ← mul_assoc (c / _) (2^n),
          div_mul_cancel₀ _ s.1.ne', mul_div_cancel_left₀ _ (show c ≠ 0 from s.2.ne')]
    change _ - k ⬝ᵥ (y-z) ≺₀[β] ‖y-z‖
    ugrow [g,e,b.age,focus hy,focus hz,hb,dy_gap n y z,dy_gap n y x,dy_gap n z x,sc]

lemma tray :
    Tray β U ![D] (Tray.push (dual (κ i h (dy n x))) 0) :=
  s.push hb slim hx a focus Tray.nil (v := κ i h (dy n x))
    (by ugrow [a.arrow.size,hb]) (.of_forall rfl) (by
      simp only [← rad_sq]; ugrow [a.arrow.size,hb,radius_tick (κ i h (dy n x))])

end

variable {l : Hy ℝ}

lemma vol_gen {β : Budget} (hb : subp ≤ β) (lp : Ev (0 < l))
    (diam : ∀ x y : Hy (V 4), Ev (x ∈ U) → Ev (y ∈ U) → ‖x-y‖ ≲[β] l) :
    volume.real U ≲[β] min D l * min L l ^ 3 := by
  refine vol_contra s.sub fun hu => ?_
  obtain ⟨F,fu,hf,focus⟩ := hu.focus id s.size.2.1
    (fun _ _ hx hy => ((s.at_mem hx).gap (s.at_mem hy)).mono hb)
  let t := s.subset fu
  obtain ⟨x,hx⟩ := hf.point
  have hdiam (y : Hy (V 4)) (hy : Ev (y ∈ F)) : ‖y-x‖ ≲[β] min L l := by
    have e : ‖y-x‖ ≺[β] L := focus y x hy hx
    ugrow [e, diam y x (fu hy) (fu hx), cuts L l]
  apply hf.false
  have a := volume0 hdiam
  by_cases g : L ≲[subp] D
  · ugrow [s.size,cuts D l,cuts L l,a,g,hb,lp]
  have gx := t.at_mem hx
  obtain ⟨h,ah⟩ := gx.seat.strike (gx.slim g)
  have b : volume.real F ≲[β] min L l * min L l * min L l * D :=
    (t.tray hb g hx ah (fun hy => focus _ x hy hx)).volume1 hdiam
  ugrow [s.size,cuts D l,cuts L l,a,b,hb,lp]

lemma vol : volume.real U ≲[subp] D * L ^ 3 := by
  have a := s.vol_gen le_rfl s.size.2.1 (fun _ _ hx hy => (s.at_mem hx).gap (s.at_mem hy))
  ugrow [a,cuts L L,cuts D L,s.size]

lemma vol_small : volume.real U ≲[poly] D * L := by ugrow [s.vol,s.size, subp_poly]

end Swatch

lemma ball_diam {z : Hy (V 4)} {l : Hy ℝ} (hx : Ev (x ∈ Metric.closedBall z l))
    (hy : Ev (y ∈ Metric.closedBall z l)) {β : Budget} :
    ‖x-y‖ ≲[β] l := by
  simp only [Metric.mem_closedBall, dist_eq_norm] at hx hy
  ugrow [tri x z y,hx,hy]

namespace Swatch

variable (s : Swatch n i D L U)
include s

lemma vol_local {l : Hy ℝ} (hl : Ev (0 < l))
    (diam : ∀ x y : Hy (V 4), Ev (x ∈ U) → Ev (y ∈ U) → ‖x-y‖ ≲[subp] l) :
    volume.real U ≲[subp] min D l * min L l * l^2 := by
  ugrow [s.vol_gen le_rfl hl diam,cuts L l,s.size,hl]

lemma shell (g : Hy Spaces.Coeff) : IsShell g D L (closure U) := by
  apply Thin.shell _ _ (fun _ hx => (s.close.at_mem hx).dur)
  refine ⟨.of_forall isClosed_closure.measurableSet,Part.sub s.close.sub,s.size,s.close.vol_small,?_⟩
  intro x l hl _
  exact (s.close.subset (V' := closure U ∩ Metric.closedBall x l) (fun hx => hx.left)).vol_local hl
    (fun _ _ hx hy => ball_diam hx.right hy.right)

end Swatch

/-! ## Transverse shell pairs -/

/-- Intersection, with both widths negligible. -/
structure JointCut (n : Hy ℤ) (i j : Hy Lift) (D L E F : Hy ℝ) (U : Hy (Set (V 4))) : Prop where
  fst : Swatch n i D L U
  snd : Swatch n j E F U
  off : Ev (Off kit i j)
  small : D ≺[poly] 1
  small' : E ≺[poly] 1

namespace JointCut

variable {E F : Hy ℝ} (w : JointCut n i j D L E F U)
include w

lemma subset (h : V' ⊏ U) : JointCut n i j D L E F V' :=
  ⟨w.fst.subset h,w.snd.subset h,w.off,w.small,w.small'⟩
lemma close : JointCut n i j D L E F (closure U) :=
  ⟨w.fst.close,w.snd.close,w.off,w.small,w.small'⟩
lemma swap : JointCut n j i E F D L U :=
  ⟨w.snd,w.fst,off_swap w.off,w.small',w.small⟩

section
variable (hx : Ev (x ∈ U))
include hx

lemma tiny : d i (dy n x) ≺[poly] 1 := by ugrow [w.small,(w.fst.at_mem hx).width,subp_poly]

lemma full : L ≐[poly] 1 := by
  have g := off_radius (w.snd.at_mem hx).seat (w.fst.at_mem hx).seat
    (w.swap.tiny hx) w.swap.off
  ugrow [g,(w.fst.at_mem hx).age,subp_poly]

lemma slim : D ≺[subp] L := by ugrow [w.full hx,w.small,subp_poly]

lemma slim' : d i (dy n x) ≺ R i (dy n x) := (w.fst.at_mem hx).slim (w.slim hx)

lemma strike : ∃ h, Strike i h (dy n x) := (w.fst.at_mem hx).seat.strike (w.slim' hx)

lemma tray (focus : ∀ {y : Hy (V 4)}, Ev (y ∈ U) → ‖y-x‖ ≺[poly] 1) :
    ∃ T : Hy (V 4 →ₗ[ℝ] V 2), Tray poly U ![D, E] T := by
  obtain ⟨h,a⟩ := w.strike hx
  obtain ⟨k,c⟩ := w.swap.strike hx
  have t := w.snd.tray subp_poly (w.swap.slim hx) hx c
    (fun hy => by ugrow [focus hy,w.swap.full hx])
  let v : Hy (V 4) := (gph (dy n x))⁻¹ *ᵥ κ j k (dy n x)
  refine ⟨_, w.fst.push subp_poly (w.slim hx) hx a (fun hy => by ugrow [focus hy,w.full hx])
    t (v := v) ?_ ?_ (a.transverse c (w.tiny hx) (w.swap.tiny hx) w.off).2⟩
  · ugrow [(temp a.ne).raise (κ j k (dy n x)), c.arrow.size,mac_subp,subp_poly]
  · filter_upwards [c.arrow.good] with _ g
    ext i; fin_cases i; exact g.null

end

/-- Local intersection volume (diameter parameter l). -/
lemma local_volume {l : Hy ℝ} (hl : Ev (0 < l))
    (diam : ∀ x y : Hy (V 4), Ev (x ∈ U) → Ev (y ∈ U) → ‖x-y‖ ≲[poly] l) :
    volume.real U ≲[poly] min D l * min E l * l^2 := by
  refine vol_contra w.fst.sub fun hu => ?_
  obtain ⟨W,wu,hw,focus⟩ := hu.focus id (.of_forall zero_lt_one)
    (fun x y hx hy => by
      change ‖x-y‖ ≲[poly] 1
      ugrow [(w.fst.at_mem hx).gap (w.fst.at_mem hy),w.fst.size,subp_poly])
  let v := w.subset wu
  have dm (x y : Hy (V 4)) (hx : Ev (x ∈ W)) (hy : Ev (y ∈ W)) := diam x y (wu hx) (wu hy)
  obtain ⟨x,hx⟩ := hw.point
  obtain ⟨_,t⟩ := v.tray hx (fun hy => focus _ x hy hx)
  have p : volume.real W ≲[poly] l * l * D * E := t.volume2 (fun y hy => dm y x hy hx)
  have a : volume.real W ≲[poly] min D l * l ^ 3 := by
    ugrow [v.fst.vol_gen subp_poly hl dm,cuts L l,v.fst.size,hl]
  have b : volume.real W ≲[poly] min E l * l ^ 3 := by
    ugrow [v.snd.vol_gen subp_poly hl dm,cuts F l,v.snd.size,hl]
  exact hw.false (by ugrow [a,b,p,cuts D l,cuts E l])

lemma vol : volume.real U ≲[poly] D * E := by
  have v := w.local_volume w.fst.size.2.1 (fun _ _ hx hy =>
    ((w.fst.at_mem hx).gap (w.fst.at_mem hy)).mono subp_poly)
  ugrow [w.fst.size, w.snd.size,v,cuts D L,cuts E L,subp_poly]

lemma thin (le : D ≲[poly] E) : Thin poly D E (closure U) where
  meas := .of_forall isClosed_closure.measurableSet
  sub := Part.sub w.close.fst.sub
  sizes := by ugrow [le,w.fst.size,w.snd.size,w.small']
  vol := w.close.vol
  localVol x l hl _ := (w.close.subset (V' := closure U ∩ Metric.closedBall x l)
    (fun hx => hx.left)).local_volume hl (fun _ _ hx hy => ball_diam hx.right hy.right)

end JointCut

/-! ## Sky caps -/

abbrev depth : Hy (Lift → Half → V 4 → ℝ) :=
  fun i h x => back kit i x 0 - σ i h x

lemma Strike.distance (a : Strike i h x) : depth i h x ≲ R i x := by
  have f : Ev (|back kit i x 0| ≤ R i x) :=
    .of_forall ((norm_le_pi_norm _ 0).trans (Pulse.norm_le_R ..))
  unfold depth
  ugrow [a.label_size,f,a.ticks]

lemma decode (i : Hy Lift) (h : Hy Half) (x : Hy (V 4)) :
    Ev (sp (back kit i x) = depth i h x • ν i h x) := .of_forall <| by
  intro
  let z := back kit i x
  have e : depth i h x = h.sign * Pulse.ρ z := sub_sub_cancel _ _
  simpa [e,Pulse.put] using congrArg sp (Pulse.put_s h z).symm

lemma combo (x y : Hy (V 4)) :
    ‖x-y‖ ≲ |x 0-y 0| + ‖sp x - sp y‖ := by
  have e : Ev (‖x-y‖ ≤ |x 0-y 0| + ‖sp x - sp y‖) := .of_forall <| by
    intro
    rw [←tx_sp (x-y),norm_tx, Pi.sub_apply,sp_sub,Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  ugrow [e]

lemma sky_gap (a : Strike i h x) (b' : Strike i h y) :
    ‖back kit i x - back kit i y‖ ≲ d i x + d i y + |depth i h x-depth i h y|
      + R i x * ‖ν i h x - ν i h y‖ := by
  have e : Ev (back kit i x 0 - back kit i y 0 =
      depth i h x - depth i h y + (σ i h x - σ i h y) ∧
      sp (back kit i x) - sp (back kit i y) =
        depth i h x • (ν i h x - ν i h y) + (depth i h x-depth i h y) • ν i h y) := by
    filter_upwards [decode i h x,decode i h y] with _ g k
    rw [g,k,smul_sub,sub_smul (depth i h x) (depth i h y)]
    unfold depth
    constructor <;> abel
  vgrow [combo (back kit i x) (back kit i y),a.distance,a.label_size,b'.label_size,
    radius_tick (ν i h y),b'.sky_size,a.ticks,b'.ticks,e.left,e.right]

lemma decode_gap (s : Grain n i D L x) (t : Grain n i D L y)
    (g : ‖back kit i (dy n x)-back kit i (dy n y)‖ ≺[poly] 1) :
    ‖x-y‖ ≲[poly] ‖back kit i (dy n x)-back kit i (dy n y)‖ := by
  obtain ⟨_,_,lt,v⟩ := t.seat.room
  have p := t.seat.ψ_lip (z := back kit i (dy n x)) lt v
    (by ugrow [g,mac_subp,subp_poly])
  have e := s.seat.right.mono (congrArg (‖·-dy n y‖))
  ugrow [p,e,scale n t.annulus,dy_gap n x y,subp_poly]

lemma Swatch.cap_vol (s : Swatch n i D L U) {θ : Hy ℝ} {w : Hy (V 3)}
    (hp : Ev (0 < θ)) (ht : θ ≺[poly] 1) (hd : D ≲[poly] θ * L)
    (cap : ∀ x : Hy (V 4), Ev (x ∈ U) →
      Strike i h (dy n x) ∧ ‖ν i h (dy n x)-w‖ ≲[poly] θ) :
    volume.real U ≲[poly] θ ^ 2 * D * L ^ 3 := by
  refine vol_contra s.sub fun hu => ?_
  obtain ⟨W,wu,hw,g⟩ := hu.grid (fun x => depth i h (dy n x) / L)
    (fun x hx => by ugrow [(cap x hx).1.distance,(s.at_mem hx).age,subp_poly])
    (q := D * (θ*L)^3) ⟨ht.bound,hp,by ugrow [hu.high,hp]⟩
  have diam (x y : Hy (V 4)) (hx : Ev (x ∈ W)) (hy : Ev (y ∈ W)) :
      ‖x-y‖ ≲[poly] θ * L := by
    have a := s.at_mem (wu hx)
    have b' := s.at_mem (wu hy)
    specialize g x y hx hy
    simp only [← sub_div] at g
    obtain ⟨c,cw⟩ := cap x (wu hx)
    obtain ⟨e,ew⟩ := cap y (wu hy)
    have p : ‖back kit i (dy n x)-back kit i (dy n y)‖ ≲[poly] θ * L := by
      ugrow [sky_gap c e, cw, ew, tri (ν i h (dy n x)) w (ν i h (dy n y)),s.size,
        a.width,b'.width,a.age,g,hd,subp_poly]
    exact (decode_gap a b' (by ugrow [p,ht,s.size,subp_poly])).trans p
  have f := (s.subset wu).vol_gen subp_poly (by ugrow [hp,s.size]) diam
  exact hw.false (by ugrow [f,cuts D (θ*L),cuts L (θ*L),s.size,hp])

/-! ## Slot lists and bins -/

abbrev slots : Hy (ℤ → Finset Lift) := fun n => roll kit.slots (dy n 1)

lemma slot_count (n : Hy ℤ) : (slots n).card ≲[subp] countCost := venue.card_roll _
lemma slot_poly (n : Hy ℤ) : (slots n).card ≲[poly] 1 := by
  ugrow [subp_poly,count_tick,slot_count n]

lemma slot (hx : Ev (x ∈ ringSet)) (a : Seat i (dy n x)) :
    Ev (i ∈ slots n) := by
  refine venue.in_roll ?_ a.screen
  have e : Ev (ell (dy n x) - ell (dy n (1 : V 4)) = ell x - ell (1 : V 4)) := by
    filter_upwards [hx] with _ hx
    rw [ell_dy (ring_ne hx),ell_dy one_ne_zero,add_sub_add_right_eq_sub]
  have f : ell x ≲[mac] 1 := log_ok (ann hx).1 (by ugrow [(ann hx).2])
  ugrow [e,f,T_tick]

section

variable {α ι : Type}

lemma count_product (s : Hy (Finset α)) (t : Hy (Finset ι)) :
    (s ×ˢ t).card ≲ (s.card : ℝ) * t.card := by
  simp only [Finset.card_product, Nat.cast_mul]; ugrow []

lemma count_image [DecidableEq ι] (s : Hy (Finset α)) (f : Hy (α → ι)) :
    (s.image f).card ≲ s.card := by
  have e : Ev (0 ≤ ((s.image f).card : ℝ) ∧ ((s.image f).card : ℝ) ≤ s.card) :=
    .of_forall ⟨Nat.cast_nonneg _, Nat.cast_le.mpr Finset.card_image_le⟩
  ugrow [e]

end

def InBin (D a : ℝ) := 0 < D ∧ D ≤ a ∧ a ≤ Real.exp 1 * D

abbrev levels : Hy ℕ := ⌊4 * Real.log r⁻¹⌋₊ + 1

def bins : Hy (Finset ℝ) :=
  (Finset.range levels).image (fun m : ℕ => Real.exp (m - 2 * Real.log r⁻¹))

lemma bin_same {a D : Hy ℝ} (h : Ev (InBin D a)) : Ev (0 < D ∧ 0 < a) ∧ a ≐ D := by
  unfold InBin at h; ugrow [h]

lemma bin_count : bins.card ≲[subp] 1 := by
  unfold bins
  have c := count_image (Finset.range levels) (fun m : ℕ => Real.exp (m - 2 * Real.log r⁻¹))
  suffices p : (Finset.range levels).card ≲[subp] 1 by ugrow [c,p]
  simp only [Finset.card_range, levels]
  push_cast
  have f : Ev (0 ≤ (⌊4 * Real.log r⁻¹⌋₊:ℝ) ∧ (⌊4 * Real.log r⁻¹⌋₊:ℝ) ≤ 4 * Real.log r⁻¹) :=
    log_r_tick.1.mono fun g => ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩
  ugrow [f,log_r_tick]

lemma bin_cover {a : Hy ℝ} (ha : Ev (0 < a) ∧ r ≲[poly] a ∧ a ≲[poly] r⁻¹) :
    ∃ D : Hy ℝ, Ev (D ∈ bins) ∧ Ev (InBin D a) := by
  have hp : Ev (0 < a ∧ r^2 ≤ a ∧ a ≤ (r⁻¹)^2) := by tempo [ha]
  let t : Hy ℝ := Real.log a + 2 * Real.log r⁻¹
  suffices p : Ev (∃ D ∈ bins, InBin D a) from
    (ev_exists.mp p).imp fun _ h => ev_and.mp h
  filter_upwards [hp,r_pos] with _ ⟨p,f,g⟩ r0
  have lo := Real.log_le_log (by positivity) f
  have hi := Real.log_le_log p g
  rw [Real.log_pow,Nat.cast_ofNat] at lo hi
  have h : 0 ≤ t := by unfold t; rw [Real.log_inv]; rarith [lo]
  refine ⟨_, Finset.mem_image.mpr ⟨⌊t⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (by unfold t; rarith [hi]))), rfl⟩, Real.exp_pos _,?_,?_⟩
  · rw [← Real.le_log_iff_exp_le p]
    rarith [show (⌊t⌋₊:ℝ) ≤ Real.log a + _ from Nat.floor_le h]
  · rw [← Real.exp_add, ← Real.log_le_iff_le_exp p]
    rarith [show Real.log a + _ < (⌊t⌋₊:ℝ)+1 from Nat.lt_floor_add_one t]

def SlotBin : Hy (Lift → ℝ → ℝ → V 4 → Prop) :=
  fun i D L x => InBin D (d i x) ∧ InBin L (R i x)

abbrev racks : Hy (Finset (ℝ × ℝ)) := bins ×ˢ bins

lemma rack_count : racks.card ≲[subp] 1 := by
  ugrow [count_product bins bins,bin_count]

lemma rack_cover (a : Seat i x) :
    ∃ DL : Hy (ℝ × ℝ), Ev (DL ∈ racks) ∧ Ev (SlotBin i DL.1 DL.2 x) := by
  obtain ⟨D,bD,hd⟩ := bin_cover (a := d i x) (by ugrow [a.ticks,subp_poly,r_pos,r_lt])
  obtain ⟨L,bL,hl⟩ := bin_cover (a := R i x) (by ugrow [a.ticks,subp_poly,r_pos,r_lt])
  exact ⟨(D,L), (bD.and bL).mono (fun g => Finset.mem_product.mpr g),hd.and hl⟩

lemma rack_grain (hx : Ev (x ∈ ringSet)) (a : Seat i (dy n x))
    (bin : Ev (SlotBin i D L (dy n x))) :
    Grain n i D L x := by
  have b := bin_same bin.left
  have l := bin_same bin.right
  exact ⟨hx,a,by unfold Units; ugrow [a.ticks,b,l], by ugrow [l], by ugrow [b]⟩

variable {β : Budget} {p : Hy ℝ} {M : Hy (Set (V 4) → ℝ)}

lemma Heavy.swatch (h : Heavy β M p U) (hb : subp ≤ β) (ring : U ⊏ ringSet)
    (a : ∀ {x : Hy (V 4)}, Ev (x ∈ U) → Seat i (dy n x)) :
    ∃ D L : Hy ℝ, ∃ W : Hy (Set (V 4)), W ⊏ U ∧ Heavy β M p W ∧ Swatch n i D L W := by
  obtain ⟨DL,W,_,wu,hw,bin⟩ := h.pick racks (rack_count.mono hb)
    (fun dl => {x | SlotBin i dl.1 dl.2 (dy n x)}) (fun _ hx => rack_cover (a hx))
  refine ⟨DL.1, DL.2, W, wu, hw, ?_⟩
  have f {x : Hy (V 4)} (hx : Ev (x ∈ W)) : Grain n i DL.1 DL.2 x :=
    rack_grain (ring (wu hx)) (a (wu hx)) (bin hx)
  obtain ⟨x,hx⟩ := hw.point
  obtain ⟨dp,lp,g,k,_⟩ := (f hx).ticks
  exact ⟨⟨dp,lp,g,k⟩, f⟩

/-! ## Temporal slab -/

variable {g : Hy Fabric}

abbrev torus (g : Hy Fabric) (n : Hy ℤ) : Hy Spaces.Coeff := torMet (met g) n

lemma tempered (hg : Like kit g) (n : Hy ℤ) (x : Hy (V 4)) : Temper (torus g n x) :=
  let ⟨_,s,e⟩ := (hg.good.torMet_good n).range
  ⟨_,s,e.mono fun ⟨f,j,k⟩ => ⟨k _,f,j⟩⟩

lemma tor_move (hg : Like kit g) (n : Hy ℤ) (x y : Hy (V 4)) :
    ‖torus g n y - torus g n x‖ ≲[subp] ‖y-x‖ := by
  have t := hg.good.torMet_good n
  simpa only [one_mul] using ball_bound (β := subp) (x := x) (y := y)
    (fun z _ => ⟨(t.cd 1).mono fun g => g.differentiable (by simp) _,(t.jet z).fderiv.val⟩)

lemma tor_close (hg : Like kit g) (n : Hy ℤ) (hx : Ev (x ∈ ringSet)) :
    ‖torus g n x - gph (dy n x)‖ ≲[poly] r := by
  have v : ‖(g-kit.g) (dy n x)‖ ≲[poly] r := Solo.val (hg.close
    ((scale n hx).1.mono fun e => rad_pos_iff.mp e.2))
  have e : Ev (‖torus g n x - gph (dy n x)‖ ≤ ‖EAlg.mat‖ * ‖(g-kit.g) (dy n x)‖) :=
    hx.mono fun hx => by
      rw [torus,torMet_eq _ _ hx]
      change ‖EAlg.mat (g (dy n x))-EAlg.mat (kit.g (dy n x))‖ ≤ _
      rw [← map_sub]
      exact EAlg.mat.le_opNorm _
  ugrow [v,e]

lemma nplus (u v : Hy (V 4)) : Ev (‖u‖ ≤ ‖u-v‖ + ‖v‖) :=
  .of_forall (by intro; simpa only [sub_add_cancel] using norm_add_le (u-v) v)

lemma perturb {G G' : Hy (Mat 4 4)} {K K' : Hy (V 4)}
    (t : Temper G) (t' : Temper G') (hk : ‖K‖ ≲[subp] 1)
    {q : Hy ℝ} (hq : q ≲[subp] 1)
    (dG : ‖G'-G‖ ≺[subp] q) (dK : ‖K'-K‖ ≺[subp] q) :
    (G'⁻¹ *ᵥ K') 0 - (G⁻¹ *ᵥ K) 0 ≺[subp] q ∧
    bil G'⁻¹ K' K' - bil G⁻¹ K K ≺[subp] q := by
  let a : Hy (V 4) := G⁻¹ *ᵥ K
  let c : Hy (V 4) := G'⁻¹ *ᵥ K'
  have e : Ev (c-a = G'⁻¹ *ᵥ ((K'-K) - (G'-G) *ᵥ a)) := by
    filter_upwards [t.sliced,t'.sliced] with _ h k
    rw [sub_mulVec,show G *ᵥ a = K from mulVec_inv_mulVec₀ h.det_ne K,
      sub_sub_sub_cancel_right,mulVec_sub,inv_mulVec_mulVec₀ k.det_ne]
  have asz : ‖a‖ ≲[subp] 1 := by ugrow [t.raise K,mac_subp,hk]
  have d : ‖c-a‖ ≺[subp] q := by
    vgrow [e,t'.raise ((K'-K)-(G'-G)*ᵥ a),mv (G'-G) a,asz,dG,dK,mac_subp]
  have z : Ev (K' ⬝ᵥ c - K ⬝ᵥ a = (K'-K) ⬝ᵥ c + K ⬝ᵥ (c-a)) :=
    .of_forall (by intro; rw [sub_dotProduct,dotProduct_sub]; ring)
  have csz : ‖c‖ ≲[subp] 1 := by ugrow [d,asz,hq,nplus c a]
  unfold bil
  ugrow [c0 c a,d,hk,dK,csz,z,dp (K'-K) c,dp K (c-a)]

lemma nonpos {g : Mat 4 4} {K K' : V 4}
    (s : Sliced g) (a : Wav g K) (a' : Wav g K') :
    bil g⁻¹ K K' ≤ 0 := by
  have h : bil g (g⁻¹ *ᵥ K) (g⁻¹ *ᵥ K') ≤ 0 := s.ker.bil_nonpos s.isSymm
    (by rw [s.bil_raise_left]; exact a.null.le)
    (by rw [s.bil_raise_left]; exact a'.null.le)
    (by rw [single_one_dotProduct]; exact a.neg.le)
    (by rw [single_one_dotProduct]; exact a'.neg.le)
  rw [s.bil_raise_left] at h
  exact h

def Timelike (G : Hy (Mat 4 4)) (K : Hy (V 4)) :=
  ‖K‖ ≲[poly] 1 ∧ Ev (bil G⁻¹ K K < 0) ∧ 1 ≲[poly] bil G⁻¹ K K ∧ Ev ((G⁻¹ *ᵥ K) 0 < 0)

lemma steady {G G' : Hy (Mat 4 4)} {I J K' H : Hy (V 4)}
    (a : Arrow G I) (c : Arrow G J) (cross : bil G⁻¹ I J ≐[poly] 1)
    (t' : Temper G')
    (dG : ‖G'-G‖ ≺[subp] bil G⁻¹ I J)
    (dK : ‖K'-(I+J)‖ ≺[subp] bil G⁻¹ I J)
    {s : Hy ℝ} (hs : Ev (0 < s) ∧ s ≐[poly] 1) (hH : Ev (H = s • K')) :
    Timelike G' H := by
  have sz : ‖I+J‖ ≲[subp] 1 := by vgrow [a.size,c.size]
  have q : bil G⁻¹ I J ≲[subp] 1 := by
    ugrow [bl G⁻¹ I J,a.field_ok.sizes,a.size,c.size,mac_subp]
  have e : Ev (bil G⁻¹ (I+J) (I+J) = 2 * bil G⁻¹ I J ∧ bil G⁻¹ I J ≤ 0) := by
    filter_upwards [a.good,c.good,a.field_ok.sliced] with _ i j g
    rw [bil_add_left,bil_add_right,bil_add_right,i.null,j.null,bil_comm g.isSymm.inv J I]
    exact ⟨by ring,nonpos g i j⟩
  have p := perturb a.field_ok t' sz q dG dK
  have h : Ev (bil G'⁻¹ H H = s*(s*bil G'⁻¹ K' K') ∧
      (G'⁻¹ *ᵥ H) 0 = s * (G'⁻¹ *ᵥ K') 0) :=
    hH.mono fun h => by rw [h,bil_smul_left,bil_smul_right,mulVec_smul]; exact ⟨rfl,rfl⟩
  refine ⟨by vgrow [hH,nplus K' (I+J),sz,dK,q,hs,subp_poly], ?_⟩
  have v : Ev ((G'⁻¹ *ᵥ H) 0 < 0) := by
    have u := a.positive
    have v := c.positive
    unfold rate at u v
    simp only [mulVec_add,Pi.add_apply] at p
    ugrow [u,v,p.1,h.right,q,hs]
  ugrow [v,p.2,h.left,e,cross,hs,subp_poly]

abbrev stamp : Hy (ℤ → Lift → Half → V 4 → ℝ) :=
  fun n i h y => σ i h (dy n y)

lemma Strike.stamp_cd (a : Strike i h (dy n x)) : Ev (ContDiffAt ℝ 1 (stamp n i h) x) :=
  ((a.solo_label a.cone).cd (by ugrow [a.ticks]) 1).mono fun g =>
    g.comp x (contDiff_dy n).contDiffAt

lemma stamp_sum (a : Strike i h (dy n y)) (c : Strike j k (dy n y)) :
    Ev (ContDiffAt ℝ 1 (stamp n i h + stamp n j k) y ∧
      grad (stamp n i h + stamp n j k) y =
        ((2:ℝ)^n / rad (dy n y)) • (κ i h (dy n y) + κ j k (dy n y))) := by
  filter_upwards [a.rad_pos,a.stamp_cd,c.stamp_cd] with _ q e f
  refine ⟨e.add f,?_⟩
  ext l
  unfold grad pd
  rw [fderiv_add (e.differentiableAt (by simp)) (f.differentiableAt (by simp))]
  unfold stamp dy κ reed
  rw [fderiv_comp_smul,fderiv_comp_smul, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply,
    Pi.smul_apply,Pi.add_apply,rpd,rpd]
  unfold pd σ
  simp only [smul_eq_mul]
  unfold dy at q
  rw [← mul_add, ← mul_add, ← mul_assoc ((2:ℝ)^n/_), div_mul_cancel₀ _ q.ne']

namespace JointCut

variable {E F : Hy ℝ} (w : JointCut n i j D L E F U)
include w

lemma stable (hx : Ev (x ∈ U)) (a : Strike i h (dy n x)) {q : Hy ℝ}
    (hq : q ≲[subp] 1) (hy : ‖y-x‖ ≺[subp] L*q) :
    Strike i h (dy n y) ∧ ‖κ i h (dy n y) - κ i h (dy n x)‖ ≺[subp] q ∧
    (Ev (y ∈ U) → stamp n i h y ≲[poly] D) := by
  have gx := w.fst.at_mem hx
  have e := gx.shift (y := y) (by ugrow [hy,hq])
  have t := a.local_strike (w.slim' hx) e
  refine ⟨t,?_,fun hu => ?_⟩
  · ugrow [a.reed_change (w.slim' hx) e, scale n gx.annulus,
      dy_gap n y x,hy,gx.age,gx.ticks]
  · ugrow [t.label_size,(w.fst.at_mem hu).width,subp_poly]

lemma slab (le : D ≲[poly] E) (hg : Like kit g) : TimeSlab (torus g n) E U := by
  intro x hx
  obtain ⟨h,a⟩ := w.strike hx
  obtain ⟨k,c⟩ := w.swap.strike hx
  let G : Hy (Mat 4 4) := gph (dy n x)
  let I : Hy (V 4 → V 4) := fun y => κ i h (dy n y)
  let J : Hy (V 4 → V 4) := fun y => κ j k (dy n y)
  let q : Hy ℝ := bil G⁻¹ (I x) (J x)
  have cross : q ≐[poly] 1 := a.transverse c (w.tiny hx) (w.swap.tiny hx) w.off
  have hq : q ≲[subp] 1 := by
    ugrow [bl G⁻¹ (I x) (J x),a.arrow.size,c.arrow.size,a.arrow.field_ok.sizes,mac_subp]
  refine ⟨b * L * F * |q|, stamp n i h + stamp n j k,
    by ugrow [b_pos,w.fst.size,w.snd.size,cross],
    by ugrow [b_tick,w.full hx,w.swap.full hx,cross], ?_⟩
  intro y hy
  simp only [dist_eq_norm] at hy
  have e : ‖y-x‖ ≺[subp] L*q ∧ ‖y-x‖ ≺[subp] F*q ∧ ‖y-x‖ ≺[subp] q := by
    ugrow [swapn x y,hy,b_small,w.fst.size,w.snd.size]
  obtain ⟨ay,da,pa⟩ := w.stable hx a hq e.1
  obtain ⟨cy,dc,pc⟩ := w.swap.stable hx c hq e.2.1
  have ring := w.fst.sub hx
  have dG : ‖torus g n y-G‖ ≺[subp] q := by
    tempo [tri (torus g n y) (torus g n x) G,tor_move hg n x y, tor_close hg n ring,
      cross,e.2.2]
  have dK : ‖I y + J y - (I x + J x)‖ ≺[subp] q := by
    simp only [add_sub_add_comm]
    vgrow [da,dc]
  have z : Ev (0 < (2:ℝ)^n/rad (dy n y)) ∧ (2:ℝ)^n/rad (dy n y) ≐[poly] 1 := by
    ugrow [radius_diff (dy n x) (dy n y), dy_gap n y x, scale n ring, e.2.2, hq,subp_poly]
  have s := stamp_sum ay cy
  obtain ⟨s₁,s₂,s₃,s₄⟩ := steady a.arrow c.arrow cross (tempered hg n y) dG dK z s.right
  refine ⟨s.left,s₁,s₂,s₃,s₄,fun hu => ?_⟩
  simp only [Pi.add_apply]
  ugrow [pa hu,pc hu,le]

end JointCut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell
