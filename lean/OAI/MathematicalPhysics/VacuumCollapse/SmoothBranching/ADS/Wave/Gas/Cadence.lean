module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Solve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale

/-!
# Interior slowness of the lattice solver; assembly

Reflecting proof; equilibrium lattice solver.
Slow arcs through sums with near-diagonal kernels. We split using a
smooth transition, and in the near zone reindex by the site difference.
This preserves slow window size without shrinkage thanks to testing
on all slightly smaller clocks. Then use the Wick argument of the Lock
library to promote slowness from frozen approximations to the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work throughout with a common stack of contracts for these internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.GScale KArith
open ZoomCalc Vapor Loom

variable [Request] [Design] [Block] [Loom] [GenericTheory] [SiteTheory]

variable [TorusTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [PlayLaw]
variable {p q : ℝ} {i j : Site}

lemma play_mass {p r : ℝ} {v : K → Vec} (hp : 0 < p)
    (f : ∀ j, Plays p (fun a => v a j))
    (l : ∀ a, IntK a → High (-p) a → Lifts (v a))
    (h : ∀ a, IntK a → High (-p) a → Price r (v a)) :
    Plays p (fun a => mass (v a)) := by
  let g := fun j a => v a j
  refine ⟨fun t => mass (fun j => playArc p (g j) t),
    arc_mass (fun j => (f j).arc) (fun t ht => ?_), ?_⟩
  · exact PlayLaw.lift (f := g) hp (fun j _ => f j)
      (fun j _ a n v => h a n v j) l ht
  · exact fun a n v => m_congr (fun j => (f j).samples a n v)

lemma play_rows {v : Site → Vec} (hp : 0 < p) (l : Lifts (fun z : Site × Site => v z.1 z.2))
    (f : ∀ j, PlaysAt p i (fun a => v a j)) :
    PlaysAt p i (fun a => mass (v a)) := by
  have c := Site.compact.prod Site.compact
  rw [Set.univ_prod_univ] at c
  obtain ⟨_, h⟩ := (c.image l).exists_price
  exact play_mass hp f (fun _ _ _ => ((LiftsOn.const _).pair .id).post l)
    (fun a _ _ j => h _ ⟨(i.offset a, j), Set.mem_univ _, rfl⟩)

def partnerAt (i j : Site) := rot 0 i j

lemma lift_partnerAt : Lifts (fun z : Site × Site => partnerAt z.1 z.2) := by
  let P := Site × Site
  have h : Lifts (fun z : P => (z.2 : K) + z.1) :=
    LiftsOn.id.snd.site_val.add LiftsOn.id.fst.site_val
  have v (z : P) := z.2.int.add z.1.int
  exact (LiftsOn.id.snd.site_lt (.const 0)).if_then_else LiftsOn.id.snd
    ((h.int_le_const (fun z _ => v z) N).if_then_else
      (Site.liftsOn_pick.comp h (fun z _ => v z))
      (Site.liftsOn_pick.comp (h.sub (.const _)) fun z _ =>
        (v z).sub ((N_int.add .one).sub (0 : Site).int)))

def χ (q : ℝ) (x : K) :=
  (1-mon q*x).smoothTransition * (1+mon q*x).smoothTransition

def slide (q : ℝ) (i j : Site) := χ q ((j : K)-i)

lemma lift_slide (q : ℝ) : Lifts (fun z : Site × Site => slide q z.1 z.2) := by
  have l : Lifts (fun z : Site × Site => mon q * ((z.2 : K)-z.1)) :=
    (LiftsOn.const _).mul (LiftsOn.id.snd.site_val.sub LiftsOn.id.fst.site_val)
  exact ((LiftsOn.const _).sub l).smoothTransition.mul
    ((LiftsOn.const _).add l).smoothTransition

lemma slide_inside (hi : Site.Inner q i) (v : Site.Touch q i j) : slide q i j = 1 := by
  rw [slide, χ, K.smoothTransition.one_of_small, K.smoothTransition.one_of_small, one_mul] <;>
    simp only [sub_add_cancel_left, sub_sub_cancel] <;> zprice [hi.high v]

lemma slide_out (qp : q < p) (v : ¬ Site.Touch p i j) : slide q i j = 0 := by
  let x := mon q * ((j : K)-i)
  suffices 1-x ≤ 0 ∨ 1+x ≤ 0 by
    exact mul_eq_zero.mpr (this.imp K.smoothTransition.zero_of_nonpos K.smoothTransition.zero_of_nonpos)
  by_contra! h
  have a : |x| ≤ 1 := abs_le.mpr (by constructor <;> karith [h])
  unfold x at a
  exact v (Site.touch_of_high (by zprice +sign [a, qp]))

lemma slide_play (hi : Site.Inner q i) (j : Site) :
    PlaysAt q i (fun k => slide q k j) := by
  let x := mon q * ((j : K)-i)
  refine ⟨fun a => (1-(x-a)).smoothTransition * (1+(x-a)).smoothTransition, ?_, ?_⟩
  · refine (((Arc.const _).sub ((Arc.const x).sub .id)).smoothTransition ?_).mul
      (((Arc.const _).add ((Arc.const x).sub .id)).smoothTransition ?_)
    · intro a ha; rw [show 1 - _ - _ = a from by karith]; zprice [ha]
    · intro a ha; rw [show 1 + _ - _ = -a from by karith]; zprice [ha]
  · intro a n h
    dsimp only
    rw [slide, χ, hi.offset n h, show x-mon q*a = mon q * (j-(i+a)) from by unfold x; karith]

lemma partner_address (i l : Site) :
    (partnerAt i l : K) =
      if (l : K)+i ≤ N then (l : K)+i else (l : K)+i-(N+1) := by
  simpa [partnerAt] using ((to_center i).address (all_sites l)).2

lemma partner_shift (hi : Site.Inner p i) (l : Site) (v : Site.Touch p i (partnerAt i l))
    {a : K} (n : IntK a) (h : High (-p) a) :
    partnerAt (i.offset a) l = (partnerAt i l).offset a := by
  let j := (partnerAt i l).offset a
  have e : (j : K) = partnerAt i l + a := (hi.touch v).offset n h
  apply Site.ext
  change _ = (j : K)
  rw [partner_address, hi.offset n h]
  rw [partner_address] at e
  split at e <;> split <;> rename_i d <;> karith [e, d, j.nonneg, j.le_N]

/-- A lifted kernel admitting the two kinds of slow parameter tests. -/
structure Tempo (p : ℝ) (i : Site) (v : Site → Vec) : Prop where
  lifts : Lifts (fun z : Site × Site => v z.1 z.2)
  near {j : Site} : Site.Touch p i j → Plays p (fun a => v (i.offset a) (j.offset a))
  far {q : ℝ} {j : Site} : 0 < q → q ≤ p → ¬ Site.Touch q i j → PlaysAt q i (fun k => v k j)

namespace Tempo

variable {v : Site → Vec}

def farPart (q : ℝ) (v : Site → Vec) (k j : Site) :=
  (1 - slide q k j)*v k j

def nearPart (q : ℝ) (v : Site → Vec) (k j : Site) :=
  slide q k (partnerAt k j)*v k (partnerAt k j)

variable (t : Tempo p i v)
include t

lemma split_mass (q : ℝ) (k : Site) :
    mass (farPart q v k) + mass (nearPart q v k) = mass (v k) := by
  let x (j : Site) := slide q k j * v k j
  have l : Lifts (fun j : Site => (k, j)) := (LiftsOn.const _).pair .id
  have m : Lifts x := (l.post (lift_slide _)).mul (l.post t.lifts)
  rw [show mass (nearPart q v k) = mass x from
    integral_siteZ_reindex _ (to_center k).perm m (to_center k).lifts, ← m_add]
  exact m_congr fun j => by unfold farPart x; karith

lemma far_sum (hi : Site.Inner p i) (qp : q ≤ p) (qp0 : 0 < q) :
    PlaysAt q i (fun k => mass (farPart q v k)) := by
  refine play_rows qp0 (((LiftsOn.const _).sub (lift_slide q)).mul t.lifts) (fun j => ?_)
  have hi := hi.weaken qp
  by_cases c : Site.Touch q i j
  · apply (Plays.const 0).congr
    intro a n h; dsimp only
    have o := hi.touch_offset n h
    rw [farPart, slide_inside (hi.touch o) (o.symm.trans c), sub_self, zero_mul]
  exact ((Plays.const _).sub (slide_play hi j)).mul (t.far qp0 qp c)

lemma near_sum (hi : Site.Inner p i) (qp : q < p) (qp0 : 0 < q) :
    PlaysAt q i (fun k => mass (nearPart q v k)) := by
  have l := LiftsOn.id.fst.pair lift_partnerAt
  refine play_rows qp0 (l.post ((lift_slide q).mul t.lifts)) (fun j => ?_)
  by_cases c : Site.Touch p i (partnerAt i j)
  · apply (((Plays.const (slide q i (partnerAt i j))).mul (t.near c)).weaken qp.le).congr
    intro a n h; dsimp only
    have g : High (-p) a := by zprice [qp, h]
    rw [nearPart, partner_shift hi j c n g, slide, slide, hi.offset n g, (hi.touch c).offset n g,
      add_sub_add_right_eq_sub]
  apply (Plays.const 0).congr
  intro a n h; dsimp only
  rw [nearPart, slide_out qp, zero_mul]
  unfold Site.Touch partnerAt at c ⊢
  rw [at_center] at c ⊢
  exact c

lemma plays (hp : 0 < p) (hi : Site.Inner p i) :
    PlaysAt p i (fun k => mass (v k)) :=
  PlayLaw.shrink hp fun q qp0 qp =>
    ((t.far_sum hi qp.le qp0).add (t.near_sum hi qp qp0)).congr fun _ _ _ => t.split_mass q _

lemma weight {x : Vec} (hi : Site.Inner p i) (l : Lifts x) (a : PlaysAt p i x) :
    Tempo p i (fun k j => x j * v k j) where
  lifts := (LiftsOn.id.snd.post l).mul t.lifts
  near h := (a.recentre (hi.high h)).mul (t.near h)
  far h s d := (Plays.const _).mul (t.far h s d)

end Tempo

/-! ## Slow trig kernels -/

lemma plays_sin (hp : 0 < p) {d : K → K} (h : Plays p d)
    (bd : ∀ a, IntK a → High (-p) a → Price 0 (d a)) :
    Plays p (fun a => (d a).sin) ∧ Plays p (fun a => (d a).cos) := by
  have l := fun t => h.price hp bd (t := t)
  have diff := fun u hu => (l u hu).sub (l _ zero_mem_delta)
  exact ⟨⟨_, h.arc.sin diff, fun a n g => congrArg _ (h.samples a n g)⟩,
         ⟨_, h.arc.cos diff, fun a n g => congrArg _ (h.samples a n g)⟩⟩

lemma plays_log (hp : 0 < p) {d : K → K} (h : Plays p d)
    (ex : ∀ a, IntK a → High (-p) a → ExactPrice q (d a)) :
    Plays p (fun a => (d a).log) := by
  have lo : Low q (playArc p d 0) := h.zero.symm ▸ (ex _ .zero .zero).low
  have l := fun t => h.price hp (fun a n g => (ex a n g).price) (t := t)
  exact ⟨_, h.arc.log lo (fun u hu => (l u hu).sub (l _ zero_mem_delta)),
    fun a n g => congrArg _ (h.samples a n g)⟩

lemma Box.play_pair {x : Vec} (g : Box x) (hp : 0 < p) {I M : K → Site}
    (h : Plays p (fun a => Q x (I a) - Q x (M a)))
    (sep : ∀ a, IntK a → High (-p) a → ExactPrice q ((I a).steps (M a))) :
    Plays p (fun a => cot x (I a) (M a)) ∧ Plays p (fun a => kernel x (I a) (M a)) := by
  obtain ⟨s, c⟩ := plays_sin hp h fun _ _ _ => (g.price_Q _).sub (g.price_Q _)
  have e := fun a n t => g.price_sine (sep a n t)
  refine ⟨(Plays.const _).mul (c.div s hp (fun a n t => (e a n t).price)
    (e _ .zero .zero).low), plays_log hp ((Plays.const _).mul s) (q := q + Jj) ?_⟩
  intro a n t; zprice [e a n t]

lemma Box.tempo {x : Vec} (g : Box x) (hp : 0 < p) (hi : Site.Inner p i)
    (u : PlaysAt p i (Q x)) : Tempo p i (cot x) ∧ Tempo p i (kernel x) := by
  have near {j : Site} (v : Site.Touch p i j) :
      Plays p (fun a => cot x (i.offset a) (j.offset a)) ∧
      Plays p (fun a => kernel x (i.offset a) (j.offset a)) := by
    by_cases h : i = j
    · subst j; simp only [cot_self, kernel, sub_self]
      exact ⟨.const _, .const _⟩
    obtain ⟨r, e⟩ := exists_exact (Site.steps_pos h).ne'
    refine g.play_pair hp (u.sub (u.recentre (hi.high v))) (q := r) ?_
    intro a n t
    unfold Site.steps
    rw [hi.offset n t, (hi.touch v).offset n t, add_sub_add_right_eq_sub]
    exact e
  have far {q : ℝ} {j : Site} (qp : 0 < q) (le : q ≤ p) (v : ¬ Site.Touch q i j) :
      PlaysAt q i (fun k => cot x k j) ∧ PlaysAt q i (fun k => kernel x k j) := by
    have h : i ≠ j := fun e => v (by rw [e]; exact Site.touch_self ..)
    obtain ⟨r, e⟩ := exists_exact (Site.steps_pos h).ne'
    refine g.play_pair qp ((u.weaken le).sub (.const _)) (q := r) ?_
    intro a n t
    have o := (hi.weaken le).touch_offset n t
    unfold Site.Touch at o v
    have f := (i.offset a).steps_triangle i j
    rw [Site.steps_comm (i.offset a) i] at f
    zprice +sign [o, v, e, f, i.steps_triangle (i.offset a) j,
      i.steps_nonneg j, (i.offset a).steps_nonneg j]
  refine ⟨⟨g.lift_cot LiftsOn.id.fst LiftsOn.id.snd, fun v => (near v).1,
    fun a b c => (far a b c).1⟩, ⟨?_, fun v => (near v).2, fun a b c => (far a b c).2⟩⟩
  exact lift_log ((LiftsOn.id.fst.post g.lift_Q).sub (LiftsOn.id.snd.post g.lift_Q)).sin
    (lift_zero_set (fun _ _ => g) LiftsOn.id.fst LiftsOn.id.snd)

/-! ## The iterative step -/

structure Window (p : ℝ) (i : Site) : Prop where
  pos : 0 < p
  inside : Site.Inner p i

namespace Window

variable (w : Window p i)
include w

lemma not_last : i ≠ Site.last := by
  intro e
  have d := w.inside
  subst i
  have s : Site.last.steps 0 = 1 := step_last ▸ steps_step Site.last
  unfold Site.Inner at d
  zprice [s, d, w.pos]

lemma offset_step : i.offset 1 = step i := by
  apply Site.ext
  rw [w.inside.offset .one (by zprice [w.pos]), step_val w.not_last]

lemma base_one : base i = 1 := ite_eq_right (not_or.mpr ⟨w.inside.ne, w.not_last⟩)

lemma touch (h : Site.Touch p i j) : Window p j := ⟨w.pos, w.inside.touch h⟩

lemma step_play {x : Vec} (u : PlaysAt p i x) : PlaysAt p i (fun k => x (step k)) := by
  have h := u.shift (a := 1) .one (by zprice [w.pos])
  apply h.congr
  intro a n t
  have v := w.touch (w.inside.touch_offset n t)
  dsimp only
  rw [← v.offset_step, Site.offset_assoc (w.inside.offset n t)]
  rw [add_comm]

lemma gap_play {x : Vec} (u : PlaysAt p i x) : PlaysAt p i (H x) :=
  u.congr_touch w.inside fun j v => by rw [H, (w.touch v).base_one, one_mul]

lemma coordinate_step {x : Vec} (g : Box x) :
    Q x (i.offset 1) - Q x i = k x * H x i := by
  have e := g.angle_eq i (step i)
  have h : ¬ step i < i := by rw [← Site.coe_lt_coe, step_val w.not_last]; karith
  rw [angle, leg_step, lap, ite_eq_right h, zero_mul, add_zero] at e
  rw [w.offset_step, ← e]

lemma Q_play {x : Vec} (g : Box x) (u : PlaysAt p i x) : PlaysAt p i (Q x) := by
  refine PlaysAt.difference w.pos (fun _ => w.inside.offset) g.lift_Q ?_
  have a : PlaysAt p i (fun j => k x * H x j) := (Plays.const _).mul (w.gap_play u)
  exact a.congr_touch w.inside fun _ v => ((w.touch v).coordinate_step g).symm

lemma P_play {x σ : Vec} (g : Box x) (h : Fine σ)
    (u : PlaysAt p i x) (v : PlaysAt p i σ) :
    PlaysAt p i (P x σ) :=
  let z := w.Q_play g u
  let a := ((g.tempo w.pos w.inside z).2.weight w.inside h.lifts v).plays w.pos w.inside
  (a.neg.sub (v.mul (.const _))).add (.const _)

lemma T_play {x σ b : Vec} (g : Box x) (h : Load σ b)
    (u : PlaysAt p i x) (v : PlaysAt p i σ) (r : PlaysAt p i b) :
    PlaysAt p i (T σ b x) := by
  have c := (g.tempo w.pos w.inside (w.Q_play g u)).1
  have d : PlaysAt p i (B x σ) := (c.weight w.inside h.lifts v).plays w.pos w.inside
  have e : PlaysAt p i (err x σ b) := d.sub r
  have a : PlaysAt p i (tap x σ (err x σ b)) :=
    (c.weight w.inside (h.lifts.mul (lift_err g h)) (v.mul e)).plays w.pos w.inside
  have pA : PlaysAt p i (A x σ b) :=
    ((((d.pow 2).sub (r.pow 2)).sub ((Plays.const _).mul a)).add (.const _)).sub (.const _)
  have ph := w.gap_play u
  exact u.add ((Plays.const _).mul ((ph.mul ((w.step_play e).sub e)).add
    (((Plays.const _).mul (ph.pow 2)).mul pA)))

end Window

/-! ## Wick bootstrap -/

variable {x σ b f : Vec}

lemma splices : Lock.Splices cube := by
  intro u v z gu gv l either
  refine ⟨l, fun j => ?_⟩
  rcases either j with h|h
  · rw [h]; exact Box.close gu j
  · rw [h]; exact Box.close gv j

abbrev width : ℝ := 0.1*Jj
abbrev rise : ℝ := 0.01*Jj

lemma wick (r : Root x σ b) (p0 : 0.25*Jj ≤ p) (hi : Site.Inner p i)
    (u : PlaysAt p i σ) (v : PlaysAt p i b) :
    Lock.Wick (T σ b) cube θ x i p width rise rise where
  ppos := by price [p0]
  interior := hi
  gain := by price []
  width := by price [p0]
  splices := splices
  damps := damps r.load
  mem := r.toBox
  fix := r.fixed
  forget _ _ := forgets r.load (by price [])
  ball _ l h := inner r l (h.sub_symm.high (by price []))
  step _ g _ y := Window.T_play ⟨by price [p0], hi⟩ g r.load y u v
  arc {y} g h := by
    have d : Flow (fun t => fun j => y j + mon rise * t) := by
      refine ⟨fun t ht => inner r ((Box.lifts g).add (.const _)) ?_, fun j =>
        (Arc.const _).add ((Arc.const _).mul Arc.id)⟩
      apply Price.high (p := rise) _ (by price [])
      intro j
      change Price _ (y j + _ - x j)
      rw [add_sub_right_comm]
      exact (h.sub_symm j).add (by zprice [ht])
    exact d.arc_T (σ := fun _ => σ) (b := fun _ => b) (fun _ => .const _) (fun _ => .const _) (fun _ _ => r.load)

lemma seed (h : Input σ f) (p0 : 0.25*Jj ≤ p) (hi : Site.Inner p i)
    (u : PlaysAt p i σ) (v : Site.Touch p i j) :
    High (rise+rise) (layout σ f j - σ j) := by
  have m : Mild (σ j) := h.weights.ordinary j (hi.touch v).ne
  have g := m.fine
  have l := admitted h.weights
  have near (k) (nk : k ∈ Lock.window width j) :
      High (0 + 0.04*Jj) (σ k - ghost (σ j) k) := by
    have tk := v.trans (Lock.touch_window nk (by price [p0]))
    rw [ghost, ite_eq_right (hi.touch tk).ne]
    exact (u.price_touch (by price [p0]) hi (fun i _ => l.price i) v tk
      (Lock.price_window nk)).sub_symm.high (by price [p0])
  have d := fixed_drift (match_local l g
    (fun j => (l.price j).sub (g.price j)) near (by price []))
    (calm_root h.weights) m.ghost_root
  have a : |layout σ 0 j - σ j| ≤ _ := d.core
  have b : Price (0.4*Ar) (layout σ f j - layout σ 0 j) := (actual_calm h).1 j
  rw [← sub_add_sub_cancel _ (layout σ 0 j)]
  zprice +sign [a, b]

attribute [local instance] actual

lemma actual_plays (h : Input σ f) (p0 : 0.25*Jj ≤ p) (hi : Site.Inner p i)
    (u : PlaysAt p i σ) (v : PlaysAt p i f) :
    PlaysAt p i (gap σ f) ∧ PlaysAt p i (pot σ f) := by
  have b : PlaysAt p i (kick σ f) := by
    have e : PlaysAt p i (fun j => gasSize * f j) := (Plays.const _).mul v
    exact e.congr_touch hi fun _ t => (kick_ne σ f (hi.touch t).ne).symm
  have r := layout_root h
  have z := (wick r p0 hi u b).playsAt h.weights.lifts u (fun _ => seed h p0 hi u)
  have w : Window p i := ⟨by price [p0], hi⟩
  exact ⟨w.gap_play z, w.P_play r.toBox r.load.toFine z u⟩

/-! ## Assembly of VaporLaw -/

variable {y τ : Vec}

lemma local_rest (r : Root x σ 0) (s : Root y τ 0)
    (h : Price p (σ - τ)) (near : ∀ j, i.steps j ≤ radius → σ j = τ j) :
    Price (p+saving) (H x i - H y i) ∧ Price (p+saving) (P x σ i - P y τ i) := by
  have z : Lens.Pair x σ y τ i (mon (p+saving)) :=
    ⟨r, s, match_local (r := 0.22*Jj) r.load.toFine s.load.toFine h
      (fun j hj => by rw [near j hj, sub_self]; exact .zero)
      (by price [])⟩
  exact ⟨by zprice +sign [z.drift.at_root], by zprice +sign [z.potential]⟩

lemma plateau {u : K} (m : Mild u) (h : Weights σ) (hi : radius < i.steps 0)
    (near : ∀ j, i.steps j ≤ radius → σ j = u) :
    Price saving (gap σ 0 i - u) ∧
    Price saving (pot σ 0 i - P (const u) (ghost u) first) := by
  have w : Window (0.22*Jj) i := ⟨by price [], Site.inner_of_le hi.le⟩
  have e : H (const u) i = u := by rw [H, w.base_one, one_mul]; rfl
  have h := local_rest (calm_root h) m.ghost_root
    (fun j => ((admitted h).price j).sub (m.fine.price j))
    (fun j hj => by rw [near j hj, ghost, ite_eq_right (show j ≠ 0 by rintro rfl; exact hi.not_ge hj)])
  rwa [zero_add, e, (m.uniform i w.inside.ne).2] at h

lemma actual_interior {u : K} (h : Weights σ) (hi : radius < i.steps 0)
    (near : ∀ j, i.steps j ≤ radius → σ j = u) :
    Price saving (gap σ 0 i - u) ∧ Price saving (pot σ 0 i - Vapor.flat u) := by
  have m : Mild u := by
    rw [← near i (by simp; zprice +sign [])]
    exact h.ordinary _ (Site.inner_of_le hi.le).ne
  let c := Site.pick (N/2)
  have far : radius < c.steps 0 := by
    have e := N_div.mul R_int
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ R_pos.ne'] at e
    have v : (c : K) = N/2 := Site.pick_coe_ok e (by karith [N_pos]) (by karith [N_pos])
    simp only [Site.steps, v, Site.coe_zero, sub_zero, abs_of_pos (half_pos N_pos)]
    have b : radius < N/2 := by zprice +sign [N_price, N_pos]
    exact lt_min b (by karith [b])
  have ok : Weights (fun j => if j = 0 then light else u) :=
    ⟨(LiftsOn.id.site_eq (.const 0)).if_then_else (.const _) (.const _),
      fun j hj => by rwa [ite_eq_right hj], by rw [ite_eq_left rfl, sub_self, abs_zero]; gscale [light_pos]⟩
  obtain ⟨a, b⟩ := plateau m h hi near
  have d := (plateau m ok far (fun j hj => ite_eq_right (by rintro rfl; exact far.not_ge hj))).2
  exact ⟨a, by simpa only [sub_sub_sub_cancel_right] using! b.sub d⟩

lemma actual_bounded : Bounded (10^300) where
  bound {σ f} h i := by
    have u : Price (0.4*Ar) (pot σ f i - pot σ 0 i) := (actual_calm h).2.2.1 i
    have z : |pot σ f i - pot σ 0 i| ≤ 1 := by zprice +sign [u]
    have w : |pot σ 0 i| ≤ 1e150 := Lens.bounded (calm_root h.weights) i
    rw [← sub_add_cancel (pot σ f i) (pot σ 0 i)]
    gscale [z, w]
  lip {σ τ e} h l b i := by
    have nn : 0 ≤ e := (abs_nonneg _).trans (b i)
    have z : Lens.Pair (layout σ 0) σ (layout τ 0) τ i (e/η) :=
      ⟨calm_root h, calm_root l,
        ⟨(admitted h).rest, (admitted l).rest, by gscale [nn],
          fun j => by gscale [b j, nn, w_lower i j],
          fun j => by rw [sub_self]; gscale [nn, w_lower i j, N_pos]⟩⟩
    exact ⟨z.drift.at_root.trans (by gscale [nn]), z.potential.trans (by gscale [nn])⟩

theorem law : VaporLaw where
  output := actual_output
  bounded := ⟨10^300, by positivity, by rw [map_pow, map_ofNat]; exact actual_bounded⟩
  flip := actual_flip
  locality h l := local_rest (calm_root h) (calm_root l)
  interior := actual_interior
  lifts := actual_lifts
  arc := actual_arc
  plays h l _ m := actual_plays h l (Site.inner_of_le m)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Gas.law

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas
