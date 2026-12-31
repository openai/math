module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineRough

/-!
# Reachability

For a live chain kernel value we route one path through the masks.
Propagate reachable sets of gates forward; blank all reachable
labels (except at the last step). Telescope this change, using
the rough bounds throughout. A live telescope term produces,
by the pair test, a reachable gate *after* the active site:
the active difference detects a label shared with some path
to that site, hence the jump tolerance is met with room.
Since the new gate is unblanked, we must already be at the last
step and have a full path. A live chain after all replacements
produces a reachable gate right at step one.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

def tol (q : Phase) : ℝ := ‖q.2‖ ^ (-0.488 : ℝ)

def Jump (R : Reel) (F : Sym) (i : ℕ) (p q : Phase) : Prop :=
  phaseErr ‖p.2‖ (R.exit F i p) (R.entry F (i+1) q) ≤ tol p

def Launch (R : Reel) (F : Sym) (y : V 3) (p : Phase) : Prop :=
  ‖(R.entry F R.G.lo p).1 - y‖ ≤ tol p

abbrev Thread := ℕ → Phase

structure Travels (R : Reel) (F : Sym) (w : Thread) (n : ℕ) : Prop where
  gate (i) : R.G.lo ≤ i → i ≤ n → R.gate F i (w i)
  jump (i) : R.G.lo ≤ i → i < n → Jump R F i (w i) (w (i+1))

def Reaches (R : Reel) (F : Sym) (y : V 3) (i : ℕ) (p : Phase) : Prop :=
  ∃ w : Thread, Travels R F w i ∧ Launch R F y (w R.G.lo) ∧ w i = p

section

variable {R : Reel} {F : Sym} {y : V 3} {i : ℕ} {p q : Phase}

theorem Reaches.base (g : R.gate F R.G.lo p) (s : Launch R F y p) :
    Reaches R F y R.G.lo p :=
  ⟨fun _ => p, ⟨fun i hi he => by rw [le_antisymm he hi]; exact g,by intros; omega⟩,s,rfl⟩

theorem Reaches.step (h : Reaches R F y i p) (hi : R.G.lo ≤ i)
    (g : R.gate F (i+1) q) (j : Jump R F i p q) :
    Reaches R F y (i+1) q := by
  obtain ⟨w,h,s,rfl⟩ := h
  refine ⟨fun k => if k ≤ i then w k else q,⟨?_,?_⟩,by simpa [hi], by simp⟩
  · intro k hk he
    split
    · exact h.gate k hk (by omega)
    · rw [show k=i+1 by omega]; exact g
  · intro k hk he
    rw [ite_eq_left (Nat.le_of_lt_succ he)]
    split
    · exact h.jump k hk (by omega)
    · rw [show k=i by omega]; exact j

open Classical
def survive (R : Reel) (F : Sym) (t : Finset Label) (y : V 3) (i : ℕ) :=
  t.filter fun n => ¬ ∃ p, Reaches R F y i p ∧ ink 0.49 p n ≠ 0

def blank (R : Reel) (F : Sym) (t : Finset Label) (y : V 3) : Masks :=
  fun i => if i+1=R.G.hi then 1 else mosaic 0.49 (survive R F t y i)

variable {t : Finset Label}

theorem blank_detect (h : Reaches R F y i p)
    (e : atGate R.G (blank R F t y) i p ≠ 0) :
    i+1=R.G.hi := by
  by_contra g
  rw [atGate,blank,ite_eq_right g] at e
  obtain ⟨n,hn,he⟩ := mosaic_speck e
  exact (Finset.mem_filter.mp hn).2 ⟨p,h,he⟩

theorem diff_early (e : atGate R.G (blank R F t y) i p ≠ 1) :
    i+1 ≠ R.G.hi := by
  intro he
  rw [atGate,blank,ite_eq_left he] at e
  exact e rfl

theorem diff_detect (a : Atlas 0.49 t F) (g : R.gate F i p)
    (e : atGate R.G (blank R F t y) i p ≠ 1) :
    ∃ q n, Reaches R F y i q ∧ ink 0.49 p n ≠ 0 ∧ ink 0.49 q n ≠ 0 := by
  have he := diff_early e
  rw [atGate,blank,ite_eq_right he,mosaic_eq] at e
  by_contra h
  apply e
  have full := a.full (R.take i) p g.aperture g.amp
  rw [mosaic_eq] at full
  refine (Finset.sum_subset (Finset.filter_subset ..) ?_).trans full
  intro n hn hc
  by_contra hp
  apply hc
  refine Finset.mem_filter.mpr ⟨hn,?_⟩
  rintro ⟨q,gq,hq⟩
  exact h ⟨q,n,gq,hp,hq⟩

end

variable [Scale] [Scene] {R : Hy Reel} {x y : Hy (V 3)} {p q : Hy Phase}
  {i : Hy ℕ} {e : Hy ℝ}

/-- A path through all steps with jumps under the tighter tolerance. -/
def Path (R : Hy Reel) (w : Hy Thread) : Prop :=
  Ev (Travels R film w (R.G.hi-1))

structure Trip (R : Hy Reel) (x y : Hy (V 3)) (w : Hy Thread) : Prop where
  path : Path R w
  χ : Ev (film.χ y ≠ 0)
  launch : Ev (Launch R film y (w R.G.lo))
  dest : Ev ((w (R.G.hi-1)).1=x)

def Hit (R : Hy Reel) (x y : Hy (V 3)) : Prop :=
  ∃ q : Hy Phase, Ev (Reaches R film y (R.G.hi-1) q ∧ q.1=x)

def curtain (R : Hy Reel) (y : Hy (V 3)) : Hy Masks :=
  blank R film (catalog 0.49) y

omit [Scale] [Scene] in
theorem trace_pos : (0:ℝ) < 0.49 := by darith

theorem curtain_veil (R : Hy Reel) (y : Hy (V 3)) : Veil 0.49 R (curtain R y) := by
  intro i _
  by_cases h : Ev (i+1=R.G.hi)
  · refine Dye.one.congr ?_
    filter_upwards [h] with _ h
    rw [curtain,blank,ite_eq_left h]
  · refine (Dye.mosaic trace_pos (.of_forall le_rfl)
      (survive R film (catalog 0.49) y i)).congr ?_
    filter_upwards [ev_not.mpr h] with _ h
    rw [curtain,blank,ite_eq_right h]

theorem detected (g : Ev (Reaches R film y i p))
    (ne : Ev (atGate R.G (curtain R y) i p ≠ 0))
    (hx : Ev (i+1=R.G.hi → p.1=x)) : Hit R x y := by
  refine ⟨p,?_⟩
  filter_upwards [g,ne,hx] with _ g ne hx
  have he := blank_detect g ne
  rw [← he,Nat.add_sub_cancel]
  exact ⟨g,hx he⟩

theorem Pitch.tol_rate (hp : Pitch e p.2) : Rate (0.488*e) (tol p) :=
  hp.pow 0.488

theorem Pitch.to_tol (hp : Pitch e p.2) {r : ℝ} (hr : 0.488 < r)
    {v : Hy ℝ} (hv : Quote (r*e) v) :
    Ev (v ≤ tol p) := by
  have hs := hp.tol_rate.sep hv (hp.std.map _) (hp.std.map _)
    (hp.epos.mono fun g => mul_lt_mul_of_pos_right hr g)
  by_contra h
  refine hs (.of_le (.of_forall (norm_nonneg (tol p))) ?_)
  filter_upwards [ev_not.mpr h] with _ g
  rw [Real.norm_of_nonneg (show 0 ≤ tol p from by unfold tol; positivity)]
  exact (le_of_not_ge g).trans (le_abs_self _)

theorem hit_start (h : Runs R)
    (hl : Live ((R.trim (curtain R y)).chain film x y)) : Hit R x y := by
  have r : Runs (R.trim (curtain R y)) := h.veil (curtain_veil _ _)
  obtain ⟨p,e,g,hp,hg,hx⟩ := r.initial hl
  obtain ⟨gp,c⟩ := trim_pass g
  have l := hp.to_tol (r := 0.499) (by darith) hg.diff.norm
  exact detected (filter_all _ => .base ¡gp ¡l) c hx

abbrev TestedAt (R : Hy Reel) (e : Hy ℝ) (i : Hy ℕ) (p : Hy Phase) :=
  Probe e (R.G.time i) (R.G.time (i+1)) p

theorem Plays.tested {s : Hy ℝ} (h : Plays s R) (hi : Member R i) (g : Passes (R.take i) p)
    (hp : Pitch e p.2) : TestedAt R e i p :=
  let ⟨_,f⟩ := (h.ready hi).probe g
  ⟨f.slot,hp,f.space⟩

theorem reachable_step (h : Runs R) (hi : Member R i)
    (g : Passes (R.take i) p) (ne : Ev (atGate R.G (curtain R y) i p ≠ 1))
    (gq : Passes (R.take (i+1)) q) (hp : Pitch e p.2)
    (t : Tie e (0.499*e) (R.exit film i p) (R.entry film (i+1) q)) :
    Ev (Reaches R film y (i+1) q) := by
  obtain ⟨p',u⟩ := ev_exists.mp (filter_all _ => diff_detect ¡(atlas trace_pos) ¡g ¡ne)
  obtain ⟨n,u⟩ := ev_exists.mp u
  have c : Covers 0.49 (mark n) p := u.mono fun h => h.2.1
  have a : Couple e (0.49*e) (R.G.time i) (R.G.time (i+1)) (R.G.time (i+1)) p p' :=
    (h.tested hi g hp).couple_of_disk (passes_disk g) (hp.fine.mul_left _ trace_pos)
      (c.tie trace_pos hp (u.mono fun h => h.2.2))
  have lt : Ev (0.49*e ≤ 0.499*e) := hp.epos.mono fun h =>
    mul_le_mul_of_nonneg_right (by darith) h.le
  have j : Ev (Jump R film i p' q) := a.right.pitch.to_tol (r := 0.49) (by darith)
    ((a.exit.symm.trans (t.weak lt)).err a.right.pitch.rate.norm)
  exact filter_all _ => (¡u).1.step (R.G.mem_steps.mp ¡hi).1 ¡gq ¡j

theorem hit_tear (h : Runs R) (hi : Member R i)
    (hl : Live ((R.trim (tear (curtain R y) i)).chain film x y)) :
    Hit R x y := by
  have r : Runs (R.trim (tear (curtain R y) i)) := h.tear (curtain_veil _ _) hi
  have hj : Member R (i+1) := by
    obtain ⟨p,g⟩ := r.pass hl hi
    filter_upwards [hi,(active_pass g).2] with _ hi ne
    obtain ⟨h₁,h₂⟩ := R.G.mem_steps.mp hi
    exact R.G.mem_steps.mpr ⟨Nat.le_succ_of_le h₁,lt_of_le_of_ne h₂ (diff_early ne)⟩
  obtain ⟨e,p,q,g,gq,hp,t,hx⟩ := r.link hl hi hj
  obtain ⟨gp,ne⟩ := active_pass g
  obtain ⟨gq,ne'⟩ := next_pass gq
  exact detected (reachable_step h hi gp ne gq hp t) ne' hx

theorem Runs.hit (h : Runs R) (hl : Live (R.chain film x y)) :
    Hit R x y := by
  rcases flat_or_live (R.chain film x y - (R.trim (curtain R y)).chain film x y) with f|l
  · exact hit_start h (hl.perturb f)
  · obtain ⟨i,hi,e⟩ := h.tear_live l
    exact hit_tear h hi e

theorem Runs.trip (h : Runs R) (hl : Live (R.chain film x y)) :
    ∃ w : Hy Thread, Trip R x y w := by
  obtain ⟨q,g⟩ := h.hit hl
  obtain ⟨w,hw⟩ := ev_exists.mp (g.mono fun e => e.1)
  refine ⟨w,hw.mono (·.1),?_,hw.mono (·.2.1),?_⟩
  · exact hl.nz.mono fun hz he => hz (film.chain_zero_right _ _ _ _ _ he)
  · filter_upwards [hw,g] with _ hw g
    rw [hw.2.2,g.2]

theorem Runs.path (h : Runs R) (hl : Live (R.chain film x y)) :
    ∃ w : Hy Thread, Path R w :=
  let ⟨w,t⟩ := h.trip hl
  ⟨w,t.path⟩

/-! ## Paths, walks and point passes -/

def Reel.walk (R : Reel) (F : Sym) (w : Thread) : Walk :=
  fun i => R.entry F i (w i)

def Reel.factor (R : Reel) (F : Sym) (w : Thread) (i : ℕ) : Mtx :=
  (R.take i).factor F (w i)

def Reel.prod (R : Reel) (F : Sym) (w : Thread) : Mtx :=
  liftProd (R.factor F w) R.G.lo R.G.hi

def Aligned (g : Met) (R : Reel) (F : Sym) (w : Thread) : Prop :=
  ∀ i ∈ R.G.steps,
    (R.walk F w).arrival g R.G i = R.exit F i (w i) ∧
    tol (w i) ≤ ‖(w i).2‖ ^ (-0.45 : ℝ)

namespace Aligned

omit [Scale] [Scene]
variable {g : Met} {R : Reel} {F : Sym} {w : Thread} (h : Aligned g R F w)
include h

theorem prod : (R.walk F w).prod g F R.imp R.G = R.prod F w := by
  refine liftProd_congr _ _ _ _ fun i hi => ?_
  rw [Walk.factor,(h i hi).1]
  rfl

theorem walk (t : Travels R F w (R.G.hi-1)) :
    WalkOK g F R.M R.imp R.G (R.walk F w) where
  gate i hi := by
    rw [(h i hi).1]
    obtain ⟨h₁,h₂⟩ := R.G.mem_steps.mp hi
    exact t.gate i h₁ (by omega)
  pos i hi := by rw [(h i hi).1]; rfl
  mom i hi := by rw [(h i hi).1]; rfl
  gap i hi hj := by
    rw [(h i hi).1]
    exact le_trans (t.jump i (R.G.mem_steps.mp hi).1 (by omega)) (h i hi).2

end Aligned

variable {w : Hy Thread} {s : Hy ℝ}

theorem Pitch.tol_le (hp : Pitch e p.2) :
    Ev (tol p ≤ ‖p.2‖ ^ (-0.45 : ℝ)) := by
  have he : Ev (1 ≤ ‖p.2‖) :=
    by_contra fun g => hp.huge (.of_le (.of_forall (norm_nonneg _))
      ((ev_not.mpr g).mono le_of_not_ge))
  exact he.mono fun g => Real.rpow_le_rpow_of_exponent_le g (by darith)

namespace Path

variable (t : Path R w)
include t

theorem out : Ev (Travels R film w (R.G.hi-1)) := t

theorem pass (hi : Member R i) : Passes (R.take i) (w i) := by
  filter_upwards [hi,t.out] with _ hi t
  obtain ⟨h₁,h₂⟩ := R.G.mem_steps.mp hi
  exact t.gate i h₁ (by omega)

theorem jump (hi : Member R i) (hj : Member R (i+1)) :
    Ev (Jump R film i (w i) (w (i+1))) := by
  filter_upwards [hi,hj,t.out] with _ hi hj t
  have e := (R.G.mem_steps.mp hj).2
  exact t.jump i (R.G.mem_steps.mp hi).1 (by omega)

variable (h : Plays s R)
include h

theorem probe (hi : Member R i) : ∃ e : Hy ℝ, TestedAt R e i (w i) :=
  (h.ready hi).probe (t.pass hi)

theorem tested (hi : Member R i) (hp : Pitch e (w i).2) : TestedAt R e i (w i) :=
  h.tested hi (t.pass hi) hp

theorem pitch (hi : Member R i) : ∃ e : Hy ℝ, Pitch e (w i).2 :=
  let ⟨e,p⟩ := t.probe h hi
  ⟨e,p.pitch⟩

theorem aligned : Ev (Aligned air R film w) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
    let ⟨_,g⟩ := t.probe h hi
    g.arrive.and g.pitch.tol_le

theorem last :
    Ev ((R.walk film w).last air R.G = R.exit film (R.G.hi-1) (w (R.G.hi-1))) :=
  filter_all _ => ((¡(t.aligned h)) _ ¡h.last).1

theorem prod :
    Ev ((R.walk film w).prod air film R.imp R.G = R.prod film w) :=
  (t.aligned h).mono Aligned.prod

theorem walk :
    Ev (WalkOK air film R.M R.imp R.G (R.walk film w)) :=
  filter_all _ => (¡(t.aligned h)).walk ¡t.out

end Path

namespace Trip

variable (t : Trip R x y w)
include t

theorem point (h : Plays s R) :
    Ev (PointPass air film R.M R.imp R.G x y (R.walk film w)) := by
  filter_upwards [t.path.walk h,t.path.aligned h,t.path.last h,t.χ,t.launch,t.dest,h.lo]
    with _ hw ha he c l d lo
  refine ⟨hw,le_trans l (ha _ lo).2,?_,c⟩
  rw [he]
  exact d

theorem gap (hp : Pitch e (w R.G.lo).2) :
    Gap (0.488*e) (R.entry film R.G.lo (w R.G.lo)).1 y :=
  hp.tol_rate.weak.of_le t.launch

end Trip

omit [Scale] [Scene] in
theorem Travels.untrim {R : Reel} {F : Sym} {b : Masks} {w : Thread} {n : ℕ}
    (t : Travels (R.trim b) F w n) : Travels R F w n where
  gate i hi hj := ((R.trim_gate ..).mp (t.gate i hi hj)).1
  jump := t.jump

section

variable {b : Hy Masks} {a : ℝ} {n : Hy Label}

theorem Path.untrim (t : Path (R.trim b) w) : Path R w := t.out.mono Travels.untrim

theorem Path.unpin (t : Path (R.pin i a n) w) : Path R w := t.untrim

theorem Path.covers (t : Path (R.pin i a n) w) (hi : Member R i) :
    Covers a (mark n) (w i) :=
  pin_cover (t.pass hi)

theorem Trip.untrim (t : Trip (R.trim b) x y w) : Trip R x y w :=
  ⟨t.path.untrim,t.χ,t.launch,t.dest⟩

theorem Trip.unpin (t : Trip (R.pin i a n) x y w) : Trip R x y w := t.untrim

end

/-! ## Comparing paths on a block of limited length

On such a block a path holds a single frequency exponent. Bringing
all its entries to any one time by the smooth flow, consecutive
points are tied (to precision .488 times exponent), hence all are.
Thus two paths tied at one gate are tied at all gates.
-/

variable {j : Hy ℕ}

abbrev Short (R : Hy Reel) := Lim R.G.span

theorem Plays.std_length (h : Plays s R) (hs : Short R) :
    Std YY (R.G.hi-R.G.lo) :=
  std_of_lim ((h.good.short_iff motor.valid).mp hs)

theorem Plays.std_index (h : Plays s R) (hs : Short R) (hi : Member R i) :
    Std YY (i-R.G.lo) :=
  (h.std_length hs).of_le (hi.mono fun g =>
    Nat.sub_le_sub_right (R.G.mem_steps.mp g).2.le _)

theorem Plays.duration (h : Plays s R) (hs : Short R) (hi : Member R i) (hj : Member R j) :
    Lim (R.G.time i - R.G.time j) := by
  refine Budget.Bound.trans (.of_abs_le ?_) hs
  filter_upwards [h.good.fits,hi,hj] with _ g hi hj
  obtain ⟨i₁,i₂⟩ := R.G.mem_steps.mp hi
  obtain ⟨j₁,j₂⟩ := R.G.mem_steps.mp hj
  rw [abs_of_nonneg g.span_nonneg]
  refine abs_sub_le_iff.mpr ⟨sub_le_sub (g.mono i₁ i₂.le le_rfl)
    (g.mono le_rfl j₁ j₂.le),sub_le_sub (g.mono j₁ j₂.le le_rfl) (g.mono le_rfl i₁ i₂.le)⟩

omit [Scale] [Scene] in
theorem along (hi : Member R i) (hj : Ev (R.G.lo ≤ j ∧ j < i)) :
    Member R j ∧ Member R (j+1) :=
  ev_and.mp (filter_all _ =>
    ⟨R.G.mem_steps.mpr ⟨(¡hj).1,(¡hj).2.trans (R.G.mem_steps.mp ¡hi).2⟩,
     R.G.mem_steps.mpr ⟨Nat.le_succ_of_le (¡hj).1,
       lt_of_le_of_lt (¡hj).2 (R.G.mem_steps.mp ¡hi).2⟩⟩)

theorem Plays.telescope {E : Type} [NormedAddCommGroup E]
    (h : Plays s R) (hs : Short R) (u : Hy (ℕ → E))
    (hi : Member R i) (hj : Member R j)
    (g : ∀ k : Hy ℕ, Member R k → Member R (k+1) → Gap e (u k) (u (k+1))) :
    Gap e (u i) (u j) := by
  suffices aux : ∀ l : Hy ℕ, Member R l → Gap e (u l) (u R.G.lo) from
    (aux i hi).trans (aux j hj).symm
  intro l hl
  obtain ⟨D,hD,_,he⟩ := ceiling (fun k => R.G.lo ≤ k ∧ k < l)
    (fun k => ‖u (k+1)-u k‖) fun k hk => (g k (along hl hk).1 (along hl hk).2).symm.out
  have n := ((h.std_index hs hl).map (Nat.cast (R := ℝ))).level_bound.mono level_le_sub
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (n.mul_left hD)
  filter_upwards [he,hl] with _ he hl
  rw [← Finset.sum_Ico_sub _ (R.G.mem_steps.mp hl).1]
  refine (norm_sum_le_of_le _ (fun k hk => he k (Finset.mem_Ico.mp hk))).trans_eq ?_
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]

namespace Path

variable (t : Path R w)
include t

theorem bridge (hi : Member R i) (hj : Member R (i+1)) (hp : Pitch e (w i).2) :
    Tie e (0.488*e) (R.exit film i (w i)) (R.entry film (i+1) (w (i+1))) := by
  refine Tie.of_err hp.rate.norm hp.pos (hp.tol_rate.weak.of_le ?_)
  filter_upwards [t.jump hi hj] with _ g
  rw [Real.norm_of_nonneg (by unfold phaseErr; positivity)]
  exact g

variable (h : Plays s R)
include h

theorem freq_next (hi : Member R i) (hj : Member R (i+1)) :
    ‖(w i).2‖ ≐[sub] ‖(w (i+1)).2‖ := by
  obtain ⟨_,g⟩ := t.probe h hi
  have n := (t.bridge hi hj g.pitch).pitch g.pitch_exit
    (g.pitch.fine.mul_left _ (by darith))
  exact g.pitch.rate.same n.rate

variable (hs : Short R)
include hs

theorem freq (hi : Member R i) :
    ‖(w R.G.lo).2‖ ≐[sub] ‖(w i).2‖ :=
  ride (hi.mono fun g => (R.G.mem_steps.mp g).1) (h.std_index hs hi) sub_powers
    (fun k => ‖(w k).2‖)
    (fun _ hk => t.freq_next h (along hi hk).1 (along hi hk).2)

theorem persist (hi : Member R i) (hj : Member R j) (hp : Pitch e (w i).2) :
    Pitch e (w j).2 :=
  (hp.of_same (t.freq h hs hi)).of_same ⟨(t.freq h hs hj).2,(t.freq h hs hj).1⟩

theorem carry (hi : Member R i) (hj : Member R j) (hp : Pitch e (w i).2) :
    Tie e (0.488*e)
      (ray air (R.G.time i) (R.entry film i (w i)) (R.G.time j))
      (R.entry film j (w j)) := by
  let u : Hy (ℕ → Phase) := fun k =>
    ray air (R.G.time k) (R.entry film k (w k)) (R.G.time j)
  have g (k : Hy ℕ) (hk : Member R k) (hk' : Member R (k+1)) :
      Tie e (0.488*e) (u k) (u (k+1)) := by
    have pk := t.tested h hk (t.persist h hs hi hk hp)
    have pk' := t.tested h hk' (t.persist h hs hi hk' hp)
    have pj := t.tested h hj (t.persist h hs hi hj hp)
    refine ((t.bridge hk hk' pk.pitch).ray pk.pitch_exit pk'.pitch_entry.nz pk'.near
      (h.duration hs hj hk')).congr ?_ (.of_forall rfl)
    filter_upwards [pk.arrive, ray_follow pk.pitch_entry pk.near pk'.near pj.near] with _ a c
    rw [Reel.exit,← a]
    exact c
  have q : Tie e (0.488*e) (u i) (u j) :=
    ⟨h.telescope hs (fun k => (u k).1) hi hj (fun _ hk he => (g _ hk he).x),
     h.telescope hs (fun k => (u k).2) hi hj (fun _ hk he => (g _ hk he).k)⟩
  exact q.congr (.of_forall rfl) ray_here

theorem compare {w' : Hy Thread} (t' : Path R w') {a : Hy ℝ}
    (ha : Fine a) (hle : Ev (a ≤ 0.488*e))
    (hi : Member R i) (hj : Member R j)
    (hp : Pitch e (w i).2) (g : Tie e a (w i) (w' i)) :
    Tie e a (w j) (w' j) := by
  have hp' := g.pitch hp ha
  have pi := t.tested h hi hp
  have pi' := t'.tested h hi hp'
  have c := (pi.couple pi' ha g).entry.ray pi.pitch_entry pi'.pitch_entry.nz pi.near
    (h.duration hs hj hi)
  have pj := t.tested h hj (t.persist h hs hi hj hp)
  have pj' := t'.tested h hj (t'.persist h hs hi hj hp')
  exact pj.of_entry pj' (((t.carry h hs hi hj hp).weak hle).symm.trans
    (c.trans ((t'.carry h hs hi hj hp').weak hle)))

end Path

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
