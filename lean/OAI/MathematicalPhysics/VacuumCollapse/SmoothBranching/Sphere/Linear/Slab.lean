module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Spherical linear response: one panel

Construction and estimates. This completes `ModeAPI` and
`TangentAPI`.

The single panel interface in Launch.lean separates two kinds of
calls. One handles the deep solve on a **single** stage with no
bounds; we discharge it via the spliced method in Pipe.lean, with
the Picard run through the turn region before the crossing slab.
The other kind assumes forcing quiet to the beginning of a crossing
slab; we pick a common slab around the given family member and
invoke the slab method directly, with prefix estimates. Both
use Cartesian cutoff reconstruction, so there's no issue of
whether a cutoff/extrapolation in the gas state itself still solves
transport: compare with true transport over the whole relevant
region via Playback.

One estimate is special to the transmission algorithm. To bound
feedback of the first, past-panel solution on the *late* panel
(making a new source), the metric contribution, including overlap
cutoffs, can use second derivative bounds since all overlap needed
for that estimate is off the horizons. The gas term needs control
throughout the first solution but involves at most one metric
derivative there, and never differentiates the root perturbation.
This uses `Gas.BoundsAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Cyl Render Half
open scoped PipeFast RowFast

abbrev Meter (m : ℕ) := ℝ → Tv m
abbrev Pace (m : ℕ) := ℝ × ℝ → Fv m
abbrev Valve := ℝ → ℝ

variable {n k m : ℕ} {F : ℝ → Stage} {p : ℝ} {S : Stage} {d : Half} {y w : ℝ}

def Half.press (d : Half) (m : ℕ) (S : Stage) (T : Duo Tensor) : Meter m :=
  fun y => Cell.impulse m (ink d S T y)

lemma Half.press_zero {T : Duo Tensor} (hz : ink d S T y = 0) :
    d.press m S T y = 0 := by rw [press,hz,Cell.impulse_zero]

lemma Joint.press (b : Family n F) (le : k ≤ n) {T : ℝ → Duo Tensor}
    (t : Joint k T p) (hy : y ∈ d.span (F p)) :
    ContDiffAt ℝ k (fun z => d.press m (F z.1) (T z.1) z.2) (p,y) :=
  Cell.cd_impulse (b.cd_ink le hy t)

def grid (χ : Valve) (t : Meter m) := fun y => χ y • Cell.value t y

def Half.special (d : Half) (S : Stage) (w : ℝ) (f : Pace m) : Duo Launch := match d with
  | past => LaunchPad.burst S w f
  | late => 0

def Half.construct (d : Half) (S : Stage) (w : ℝ) (χ : Valve) (t : Meter m) (f : Pace m) :
    Duo Seed := fun i => (d.build S w (grid χ t) i, d.special S w f i)

def Half.depth (d : Half) (S : Stage) (y : ℝ) : ℝ := match d with
  | past => y
  | late => S.Y-y

structure Lab (d : Half) (S : Stage) (I : Set ℝ) (χ : Valve) : Prop where
  compact : IsCompact I
  subset : I ⊆ d.span S
  pocket : ∀ y ∈ I, d.depth S y ∈ d.pocket S
  cd : ContDiff ℝ ∞ χ
  one : ∀ y ∈ d.window S, χ y = 1

/-- What we will need at each member of the family in order to
make the Cartesian reconstruction. -/
structure Test (d : Half) (k : ℕ) (S : Stage) (w : ℝ) (I : Set ℝ) (χ : Valve)
    (T : Duo Tensor) (t : ℝ → Meter m) (f : ℝ → Pace m) (p : ℝ) : Prop where
  lab : Lab d S I χ
  source : Source k m w S T
  support : ∀ y, y ∉ I → grid χ (t p) y = 0
  doTest : ∀ y ∈ d.window S ∪ I,
    Pipe.Joint k (d.q S) t f p y ∧ d.Run k S w T (t p) (f p) y
  launch : d = late → ∀ z, f p (d.launch S,z) = 0
  start : ∃ y ∈ d.window S, ink d S T y = 0 ∧ t p =ᶠ[𝓝 y] 0 ∧ ∀ z, f p (y,z) = 0

variable {I : Set ℝ} {χ : Valve} {T : Duo Tensor} {t : ℝ → Meter m} {f : ℝ → Pace m}

namespace Test
variable (s : Test d k (F p) w I χ T t f p)
  (fam : Family n F) (le : k ≤ n)

include s in
lemma cd_grid (hy : y ∈ I) :
    ContDiffAt ℝ k (fun z => grid χ (t z.1) z.2) (p,y) :=
  (cda ((s.lab.cd.of_le (Stage.nat_le_top k)).contDiffAt (x := y)) contDiffAt_snd rfl).smul
    (contDiffAt_const.clm_apply (s.doTest _ (.inr hy)).1.metric)

include s fam le

lemma cd_special (i) {x v} (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun z => d.special (F z.1) w (f z.1) i z.2.1 z.2.2) (p,x,v) := by
  have h := (s.doTest _ (.inl (((fam.base p).window d).launch))).1.gas
  cases d
  · exact LaunchPad.cd fam le h hx w i
  · exact contDiffAt_const

lemma seed : PolySeed k m w (d.construct (F p) w χ (t p) (f p)) := by
  have b := fam.base p
  have h := (s.doTest _ (.inl ((b.window d).launch))).1.gas
  exact {
    cd := b.cd_build (by omega) s.lab.compact s.lab.subset
      (fun _ hy => cda (s.cd_grid hy) (contDiffAt_const.prodMk contDiffAt_id) rfl)
      (fun y _ => s.support y) w
    phase i := by
      cases d
      · exact LaunchPad.phase fam le h w i
      · exact Gas.IsPhase.zero
    wave := by
      refine wave_prod.mpr ⟨b.wave_build d w (grid χ (t p)), ?_⟩
      cases d
      · exact LaunchPad.wave b.valid
      · exact Wave.zero
    poly := b.poly_build d w (grid χ (t p))
    support i _ := b.build_support d w (grid χ (t p)) i
    launch_poly i := by
      cases d
      · exact LaunchPad.poly b.valid i
      · exact fun _ _ => IsPoly.const (0:ℝ) }

def track [Gas.CoreAPI] (hk : 101 ≤ k) :
    Track d n k m (F p) w T (d.construct (F p) w χ (t p) (f p)) where
  t := t p
  f := f p
  base := fam.base p
  level := hk
  le := le
  source := s.source
  seed := s.seed fam le
  area i x v h := by
    cases d
    · exact LaunchPad.area (fam.base p).valid h i
    · rfl
  blank h := by subst d; intro i; rfl
  pocket i x hx := by
    have b := fam.base p
    refine b.build_vanish (fun y _ => s.support y) ?_ w i
    rintro ⟨y,hy,r,g,rfl⟩
    apply hx
    cases d
    · rw [panel,b.elevI]; exact s.lab.pocket y hy
    · rw [panel,b.elevE]; exact s.lab.pocket y hy
  play := by
    have b := fam.base p
    refine ⟨b.window d,d.open_window _,by omega,fun y hy => (s.doTest y (.inl hy)).2,
      ?_,?_,?_⟩
    · intro y hy i
      have e := b.seen ((b.window d).subset hy) w i (grid χ (t p))
      rwa [show grid χ (t p) y = Cell.value (t p) y by rw [grid,s.lab.one y hy,one_smul]] at e
    · have h : Trial n m (F p) w (d.construct (F p) w χ (t p) (f p)) :=
        ⟨b,hk.trans le,(s.seed fam le).of_le hk⟩
      cases d
      · exact LaunchPad.trace h (fun _ => rfl)
      · exact h.launch_nil (fun _ => rfl) (fun z _ => s.launch rfl z)
    · obtain ⟨y,hy,h,h',h''⟩ := s.start
      exact ⟨y,hy,h,h',fun z _ => h'' z⟩

end Test

lemma Family.construct (fam : Family n F) (le : k ≤ n)
    {V : ℝ → Duo Tensor}
    (hs : ∀ᶠ a in 𝓝 p, Test d k (F a) 0 I χ (V a) t f a) (i) :
    SeedAt 1 k (fun a => d.construct (F a) 0 χ (t a) (f a) i) p := by
  have s := hs.self_of_nhds
  refine ⟨⟨fun hx => fam.cd_build (by omega) s.lab.compact s.lab.subset
    (fun _ => s.cd_grid) (hs.mono fun _ s y _ => s.support y) hx 0 i, ?_⟩,
    ⟨s.cd_special fam le i, ?_⟩⟩
  · filter_upwards [hs] with a s
    have h := s.seed fam le
    exact ⟨(h.cd i).at_zero, (wave_zero_iff.mp h.wave i).fst⟩
  · filter_upwards [hs] with a s
    have h := s.seed fam le
    exact ⟨(h.phase i).at_zero,(wave_zero_iff.mp h.wave i).snd,(h.phase i).profile⟩

/-! ## The deep past solve -/

namespace BaseShot

variable (b : BaseShot n S) [PlayAPI] [VaryAPI]
  (hk : 101 ≤ k) (le : 100+k ≤ n) (hε : S.ε ≤ threshold k)
include b le hε

lemma indicial (d : Half) (m w) :
    ∃ w' J D, Pipe.Indicial k (d.pipe S m w) (d.horizon S) w' J D :=
  ⟨w,_,_,(b.atRoot hε d m w).indicial (b.cell le (b.horizon_mem d) m w)⟩

variable (s : Source k m w S T) (z : ∀ᶠ y in atBot, ink past S T y = 0)
include s z hk

lemma inbound : Pipe.Inbound k (past.pipe S m w) S.c (S.mid+9) (past.press m S T) := by
  have h y (hy : y ≤ S.mid+9) : y ∈ past.span S := hy.trans_lt b.past_room
  have hc : S.c < S.mid+9 := by linarith only [b.dry.mid_lo]
  refine ⟨by omega, hc, fun y hy => (b.cell le (h y hy) m w).regular w,
    fun y hy => Cell.cd_impulse (s.cd_ink b (by omega) (h y hy)),
    z.mono (fun _ => press_zero), ?_, ?_, fun y hy => b.positive (h y hy.2) hy.1,
    b.indicial le hε past m w⟩
  · exact ⟨by simp,fun hy => (b.rising.cd hy).of_le
      (by exact_mod_cast (show k+1 ≤ n+2 by omega)), b.rising.pos,b.rising.zero,b.rising.low⟩
  intro y hy z hz hn
  refine Cell.pipe_K_zero _ (past.kernel_zero S (b.vacant (h y (hy.trans hc).le) hn ?_)) w
  intro hl
  exact (hl.pos (b.frozen.qI_neg y hy).le).not_ge (neg_nonpos.mpr hz.le)

theorem deep [Gas.CoreAPI] [RadialSolver.Theory] :
    ∃ H, Nonempty (Track past n k m S w T H) := by
  obtain ⟨t,f,h,z'⟩ := (b.inbound hk le hε s z).solve
  obtain ⟨a,ha⟩ := eventually_atBot.1 ((z.and z').and (eventually_lt_atBot (S.mid+5)))
  obtain ⟨χ,dχ,χ₁,χ₀⟩ := Pipe.gate (show S.mid+5 < S.mid+9 by linarith)
  suffices hs : Test past k S w (Icc a (S.mid+9)) χ T (fun _ => t) (fun _ => f) 0 from
    ⟨_, ⟨Test.track hs b.const (by omega) hk⟩⟩
  refine ⟨⟨isCompact_Icc, fun _ hy => hy.2.trans_lt b.past_room, fun _ hy => hy.2,
    dχ,fun y hy => (χ₁ y (le_of_lt hy)).eq_of_nhds⟩,s,?_,?_,(by intro e; cases e),?_⟩
  · intro y hy
    rcases le_total y a with hl|hl
    · rw [grid, Cell.value,(ha y hl).1.2.1,map_zero,smul_zero]
    · rw [grid,(χ₀ y (le_of_not_ge fun e => hy ⟨hl,e⟩)).eq_of_nhds, zero_smul]
  · intro y hy
    have r := h y (hy.elim (fun h => by change y < S.mid+5 at h; linarith) (fun h => h.2))
    exact ⟨⟨cda r.cd_t contDiffAt_snd rfl,fun _ hz => cda (r.cd_f _ hz) contDiffAt_snd rfl⟩,r⟩
  · obtain ⟨y,hy⟩ := exists_lt a
    exact ⟨y,(ha y hy.le).2,(ha y hy.le).1.1,
      (gt_mem_nhds hy).mono (fun y hy => (ha y (le_of_lt hy)).1.2.1), (ha y hy.le).1.2.2⟩

end BaseShot

/-! ## Crossing plans

Choose the crossing-slab endpoints *fixed* in a family; the
horizons and launch levels needn't be fixed.
-/

def Half.shape (d : Half) (S : Stage) (a g b : ℝ) := match d with
  | past => S.c - 0.02 < a ∧ a < S.c - 0.01 ∧ S.mid+5 < g ∧ g < b ∧ b < S.mid+9
  | late => late.launch S - 4 < a ∧ a < late.launch S - 2 ∧
      S.e.height 0.209 < b ∧ b < g ∧ g < floorE S

def Half.valve (d : Half) (g b : ℝ) (χ : Valve) : Prop :=
  ContDiff ℝ ∞ χ ∧ match d with
  | past => (∀ y ≤ g, χ y = 1) ∧ ∀ y, b ≤ y → χ y = 0
  | late => (∀ y, g ≤ y → χ y = 1) ∧ ∀ y ≤ b, χ y = 0

lemma Family.shape (fam : Family n F) (p) (d : Half) :
    ∃ a g b, (∀ᶠ u in 𝓝 p, d.shape (F u) a g b) ∧ ∃ χ, d.valve g b χ := by
  have h := fam.smooth p
  cases d
  · obtain ⟨a,la,ha⟩ := exists_between (show (F p).c - 0.02 < (F p).c - 0.01 by linarith)
    obtain ⟨b,hb,ub⟩ := exists_between (show (F p).mid+5 < (F p).mid+9 by linarith)
    obtain ⟨g,hg,gb⟩ := exists_between hb
    obtain ⟨χ,dχ,h₁,h₀⟩ := Pipe.gate gb
    have c := h.c.continuousAt
    have m := h.mid.continuousAt
    refine ⟨a,g,b,?_,χ,dχ, fun y hy => (h₁ y hy).eq_of_nhds,fun y hy => (h₀ y hy).eq_of_nhds⟩
    filter_upwards [(c.sub_const _).eventually (gt_mem_nhds la),
      (c.sub_const _).eventually (lt_mem_nhds ha),
      (m.add_const _).eventually (gt_mem_nhds hg),
      (m.add_const _).eventually (lt_mem_nhds ub)] with _ l r s t
    exact ⟨l,r,s,gb,t⟩
  obtain ⟨a,la,ha⟩ := exists_between
    (show late.launch (F p) - 4 < late.launch (F p) - 2 by linarith)
  obtain ⟨b,hb,ub⟩ := exists_between (fam.base p).floor_room
  obtain ⟨g,bg,ug⟩ := exists_between ub
  obtain ⟨χ,dχ,h₁,h₀⟩ := Pipe.gate (neg_lt_neg bg)
  have c : ContinuousAt (fun u => late.launch (F u)) p :=
    ((h.Y.sub h.c).div_const _).continuousAt
  have e (r) (hr : 0 < r) : ContinuousAt (fun u => (F u).e.height r) p :=
    (cda (h.height_e hr) (contDiffAt_id.prodMk contDiffAt_const) rfl).continuousAt
  refine ⟨a,g,b,?_,fun y => χ (-y),dχ.comp contDiff_id.neg,
    fun y hy => (h₁ _ (neg_le_neg hy)).eq_of_nhds,fun y hy => (h₀ _ (neg_le_neg hy)).eq_of_nhds⟩
  filter_upwards [(c.sub_const _).eventually (gt_mem_nhds la),
    (c.sub_const _).eventually (lt_mem_nhds ha),
    (e _ (by norm_num)).eventually (gt_mem_nhds hb),
    (e 0.206 (by norm_num)).eventually (lt_mem_nhds ug)] with _ l r s t
  exact ⟨l,r,s,bg,t⟩

structure Layout (d : Half) (S : Stage) (a b : ℝ) (χ : Valve) : Prop where
  lab : Lab d S (uIcc a b) χ
  hor : d.horizon S ∈ uIoo a b
  disc y : y ∈ uIcc a b → -1 < d.q S y
  pre y : y ∈ uIcc a (d.horizon S) → y ≠ d.horizon S → (b-a)*d.q S y < 0
  run y : y ∈ d.window S → y ∉ uIcc a b → Pipe.Early a b y
  off y : y ∉ uIcc a b → ¬Pipe.Early a b y → χ y = 0
  clean y : y ∈ d.window S → Pipe.Early a b y → y ∈ d.entrance S
  start : ∃ y ∈ d.window S, Pipe.Early a b y
  nil : d = late → Pipe.Early a b (d.launch S)
  edge l : l ∈ Icc (0:ℝ) 0.001 → d.edge S l ∈ uIcc a (d.horizon S) ∧
    uIcc a (d.edge S l) ⊆ d.front S l

variable {a g b : ℝ}

namespace BaseShot
variable (s : BaseShot n S)
include s

lemma marker : S.height 0.09 = S.c - 0.01 := by
  rw [s.dry.height_mark (show (0.09:ℝ) ∈ Icc _ _ from ⟨by norm_num,by norm_num⟩)]
  ring

lemma negI (hy : y < S.c) : past.q S y < 0 := s.frozen.qI_neg _ hy

lemma past_disc (lo : S.c-0.02 < y) (hy : y ∈ past.span S) : -1 < past.q S y := by
  rcases le_or_gt y S.c with h|h
  · have hr : (0.08:ℝ) ∈ Icc 0.08 0.103 := ⟨le_rfl,by norm_num⟩
    have hl : S.height 0.08 ≤ y := by rw [s.dry.height_mark hr]; linarith
    exact (s.dry.qI_mark hr).trans_le (s.rising.mono.monotoneOn (hl.trans h) h hl)
  · exact (by norm_num : (-1:ℝ) < 0).trans (s.positive hy h)

lemma layoutI (h : past.shape S a g b) (v : past.valve g b χ) :
    Layout past S a b χ := by
  obtain ⟨alo,ahi,hg,gb,bhi⟩ := h
  have ac : a < S.c := by linarith only [ahi]
  have cw : S.c < S.mid+5 := by linarith only [s.dry.mid_lo]
  have cb := cw.trans (hg.trans gb)
  have ab := ac.trans cb
  have sub {y} (hy : y ∈ Icc a b) : y ∈ past.span S :=
    hy.2.trans_lt (bhi.trans s.past_room)
  constructor
  · rw [uIcc_of_le ab.le]
    exact ⟨isCompact_Icc, fun _ => sub, fun _ hy => hy.2.trans bhi.le, v.1,
      fun y hy => v.2.1 y ((show y < S.mid+5 from hy).trans hg).le⟩
  · rw [uIoo_of_lt ab]; exact ⟨ac,cb⟩
  · rw [uIcc_of_le ab.le]
    exact fun _ hy => s.past_disc (alo.trans_le hy.1) (sub hy)
  · rw [horizon,uIcc_of_le ac.le]
    exact fun _ hy ne => mul_neg_of_pos_of_neg (sub_pos.mpr ab)
      (s.negI (hy.2.lt_of_ne ne))
  · rw [uIcc_of_le ab.le]
    intro y hy no
    rw [Pipe.early_of_lt ab]
    exact lt_of_not_ge fun e => no ⟨e,((show y < _ from hy).trans (hg.trans gb)).le⟩
  · rw [uIcc_of_le ab.le]
    intro y hy ne
    rw [Pipe.early_of_lt ab,not_lt] at ne
    exact v.2.2 y (le_of_not_ge fun e => hy ⟨ne,e⟩)
  · rw [entrance,s.marker]
    exact fun _ _ hy => (((Pipe.early_of_lt ab).mp hy).trans ahi).le
  · obtain ⟨y,hy⟩ := exists_lt a
    exact ⟨y,hy.trans (ac.trans cw), (Pipe.early_of_lt ab).mpr hy⟩
  · intro e; cases e
  · rintro l ⟨hl,hu⟩
    have h : a ≤ S.c-l := by linarith only [hu,ahi]
    rw [front,edgeI,horizon,uIcc_of_le ac.le,uIcc_of_le h]
    exact ⟨⟨h,sub_le_self _ hl⟩,fun _ hy => hy.2⟩

lemma layoutE (h : late.shape S a g b) (v : late.valve g b χ) :
    Layout late S a b χ := by
  obtain ⟨alo,ahi,blo,bg,ghi⟩ := h
  have one : 1 < a := by linarith only [alo,s.late_big]
  have al : a < late.launch S := by linarith only [ahi]
  have za := zero_lt_one.trans one
  have bz := bg.trans (ghi.trans s.floor_neg)
  have ba := bz.trans za
  have sub {y} (hy : y ∈ Icc b a) : y ∈ late.span S :=
    ⟨blo.trans_le hy.1,hy.2.trans_lt (al.trans (s.launch_mem late).2)⟩
  constructor
  · rw [uIcc_of_ge ba.le]
    refine ⟨isCompact_Icc, fun _ => sub, ?_, v.1, fun y hy => v.2.1 y (ghi.trans hy.1).le⟩
    rintro y ⟨-,hy⟩
    change S.mid+2 ≤ S.Y-y
    linarith only [ahi,launch_flip S,hy]
  · rw [uIoo_of_gt ba]; exact ⟨bz,za⟩
  · rw [uIcc_of_ge ba.le]
    exact fun _ hy => (by norm_num : (-1:ℝ) < 0).trans_le (s.nonneg_late (sub hy))
  · rw [horizon,uIcc_of_ge za.le]
    exact fun _ hy ne => mul_neg_of_neg_of_pos (sub_neg.mpr ba)
      (s.positive (sub ⟨bz.le.trans hy.1,hy.2⟩) (hy.1.lt_of_ne ne.symm))
  · rw [uIcc_of_ge ba.le]
    intro y hy no
    rw [Pipe.early_of_gt ba]
    exact lt_of_not_ge fun e => no ⟨(bg.trans (ghi.trans hy.1)).le,e⟩
  · rw [uIcc_of_ge ba.le]
    intro y hy ne
    rw [Pipe.early_of_gt ba,not_lt] at ne
    exact v.2.2 y (le_of_not_ge fun e => hy ⟨e,ne⟩)
  · exact fun _ h hy => ⟨(alo.trans ((Pipe.early_of_gt ba).mp hy)).le,h.2⟩
  · exact ⟨_,(s.window late).launch,(Pipe.early_of_gt ba).mpr al⟩
  · exact fun _ => (Pipe.early_of_gt ba).mpr al
  · rintro l ⟨hl,hu⟩
    have h := hu.trans ((by norm_num : (0.001:ℝ) < 1).trans one).le
    rw [front,edgeE,horizon,uIcc_of_ge za.le,uIcc_of_ge h]
    exact ⟨⟨hl,h⟩,Icc_subset_Icc le_rfl al.le⟩

lemma layout (h : d.shape S a g b) (v : d.valve g b χ) : Layout d S a b χ := by
  cases d
  · exact s.layoutI h v
  · exact s.layoutE h v

lemma root (hy : y ∈ d.span S) : d.q S y = 0 ↔ y = d.horizon S := by
  refine ⟨fun e => ?_, by rintro rfl; exact s.horizon_zero _⟩
  by_contra ne
  cases d
  · rcases lt_or_gt_of_ne ne with h|h
    · exact (s.negI h).ne e
    · exact (s.positive hy h).ne' e
  exact (s.dry.qE_pos_double s.m (by linarith only [s.true_late hy,s.dry.b_lt])
    hy.2 ne).ne' e

end BaseShot

namespace Family

variable (fam : Family n F)
include fam

lemma mouth (h : d.shape (F p) a g b) :
    ∀ᶠ z in 𝓝 (p,a), z.2 ∈ d.entrance (F z.1) := by
  have r := fam.smooth p
  have c : ContinuousAt (fun z => (F z.1).c) (p,a) :=
    r.c.continuousAt.comp (f := Prod.fst) (x := (p,a)) continuousAt_fst
  cases d
  · filter_upwards [continuousAt_snd.eventually_lt (c.sub_const 0.01) h.2.1] with z hz
    rw [entrance,(fam.base z.1).marker]; exact hz.le
  have v : ContinuousAt (fun z => (F z.1).Y - (F z.1).c) (p,a) :=
    (r.Y.continuousAt.comp (f := Prod.fst) (x := (p,a)) continuousAt_fst).sub c
  have u : a < (F p).Y - (F p).c :=
    h.2.1.trans ((sub_lt_self _ (by norm_num)).trans ((fam.base p).launch_mem late).2)
  filter_upwards [((v.div_const 2).sub_const 4).eventually_lt continuousAt_snd h.1,
    continuousAt_snd.eventually_lt v u] with z hz hu
  exact ⟨hz.le,hu⟩

lemma crossing [PlayAPI] [VaryAPI]
    (hs : ∀ᶠ x in 𝓝 p, Layout d (F x) a b χ) (hk : 0 < k)
    (le : 100+k ≤ n) (he : (F p).ε ≤ threshold k) (m w) :
    Pipe.Crossing k p a b (d.horizon (F p)) (fun x => d.pipe (F x) m w) := by
  have l := hs.self_of_nhds
  exact ⟨hk,l.hor,hs.mono (fun x l y hy =>
    ⟨(fam.cell le (l.lab.subset hy) m w).pipe_cd w,l.disc y hy⟩),
    fun _ hy => (fam.base p).root (l.lab.subset hy), l.pre,
    (fam.base p).indicial le he d m w⟩

end Family

def Paid (d : Half) (S : Stage) (a b C : ℝ) (T : Duo Tensor) (t : Meter m) (f : Pace m) : Prop :=
  ∀ x, (x = b ∨ x ∈ uIcc a (d.horizon S)) →
    ∀ P ≥ 0, Low d S T (uIcc a x) P →
      ∀ y ∈ uIcc a x, ‖t y‖ ≤ C*P ∧ ∀ z, Ray.Live (d.q S y) z → ‖f (y,z)‖ ≤ C*P

variable {C : ℝ}

namespace Layout

variable (l : Layout d S a b χ)
include l

lemma test (s : Source k m w S T) (h : Clean d S T)
    (z : Pipe.Spans k p a b (d.pipe S m w) (d.press m S T) 0 t f) :
    Test d k S w (uIcc a b) χ T t f p where
  lab := l.lab
  source := s
  support y hy := by
    by_cases he : Pipe.Early a b y
    · rw [grid,Cell.value,(z.early _ he).2.1,map_zero,smul_zero]
    rw [grid,l.off y hy he,zero_smul]
  doTest y hu := by
    by_cases hy : y ∈ uIcc a b
    · exact z.seg _ hy
    have hw : y ∈ d.window S := Or.resolve_right hu hy
    have he := l.run y hw hy
    exact ⟨(z.early _ he).1,
      z.at_early he (press_zero (h y (l.clean y hw he))) (fun _ => rfl)⟩
  launch hl := (z.early _ (l.nil hl)).2.2
  start := by
    obtain ⟨y,hw,he⟩ := l.start
    exact ⟨y,hw,h y (l.clean y hw he),
      mem_of_superset ((Pipe.early_open _ _).mem_nhds he) (fun _ he => (z.early _ he).2.1),
      (z.early _ he).2.2⟩

lemma paid {t : Meter m} {f : Pace m}
    (hz : d.q S (d.horizon S) = 0)
    (r : Pipe.Prefix (d.q S) a b C (d.press m S T) t f) :
    Paid d S a b (C * max ‖regrow‖ ‖tf‖) T t f := by
  intro x hx P hp lo
  rw [mul_assoc]
  have rate : x ∈ uIcc a b ∧ ((b-a)*d.q S x ≤ 0 ∨ x = b) := by
    rcases hx with rfl|h
    · exact ⟨right_mem_uIcc, .inr rfl⟩
    refine ⟨ordConnected_uIcc.uIcc_subset left_mem_uIcc (uIoo_subset_uIcc_self l.hor) h,
      .inl ?_⟩
    by_cases e : x = d.horizon S
    · rw [e,hz,mul_zero]
    · exact (l.pre x h e).le
  exact r x rate.1 rate.2 _ (by positivity)
    (fun y hy => Cell.norm_impulse (lo y hy))

end Layout

lemma Paid.frugal {H : Duo Seed} (l : Layout d S a b χ) (r : Track d n k m S w T H)
    (z : Paid d S a b C T r.t r.f) : r.Frugal C := by
  intro x hx P hp lo
  obtain ⟨e,sub⟩ := l.edge x hx
  exact z _ (.inr e) P hp (fun y hy => lo y (sub hy)) _ right_mem_uIcc

/-- Last obligation in the crossing-slab algorithm. Need a low-norm
estimate for the feedback on the late patch, up to its horizon. -/
def Connection : Prop :=
  ∀ {n k} (_ : 101 ≤ k) (_ : 100+k ≤ n) {S} {d : Half} (_ : BaseShot n S)
    {a g b χ} (_ : d.shape S a g b) (_ : Layout d S a b χ) (m : ℕ)
    {C} (_ : 0 ≤ C), ∃ D ≥ 0,
    d = past →
      ∀ T (t : ℝ → Meter m) f p,
        Test d k S 0 (uIcc a b) χ T t f p →
        Paid d S a b C T (t p) (f p) →
        Fare S T (d.construct S 0 χ (t p) (f p)) D

theorem Connection.solvers [PlayAPI] [VaryAPI] [Gas.CoreAPI] [RadialSolver.Theory]
    (h : Connection) : Solvers where
  deep hk le _ s he _ _ _ t z := s.deep hk le he t z
  slab {n k} hk le {F} fam p he d m w := by
    obtain ⟨a,g,b,sh,χ,valve⟩ := fam.shape p d
    have ly := sh.mono (fun x hx => (fam.base x).layout hx valve)
    obtain ⟨C,hC,solve⟩ := (fam.crossing ly (by omega) le he m w).solves
    have hc : 0 ≤ C * max ‖regrow‖ ‖tf‖ := by positivity
    obtain ⟨D,hd,br⟩ := h hk le (fam.base p) sh.self_of_nhds ly.self_of_nhds m hc
    refine ⟨_,hc,D,hd,?_⟩
    intro T j s
    have lk : k ≤ n := by omega
    have feed : Pipe.Feed k p a b (fun x => d.press m (F x) (T x)) := by
      refine ⟨fun _ hy => j.press fam lk (ly.self_of_nhds.lab.subset hy),?_⟩
      filter_upwards [fam.mouth sh.self_of_nhds,continuousAt_fst.eventually s] with x hx ss
      exact press_zero (ss.2 _ hx)
    obtain ⟨t,f,tu⟩ := solve _ _ feed (Pipe.spray_zero ..)
    have test := (ly.and (s.and tu)).mono
      (fun _ ⟨l,st,sp⟩ => l.test st.1 st.2 sp.1)
    have pa := (ly.and tu).mono
      (fun x ⟨l,sp⟩ => l.paid ((fam.base x).horizon_zero d) (sp.2 rfl))
    refine ⟨fun x => d.construct (F x) w χ (t x) (f x),?_,?_,?_⟩
    · filter_upwards [ly,test,pa] with x l s p
      exact ⟨s.track fam lk hk,Paid.frugal l _ p⟩
    · rintro rfl
      exact fam.construct lk test
    · rintro rfl dd
      exact br dd _ _ _ _ test.self_of_nhds pa.self_of_nhds

/-! ## Across-panel feedback cost -/

structure LightCost (S : Stage) (e : Seed) (r : ℝ) : Prop where
  met x : x ≠ 0 → cnorm 1 e.1 x ≤ r
  launch x v : ‖e.2 x v‖ ≤ r
  lateMet y : y ∈ Icc 0 (late.launch S) → ∀ g, cnorm 2 e.1 (late.point S y g) ≤ r

namespace BaseShot

variable (s : BaseShot n S)
include s

lemma tools (hy : y ∈ d.span S) (g) :
    FrameAt 0 (fun y g => (d.frame S y g, paint S.g (d.point S y g))) y g := by
  have ht : ContDiffAt ℝ 0 (fun z => ((0:ℝ),z.1)) (y,g.1) := contDiffAt_const.prodMk contDiffAt_fst
  have hg := cda (x := (y,g.1)) (cd_snap (k := 0) g) contDiffAt_snd rfl
  have hp := s.const.point hy (contDiffAt_const (c := 0)) ht hg (by simp)
  have hf := s.const.frame hy (contDiffAt_const (c := 0)) ht hg
    (by rw [zero_add]; exact Stage.one_le _)
  have hx := d.nonzero S (0,y) (snap g.1)
  exact hf.prodMk (cd_paint (g := fun _ => S.g)
    (cda ((s.isCd.contDiffAt hx).of_le (by simp)) hp rfl) hp hx (s.det hx))

lemma feedback_cost [Gas.BoundsAPI] (le : 8 ≤ n) :
    ∃ D ≥ 0, ∀ (e : Seed), (Gas.srcG 1 8).mem e → ∀ r ≥ 0, LightCost S e r →
      ∀ y ∈ Icc 0 (late.launch S), ∀ g,
        ‖fieldE S (painted S (stressLin S.seed e)) y g‖ ≤ D*r := by
  obtain ⟨Gr,hgr,gr⟩ := s.grav_bound
  have ha : Gas.Anchor n S.seed.1 :=
    .of_echo Nat.one_pos (s.valid.css_g.loops 1).echo s.gentle
  obtain ⟨R,rh⟩ := ha.bounds le (.inl rfl) (src_lower s.src le)
  have hr := rh.pos
  have sub : Icc 0 (late.launch S) ⊆ late.span S :=
    Icc_subset_Ioo s.e_floor (s.launch_mem late).2
  obtain ⟨B,hb⟩ := FrameAt.bound isCompact_Icc (fun _ hy => s.tools (sub hy))
  have b := (norm_nonneg _).trans (hb 0 ⟨le_rfl,(s.launch_order late).le⟩ 1)
  refine ⟨(4:ℕ)^2 * (B * (Gr+R)) * B^2, by positivity, ?_⟩
  intro e he r hp l y hy g
  have h := rh.d_weak he (r := r)
  have d : Gas.phaseGauge 1 0 e.2 r :=
    ⟨(Gas.srcG_mem.mp (src_lower he (Nat.zero_le _))).2.choose_spec.isPhase,hp,
      fun _ => by rw [Gas.pnorm,jnorm_zero]; exact l.launch ..⟩
  have hx := late.nonzero S (0,y) g
  have u := (h ⟨(src_cd he).of_le (by decide),hp,fun h => l.met _ h⟩ d).2.bound hx
  rw [cnorm_zero] at u
  have v : ‖stressLin S.seed e (late.point S y g)‖ ≤ (Gr+R)*r := by
    rw [stressLin,Pi.sub_apply,add_mul]
    exact (norm_sub_le ..).trans (add_le_add ((gr _ ((src_cd he).of_le (by decide)) _ hx).trans
      (mul_le_mul_of_nonneg_left (l.lateMet y hy g) hgr)) u)
  have ht := hb y hy g
  rw [Prod.norm_def,max_le_iff] at ht
  have vp := (paint S.g (late.point S y g)).le_of_opNorm_le_of_le ht.2 v
  refine (norm_pull_le ..).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left vp (sq_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) ht.1 2)
    (sq_nonneg _) (by positivity)).trans ?_)
  apply le_of_eq
  ring

end BaseShot

/-- Uniform lifting cost for metric jets. -/
lemma BaseShot.grid_cost (s : BaseShot n S) (l : Lab d S I χ) (le : k ≤ n)
    (m : ℕ) :
    ∃ D ≥ 0, ∀ (t : Meter m),
      (∀ y, y ∉ I → grid χ t y = 0) →
      (∀ y ∈ I, ContDiffAt ℝ k (Cell.value t) y) →
      ∀ x, x ≠ 0 → ∀ r ≥ 0,
      (∀ y ∈ I, elevation S x = d.depth S y → jnorm k (Cell.value t) y ≤ r) → ∀ i,
      cnorm k (d.build S 0 (grid χ t) i) x ≤ D*r := by
  have c := l.cd.of_le (Stage.nat_le_top k)
  obtain ⟨C,hC⟩ := l.compact.exists_bound_of_continuousOn
    (fun _ _ => c.contDiffAt.continuousAt_jnorm.continuousWithinAt)
  choose B hB h using s.build_estimate (le.trans (Nat.le_succ _)) l.compact l.subset m
  obtain ⟨D,hD⟩ := (Set.finite_range B).bddAbove
  have hd := (hB 0).trans (hD (mem_range_self 0))
  have nn : 0 ≤ D * (2^k * |C|) := by positivity
  refine ⟨_,nn,?_⟩
  intro t hz ct x hx r hr hb i
  by_cases ho : x ∉ d.image S I
  · rw [s.cnorm_off l.compact l.subset (fun y _ => hz y) hx ho i]
    exact mul_nonneg nn hr
  rw [mul_assoc]
  have hi := not_not.mp ho
  obtain ⟨y,hy,r',g,e⟩ := hi
  have el : elevation S x = d.depth S y := by
    rw [← e]; cases d
    · exact s.elevI ..
    · exact s.elevE ..
  have addr : d.addr S x = y := by rw [← e, s.addr]
  have u := c.contDiffAt.smul (ct y hy)
  refine (h i (grid χ t) x ⟨y,hy,r',g,e⟩ (by rw [addr]; exact u)).trans ?_
  rw [addr]
  refine mul_le_mul (hD (mem_range_self i))
    ((jnorm_smul c.contDiffAt (ct y hy)).trans ?_) (jnorm_nonneg ..) hd
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hC y hy).trans (le_abs_self _))) (by positivity))
    (hb y hy el) (jnorm_nonneg ..) (by positivity)

private lemma interval_limit {u v d : ℝ} (h : u < v) {F : ℝ → ℝ}
    (hc : ∀ x ∈ Icc u v, ContinuousAt F x)
    (hi : ∀ x ∈ Ioo u v, F x ≤ d) (x : ℝ) (hx : x ∈ Icc u v) :
    F x ≤ d := by
  have hm : x ∈ closure (Ioo u v) := by rwa [closure_Ioo h.ne]
  by_contra! he
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hm _ (hc x hx (lt_mem_nhds he))
  exact (hi z hz').not_gt hz

namespace BaseShot

variable [VaryAPI]

/-- Control of the actual seed on a past slab solve, including the
higher metric jet where the late panel uses it. -/
lemma light (s : BaseShot n S) (hk : 101 ≤ k) (le : 100+k ≤ n)
    (sh : past.shape S a g b) (l : Layout past S a b χ) (m : ℕ) (hc : 0 ≤ C) :
    ∃ K ≥ 0, ∀ T (t : ℝ → Meter m) f p,
      Test past k S 0 (uIcc a b) χ T t f p →
      Paid past S a b C T (t p) (f p) →
      ∀ P ≥ 0, Low past S T (Iic (S.mid + 9)) P →
      ∀ i, LightCost S (past.construct S 0 χ (t p) (f p) i) (K*P) := by
  have am : a < S.mid := by linarith only [s.dry.mid_lo,sh.2.1]
  have mb : S.mid < b := by linarith only [sh.2.2.1, sh.2.2.2.1]
  let I := uIcc a b
  have sub : Icc S.mid b ⊆ I := fun _ hy =>
    ⟨(min_le_left ..).trans (am.le.trans hy.1),hy.2.trans (le_max_right ..)⟩
  have goods y (hy : y ∈ I) : Cell.Good 1 (past.cell S m 0) y := by
    simpa using s.cell (k := 1) (by omega) (l.lab.subset hy) m 0
  obtain ⟨D,d,inter⟩ := Cell.interior_bound isCompact_Icc (fun y hy => goods y (sub hy))
    (fun _ hy => (s.positive (l.lab.subset (sub hy)) (s.dry.mid_lo.trans_le hy.1)).ne') 0
  obtain ⟨B,hB,burst⟩ := LaunchPad.bound s.valid m
  obtain ⟨L,hL,lift1⟩ := s.grid_cost (k := 1) l.lab (by omega) m
  obtain ⟨R,hR,lift2⟩ := s.grid_cost (k := 2) l.lab (by omega) m
  let K := max (L*C) (max (B*C) (R * (D*(C+1))))
  refine ⟨K,(mul_nonneg hL hc).trans (le_max_left ..),?_⟩
  intro T t f p h z P hp lo
  have li : Low past S T I P := fun y hy => lo y (l.lab.pocket _ hy)
  have sm := z b (.inl rfl) P hp li
  have rr y (hy : y ∈ I) := (h.doTest _ (.inr hy)).2
  have dv y hy := (rr y hy).deriv_value (goods y hy) (by omega)
  have cd {j : ℕ} (hle : j ≤ k) y (hy : y ∈ I) :
      ContDiffAt ℝ j (Cell.value (t p)) y :=
    contDiffAt_const.clm_apply ((rr y hy).cd.of_le (by exact_mod_cast hle))
  have j1 y (hy : y ∈ I) := (Cell.jnorm_value (dv y hy)).trans (sm y hy).1
  have j2 : ∀ y ∈ Icc S.mid b, jnorm 2 (Cell.value (t p)) y ≤ D*((C+1)*P) := by
    refine interval_limit mb (fun y hy => (cd (by omega) y (sub hy)).continuousAt_jnorm) ?_
    intro y ym
    have y' := Ioo_subset_Icc_self ym
    have hy := sub y'
    have e := (rr y hy).cd.differentiableAt (by exact_mod_cast (show k ≠ 0 by omega))
    refine (Cell.jnorm_two (mem_of_superset (isOpen_Ioo.mem_nhds ym)
      (fun _ hm => dv _ (sub (Ioo_subset_Icc_self hm)))) e).trans ?_
    have big : C*P ≤ (C+1)*P := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right hp
    exact max_le ((sm y hy).1.trans (big.trans (le_mul_of_one_le_left (by positivity) d)))
      (inter y y' _ _ _ _ (rr y hy) _ (Cell.Small.mono ⟨(sm y hy).1,(sm y hy).2⟩ big)
        (fun _ _ => (li y hy _ _).trans (le_mul_of_one_le_left hp (le_add_of_nonneg_left hc))))
  intro i
  refine ⟨fun x hx => ?_,fun x v => ?_,fun y hy g => ?_⟩
  · refine (lift1 _ h.support (cd (by omega)) x hx _ (mul_nonneg hc hp)
      (fun y hy _ => j1 y hy) i).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hp
  · refine (burst (f p) _ (mul_nonneg hc hp)
      (sm _ (sub ⟨le_rfl,mb.le⟩)).2 0 i x v).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hp
  · have hn : 0 ≤ D := zero_le_one.trans d
    refine (lift2 _ h.support (cd (by omega)) _ (late.nonzero S (0,y) g)
      (D*((C+1)*P)) (by positivity) ?_ i).trans ?_
    · intro x hx e
      rw [panel,s.elevE,depth] at e
      have xl : S.mid ≤ x := by linarith only [launch_flip S,e,hy.2]
      rw [uIcc_of_le (am.trans mb).le] at hx
      exact j2 x ⟨xl,hx.2⟩
    · simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right
          (show R * (D*(C+1)) ≤ K from (le_max_right ..).trans (le_max_right ..)) hp)

end BaseShot

theorem connection [Gas.BoundsAPI] [VaryAPI] : Connection := by
  intro n k hk le S d s a g b χ sh l m C hc
  by_cases e : d = past
  · subst d
    obtain ⟨D,hd,d⟩ := s.feedback_cost (by omega)
    obtain ⟨K,hK,h⟩ := s.light hk le sh l m hc
    refine ⟨D*K,mul_nonneg hd hK,?_⟩
    intro _ T t f p u z P hp lo y hy g i
    have v := Test.seed (F := fun _ => S) u s.const (by omega)
    rw [mul_assoc]
    exact d _ ((v.toModeSeed.of_le (by omega : 8 ≤ k)).src i) _
      (mul_nonneg hK hp) (h T t f p u z P hp lo i) y hy g
  · exact ⟨0,le_rfl,fun e' => False.elim (e e')⟩

/-! ## The mode solver and the tangent solver -/

variable [PlayAPI] [VaryAPI] [Gas.CoreAPI] [Gas.BoundsAPI] [RadialSolver.Theory]

public theorem modeAPI : ModeAPI := connection.solvers.mode

public theorem tangentAPI [SmoothGas] : TangentAPI := connection.solvers.tangent

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Linear.modeAPI SmoothBranching.Sphere.Linear.tangentAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
