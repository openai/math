module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Air
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Solver
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Inner Picard model of a single pulse

Construct the flat profiles for leading-order comparison of pulses.
Start with the quadratic pair (both modes); in the strong case
continue on a continuous amplitude interval using the nonlinear
estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
namespace Pulse
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-- Leading field including normalized nonlinear correction `g`. -/
def blend (f : Fabric) (a : ℝ) (g : Fabric) := f + a • g

/-- Nonlinear source at amplitude `a`, with correction `g`. -/
def load (S : Co) (f : Fabric) (a : ℝ) (g : Fabric) :=
  nonlinear S (blend f a g) a

def flaw (S : Co) (f : Fabric) (a : ℝ) (g : Fabric) :=
  Lin S g + load S f a g

lemma blend_sub (f : Fabric) (a : ℝ) (g v : Fabric) :
    blend f a (g+v) - blend f a g = a • v := by
  rw [blend,blend,smul_add]
  abel

lemma load_zero (S : Co) (f g : Fabric) : load S f 0 g = Quad S f := by
  rw [load,blend,nonlinear_zero,zero_smul,add_zero]

lemma flaw_zero (S : Co) (f g : Fabric) :
    flaw S f 0 g = Lin S g + Quad S f := by
  rw [flaw,load_zero]

section

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}
  {f g : Hy (I → Fabric)} {a : Hy (I → ℝ)} {z : Hy X}

lemma Arrives.blend (ha : Ev (ContinuousWithinAt a K t))
    (hf : Arrives K f t z) (hg : Arrives K g t z) :
    Arrives K (fun s => blend (f s) (a s) (g s)) t z :=
  hf.add ((Arrives.const ha).smul hg)

end

section

/-- Size of the amplitude interval; also convenient contraction
factor for both Picard iterations. -/
def gain [Zoom] : Hy ℝ := b ^ (0.49 : ℝ)

variable [Zoom] [Early]

lemma gain_tick : Ev (0 < gain) ∧ gain ≺[subp] 1 ∧ b ≲[subp] gain := by
  unfold gain; ugrow [b_tick]

lemma gain_pos (n : ℕ) : Ev (0 < gain ^ n) :=
  gain_tick.1.mono fun h => pow_pos h _

omit [Early] in
lemma boxed {a : Hy ℝ} (ha : Ev (a ∈ Phase.box b)) :
    a ≲[subp] gain := by
  have : Ev (|a| ≤ gain) := ha
  ugrow [this]

lemma flat_tiny {a : Hy ℝ} (ha : a ≲[subp] gain) (z : Hy X) :
    a * (1 / R 1 z / 1) ≺[Pulse.flat z] 1 := by
  unfold gain at ha
  ugrow [ha,b_tick,sizes (.of_forall one_pos) z,FlatCost.size z,FlatCost.base z]

lemma wins {x : Hy ℝ} (hx : x ≺[subp] 1) :
    ∃ n : ℕ, x ^ n ≲[subp] b := by
  obtain ⟨t,h,p,e⟩ := b_huge.strict_subpow_iff.mp hx
  obtain ⟨y,eq⟩ := std_zero_iff.mp h
  obtain ⟨n,hnt⟩ := exists_nat_gt (1 / y)
  have v : Ev (b⁻¹ * |x ^ n| ≤ 1) := by
    filter_upwards [b_pos,b_lt,p,e,eq] with _ h l p e q
    rw [abs_one] at e
    rw [← q] at hnt
    rw [abs_pow]
    calc
      _ ≤ b⁻¹ ^ (t * (n:ℝ)) * |x| ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          ((one_lt_inv₀ h).mpr l).le ((div_lt_iff₀' p).mp hnt).le
      _ ≤ 1 := by
        rw [Real.rpow_mul_natCast (by positivity), ← mul_pow]
        exact pow_le_one₀ (by positivity) e.le
  exact ⟨n,by ugrow [b_pos,v]⟩

lemma wins_r [Depth] (hK : Std 0 Depth.K) {x : Hy ℝ} (hx : x ≺[subp] 1) (n : ℕ) :
    ∃ m : ℕ, x^m ≲[subp] r^n :=
  let ⟨k,e⟩ := r_power hK
  let ⟨j,h⟩ := wins hx
  ⟨j*k*n, by
    have d : (x^j)^k ≲[subp] r := by ugrow [e,h.pow k]
    simpa only [pow_mul] using d.pow n⟩

end

variable [Zoom] [Bench]

namespace Melody

variable {p : Hy Plan} {L : ℝ} {a u c : Hy ℝ} {f g : Hy Fabric}

lemma congr (hf : Melody p L c f) (he : Ev (g = f)) : Melody p L c g where
  note z := (hf.note z).congr (he.mono fun e => e ▸ .rfl)
  quarter w := (he.and (hf.quarter w)).mono fun ⟨e,q⟩ => e.symm ▸ q

lemma lin_add {d : Hy ℝ} (hf : Melody p L c f) (hg : Melody p L d g) :
    Ev (Lin 1 (f+g) = Lin 1 f + Lin 1 g) :=
  ((hf.note.cd 2).and (hg.note.cd 2)).mono fun h => funext fun _ =>
    Pulse.lin_add (sound_one _) h.1.contDiffAt h.2.contDiffAt

lemma stream {I : Type} [TopologicalSpace I] (hf : Melody p L c f) (K : Hy (Set I)) :
    Streams K (fun _ => f) :=
  fun _ _ _ _ => .fixed fun n => (hf.note.cd n).mono fun h => h.contDiffAt

variable [Early]

lemma blend (hf : Melody p L 1 f) (ha : a ≲[subp] gain) (hg : Melody p L 1 g) :
    Melody p L 1 (blend f a g) :=
  hf.add ((hg.smul a).mono (by ugrow [ha,gain_tick]))

lemma eligible (hf : Melody p L 1 f) (ha : a ≲[subp] gain) (z : Hy X) :
    Moment.Eligible (Pulse.flat z) 1 1 1 z (Quiet 1 z p L) (weak = false) (1 / R 1 z) a f where
  signal := hf.signal z
  medium := medium_one _ (.of_forall one_pos) _
  level := by ugrow [sizes (.of_forall one_pos) z]
  tiny := flat_tiny ha z

lemma plays (hf : Melody p L 1 f) (ha : a ≲[subp] gain) (z : Hy X) :
    Ev (PlaysHere (a • f z)) :=
  (hf.signal z).plays (flat_tiny ha z)

variable [Gravity.UltraAPI] [CovarianceAPI]

lemma emit (hf : Melody p L 1 f) (ha : a ≲[subp] gain) :
    Lyrics p L 1 (nonlinear 1 f a) where
  drive z := (hf.eligible ha z).drive (by ugrow [sizes (.of_forall one_pos) z])
  quarter w := by
    filter_upwards [hf.quarter w,hf.note.cd 2,(ev_forall.mpr (hf.plays ha) :
      Ev (∀ z, PlaysHere (a • f z)))] with _ q d h
    exact q.nonlinear d h

lemma diff (hf : Melody p L 1 f) (ha : a ≲[subp] gain)
    (hg : Melody p L 1 g) (hu : u ≲[subp] gain)
    (df : Melody p L c (f-g)) (da : a-u ≲[subp] c) :
    Lyrics p L c (nonlinear 1 f a - nonlinear 1 g u) where
  drive z := by
    have s := sizes (.of_forall one_pos) z
    exact ((hf.eligible ha z).diff (hg.eligible hu z) (C := c) (by ugrow [s])
      ((df.signal z).mono (by ugrow [])) (by ugrow [s,da,FlatCost.base z])).mono (by ugrow [])
  quarter w :=
    (((hf.emit ha).quarter w).and ((hg.emit hu).quarter w)).mono fun h => h.1.sub h.2

end Melody

structure Companion (p : Hy Profile) (P : Hy Plan) (L : ℝ) (g : Hy Fabric) : Prop where
  melody : Melody P L 1 g
  eq : Ev (Lin 1 g + Quad 1 (Profile.wave p) = 0)
  base : Phase.Base p g

section
variable [Early] [Gravity.UltraAPI] [CovarianceAPI]
variable [Depth] [Slow] [Brief] [SolverTheory] [Calibrated]
variable [Gravity.API] [Profile.WaveTheory] [FourierTheory] [GeometryAPI] [CurvatureAPI]

lemma companion {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
    {K : Hy (Set I)} (hK : Ev (IsCompact K)) {P : Hy (I → Plan)} (hp : Steady K P)
    {p : Hy (I → Profile)} (he : ∀ t : Hy I, Ev (t ∈ K) → Entry (p t) (P t))
    (hf : Streams K (fun t => Profile.wave (p t))) {L : ℝ} (hl : Fades 0 L) :
    ∃ g : Hy (I → Fabric), Streams K g ∧
      ∀ t : Hy I, Ev (t ∈ K) → Companion (p t) (P t) L (g t) := by
  let f : Hy (I → Fabric) := fun t => Profile.wave (p t)
  let n : Hy (I → Fabric) := fun t => nonlinear 1 (f t) 0
  have m (t : Hy I) (ht : Ev (t ∈ K)) : Melody (P t) 0 1 (f t) :=
    (he t ht).melody
  have ha : 0 ≲[subp] gain := by ugrow []
  have streams : Streams K n := by
    intro t ht z hz
    exact Arrives.nonlinearize (.constant 1) (hf ht hz)
      (a := fun _ => 0) (.of_forall fun [_] => continuousWithinAt_const)
      (.of_forall (sound_one _)) ((m t ht).plays ha z)
  obtain ⟨g,k,h⟩ := melody_solve hK hp hl (.of_forall one_pos) streams
    (fun t ht => (m t ht).emit ha) (fun w t ht => by
      refine ⟨p t,(he t ht).band,(he t ht).support.mono ?_⟩
      simp [Plan.origin,w,n,f,nonlinear_zero])
  refine ⟨fun t => -(g t),?_,?_⟩
  · exact fun _ ht _ hz => (k ht hz).neg
  · intro t ht
    obtain ⟨mel,eq⟩ := h t ht
    have e : Ev (Lin 1 (-(g t)) + Quad 1 (f t) = 0) :=
      eq.mono fun h => by simp only [Lin.neg,h,n,nonlinear_zero,neg_add_cancel]
    exact ⟨mel.neg,e,
      phase_base (he t ht).band (m t ht).note mel.neg.note (he t ht).band.lin e⟩

lemma Entry.second {p : Hy Profile} {P : Hy Plan} (he : Entry p P)
    {L : ℝ} (hl : Fades 0 L) :
    ∃ g : Hy Fabric, Companion p P L g := by
  let J : Hy (Set Unit) := univ
  obtain ⟨g,-,h⟩ := companion (K := J) (.of_forall fun [_] => isCompact_univ)
    (P := fun _ => P) (.of_forall fun _ _ => .of_forall fun _ => rfl)
    (p := fun _ => p) (fun _ _ => he) (he.melody.stream J) hl
  exact ⟨_,h () (.of_forall trivial)⟩

end

/-- Inner model ready for patch matching. -/
structure Inner [Depth] (p : Hy Profile) (P : Hy Plan) (L : ℝ) (a : Hy ℝ)
    (v : Hy Fabric) : Prop where
  melody : Melody P L 1 v
  residual : Lyrics P L (r^2) (flaw 1 (Profile.wave p) a v)

lemma Companion.inner [Depth] {p : Hy Profile} {P : Hy Plan} {L : ℝ} {v : Hy Fabric}
    (h : Companion p P L v) :
    Inner p P L 0 v :=
  ⟨h.melody,Lyrics.zero.congr (by simpa only [flaw_zero] using h.eq)⟩

namespace Cubic

/-!
### Cubic iteration

Here `f` will be the free wave, `g` its quadratic companion,
the state `u` our cubic term. At amplitude `a`, write
`v := g + a u`, `Δ := N(f + a v,a) − N(f,0)`. Compute the
residual for `u` using a continuous approximate division by `a`,
`q a`, throughout the amplitude range.
-/

def delta (f g : Fabric) (a : ℝ) (u : Fabric) : Fabric :=
  load 1 f a (blend g a u) - nonlinear 1 f 0

variable [Depth]

def q : Hy (ℝ → ℝ) := fun a => a / (a^2 + (r^2)^2)

def error : Hy (Fabric → Fabric → ℝ → Fabric → Fabric) :=
  fun f g a u => Lin 1 u + q a • delta f g a u

structure Step (P : Hy Plan) (L : ℝ) (f g : Hy Fabric) (n : ℕ) (a : Hy ℝ)
    (u : Hy Fabric) : Prop where
  melody : Melody P L 1 u
  err : Lyrics P L (gain^n) (error f g a u)

variable [Early]

omit [Bench] in
lemma q_cont : Ev (Continuous q) := by
  filter_upwards [r_pos] with _ h
  exact continuous_id.div ((continuous_id.pow _).add continuous_const)
    (fun a => by dsimp; positivity)

omit [Bench] in
lemma q_tick (a : Hy ℝ) :
    q a * a ≲[subp] 1 ∧ (1 - a * q a) * a ≲[subp] r^2 := by
  unfold q
  have e : Ev (1 - a * (a / (a^2 + (r^2)^2)) = (r^2)^2 / (a^2 + (r^2)^2)) :=
    r_pos.mono fun p => by field_simp; ring
  ugrow [e,r_pos]

section

variable [Gravity.UltraAPI] [CovarianceAPI]
  {P : Hy Plan} {L : ℝ} {f g : Hy Fabric} {a : Hy ℝ}
  (hf : Melody P L 1 f) (hg : Melody P L 1 g) (ha : a ≲[subp] gain)
include hf hg ha

omit [Depth] in
lemma size {u : Hy Fabric} (hu : Melody P L 1 u) :
    Lyrics P L a (delta f g a u) := by
  have hv := hg.blend ha hu
  refine (hf.blend ha hv).diff ha hf (by ugrow []) ?_ (by ugrow [])
  simp only [blend,add_sub_cancel_left]
  exact (hv.smul a).mono (by ugrow [])

lemma start : Step P L f g 0 a 0 where
  melody := .zero
  err := by
    simp only [error,lin_zero,zero_add]
    exact ((size hf hg ha Melody.zero).smul (q a)).mono (by ugrow [q_tick a])

lemma advance {n : ℕ} {u z : Hy Fabric}
    (hu : Melody P L 1 u) (hz : Melody P L (gain^n) z)
    (he : Ev (Lin 1 z = error f g a u)) :
    Step P L f g (n+1) a (u + -z) := by
  have h₁ : Melody P L 1 (u + -z) :=
    hu.add (hz.neg.mono (budget_pow (by ugrow [gain_tick]) n))
  have d : Lyrics P L (a*(a*gain^n)) (delta f g a (u + -z) - delta f g a u) := by
    simp only [delta, sub_sub_sub_cancel_right]
    refine (hf.blend ha (hg.blend ha h₁)).diff ha
      (hf.blend ha (hg.blend ha hu)) ha ?_ (by simp only [sub_self]; ugrow [])
    simp only [blend, add_sub_add_left_eq_sub, ← smul_sub, add_sub_cancel_left]
    exact (hz.neg.smul a).smul a
  refine ⟨h₁, ((d.smul (q a)).mono (by simp only [pow_succ]; ugrow [q_tick a, ha])).congr ?_⟩
  filter_upwards [hu.lin_add hz.neg,he] with _ hadd he
  rw [error,hadd, Lin.neg, he,error,smul_sub]
  abel

lemma residual {n : ℕ} {u : Hy Fabric} (h : Step P L f g n a u)
    (hn : gain^n ≲[subp] r^2) (he : Ev (Lin 1 g + Quad 1 f = 0)) :
    Lyrics P L (r^2) (flaw 1 f a (blend g a u)) := by
  have t : Lyrics P L (r^2)
      (a • error f g a u + (1 - a*q a) • delta f g a u) :=
    ((h.err.smul a).mono (by ugrow [ha,gain_tick,hn])).add
      (((size hf hg ha h.melody).smul _).mono (q_tick a).2)
  refine t.congr ?_
  filter_upwards [he,hg.lin_add (h.melody.smul a)] with _ he hl
  rw [flaw,error,smul_add,smul_smul,sub_smul,one_smul]
  rw [delta,nonlinear_zero,blend,hl,lin_smul,eq_neg_of_add_eq_zero_left he]
  abel

end

section

local notation "J" => Phase.box b

variable [Calibrated]
    {P : Hy Plan} {L M : ℝ} {f g : Hy Fabric} (hf : Melody P L 1 f) (hg : Melody P L 1 g)
include hf hg

lemma continuous {u : Hy (ℝ → Fabric)} (k : Streams J u)
    (hu : ∀ a : Hy ℝ, Ev (a ∈ J) → Melody P L 1 (u a)) :
    Streams J (fun a => error f g a (u a)) := by
  intro a ha z hz
  have o : Arrives J (fun _ => (1:Co)) a z := .constant 1
  have i : Ev (ContinuousWithinAt id J a) := .of_forall fun [_] => continuousWithinAt_id
  have s := k ha hz
  have t := hf.stream J ha hz
  have c := Arrives.blend i t (Arrives.blend i (hg.stream J ha hz) s)
  have h := boxed ha
  have p := (hf.blend h (hg.blend h (hu a ha))).plays h z
  have n : Ev (ContinuousWithinAt (fun _ => (0:ℝ)) J a) :=
    .of_forall fun [_] => continuousWithinAt_const
  have one : Ev (Sound 1 z) := .of_forall (sound_one _)
  have d := (o.nonlinearize c i one p).sub
    (o.nonlinearize t n one (hf.plays (by ugrow []) z))
  have cq : Ev (ContinuousWithinAt q J a) := q_cont.mono fun h => h.continuousWithinAt
  exact (o.linearize s ha (.of_forall (by simp))).add ((Arrives.const cq).smul d)

variable [Slow] [Brief] [SolverTheory] [Gravity.UltraAPI] [CovarianceAPI]

lemma solution (hw : weak = false) (hl : Fades L M) (n : ℕ) :
    ∃ u : Hy (ℝ → Fabric), Streams J u ∧
      ∀ a : Hy ℝ, Ev (a ∈ J) → Step P M f g n a (u a) := by
  induction n generalizing M with
  | zero =>
    exact ⟨0, fun _ _ _ _ => .zero,
      fun _ ha => start (hf.fade hl.lt.le) (hg.fade hl.lt.le) (boxed ha)⟩
  | succ n ih =>
    obtain ⟨x,l,d⟩ := hl.split
    obtain ⟨u,k,s⟩ := ih l
    have c := continuous (hf.fade l.lt.le) (hg.fade l.lt.le) k fun a ha => (s a ha).melody
    have j : Ev (IsCompact J) := by
      refine .of_forall fun [_] => ?_
      rw [show J = Icc (-gain) gain from Set.ext fun a => (abs_le : |a| ≤ gain ↔ _)]
      exact isCompact_Icc
    have p : Steady J (fun _ => P) := .of_forall fun _ _ => .of_forall fun _ => rfl
    obtain ⟨v,t,e⟩ := melody_solve j p d (gain_pos n) c
      (fun a ha => (s a ha).err) (by simp [hw])
    exact ⟨fun a => u a + -(v a), fun _ ha _ hz => (k ha hz).add (t ha hz).neg,
      fun a ha => advance (hf.fade hl.lt.le) (hg.fade hl.lt.le) (boxed ha)
        ((s a ha).melody.fade d.lt.le) (e a ha).1 (e a ha).2⟩

end

end Cubic

/-- Strong field at an amplitude as a function of the linear field
and normalized nonlinear correction. -/
def total (f : Fabric) (a : ℝ) (v : Fabric) :=
  a • blend f a v

variable [Depth]

structure Repertoire (p : Hy Profile) (P : Hy Plan) (L : ℝ) (v : Hy (ℝ → Fabric)) : Prop where
  stream : Streams (Phase.box b) v
  inner {a : Hy ℝ} : Ev (a ∈ Phase.box b) → Inner p P L a (v a)
  input : Phase.Input p (fun a => total (Profile.wave p) a (v a))

section
variable [Early] [Gravity.UltraAPI] [CovarianceAPI]
variable [Slow] [Brief] [SolverTheory] [Calibrated]
variable [Gravity.API] [Profile.WaveTheory] [FourierTheory] [GeometryAPI] [CurvatureAPI]

lemma Entry.repertoire (hK : Std 0 Depth.K) (hw : weak = false)
    {p : Hy Profile} {P : Hy Plan} (he : Entry p P)
    {M : ℝ} (hl : Fades 0 M) :
    ∃ v : Hy (ℝ → Fabric), Repertoire p P M v := by
  obtain ⟨x,l,d⟩ := hl.split
  obtain ⟨g,h⟩ := he.second l
  obtain ⟨n,hn⟩ := wins_r hK gain_tick.2.1 2
  obtain ⟨u,k,s⟩ := Cubic.solution (he.melody.fade l.lt.le) h.melody hw d n
  have m := h.melody.fade d.lt.le
  refine ⟨fun a => blend g a (u a),?_,?_,?_⟩
  · intro a ha z hz
    exact .blend (a := id) (.of_forall fun [_] => continuousWithinAt_id)
      (m.stream _ ha hz) (k ha hz)
  · intro a ha
    exact ⟨m.blend (boxed ha) (s a ha).melody,
      Cubic.residual (he.melody.fade hl.lt.le) m (boxed ha) (s a ha) hn h.eq⟩
  · refine ⟨g,u,h.base,?_,fun a ha => (s a ha).melody.note.radiating,?_⟩
    · refine .of_forall fun a _ => ?_
      dsimp only
      rw [total,blend,blend,Phase.quad,smul_add,smul_smul,smul_add,smul_smul,pow_succ a 2,sq]
      abel
    · intro j
      simpa only [mem_univ,true_implies] using k.ev j

end

/-!
## Choosing on the lot

Weak mode: companions for the family indexed by seats.

Strong mode: use a repertoire per quiet option, each common across
the lot and evaluated at the actual seat amplitudes.
-/

section

omit [Bench] [Depth] in
lemma phase_transfer {p p' : Hy Profile} {k k' : Hy (ℝ → Fabric)}
    (h : Phase.Input p k) (ep : Ev (p' = p)) (ek : Ev (k' = k)) :
    Phase.Input p' k' := by
  obtain ⟨g,u,b,e,h⟩ := h
  refine ⟨g,u,⟨?_,?_,⟨?_,?_⟩,b.second⟩,?_,h⟩
  · filter_upwards [ep,b.good] with _ e h; rwa [e]
  · filter_upwards [ep,b.vacuum] with _ e h; rwa [e]
  · exact fun z => (b.first.size z).congr (ep.mono fun e => by dsimp only; rw [e])
  · intro n hn z
    exact (b.first.null hn z).congr (ep.mono fun e => by dsimp only; rw [e])
  · filter_upwards [ep,ek,e] with _ ep ek e; rwa [ek,ep]

lemma Inner.transfer {p p' : Hy Profile} {P P' : Hy Plan} {L : ℝ}
    {a a' : Hy ℝ} {v v' : Hy Fabric}
    (h : Inner p P L a v)
    (ep : Ev (p' = p)) (eP : Ev (P' = P)) (ea : Ev (a' = a)) (ev : Ev (v' = v)) :
    Inner p' P' L a' v' := by
  have q (z : Hy X) (h : Quiet 1 z P' L) : Quiet 1 z P L := by
    unfold Quiet
    filter_upwards [eP,h] with _ e h; rwa [← e]
  refine ⟨Melody.congr ⟨fun z => (h.melody.note z).attenuate (q z) id,
    h.melody.quarter⟩ ev, ?_⟩
  refine Lyrics.congr ⟨fun z => (h.residual.drive z).attenuate (q z) id,
    h.residual.quarter⟩ ?_
  filter_upwards [ep,ea,ev] with _ e f g; rw [e,f,g]

end

/-- Nonlinear solve amplitude; zero in weak mode as we
only construct the quadratic fields. -/
def volume : Hy (Lot → Seat → ℝ) :=
  fun A t => if weak then 0 else amp (useKit A t) t.2

structure Stock (A : Hy Lot) (L : ℝ) (k : Hy Keys) (v : Hy (Seat → Fabric)) : Prop where
  stream : Streams (seats A) v
  inner {t : Hy Seat} : Ev (t ∈ seats A) →
    Inner (music A t) (seatPlan A t) L (volume A t) (v t)
  score {t : Hy Seat} : Ev (t ∈ seats A) → Score (useKit A t) t.2 k (v t)
  key : weak = false → ∀ {t : Hy Seat}, Ev (t ∈ seats A) →
    Ev (k (seatPlan A t).side (volume A t) =
      total (Profile.wave (music A t)) (volume A t) (v t))

end Pulse
end

open SmoothBranching SmoothBranching.Rig

open Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Filter
open scoped Topology

namespace Sweep

variable [Zoom] [Depth] [Bench] {A : Hy Lot} (ha : Sweep A)
include ha

section
variable {t : Hy Seat} (ht : Ev (t ∈ seats A))
include ht

lemma steady_profile (hw : weak = false) :
    Ev (Placement.StrongProfile (music A t) ∧ (seatPlan A t).beam = Beam.strong) := by
  obtain ⟨p,-,e⟩ := ha.strong hw
  filter_upwards [ht,ha.seat_label ht,e] with _ h i g
  have u := g.2 _ h.1
  exact ⟨show Placement.StrongProfile ((A.d t.1).profile t.2) by rw [u.profile _ i]; exact g.1,
    u.beam _ i⟩

lemma fixed_profile (hw : weak = false)
    {s : Hy Seat} (hs : Ev (s ∈ seats A)) :
    Ev (music A t = music A s) := by
  obtain ⟨p,-,e⟩ := ha.strong hw
  filter_upwards [ht,hs,ha.seat_label ht,ha.seat_label hs,e] with _ h h' i i' g
  exact ((g.2 _ h.1).profile _ i).trans ((g.2 _ h'.1).profile _ i').symm

lemma origin :
    Ev ((seatPlan A t).origin weak = (seatPlan A t).beam) := by
  cases hw : weak
  · exact (ha.steady_profile ht hw).mono fun h => h.2.symm
  · exact .of_forall rfl

lemma volume_cont :
    Ev (ContinuousWithinAt (volume A) (seats A) t) := by
  unfold volume
  cases weak
  · exact ha.seat_amp ht
  · exact .of_forall fun [_] => continuousWithinAt_const

variable [Early]

lemma entry : Entry (music A t) (seatPlan A t) where
  band := (ha.seat_spectrum ht).pulse_band
  support := by
    filter_upwards [ha.origin ht,ha.seat_support ht] with _ e g
    rw [e]; exact g
  quarter hw := (ha.steady_profile ht hw).mono fun h => h.1.quarter

lemma option_entry (hw : weak = false) (h : Hy Half) :
    Entry (music A t) ⟨h, Beam.strong⟩ where
  band := (ha.entry ht).band
  support := by
    rw [hw]
    exact (ha.steady_profile ht hw).mono fun h => h.1.support
  quarter := (ha.entry ht).quarter

variable [Slow]

lemma volume_size : volume A t ≲[subp] √b := by
  cases hw : weak
  · simp [volume,hw]
    ugrow [(ha.seat_spot ht).amp_bound (ha.seat_label ht),mac_subp]
  · simp [volume,hw]
    ugrow []

lemma volume_box : Ev (volume A t ∈ Phase.box b) := by
  change Ev (|volume A t| ≤ b ^ (0.49:ℝ))
  ugrow [ha.volume_size ht,b_tick]

lemma volume_tendsto :
    Ev (Tendsto (volume A) (𝓝[seats A] t) (𝓝[Phase.box b] (volume A t))) := by
  have e : Ev (∀ s ∈ seats A, volume A s ∈ Phase.box b) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hs => ha.volume_box hs
  filter_upwards [e,ha.volume_cont ht] with _ e g using g.tendsto_nhdsWithin e

end

open SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

omit ha [Zoom] [Depth] [Bench] in
private lemma side_std (h : Hy Half) : ∃ x : Half, Ev (h = x) := by
  have e : Ev (h = .past ∨ h = .future) := .of_forall (fun [_] => by cases h <;> simp)
  rcases ev_or.mp e with g|g <;> exact ⟨_,g⟩

variable [Early] [Slow] {L : ℝ}

lemma select_stock (hw : weak = false) {s : Hy Seat} (hs : Ev (s ∈ seats A))
    (u : Hy Keys)
    (rep : ∀ h : Half, Repertoire (music A s) ⟨h, Beam.strong⟩ L (u h)) :
    ∃ k v, Stock A L k v := by
  let k : Hy Keys := fun h a => total (Profile.wave (music A s)) a (u h a)
  let v : Hy (Seat → Fabric) := fun t => u (seatPlan A t).side (volume A t)
  refine ⟨k,v,?_,?_,?_,?_⟩
  · intro t ht z hz
    obtain ⟨h,e⟩ := side_std (seatPlan A t).side
    have c := (rep h).stream (ha.volume_box ht) hz
    refine (c.reindex (ha.volume_tendsto ht)).congr ht ?_
    filter_upwards [e,ht,seatPlan_steady ha] with _ e ht he
    filter_upwards [tendsto_fst.eventually (he _ ht)] with _ j
    simp only [v,j,e]
  · intro t ht
    obtain ⟨h,e⟩ := side_std (seatPlan A t).side
    refine ((rep h).inner (ha.volume_box ht)).transfer
      (ha.fixed_profile ht hw hs) ?_ (.of_forall rfl) ?_
    · filter_upwards [e,ha.steady_profile ht hw] with _ e g; rw [← e,← g.2]
    · filter_upwards [e] with _ e; simp only [v,e]
  · intro t ht
    refine ⟨by simp [hw],fun _ h' => ?_⟩
    obtain ⟨h,e⟩ := side_std h'
    refine phase_transfer (rep h).input (ha.fixed_profile ht hw hs) ?_
    filter_upwards [e] with _ e; rw [e]
  · intro _ t ht
    filter_upwards [ha.fixed_profile ht hw hs] with _ e; rw [e]

variable [Gravity.UltraAPI] [CovarianceAPI]
variable [Brief] [SolverTheory] [Calibrated]
variable [Gravity.API] [Profile.WaveTheory] [FourierTheory] [GeometryAPI] [CurvatureAPI]

lemma stock (hK : Std 0 Depth.K) (hl : Fades 0 L) :
    ∃ k v, Stock A L k v := by
  cases hw : weak with
  | true =>
    obtain ⟨g,k,h⟩ := companion ha.compact_seats (seatPlan_steady ha)
      (fun _ ht => ha.entry ht) ha.music_wave hl
    refine ⟨0,g,k,?_,?_,by simp [hw]⟩
    · intro t ht
      simpa only [volume,hw,ite_true] using (h _ ht).inner
    · intro t ht
      exact ⟨fun _ => (h _ ht).base,by simp [hw]⟩
  | false =>
    by_cases h : ∃ s : Hy Seat, Ev (s ∈ seats A)
    · obtain ⟨s,hs⟩ := h
      obtain ⟨x,i⟩ := (ha.option_entry hs hw .past).repertoire hK hw hl
      obtain ⟨y,j⟩ := (ha.option_entry hs hw .future).repertoire hK hw hl
      refine ha.select_stock hw hs (fun | .past => x | .future => y) ?_
      rintro (_|_)
      · exact i
      · exact j
    · exact ⟨0,0,fun _ _ _ _ => .zero,fun {_} ht => (h ⟨_,ht⟩).elim,
        fun {_} ht => (h ⟨_,ht⟩).elim,fun _ {_} ht => (h ⟨_,ht⟩).elim⟩

end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
