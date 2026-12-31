module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Keys
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# The interior row (including pin tickets)

We solve the interior correction problem deterministically by sewing
samples of the trace defect in the formal logarithm (`Vigil.last`).
This suffices for ordinary advancement and initial launch; we then
deepen the construction for pinned variations and for
passive amendments.

We can do the last stage of a row even without prescribing the low-order
exterior amplitude. This gives one step also for the first row and for the
auxiliary pin runs of length three. Actual advancement involves checking
those exterior prescriptions and the low signals on the resulting run,
done later.

The `silent` flag is only used in the passive construction (where
the wave part of the field is identically zero). It says that only
a phase correction should be made.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond
variable {p : Pier} {d e : ℝ} {k : Kind} {n : ℕ} {f : Hy MeanFn} {bg H : Hy Story}

namespace Pier

/-- At the beginning of the last stage of a row. -/
structure Vigil (p : Pier) (d : ℝ) (k : Kind) (n : ℕ) (f : Hy MeanFn) (bg H : Hy Story) : Prop
    extends Trial p d k f bg H where
  pos : 0 < n
  outer : Ev (At d .ext (n+1) (p.c.active k f bg H))
  order : Ev (Order d n (p.c.active k f bg H))
  already : k ≠ .nonlinear → Ev (At d .int (n+1) (p.c.residual bg))

lemma Vigil.mono (v : p.Vigil d k n f bg H) (he : e ≤ d) : p.Vigil e k n f bg H :=
  ⟨v.toTrial.mono he,v.pos,v.outer.mono fun i ↦ i.mono he,v.order.mono fun i ↦ i.mono he,
    fun hk ↦ (v.already hk).mono fun i ↦ i.mono he⟩

variable {S : Hy (ℝ → Res)}

lemma Vigil.comb [Reduced.ReducedAPI] [BandTheory] [LeakagePlus] (g : p.Hall d)
    (v : p.Vigil d k n f bg H) (im : Ev (Image d .int n (p.c.active k f bg H) S))
    {ℓ : ℝ} (a : p.InnerSource d n (S ℓ)) :
    p.Comb d n (S ℓ) where
  toInnerSource := a
  ash t ht b := by
    obtain ⟨_,r⟩ := v.toTrial.valid.glass g (v.order.mono fun i ↦ i .ext)
    filter_upwards [r.inner_silent _ ht b,im,ht] with _ h w ht x θ
    have u : slab d (tx t x) := by simpa [slab]
    exact congrFun ((w.wave _ θ u).unique (Trace.trace_zero_iff.mpr (h x θ))) ℓ
  eligible := by
    by_cases hk : k = .nonlinear
    · subst k
      exact eligible (j := false) (f := 0) g v.fit Fit.zero
        (.of_forall Oil.zero) im (.of_forall (by simp)) a
    · simp only [active,ite_eq_right hk] at im
      exact eligible (j := true) g (v.backdrop hk) (v.fit.weaken (Nat.zero_le _))
        (v.force hk).oil im ((v.already hk).mono fun h _ ↦ h) a

end Pier

def Hollow (d : ℝ) (S : Res) := ∀ z θ, slab d z → S.2 (z,θ) = 0

def Bare (d : ℝ) (n : ℕ) (r : ℝ → Res) :=
  ∀ (z : V 4) (θ : ℝ), slab d z →
    Weak n (fun b ↦ Face.int.sample z θ b (r b))

def Recluse (H : Story) :=
  ∀ b, (H b).1 = 0 ∧ (H b).2.2 = 0

lemma Bare.hollow {r S} (h : Bare d (n+1) r) (a : Image d .int n r S) (ℓ : ℝ) :
    Hollow d (S ℓ) :=
  fun _ _ hz ↦ congrFun ((a.wave _ _ hz).unique (Trace.trace_zero_iff.mpr (h _ _ hz))) ℓ

namespace Cove

def flute (c : Cove) (e : ℝ) (n : ℕ) (S : Res) : State :=
  (0,c.tangentPhase e n S 0,0)

lemma flute_recluse (c : Cove) (K : ℝ) (S : Res) :
    Recluse (c.plant K n (c.flute e n S) 0) := by
  intro b
  constructor
  · funext z
    simp [plant,seedling,sink,sinkMean,Reef.hum,bury,flute,Reef.pulse,song]
  · have h : c.beam 0 = 0 := map_zero _
    funext z
    simp [plant,seedling,h,sink,sinkMean,Reef.hum,sinkWave,bury,flute,Reef.pulse,song,
      haloWave,sliceWave,rind]

lemma flute_mends (c : Cove) {S : Res} (h : Hollow e S)
    (a : ∀ i, c.Tilted e S 0 i ((c.flute e n S).2.1 i)) :
    c.Mends e S (c.flute e n S) := by
  refine ⟨fun i z hz ↦ (a i).1 z hz,?_,?_⟩
  · intro z θ hz
    simp only [normal,h z θ hz,flute]
    rw [show innerField _ (z 0) = fun _ ↦ 0 from funext fun _ ↦ add_zero _]
    simp [surface_diag,show ∀ i, pd i (fun _ : V 4 ↦ (0 : Ten ℝ)) = fun _ ↦ 0 from
      fun _ ↦ funext fun _ ↦ pd_const _]
  · intro P hp t ht pt
    exact ⟨⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩,fun i x ↦
      (a i).2 _ (by simpa [slab]) (fun _ ↦ rfl) (fun _ ↦ (hp _ (by simpa)).1 i)⟩

end Cove

namespace Pier

lemma Comb.flute [Passages] {S : Hy Res} (h : p.Comb d n S) (g : p.Tighten d e)
    (l : Ev (Hollow d S)) :
    p.Cache e n (p.c.flute e n S) 0 ∧ Ev (p.c.Mends e S (p.c.flute e n S)) := by
  have z : Far p.cost e (dress (0:MeanFn)) := by
    unfold dress
    simp only [Pi.zero_apply,smul_zero]
    exact Far.zero
  have v i := phase_service g.inner (S := S) (n := n) i ((h.phase i).mono g.lt.le) z
    (h.parity.mono fun r hn ↦ ⟨rfl,fun _ _ hz ↦
      r.odd hn _ _ (Face.Rim.mono hz g.lt.le)⟩)
  constructor
  · refine {
      mean := z, wave := fun _ ↦ z, phase := fun i ↦ (v i).1
      pale := fun _ _ _ ↦ .of_forall ⟨fun _ ↦ rfl,fun _ _ ↦ rfl⟩
      music := ⟨0,.of_forall fun _ _ ↦ Musical.zero⟩
      odd := fun hn ↦ .of_forall ⟨rfl,tangent_phase_odd hn S 0⟩
      rapid := fun _ _ ↦ .of_forall fun _ _ _ _ ↦ FlatAlong.zero
      screen := ScreenOK.zero, trail := .of_forall ?_ }
    intro _ t x θ ht hx
    simp [Cove.flute]
  · have w : Ev (∀ i, p.c.Tilted e S 0 i ((p.c.flute e n S).2.1 i)) :=
      eventually_all.mpr fun i ↦ (v i).2
    filter_upwards [l,w] with _ l w
    exact flute_mends _ (fun _ _ hz ↦ l _ _ (hz.mono g.lt.le)) w

end Pier

/-! ### One patch -/

structure PatchData where
  D : Story
  B : Screen

def Bed.patch [JointSolver] (w : Bed) (silent : Bool) (d e : ℝ) (n : ℕ) (S : Res) : PatchData :=
  let q := if silent then (w.c.flute e n S, 0) else w.tune d e n S
  ⟨w.c.plant w.K n q.1 q.2, q.2⟩

def echoFrame : Res →ₗ[ℝ] Frames where
  toFun v
  | .ext => 0
  | .int => v
  map_add' _ _ := by funext s; cases s; exact (add_zero _).symm; rfl
  map_smul' x _ := by funext s; cases s; exact (smul_zero x : x • (0:Res) = 0).symm; rfl

namespace Pier

structure Patch (p : Pier) (d : ℝ) (n : ℕ) (x : Hy PatchData) : Prop where
  bolt : p.Bolt d n x.D
  screen : p.ScreenOK p.cost d n x.B
  cue : Ev (Cue d n (n+4) x.D (song (p.c.beam x.B)))
  seen : p.Seen d x.D (note n (song (p.c.beam x.B)))

structure Thread (p : Pier) (d : ℝ) (n : ℕ) (H : Hy Story) (S : Hy Res)
    (x : Hy PatchData) : Prop extends Patch p d n x where
  solved : Ev (p.c.Solves d True False n H x.D (fun _ ↦ -echoFrame S))
  dark (P : Hy (ℝ → Prop)) :
    Ev (Stream.Past P) → Ev (Night P S) → p.Dark d P x.D

section

variable [Reduced.ReducedAPI] [Transit] {S : Hy Res}

lemma Cache.thread (g : p.Hall d) (hn : 0 < n) (h : p.Fit d 2 H) {u : Hy State} {B : Hy Screen}
    (a : p.Cache d n u B) (r : Ev (p.c.Mends d S u)) :
    p.Thread d n H S ⟨p.c.plant p.ω.K n u B, B⟩ where
  toPatch := ⟨a.bolt g hn,a.screen,a.cue g hn,a.seen g⟩
  solved := by
    have b := (a.streams g).packet g
    have t := (a.bolt g hn).fit.reg
    have l := t.swing g h ((a.cue g hn).mono fun i ↦ i.down (by omega)) (b.mono fun i ↦ i.sketch)
    filter_upwards [b,r,l,t.soft g,a.image g hn h] with _ b r l t i
    refine ⟨t,?_,i.weak,fun _ ↦ ?_⟩
    · change Hit _ _ _ _ _ (fun _ ↦ -0)
      simp only [neg_zero]
      exact Hit.through (b.unison.fade l)
    · refine Hit.full (fun j z hz ↦ ?_) (fun z θ hz ↦ ?_)
      · have q := i.eik j z hz
        simp only [r.1 j z hz] at q
        exact q
      · have q := i.wave z θ hz
        simp only [r.2.1 z θ hz] at q
        exact q
  dark P v w := by
    apply a.dark g v
    filter_upwards [r,w] with _ r w
    exact r.2.2 P w

variable [JointSolver] [JointTheory] [Passages]

lemma Comb.thread (g : p.Tighten d e) (hn : 0 < n) (t : p.Fit e 2 H)
    (v : p.Comb d n S) {s : Bool} (h : s = true → Ev (Hollow d S)) :
    p.Thread e n H S (p.bed.patch s d e n S) := by
  cases s
  · exact (v.service g).1.thread g.inner hn t (v.service g).2
  · obtain ⟨a,b⟩ := v.flute g (h rfl)
    exact a.thread g.inner hn t b

end

end Pier

/-! ### Weaving the patches -/

variable {m : ℕ}

def sew (x : Fin (m+1) → PatchData) : Message :=
  ⟨logmix (fun i ↦ (x i).D),pmix (fun i ↦ (x i).B)⟩

namespace Cove

variable (c : Cove) (n : ℕ)

def pingNote (b : ℝ) : Screen →ₗ[ℝ] State where
  toFun S := note n (song (c.beam S)) b
  map_add' _ _ := by simp [note,song,smul_add]
  map_smul' x _ := by simp [note,song,smul_comm _ x]

lemma replay_sew (x : Fin (m+1) → PatchData) :
    c.replay n (sew x).B = logmix (fun i ↦ note n (song (c.beam (x i).B))) :=
  funext fun b ↦ map_pmix (c.pingNote n b) (fun i ↦ (x i).B) (Real.log b)

lemma Drop.log {D : Fin (m+1) → Story} (h : ∀ i, Drop d n (D i)) :
    Drop d n (logmix D) := by
  rw [← Nat.zero_add n]
  convert! Drop.sum (s := Finset.univ) (fun i ↦
    (h i).scale (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)).weak_log) using 1
  funext; rw [Finset.sum_apply]; rfl

lemma sep_sew (x : Fin (m+1) → PatchData)
    (h : ∀ i, Cue d n (n+4) (x i).D (song (c.beam (x i).B))) :
    Drop d (n+4) ((sew x).D - c.replay n (sew x).B) := by
  convert! Drop.log _ h using 1
  rw [replay_sew]
  funext; simp only [Pi.sub_apply,sew,logmix,pmix_sub]

end Cove

namespace Pier

/-- A finite packet. Keep the decomposition to evaluate quadratic
pressure at the next order. -/
def Curtain (p : Pier) (d : ℝ) (n : ℕ) (q : Hy Message) : Prop :=
  ∃ (m : ℕ) (x : Hy (Fin (m+1) → PatchData)),
    (∀ i : Fin (m+1), p.Patch d n (x i)) ∧ Ev (q = sew x)

variable {q : Hy Message}

namespace Curtain
open scoped SmoothBranching.Ultra.Grow

variable (t : p.Curtain d n @q)
include t

lemma bolt : p.Bolt d n q.D := by
  obtain ⟨_,_,h,l⟩ := t
  exact Bolt.congr
    ⟨shift_rule.log (fun i ↦ (h i).bolt.shift),fit_rule.log (fun i ↦ (h i).bolt.fit)⟩
    (l.mono fun e ↦ by rw [e]; rfl)

lemma shower : p.Shower d n q.B := by
  obtain ⟨m,_,h,l⟩ := t
  refine ⟨⟨m,l.mono fun e ↦ by rw [e]; exact pmix_poly _⟩,fun ℓ ↦ ?_⟩
  exact (ScreenOK.sum (s := Finset.univ) (fun i _ ↦
    (h i).screen.smul (show P1.pw m i.val ℓ ≲[p.cost] 1 by ugrow []))).of_ev
    (l.mono fun e ↦ by rw [e]; rfl)

lemma seen : p.Seen d q.D (p.c.replay n q.B) := by
  obtain ⟨_,_,h,l⟩ := t
  exact (Seen.log (fun i ↦ (h i).seen)).congr (l.mono fun e ↦ by rw [e]; rfl)
    (l.mono fun e ↦ by rw [e,replay_sew])

lemma sep : Ev (Drop d (n+4) (q.D - p.c.replay n q.B)) := by
  obtain ⟨_,x,h,l⟩ := t
  have u : Ev (∀ i, Cue d n (n+4) (x i).D (song (p.c.beam (x i).B))) :=
    eventually_all.mpr fun i ↦ (h i).cue
  filter_upwards [l,u] with _ l u
  rw [l]; exact sep_sew _ _ _ u

end Curtain

end Pier

/-! ### Order advance -/

def Bed.gather [JointSolver] (w : Bed) (silent : Bool) (d e : ℝ) (n : ℕ)
    (r : ℝ → Res) : Message :=
  let i := (d+e)/2
  let S := Pier.still .int d (Shop.guard i) n r
  let m := standardIndex (fun m ↦ P1 m S)
  sew fun j : Fin (m+1) ↦ w.patch silent i e n (S j.val)

namespace Pier

structure Sewn (p : Pier) (d : ℝ) (k : Kind) (n : ℕ) (f : Hy MeanFn) (bg H : Hy Story)
    (q : Hy Message) : Prop where
  curtain : p.Curtain d n q
  through : Ev (Order d (n+1) (p.c.active k f bg (H + q.D)))

variable [Reduced.ReducedAPI]

lemma stitch (g : p.Hall d) (v : p.Vigil d k n f bg H) {S : Hy (ℝ → Res)}
    (im : Ev (Image d .int n (p.c.active k f bg H) S)) (poly : Ev (P1 m S))
    {q : Hy Message} (x : Hy (Fin (m+1) → PatchData))
    (t : ∀ i : Fin (m+1), p.Thread d n (canvas k bg H) (S i.val) (x i))
    (l : Ev (q = sew x)) :
    p.Sewn d k n f bg H q := by
  have a : p.Curtain d n q := ⟨_,_,fun i ↦ (t i).toPatch,l⟩
  refine ⟨a, Ev.mono (v.toTrial.replay g v.pos (S := fun ℓ ↦ echoFrame (S ℓ))
    (fun _ ↦ a.bolt.shift) ?_ ?_) Aim.next⟩
  · filter_upwards [im,v.outer] with _ i r
    exact ⟨Hit.through r,i.weak,fun _ ↦ i⟩
  · have u : Ev (∀ i : Fin (m+1), p.c.Solves d True False n (canvas k bg H) (x i).D
        (fun _ ↦ -echoFrame (S i.val))) :=
      eventually_all.mpr fun i ↦ (t i).solved
    filter_upwards [l,u,poly,g.shell,v.toTrial.canvas_fit.first.runs g] with _ l u poly g r
    rw [l]
    exact Solves.mix g r (poly.map echoFrame).neg u

omit [Reduced.ReducedAPI] in
lemma Tighten.halve (g : p.Tighten d e) :
    p.Tighten d ((d+e)/2) ∧ p.Tighten ((d+e)/2) e :=
  have r : (d+e)/2 < d := by linarith [g.lt]
  have s : e < (d+e)/2 := by linarith [g.lt]
  have w : p.Tighten d ((d+e)/2) :=
    ⟨g.hall, ⟨g.range.1.trans s.le,r.trans g.hall.range.2⟩,r⟩
  ⟨w,w.inner,g.range,s⟩

variable [Transit] [Passages] [BandTheory] [LeakagePlus]
  [JointSolver] [JointTheory]

lemma Vigil.last (g : p.Tighten d e) (v : p.Vigil d k n f bg H) {s : Bool}
    (l : s = true → Ev (Bare d (n+1) (p.c.active k f bg H))) :
    let q : Hy Message := p.bed.gather s d e n (p.c.active k f bg H)
    p.Sewn e k n f bg H q ∧
      ∀ P : Hy (ℝ → Prop), p.Blackout d k f P H → p.Dark e P q.D := by
  intro q
  obtain ⟨w,w'⟩ := g.halve
  let i := (d+e)/2
  let S : Hy (ℝ → Res) := still .int d (Shop.guard i) n (p.c.active k f bg H)
  obtain ⟨j,im,a,r⟩ := v.toTrial.valid.extract_inner g.hall v.order w.inner.pos w.lt v.outer
  obtain ⟨m,poly,b⟩ := standard_index (P := fun m ↦ P1 m S) ⟨j,a⟩
  let x : Hy (Fin (m+1) → PatchData) := fun j ↦ p.bed.patch s i e n (S j.val)
  have t (j : Fin (m+1)) : p.Thread e n (canvas k bg H) (S j.val) (x j) := by
    refine ((v.mono w.lt.le).comb w.inner im (r _)).thread w' v.pos
      (v.toTrial.canvas_fit.mono g.lt.le) (fun h ↦ ?_)
    filter_upwards [l h,im] with _ l r
    exact Bare.hollow (fun _ _ hz ↦ l _ _ (hz.mono w.lt.le)) r _
  have z : Ev (q = sew x) := by
    filter_upwards [b] with _ b
    unfold x; rw [← b]; rfl
  refine ⟨stitch g.inner (v.mono g.lt.le) (im.mono fun i ↦ i.mono w'.lt.le) poly x t z,?_⟩
  intro P hp
  have u := v.toTrial.mute g.hall hp
  exact (dark_rule.log (fun j ↦ (t j).dark P hp.past
    (by filter_upwards [u,p.a_pos] with _ u a; exact u.night a _ _ _ _))).congr
      (z.mono fun i ↦ by rw [i]; rfl)

end Pier

lemma Recluse.add {H K : Story} (h : Recluse H) (k : Recluse K) :
    Recluse (H+K) :=
  fun b ↦ by simp [(h b).1,(k b).1,(h b).2,(k b).2]

lemma Recluse.log {H : Fin (m+1) → Story} (h : ∀ i, Recluse (H i)) :
    Recluse (logmix H) :=
  fun b ↦ by simp [logmix,pmix,Prod.fst_sum,Prod.snd_sum,fun i ↦ (h i b).1,fun i ↦ (h i b).2]

lemma sew_recluse (x : Fin (m+1) → PatchData) (h : ∀ i, Recluse (x i).D ∧ (x i).B = 0) :
    Recluse (sew x).D ∧ (sew x).B = 0 :=
  ⟨Recluse.log (fun i ↦ (h i).1), funext fun _ ↦ by simp [sew,pmix,fun i ↦ (h i).2]⟩

lemma Bed.recluse [JointSolver] (w : Bed) (d e n r) :
    Recluse (w.gather true d e n r).D ∧ (w.gather true d e n r).B = 0 :=
  sew_recluse _ (fun _ ↦ ⟨flute_recluse _ _ _,rfl⟩)

/-! ### Signal read after sewing -/

namespace Cove

variable {H : Story} {w : WaveFn}

lemma Faint.tint (h : Faint d (n+1) (H - note 1 (song w))) : Tint d n H w := by
  refine fun z hz θ ↦ Trace.trace_zero_iff.mpr ?_
  simpa [note,song] using h z hz θ

lemma Luster.tint (h : Luster d H w) (hn : n ≤ 2) : Tint d n H w :=
  Tint.down (Faint.tint h) hn

lemma lit (h : Tint d n H w) {c : Cove} {q : Message}
    (p : P1 m q.B) (r : Drop d (n+4) (q.D - c.replay n q.B)) :
    Hue d n (H + q.D) w (fun ℓ ↦ c.beam (q.B ℓ)) := by
  intro z hz θ
  have u := Trace.trace_zero_iff.mpr ((r.wave z θ hz).mono (by omega : n+1 ≤ n+4))
  have v := Trace.monomial n ((p.map c.beam).map (LinearMap.proj (z,θ)))
  refine (((h z hz θ).add u).add v).congr' (fun b ↦ ?_) (fun ℓ ↦ ?_)
  · simp [replay,song]
    rw [add_assoc,sub_add_cancel,sub_add_eq_add_sub]
  · simp

lemma dnil (c : Cove) (H : Story) : c.dResidual 0 H 0 = 0 := by
  funext b
  exact Prod.ext (funext fun _ ↦ funext fun _ ↦ dResidual_eik_zero ..) (by
    funext z; rcases z with ⟨z,θ⟩; simp [dResidual_wave_zero])

end Cove

namespace Pier

variable {q : Hy Message} {A : Hy DomeAmp}

lemma Curtain.hue {w : Hy WaveFn} (t : p.Curtain d n q) (b : Ev (Tint d n H w)) :
    Ev (Hue d n (H + q.D) w (fun ℓ ↦ p.c.beam (q.B ℓ))) := by
  obtain ⟨_,s⟩ := t.shower.poly
  filter_upwards [s,t.sep,b] with _ s r b
  exact lit b s r

lemma Sewn.trial (a : p.Sewn d k n f bg H q) (v : p.Vigil d k n f bg H) :
    p.Trial d k f bg (H + q.D) :=
  v.toTrial.add (a.curtain.bolt.weaken _)

variable [Transit]

lemma Sewn.dawn (a : p.Sewn d .nonlinear n f bg H q) (v : p.Vigil d .nonlinear n f bg H)
    (g : p.Hall d) (r : p.Rune p.cost d A)
    (b : Ev (Tint d n H (p.c.dawn A))) :
    p.Dawn d false n A 0 q.B 0 (H + q.D) 0 where
  room := g
  bg := (a.trial v).fit
  tangent := .zero
  oil := .of_forall Oil.zero
  prism := prism g r
  sky := Fit.zero.sky (p := p)
  shower := a.curtain.shower
  through
    | false => a.through.mono fun i ↦ i .int
    | true => by
      refine .of_forall ?_
      intro
      change At _ _ _ (Cove.dResidual _ _ _ _)
      rw [dnil]; exact .zero
  top := a.curtain.hue b
  side := .of_forall (Luster.tint luster_zero (min_le_right ..))

lemma Sewn.sun (a : p.Sewn d k n f bg H q) (v : p.Vigil d k n f bg H)
    (g : p.Hall d) (hk : k ≠ .nonlinear) {m} (r : p.Built d m A bg)
    (b : Ev (Tint d n H 0)) {Y : Hy SkyFace} (sky : Ev (TintSky d (H + q.D) Y)) :
    p.Dawn d true n A Y q.B f bg (H + q.D) where
  room := g
  bg := v.backdrop hk
  tangent := (a.trial v).fit.weaken (Nat.zero_le _)
  oil := (v.force hk).oil
  prism := prism g r.rune
  sky := sky
  shower := a.curtain.shower
  through
    | false => v.already hk
    | true => by
      filter_upwards [a.through] with _ i
      rw [active,ite_eq_right hk] at i
      exact i _
  top := a.curtain.hue b
  side := r.luster.mono fun i ↦ Luster.tint i (min_le_right ..)

end Pier

namespace Cove

/-- No resulting outgoing excess. -/
def Cleared (c : Cove) (d : ℝ) (B : ℝ → Screen) :=
  ∀ ℓ z, Polar.diamond d z → ∀ θ, c.beam (B ℓ) (z,θ) = 0

lemma Cleared.drop {c : Cove} {B} (h : c.Cleared d B) (n m) :
    Drop d m (c.replay n B) where
  slow _ _ := by simp [replay,song]; exact Weak.zero
  phase _ _ _ := by simp [replay,song]; exact Weak.zero
  wave z _ hz := by simp [replay,song,h _ z hz.1]; exact Weak.zero

end Cove

namespace Pier

variable {q : Hy Message} {A : Hy DomeAmp}

lemma Curtain.drop (t : p.Curtain d n q) (c : Ev (p.c.Cleared d q.B)) :
    Ev (Drop d (n+4) q.D) := by
  filter_upwards [t.sep,c] with _ r c
  simpa using r.add (c.drop n _)

lemma Curtain.gone (t : p.Curtain d n q) (c : Ev (p.c.Cleared d q.B)) :
    p.Seen d q.D 0 := by
  refine t.seen.trans ?_
  exact {
    mean := fun _ _ _ ↦ .of_forall (by simp [replay,song])
    phase := fun _ _ _ ↦ .of_forall (by simp [replay,song])
    wave := fun z hz _ ↦ by
      filter_upwards [hz,c] with _ hz c
      simp [replay,song,c _ z hz] }

lemma Run.vigil (r : p.Run d k n .c A f bg H)
    (b : k ≠ .nonlinear → p.Built d (n+1) A bg) : p.Vigil d k n f bg H where
  toTrial := r.toTrial
  pos := one_le_two.trans r.row
  outer := r.progress.mono fun i ↦ i.last rfl
  order := r.progress.mono fun i ↦ i.order
  already hk := (b hk).progress.mono fun i ↦ i.order _

lemma Sewn.cleared [Transit] [Radiation] [Quart.Theory] [Reduced.ReducedAPI]
    (a : p.Sewn d k 2 f bg H q) (r : p.Run d k 2 .c A f bg H) (g : p.Hall d)
    (b : k ≠ .nonlinear → p.Built d 3 A bg) :
    Ev (p.c.Cleared d q.B) := by
  have v := r.vigil b
  have h := r.luster.mono fun i ↦ Luster.tint i le_rfl
  by_cases hk : k = .nonlinear
  · subst k
    exact (a.dawn v g r.rune h).clear (.inr rfl)
  · have j : p.Fit d 2 (H + q.D) :=
      (a.trial v).fit.weaken (by rw [rating,ite_eq_right (fun h ↦ by have := r.pin h; omega)])
    simp only [early,ite_eq_right hk] at h
    exact (a.sun v g hk (b hk) h j.sky).clear (.inr rfl)

lemma Sewn.advance (a : p.Sewn d k n f bg H q) (r : p.Run d k n .c A f bg H)
    (w : n = 2 → Ev (p.c.Cleared d q.B)) :
    p.Advance d k n .c A f bg H q.D := by
  refine ⟨?_,fun _ ↦ a.curtain.bolt.shift⟩
  change p.Run _ _ (n+1) .a _ _ _ _
  refine {
    toTrial := r.toTrial.add (a.curtain.bolt.weaken _)
    row := r.row.trans (Nat.le_succ _)
    pin := fun hk ↦ (r.pin hk).trans (Nat.le_succ _)
    rune := r.rune
    progress := a.through.mono fun i ↦ ⟨i,by simp,by simp⟩
    armor := fun e ↦ by have := r.row; omega
    luster := ?_ }
  have h : Ev (Drop d 3 q.D) := by
    rcases r.row.eq_or_lt with e | l
    · exact (a.curtain.drop (w e.symm)).mono fun i ↦ i.down (by omega)
    · exact Reg.drop (a.curtain.bolt.shift.down l)
  filter_upwards [r.luster,h] with _ l h
  rw [Luster,add_sub_right_comm]
  exact l.add h.faint

lemma Shower.zero : p.Shower d n 0 :=
  ⟨⟨0,.of_forall (P1.const 0)⟩,fun _ ↦ .zero⟩

end Pier

def Message.report (q : Message) (n : ℕ) : Message :=
  ⟨q.D, if n = 2 then 0 else q.B⟩

def Bed.hem [JointSolver] (w : Bed) (d e : ℝ) (k : Kind) (n : ℕ)
    (f : MeanFn) (bg H : Story) : Message :=
  (w.gather false d e n (w.c.active k f bg H)).report n

lemma Cove.replay_zero (c : Cove) (n) : c.replay n 0 = 0 := by
  funext
  simp [replay,song_zero]

variable [Transit] [Passages] [Radiation] [Quart.Theory] [Reduced.ReducedAPI]
  [JointSolver] [JointTheory] [BandTheory] [LeakagePlus]

namespace Pier

variable {A : Hy DomeAmp}

omit [JointSolver] [JointTheory] [BandTheory] [LeakagePlus] [Passages] in
lemma Sewn.hem {q : Hy Message} (a : p.Sewn d k n f bg H q)
    (r : p.Run d k n .c A f bg H) (g : p.Hall d)
    (b : k ≠ .nonlinear → p.Built d (n+1) A bg) :
    p.Hem d k n A f bg H (q.report n) := by
  have w : n = 2 → Ev (p.c.Cleared d q.B) := by
    rintro rfl
    exact a.cleared r g b
  unfold Message.report
  split_ifs with e
  · refine ⟨a.advance r w,.zero,?_, fun _ ↦ .of_forall rfl⟩
    simp only [replay_zero]
    exact a.curtain.gone (w e)
  · exact ⟨a.advance r w,a.curtain.shower,a.curtain.seen,fun h ↦ (e h).elim⟩

theorem finish (g : p.Tighten d e) (r : p.Run d k n .c A f bg H)
    (b : k ≠ .nonlinear → p.Built d (n+1) A bg) :
    let x : Hy Message := p.bed.hem d e k n f bg H
    p.Hem e k n A f bg H x ∧
    ∀ P : Hy (ℝ → Prop), p.Blackout d k f P H → p.Dark e P x.D :=
  let ⟨a,l⟩ := (r.vigil b).last g (s := false) (by simp)
  ⟨a.hem (r.mono g.lt.le) g.inner (fun hk ↦ (b hk).mono g.lt.le),l⟩

end Pier

/-! ### First row -/

def Bed.kick (w : Bed) (d e : ℝ) (A : DomeAmp) : Story :=
  let H := Reef.strike 1 (w.c.dawn A)
  H + (w.gather false d e 1 (w.c.residual H)).D

namespace Pier

variable {A : Hy DomeAmp}

theorem launch (g : p.Tighten d e) (h : p.Rune p.cost d A) :
    let F : Hy Story := p.bed.kick d e A
    p.Built e 2 A F ∧ p.Shift e 1 F ∧ p.Seen e F (note 1 (song (p.c.dawn A))) := by
  let H : Hy Story := Reef.strike 1 (p.c.dawn A)
  have b := (h.dawn g.hall).strikes (by decide)
  have v : Ev (At d .ext 2 (p.c.residual H)) := by
    filter_upwards [h.starts g.hall,b.fit.reg.turnout g.hall,g.hall.shell] with _ s t g
    exact (t.duet g (strike_cue _ _ _) s.sketch s.unison).weak
  have u : p.Vigil d .nonlinear 1 0 0 H := by
    refine ⟨⟨b.fit,by simp,by simp⟩,by decide,v,?_,by simp⟩
    filter_upwards [v,inside_safe g.hall b.fit] with _ v i
    exact fun | .ext => v.down (by decide) | .int => i
  let q : Hy Message := p.bed.gather false d e 1 (p.c.residual H)
  have a : p.Sewn e .nonlinear 1 0 0 H q := (u.last g (by simp)).1
  have v' := u.mono g.lt.le
  have h' := h.mono g.lt.le
  have w := (a.dawn v' g.inner h'
    (.of_forall (Faint.tint (Drop.faint (strike_cue _ _ _))))).clear (.inl rfl)
  have c : Ev (Cue e 1 3 (H + q.D) (song (p.c.dawn A))) :=
    (a.curtain.drop w).mono fun r ↦ (strike_cue _ _ _).add_drop (r.down (by decide))
  exact ⟨{
    toTrial := a.trial v'
    row := le_rfl
    pin := by simp
    rune := h'
    progress := a.through.mono fun i ↦ ⟨i,by simp,by simp⟩
    luster := c.mono Drop.faint
    armor := fun _ _ ↦ c },
   (b.shift.mono g.lt.le).add a.curtain.bolt.shift,
   (((h'.dawn g.inner).seen g.inner).add (a.curtain.gone w)).congr
     (.of_forall rfl) (.of_forall (add_zero _))⟩

end Pier

end

end

/-!
# The pinned ticket

A pinned shift, with fixed mean increment, is a single linear problem
*lowered* to row four, whether or not the desired ticket is for row four.
Construct the corresponding order-four exterior image as follows.

* Start with just the exterior mean/phase lift. This has
  an order-zero effect inside (fringe tilt) but solves the order-zero interior
  system. The order-four exterior image has not yet included any outgoing
  pressure.
* Sew interior corrections through degree three. Those in degrees one
  and two leave the exterior degree-four image unchanged. This uses
  `Dawn.clear`, proved using the low-order radiation law in `Low`.
* After sewing in degree three we can test for the desired pressure
  (quartic radiation law `Dawn.full`). Simultaneously, the resulting
  outgoing wave exactly contributes the required pressure term in
  the exterior degree-four equations provided it passes the pressure test
  (`ClearsPressure`). So clients can close by solving for the mean
  response *including* that predicted pressure.
* Multiply back to the desired row. This works because the pinned run
  is a linear variation about a fixed background.
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond

variable {p : Pier} {d e : ℝ} {n : ℕ}

namespace Cove

structure Pays (c : Cove) (d : ℝ) (bg H : Story) (S : ℝ → Res) : Prop where
  soft : c.Soft d H
  hit : Hit d .ext True 4 (c.dResidual 0 bg H) S

variable {c : Cove} {bg H D : Story} {S S' : ℝ → Res}

namespace Pays

variable [Reduced.ReducedAPI] (g : c.Shell d) (w : c.Runs d 1 bg)
include g w

lemma add (h : c.Pays d bg H S) (k : c.Pays d bg D S') :
    c.Pays d bg (H + D) (S + S') :=
  ⟨h.soft.add k.soft,(h.hit.add k.hit).near (w.variation_add g h.soft k.soft 0 _)⟩

lemma scale (h : c.Pays d bg H S) {a f : ℝ → ℝ} (t : Trace 0 a f) :
    c.Pays d bg (fun b ↦ a b • H b) (fun ℓ ↦ f ℓ • S ℓ) :=
  ⟨h.soft.scale _,(h.hit.scale t).near (w.variation_scale g h.soft _ _)⟩

lemma sum {ι : Type} (s : Finset ι) {H : ι → Story} {S : ι → ℝ → Res}
    (h : ∀ i, c.Pays d bg (H i) (S i)) :
    c.Pays d bg (∑ i ∈ s, H i) (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨.zero, by rw [dnil]; exact Hit.through .zero⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add g w ih

lemma log {D : Fin (n+1) → Story} {R : Res}
    (h : ∀ i, c.Pays d bg (H + D i) (fun _ ↦ -R)) :
    c.Pays d bg (H + logmix D) (fun _ ↦ -R) := by
  convert! sum g w Finset.univ (fun i ↦ (h i).scale g w
    (Trace.monomial 0 (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)))) using 1
  · funext b
    simp only [Finset.sum_apply,pow_zero,one_smul,Pi.add_apply,logmix]
    change _ = pmix (fun i ↦ H b + D i b) (Real.log b)
    rw [pmix_add,pmix_const]
  · funext
    rw [Finset.sum_apply]
    exact (pmix_const (d := n) _ _).symm

end Pays

lemma sponsored [Reduced.ReducedAPI] {A : DomeAmp} {m : OrderForm} {B : Screen} {R : Res}
    (g : c.Shell d) (s : c.Starts d A) (w : c.Runs d 1 bg)
    (h : c.Soft d H) (v : c.Soft d D)
    (u : Image d .ext 4 (c.dResidual 0 bg H) (fun _ ↦ c.emanate m.state))
    (l : Image d .ext 4 (c.dResidual 0 bg D)
      (fun _ ↦ c.voltaResult (c.dawn A) (c.beam B)))
    (r : c.Packet d (c.beam B)) (t : c.Solo d .out (c.beam B))
    (a : OrderSlip d n .a R)
    (ph : c.ClearsPhase d R m) (pr : c.ClearsPressure d A R m B) :
    c.Pays d bg (H + D) (fun _ ↦ -R) := by
  refine ⟨h.add v,?_⟩
  apply Image.cover ((u.add l).near (w.variation_add g h v 0 _))
  · intro z hz i ℓ
    change c.eikOp i m.u (m.ψ i) z + 0 = _
    rw [add_zero]
    exact ph _ _ hz
  · intro z hz ℓ
    obtain ⟨cts,fb⟩ := s.feedback g hz r t (pr z hz).1
    simp only [Pi.add_apply,Prod.snd_add,emanate_order,(pr z hz).2]
    refine ⟨(continuous_const.add cts).add (a.continuous z hz),?_,by simp⟩
    rw [circleMean_add (cts.const_add _) (a.continuous z hz),
      circleMean_add continuous_const cts,circleMean_const, ← charge,fb,← charge]
    abel

end Cove

namespace Pier

/-- After low sewing, before the third-order outgoing packet is entered. -/
structure Act (p : Pier) (d : ℝ) (n : ℕ) (A : Hy DomeAmp) (bg : Hy Story)
    (m : Hy OrderForm) (y : Hy SkyFace) (H : Hy Story) : Prop where
  built : p.Built d 5 A bg
  fit : p.Fit d 0 H
  inner : Ev (At d .int n (p.c.dResidual 0 bg H))
  cue : Ev (Cue d 4 5 H m.state)
  sketch : Ev (Sketch d m.state)
  tilt : Ev (Tilt d H y)
  face : DomeTame p.cost d y
  seen : p.Seen d H (outerMean 4 m)

end Pier

variable {A : Hy DomeAmp} {bg H : Hy Story} {m : Hy OrderForm} {y : Hy SkyFace}

namespace Pier

lemma stage [Passages] [Reduced.ReducedAPI] (g : p.Hall d) (u : p.InOrder d y m)
    (b : p.Built d 5 A bg) :
    p.Act d 1 A bg m y (press 4 m) :=
  ⟨b,u.starter g,u.start_inside g b.fit,.of_forall (press_cue ..),
    u.sketch g,u.tilt g,u.face,u.seen _⟩

namespace Act

variable (a : p.Act d n A bg m y H)
include a

lemma mono (he : e ≤ d) : p.Act e n A bg m y H where
  built := a.built.mono he
  fit := a.fit.mono he
  inner := a.inner.mono fun i ↦ i.mono he
  cue := a.cue.mono fun i ↦ i.mono he
  sketch := a.sketch.mono fun i ↦
    ⟨fun _ hz ↦ i.slow _ (hz.mono he),
      fun _ _ hz ↦ i.phase _ _ (hz.mono he),
      fun _ _ hz ↦ i.wave _ _ (hz.mono he)⟩
  tilt := a.tilt.mono fun i ↦ i.mono he
  face u hu := a.face u (hu.mono (domer he))
  seen := a.seen.mono he

lemma drop : Ev (Drop d 4 H) :=
  a.cue.mono fun i ↦ i.drop (by decide)

lemma tint (hn : n ≤ 3) : Ev (Tint d n H 0) := by
  filter_upwards [a.drop] with _ h
  apply Faint.tint
  rw [song_zero,note_zero,sub_zero]
  exact (h.down (by omega)).faint

lemma tilted {D : Hy Story} (v : p.Fit d 2 D) :
    Ev (Tilt d (H+D) y) := by
  filter_upwards [a.tilt,v.tilt] with _ h v
  exact h.add_zero v

variable [Reduced.ReducedAPI] (g : p.Hall d)
include g

lemma paid :
    Ev (Image d .ext 4 (p.c.dResidual 0 bg H) (fun _ ↦ p.c.emanate m.state)) :=
  a.fit.reg.swing g a.built.fit a.cue a.sketch

lemma vigil (hn : 0 < n) (hs : n ≤ 3) : p.Vigil d .pin n 0 bg H := by
  have v : Ev (At d .ext (n+1) (p.c.dResidual 0 bg H)) :=
    (a.paid g).mono fun i ↦ i.weak.down (by omega)
  exact ⟨⟨a.fit,fun _ _ _ ↦ .zero,fun _ ↦ a.built.fit⟩,hn,v,
    (a.inner.and v).mono (fun ⟨i,o⟩ ↦ fun | .int => i | .ext => o.down (Nat.le_succ _)),
    fun _ ↦ a.built.progress.mono fun r ↦ (r.order .int).down (by omega)⟩

variable [Transit] {q : Hy Message}

lemma dawn (hn : 0 < n) (hs : n ≤ 3) (s : p.Sewn d .pin n 0 bg H q) :
    p.Dawn d true n A (feather y) q.B 0 bg (H + q.D) :=
  s.sun (a.vigil g hn hs) g (by decide) a.built (a.tint hs)
    (((a.tilted s.curtain.bolt.fit).and (dome_smooth a.face)).mono
      fun ⟨t,r⟩ ↦ t.sky r)

lemma next [Radiation] [Quart.Theory] (hn : n = 1 ∨ n = 2)
    (s : p.Sewn d .pin n 0 bg H q) :
    p.Act d (n+1) A bg m y (H + q.D) := by
  have c := (a.dawn g (by omega) (by omega) s).clear hn
  exact { a with
    fit := a.fit.add (s.curtain.bolt.weaken .pin)
    inner := s.through.mono fun i ↦ i _
    cue := (a.cue.and (s.curtain.drop c)).mono
      fun ⟨r,l⟩ ↦ r.add_drop (l.down (by omega))
    tilt := a.tilted s.curtain.bolt.fit
    seen := (a.seen.add (s.curtain.gone c)).congr (.of_forall rfl) (.of_forall (add_zero _)) }

end Act

end Pier

lemma Cove.Drop.weave {H : Story} (h : Drop d n H) : OutWeak d n (weave H) := by
  intro z hz
  have r := trace_cd ((rho_read_cd hz.2).inv (by simpa [rho] using hz.2.ne'))
  have w i := (weak_smul r.weak (h.phase z i hz)).const_smul (cap i (sp z))
  refine ((w .out).add (w .back)).congr ?_
  filter_upwards [shade_ev hz.2] with b hb
  unfold shade at hb
  simp [Cove.weave,Shop.blend,pom,Shop.mix,hb,div_eq_inv_mul]

namespace Pier

lemma Patch.mono {x : Hy PatchData} (v : p.Patch d n x) (he : e ≤ d) : p.Patch e n x :=
  ⟨⟨v.bolt.shift.mono he,v.bolt.fit.mono he⟩,
   v.screen.transfer (.refl _) le_rfl he (.of_forall rfl),
   v.cue.mono (fun i ↦ i.mono he),v.seen.mono he⟩

lemma Sewn.mono {k : Kind} {f : Hy MeanFn} {q : Hy Message}
    (s : p.Sewn d k n f bg H @q) (he : e ≤ d) :
    p.Sewn e k n f bg H q :=
  let ⟨_,_,t,l⟩ := s.curtain
  ⟨⟨_,_,fun i ↦ (t i).mono he,l⟩, s.through.mono fun i ↦ i.mono he⟩

/-- The only possibly nontrivial outgoing excess. -/
structure Finale (p : Pier) (d : ℝ) (A : Hy DomeAmp) (bg : Hy Story)
    (m : Hy OrderForm) (y : Hy SkyFace) (H : Hy Story) (q : Hy Message) : Prop where
  hall : p.Hall d
  act : p.Act d 3 A bg m y H
  sewn : p.Sewn d .pin 3 0 bg H q

namespace Finale

variable {q : Hy Message}
  (f : p.Finale d A bg m y H q)
include f

lemma mono (r : p.Range e) (he : e ≤ d) : p.Finale e A bg m y H q :=
  ⟨⟨f.hall.core,r⟩,f.act.mono he,f.sewn.mono he⟩

lemma faded : Ev (Drop d 3 (H + q.D)) :=
  (f.act.drop.and (Reg.drop f.sewn.curtain.bolt.shift)).mono
    fun ⟨l,r⟩ ↦ (l.down (by decide)).add r

variable [Transit] [Reduced.ReducedAPI]

lemma tested [Radiation] [Quart.Theory] (ℓ : ℝ) :
    Ev (p.c.Tested d A y (q.B ℓ)) :=
  (f.act.dawn f.hall (by decide) le_rfl f.sewn).full
    (f.faded.mono fun i ↦ i.slow)
    (f.faded.mono fun i ↦ i.weave) ℓ

variable {R : Hy Res} (r : Ev (OrderSlip d n .a R)) (ph : Ev (p.c.ClearsPhase d R m))
include r ph

lemma patch {x : Hy PatchData} (v : p.Patch d 3 x) (pr : Ev (p.c.ClearsPressure d A R m x.B)) :
    Ev (p.c.Pays d bg (H + x.D) (fun _ ↦ -R)) := by
  have b := f.act.built
  have h := f.hall
  have s := Transit.homogeneous .out h.core h.range v.screen
  have t := s.packet h
  filter_upwards [t,h.shell,s.regular.solo h,b.rune.starts h,b.fit.first.runs h,
    f.act.fit.reg.soft h,v.bolt.fit.reg.soft h,f.act.paid h,b.fit.reg.turnout h,
    v.bolt.fit.reg.turnout h,b.cue,v.cue,r,ph,pr]
      with _ t g so a w h v u i j l m r ph pr
  exact sponsored g a w h v u
    (i.volta g l a.sketch j (m.down (by decide)) t.sketch t.unison) t so r ph pr

lemma pays (pr : ∀ ℓ : ℝ, Ev (p.c.ClearsPressure d A R m (q.B ℓ))) :
    Ev (p.c.Pays d bg (H + q.D) (fun _ ↦ -R)) := by
  obtain ⟨_,x,v,l⟩ := f.sewn.curtain
  change Ev (q = sew x) at l
  have u : Ev (∀ i, p.c.Pays d bg (H + (x i).D) (fun _ ↦ -R)) := by
    refine eventually_all.mpr fun i ↦ f.patch r ph (v i) ?_
    filter_upwards [pr i.val,l] with _ c l
    rw [l] at c
    simpa only [sew,pmix_node] using c
  filter_upwards [u,l,f.hall.shell,f.act.built.fit.first.runs f.hall] with _ u l g w
  rw [l]
  exact Pays.log g w u

end Finale
end Pier

lemma Cove.Pays.solves [Reduced.ReducedAPI] {bg H : Story} {c : Cove} {R : Res}
    (t : c.Pays d bg H (fun _ ↦ -R)) (g : c.Shell d) (w : c.Runs d 1 bg)
    (a : At d .int 4 (c.dResidual 0 bg H)) (m) :
    c.Solves d False (loosen (m+4) .a) (m+4) bg (Reef.pulse m H) (debit R) :=
  ⟨t.soft.scale _,(w.pulse g t.soft t.hit m).relax
    (fun _ ↦ ⟨rfl, by unfold slack; omega⟩),
    Hit.next (w.pulse g t.soft (n := 3) (Hit.through a) m),False.elim⟩

def Message.wrap (n : ℕ) (H : Story) (q : Message) : Message :=
  ⟨Reef.pulse (n-4) (H + q.D), q.B⟩

namespace Pier.Finale

variable {q : Hy Message} (f : p.Finale d A bg m y H q) (hn : 4 ≤ n)
include f hn

lemma seen :
    p.Seen d (q.wrap n H).D (outerMean n m + p.c.replay (n-1) (q.wrap n H).B) :=
  ((f.act.seen.add f.sewn.curtain.seen).scale (fun b ↦ b^(n-4))).congr (.of_forall rfl)
    (.of_forall (funext fun b ↦ by
      simp [Message.wrap,replay,outerMean,note,smul_add,smul_smul,← pow_add,Nat.sub_add_cancel hn,
        show n-4+3 = n-1 by omega]))

variable [Transit] [Reduced.ReducedAPI]

lemma ticket {R : Hy Res} (he : Even n)
    (r : Ev (OrderSlip d n .a R)) (ph : Ev (p.c.ClearsPhase d R m))
    (pr : ∀ ℓ : ℝ, Ev (p.c.ClearsPressure d A R m (q.B ℓ))) :
    p.Ticket d .pin n .a bg R (q.wrap n H).D where
  fit := (f.act.fit.add (f.sewn.curtain.bolt.weaken .pin)).scale (.mon (n-4))
    (.of_forall fun _ ↦ ((Nat.even_sub hn).mpr (iff_of_true he (by decide))).neg_pow _)
  shift := by simp
  faint := f.faded.mono fun i ↦ i.faint.smul ((Weak.mon (n-4)).mono (Nat.zero_le _))
  solves := by
    filter_upwards [f.pays r ph pr,f.hall.shell,f.act.built.fit.first.runs f.hall,
      f.sewn.through] with _ t g w a
    simpa only [Nat.sub_add_cancel hn,Message.wrap] using t.solves g w (a _) (n-4)

theorem pin [Quart.Theory] [Radiation] (he : Even n) :
    p.TestedPin d n A bg m y (q.wrap n H) where
  shower := f.sewn.curtain.shower
  tested := f.tested
  seen := f.seen hn
  ticket hd h := (f.mono hd h).ticket hn he

end Pier.Finale

/-! ### The three sewing calls -/

variable [JointSolver]

def Bed.seam (w : Bed) (d e : ℝ) (n : ℕ) (bg H : Story) : Message :=
  w.gather false d e n (w.c.dResidual 0 bg H)

def Bed.pin (w : Bed) (d e : ℝ) (n : ℕ) (bg : Story) (m : OrderForm) : Message :=
  let i := (d+e)/2
  let j := (i+e)/2
  let H := press 4 m
  let H := H + (w.seam d i 1 bg H).D
  let H := H + (w.seam i j 2 bg H).D
  (w.seam j e 3 bg H).wrap n H

namespace Pier

variable [Transit] [Passages] [BandTheory] [LeakagePlus] [JointTheory] [Reduced.ReducedAPI]

lemma Act.seam (a : p.Act d n A bg m y H) (g : p.Tighten d e) (h : 1 ≤ n ∧ n ≤ 3) :
    let q : Hy Message := p.bed.seam d e n bg H
    p.Sewn e .pin n 0 bg H q ∧
      ∀ P : Hy (ℝ → Prop), Ev (Stream.Past P) →
        p.Dark d P H → p.Dark e P (H + q.D) := by
  obtain ⟨b,c⟩ := (a.vigil g.hall h.1 h.2).last g (s := false) (by simp)
  exact ⟨b,fun P v l ↦ (l.mono g.lt.le).add
    (c P ⟨by decide,v,.of_forall (fun _ _ _ ↦ rfl),l⟩)⟩

variable [Quart.Theory] [Radiation]

attribute [local irreducible] Bed.seam

theorem pin_ticket (g : p.Tighten d e) (b : p.Built d (n+1) A bg)
    (hn : 4 ≤ n) (he : Even n) (u : p.InOrder d y m) :
    let x : Hy Message := p.bed.pin d e n bg m
    p.TestedPin e n A bg m y x ∧
    ∀ P : Hy (ℝ → Prop), Ev (Stream.Past P) → Ev (unlit d P m) → p.Dark e P x.D := by
  obtain ⟨g₁,r⟩ := g.halve
  obtain ⟨g₂,g₃⟩ := r.halve
  have a₁ := stage g.hall u (Built.down b (by decide) (Nat.succ_le_succ hn))
  obtain ⟨b₁,c₁⟩ := a₁.seam g₁ (by decide)
  have a₂ := (a₁.mono g₁.lt.le).next g₁.inner (.inl rfl) b₁
  obtain ⟨b₂,c₂⟩ := a₂.seam g₂ (by decide)
  have a₃ := (a₂.mono g₂.lt.le).next g₂.inner (.inr rfl) b₂
  obtain ⟨b₃,c₃⟩ := a₃.seam g₃ (by decide)
  exact ⟨((Finale.mk g.inner (a₃.mono g₃.lt.le) b₃).pin hn he :),
    fun P v l ↦ (c₃ P v (c₂ P v (c₁ P v (press_dark _ l)))).scale (fun x ↦ x^(n-4))⟩

end Pier

end

end

/-!
# Passive focus

If there is no incident beam, there need be no scattered wave. Moreover,
we can **prescribe** an entire regular mean-history increment. Thus
constructions can be synchronized with runs where the focus is simply
absent. Still, passive runs need phase corrections (including inner-face
corrections). We construct them with both-face machinery, ensuring
the pure phase character at each step by taking special choices when
the wave equation is automatic.

* `Tweak.path`: errors on regularly moving paths; the mean history has
  a Cartesian expansion (logs allowed), even at the axis and in the focusing halo.
* `ClearAir`: a passive story with one extra row solved on the mean.
* `Pier.passive`: takes such an increment on input and returns an
  amended run with accompanying outer phase increments.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond

variable {p : Pier} {d e : ℝ} {n : ℕ} {H : Hy Story} {f : Hy (ℝ → MeanFn)}

namespace Pier

lemma Tweak.bolt (hn : 2 ≤ n) (h : Tweak p.ω (dia d) n @f) :
    p.Bolt d n (hum f 0) := by
  induction h with
  | zero => exact .zero
  | @term _ m hm he q hq f hf =>
    have v : p.Reg d (hum (fun _ ↦ f) 0) :=
      Reg.hum (B.of_tame hf) (.cart hf) Reg.zero.phase
    have w : p.Shift d n (hum (fun b ↦ (b^m * q (Real.log b)) • f) 0) :=
      (((v.pulse m).scale (.log hq)).down hm).congr (.of_forall (by
        intro; funext b
        simp [pulse,hum,mul_comm (b^m),mul_smul]))
    exact ⟨w,.of_reg w (.of_forall fun b _ z _ ↦ by simp [hum,he.neg_pow]) hn hn⟩
  | add _ _ i j =>
    exact (i.add j).congr (.of_forall (by intro; funext; simp [hum]))
  | congr _ e i => exact i.congr (e.mono fun e ↦ congrArg (hum · 0) e)

lemma Tweak.pack (g : p.Hall d) (h : Tweak p.ω (dia d) 2 @f) :
    ∃ v : Hy (ℝ → V 4 → Jet2 (Ten ℝ)), Packed p.cost d v ∧
      Ev (∀ z, Polar.diamond d z → ∀ b,
        ContDiffAt ℝ ∞ (f b ∘ p.c.toChart) (p.c.chart z) ∧
        j2 (f b ∘ p.c.toChart) (p.c.chart z) = b^2 • v b z) := by
  induction h with
  | zero => exact ⟨_,Packed.zero,.of_forall fun _ _ b ↦
      ⟨contDiffAt_const,jet_zero.trans (smul_zero _).symm⟩⟩
  | @term _ m hm he q hq f hf =>
    let t : Hy (V 4 → Jet2 (Ten ℝ)) := j2 (f ∘ p.c.toChart) ∘ p.c.chart
    have s : Packed p.cost d (fun _ ↦ t) := Packed.cart fun z hz ↦
      (g.chart_tame hz).comp_left (jet_tame (g.through hz (hf z hz)))
    refine ⟨_,(Packed.mon (m-2)).smul ((Packed.log_poly hq).smul s),?_⟩
    refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
    filter_upwards [(g.through hz (hf z hz)).sm] with _ a b
    exact ⟨a.const_smul (b^m * q (Real.log b)), by
      rw [smul_smul (b^2), ← pow_add, Nat.add_sub_of_le hm, smul_smul]
      exact jet_smul (f := f ∘ p.c.toChart) _⟩
  | add _ _ i j =>
    obtain ⟨_,a,c⟩ := i
    obtain ⟨_,b,d⟩ := j
    refine ⟨_,a.add b,?_⟩
    filter_upwards [c,d] with _ c d z hz b
    obtain ⟨u,e⟩ := c z hz b
    obtain ⟨v,f⟩ := d z hz b
    exact ⟨u.add v,(jet_add u v).trans (by rw [e,f,← smul_add])⟩
  | congr _ e i =>
    obtain ⟨_,a,b⟩ := i
    exact ⟨_,a,(e.and b).mono fun ⟨e,b⟩ ↦ by dsimp only; rwa [← e]⟩

/-- Persistence of order on a slowly moving path,
also for smooth combinations of packed fields. -/
lemma persist_sec {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {β : Budget} {U : Set E} {u : Hy (V 4 → E)}
    (hu : ∀ z : Hy (V 4), Ev (Polar.diamond d z) → SoftAt U u z)
    {k : E → F} (hk : ∀ x ∈ U, ContDiffAt ℝ ∞ k x)
    {r : Hy (ℝ → V 4 → F)} {v : Hy (ℝ → V 4 → E)}
    (hv : Packed β d v)
    (e : Ev (∀ z, Polar.diamond d z → ∀ b, r b z = k (u z + b^2 • v b z)))
    (ord : Ev (∀ z, Polar.diamond d z → Weak n (fun b ↦ r b z))) :
    Ev (∀ z, Polar.diamond d z → ∀ w : ℝ → V 4, Weak 1 (fun b ↦ w b - z) →
      Weak n (fun b ↦ r b (w b))) := by
  let f : Hy (ℝ → V 4 → F) := fun b z ↦ sec n k (u z) (b^2 • v b z)
  have hf : Packed β d f := Packed.sec_packed n hu hk ((Packed.mon 2).smul hv)
  have q : Ev (∀ z, Polar.diamond d z → ∀ w : ℝ → V 4, Weak 1 (fun b ↦ w b - z) →
      Weak n (fun b ↦ r b (w b) - f b (w b))) := by
    refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
    filter_upwards [e,hv.weak_move,(hu z hz).jet.sm,(hu z hz).mem,hz] with _ e t s m hz w h
    have j := h.tendsto_of_sub
    refine (weak_sec n (hk _ m) (h.comp s)
      (((Weak.mon 2).smul (t z hz w j)).mono (by decide))).congr ?_
    filter_upwards [j.eventually hz.eventually] with b hz
    rw [e _ hz]
  filter_upwards [q,hf.persist n,ord] with _ q p ord z hz w h
  have j := h.tendsto_of_sub
  refine ((q _ hz _ h).add (p z hz w j ?_)).congr' fun _ ↦ sub_add_cancel ..
  refine j.eventually (hz.eventually.mono fun y hy ↦ subset_closure ⟨hy,?_⟩)
  exact ((ord y hy).sub (q y hy (fun _ ↦ y) (by simp; exact .zero))).congr' fun _ ↦
    sub_sub_cancel ..

end Pier

namespace Cove

def checks (c : Cove) (f : MeanFn) (z : V 4) :=
  Reduced.form.resid (c.param (c.chart z), j2 (c.base + f ∘ c.toChart) (c.chart z))

def Quiet (H : Story) := ∀ b, (H b).2.2 = 0

lemma Quiet.checks (c : Cove) {H : Story} (h : Quiet H) (z b θ) :
    (c.residual H b).2 (z,θ) = c.checks (H b).1 z :=
  defect_sleep _ _ _ (.of_forall fun x θ ↦ by simp [wave,h b])

end Cove

namespace Pier

set_option synthInstance.maxSize 2048 in
lemma Tweak.path (g : p.Hall d) (h : Tweak p.ω (dia d) 2 @f)
    (t : Ev (p.c.meanTarget d n f)) :
    Ev (∀ z, Polar.diamond d z → ∀ w : ℝ → V 4, Weak 1 (fun b ↦ w b - z) →
      Weak n (fun b ↦ p.c.checks (f b) (w b))) := by
  obtain ⟨_,v,a⟩ := h.pack g
  refine persist_sec g.payload_soft payload_cd (Packed.zero.prodMk v) ?_ t
  filter_upwards [g.shell,a] with _ g a z hz b
  obtain ⟨u,e⟩ := a z hz b
  rw [checks,jet_add (g.core.base_cd (g.zone hz)) u, e]
  simp [state]

/-- Quiet state after setting means through the present row. -/
structure ClearAir (p : Pier) (d : ℝ) (n : ℕ) (H : Hy Story) : Prop where
  row : 2 ≤ n
  fit : p.Fit d 2 H
  order : Ev (Order d n (p.c.residual H))
  quiet : Ev (Quiet H)
  tweak : Tweak p.ω (dia d) 2 (fun b ↦ (H b).1)
  target : Ev (p.c.meanTarget d (n+1) (fun b ↦ (H b).1))

variable [Reduced.ReducedAPI]

lemma parade (g : p.Hall d) (x : p.Fit d 2 H)
    (o : Ev (Order d n (p.c.residual H)))
    (hn : 1 ≤ n) {D : Hy Story} (h : p.Shift d n D) :
    Ev (Order d n (p.c.residual (H + D))) := by
  filter_upwards [g.shell,x.first.runs g,Reg.runs g h,o] with _ g x h o
  exact (o.add (x.variation g h)).of_sub ((x.remainder g hn h).down (Nat.le_succ _))

lemma Dry.start (g : p.Hall d) (a : p.Dry d n H)
    (h : Tweak p.ω (dia d) n @f)
    (t : Ev (p.c.meanTarget d (n+1) (fun b ↦ (H b).1 + f b))) :
    p.ClearAir d n (H + hum f 0) := by
  have r := a.built.row
  have v := h.bolt r
  exact ⟨r,a.built.fit.add v.fit,parade g a.built.fit
    (a.built.progress.mono Progress.order) (one_le_two.trans r) v.shift,
    a.quiet.mono (fun h b ↦ (add_zero _).trans (h b)),
    a.tame.add (h.mono (.of_forall id) r),t⟩

end Pier

namespace Pier.ClearAir

variable (a : p.ClearAir d n H)
include a

lemma pos : 0 < n := one_le_two.trans a.row

lemma mono (he : e ≤ d) : p.ClearAir e n H :=
  ⟨a.row,a.fit.mono he,a.order.mono (fun o ↦ o.mono he),a.quiet,
    a.tweak.mono (.of_forall fun t ↦ dia_mono he t) le_rfl,
    a.target.mono fun t z hz ↦ t z (hz.mono he)⟩

lemma bare (g : p.Hall d) : Ev (Bare d (n+1) (p.c.residual H)) := by
  filter_upwards [a.tweak.path g a.target,a.quiet] with _ t q z θ hz
  rw [← tx_sp z]
  have k := t (tx (z 0) 0) (by simpa [Polar.diamond,slab] using hz) _ (Glass.inner_path (z 0) (sp z))
  exact (((Weak.mon 8).smul k).mono (by omega)).congr' fun _ ↦
    congrArg (_ • ·) (q.checks _ _ _ θ).symm

lemma muted {S : Hy (ℝ → Res)} (im : Ev (Image d .ext n (p.c.residual H) S)) (ℓ : ℝ) :
    Ev (∀ z, punct d z → ∀ θ, (S ℓ).2 (z,θ) = 0) := by
  filter_upwards [im,a.quiet,a.target] with _ i q t z hz θ
  refine congrFun ((i.wave _ _ hz).unique (Trace.trace_zero_iff.mpr ?_)) ℓ
  exact (t _ hz.1).congr' fun _ ↦ (q.checks _ _ _ θ).symm

lemma trial : p.Trial d .nonlinear 0 0 H :=
  ⟨a.fit,by simp,by simp⟩

lemma vigil (o : Ev (At d .ext (n+1) (p.c.residual H))) :
    p.Vigil d .nonlinear n 0 0 H :=
  ⟨a.trial,a.pos,o,a.order,by simp⟩

lemma dry (o : Ev (Order d (n+1) (p.c.residual H))) : p.Dry d (n+1) H := by
  refine ⟨⟨a.trial,Nat.le.step a.row,by simp,.zero _,
    o.mono (fun o ↦ ⟨o,by simp,by simp⟩),?_,fun h ↦ by have := a.row; omega⟩,
    a.tweak,a.quiet⟩
  filter_upwards [a.quiet] with _ q z _ θ
  exact Weak.zero.congr' fun b ↦ by simp [early,note,song,q b]

lemma add [Reduced.ReducedAPI] {D : Hy Story} (g : p.Hall d) (v : p.Bolt d n D)
    (h : Ev (Recluse D)) : p.ClearAir d n (H+D) := by
  have e : Ev ((fun b ↦ ((H + D) b).1) = fun b ↦ (H b).1) :=
    h.mono fun h ↦ funext fun b ↦ by simp [(h b).1]
  refine ⟨a.row,a.fit.add v.fit,parade g a.fit a.order a.pos v.shift,?_,
    a.tweak.congr (e.mono Eq.symm),?_⟩
  · filter_upwards [a.quiet,h] with _ q h b
    simp [q b,(h b).2]
  · filter_upwards [a.target,e] with _ t e
    rwa [e]

end Pier.ClearAir

/-! ## Exterior phase ticket -/

def phaseOnly (ψ : Phases) : OrderForm := ⟨0,0,ψ⟩

def pen (n : ℕ) (ψ : Phases) := press n (phaseOnly ψ)

def Cove.parcel (c : Cove) (d : ℝ) (n : ℕ) (R : Res) : Phases :=
  if Even n then fun i ↦ c.follow i d (-R.1 i) else 0

lemma pen_recluse (n ψ) : Recluse (pen n ψ) := by
  intro b
  have u : pressMean (phaseOnly ψ) b = 0 := by funext; simp [pressMean,phaseOnly]
  simp [pen,press,pulse,hum,u]

lemma pen_zero (n) : pen n 0 = 0 := by
  funext b
  have h := pen_recluse n 0 b
  refine Prod.ext h.1 (Prod.ext ?_ h.2)
  funext i z
  simp [pen,press,pulse,hum,pressPhase,phaseOnly]

namespace Pier

structure Postage (p : Pier) (d : ℝ) (n : ℕ) (R : Hy Res) (ψ : Hy Phases) : Prop where
  phase (i) : Axis p.cost d (fun z ↦ ψ i z / rz z)
  satisfies (i) : Ev (∀ z, punct d z → p.c.phaseOp i (ψ i) z = -R.1 i z)
  odd : Odd n → Ev (ψ = 0)

variable {R : Hy Res} {ψ : Hy Phases}

lemma postage [Passages] (g : p.Hall d) (r : p.OuterSource d n R) :
    p.Postage d n R (p.c.parcel d n R) := by
  by_cases e : Even n
  · simp only [parcel,e,ite_true]
    exact ⟨fun i ↦ (Passages.solve i g.core g.range (r.phase i).neg).1,
      fun i ↦ (Passages.solve i g.core g.range (r.phase i).neg).2.1,by simp [e]⟩
  · simp only [parcel,e,ite_false]
    refine ⟨fun _ ↦ by simp; exact .zero, fun i ↦ ?_, fun _ ↦ .of_forall rfl⟩
    filter_upwards [r.parity] with _ r z hz
    have k : grad (0 : PhaseFn) (p.c.chart z) = 0 := by funext; simp [grad,pd]
    simp [Cove.phaseOp,Cove.D,k,r.odd (Nat.not_even_iff_odd.mp e) i z hz]

namespace Postage

variable (s : p.Postage d n R ψ)
include s

lemma form : p.InOrder d 0 (phaseOnly ψ) where
  clear _ _ := .zero
  halo := ⟨.zero,fun _ _ _ ↦ .of_forall rfl⟩
  face _ _ := .zero
  phase i := by simpa [phaseOnly] using s.phase i

lemma bolt (hn : 2 ≤ n) : p.Bolt d n (pen n ψ) := by
  rcases Nat.even_or_odd n with e|o
  · exact s.form.free hn e
  · exact Bolt.zero.congr ((s.odd o).mono fun e ↦ by rw [e,pen_zero])

variable [Reduced.ReducedAPI] [Passages]

lemma solves (g : p.Hall d) (a : p.ClearAir d n H)
    (m : Ev (∀ z, punct d z → ∀ θ, R.2 (z,θ) = 0)) :
    Ev (p.c.Solves d False False n H (pen n ψ) (debit R)) := by
  have v := s.bolt a.row
  have u : Ev (∀ i z, punct d z → p.c.phaseOp i (ψ i) z = -R.1 i z) :=
    eventually_all.mpr fun i ↦ s.satisfies i
  filter_upwards [s.form.swing g a.fit v.fit.reg,Reg.runs g v.shift,m,u,
    g.shell,a.fit.first.runs g] with _ t v m u g x
  refine ⟨v.soft,Image.cover t ?_ ?_, x.variation g v _,False.elim⟩
  · intro z hz i _
    change p.c.eikOp i (phaseOnly ψ).u (ψ i) z = _
    simp [eikOp,h_eq,u i z hz,phaseOnly,OrderForm.u]
  · intro z hz _
    convert! Slack.zero using 1
    funext θ
    rw [emanate_order,m z hz,add_zero]
    simp only [phaseOnly,OrderForm.u,add_zero]
    exact mean_zero ..

end Postage

end Pier

/-! ## Reassembly and finishing -/

variable {m : ℕ}

def mail (n : ℕ) (x : Fin (m+1) → Phases) : Amendment :=
  ⟨logmix (pen n ∘ x),pmix x⟩

def tagLog (n : ℕ) (φ : ℝ → Phases) : Story :=
  fun b ↦ (0,b^n • φ (Real.log b),0)

lemma tag_mail (n) (x : Fin (m+1) → Phases) :
    tagLog n (mail n x).ψ = logmix (fun i ↦ outerMean n (phaseOnly (x i))) := by
  funext b
  let L : Phases →ₗ[ℝ] State :=
    { toFun := fun ψ ↦ outerMean n (phaseOnly ψ) b
      map_add' := by intros; simp [outerMean,note,phaseOnly,OrderForm.u,smul_add]
      map_smul' := by intros; simp [outerMean,note,phaseOnly,OrderForm.u,smul_comm (b^n)] }
  refine Eq.trans ?_ (map_pmix L x (Real.log b))
  simp [tagLog,mail,L,outerMean,note,phaseOnly,OrderForm.u]

def Cove.sendMail (c : Cove) (d : ℝ) (n : ℕ) (H : Story) :=
  let S := Pier.still .ext d (1/2) n (c.residual H)
  let m := standardIndex fun m ↦ P1 m S
  mail n (fun i : Fin (m+1) ↦ c.parcel d n (S i.val))

namespace Pier

structure Letter (p : Pier) (d : ℝ) (n : ℕ) (H : Hy Story) (y : Hy Amendment) : Prop where
  bolt : p.Bolt d n y.D
  outer : Ev (At d .ext (n+1) (p.c.residual (H + y.D)))
  recluse : Ev (Recluse y.D)
  seen : p.Seen d y.D (tagLog n y.ψ)
  poly : ∃ m : ℕ, Ev (P1 m y.ψ)
  phase (ℓ : ℝ) (i) : Axis p.cost d (y.ψ ℓ i)
  odd : Odd n → Ev (y.ψ = 0)

variable [Passages] [Reduced.ReducedAPI]

lemma lettering (g : p.Hall d) (a : p.ClearAir d n H)
    {S : Hy (ℝ → Res)} (im : Ev (Image d .ext n (p.c.residual H) S))
    (poly : Ev (P1 m S)) (x : Hy (Fin (m+1) → Phases))
    (s : ∀ i : Fin (m+1), p.Postage d n (S i.val) (x i))
    {y : Hy Amendment} (e : Ev (y = mail n x)) :
    p.Letter d n H y := by
  let D : Hy (Fin (m+1) → Story) := pen n ∘ x
  have w : p.Bolt d n (logmix D) :=
    ⟨shift_rule.log (fun i ↦ ((s i).bolt a.row).shift),
      fit_rule.log (fun i ↦ ((s i).bolt a.row).fit)⟩
  have v : Ev (logmix D = y.D) := e.mono fun e ↦ by rw [e]; rfl
  refine ⟨w.congr v, ?_, v.mono (fun v ↦ v ▸ Recluse.log (fun i ↦ pen_recluse _ _)),
    (Seen.log (fun i ↦ (s i).form.seen n)).congr v (e.mono fun e ↦ by rw [e,tag_mail]),
    ⟨_,e.mono fun e ↦ by rw [e]; exact pmix_poly _⟩,?_,?_⟩
  · have l : Ev (∀ i : Fin (m+1), p.c.Solves d False False n H (D i) (debit (S i.val))) :=
      eventually_all.mpr fun i ↦ (s i).solves g a (a.muted im _)
    filter_upwards [l,poly,v,g.shell,a.order,a.fit.first.runs g,im,Reg.runs g w.shift]
      with _ l poly v g o r im w
    rw [← v]
    have u := Solves.mix g r (poly.map credit).neg (fun i ↦ debit_eq _ ▸ l i)
    exact (r.replay g a.pos w ⟨im,o .int,False.elim⟩ u.aim).outer.next
  · intro ℓ j
    refine (Axis.sum (t := Finset.univ) (fun i _ ↦ (Axis.standard (P1.pw m i.val ℓ)).smul
      ((s i).form.axis g j))).congr ?_
    filter_upwards [e] with _ e z _
    rw [e]
    simp [phaseOnly,mail,pmix,Finset.sum_apply]
  · intro o
    have z : Ev (∀ i, x i = 0) := eventually_all.mpr fun i ↦ (s i).odd o
    filter_upwards [e,z] with _ e z
    funext ℓ
    simp [e,mail,pmix,z]

lemma ClearAir.letter (g : p.Hall d) (a : p.ClearAir d n H) :
    p.Letter d n H (p.c.sendMail d n H) := by
  let S : Hy (ℝ → Res) := still .ext d (1/2) n (p.c.residual H)
  obtain ⟨k,i,p₀,r⟩ := a.trial.valid.extract_outer g a.order
  obtain ⟨m,w,v⟩ := standard_index (P := fun m ↦ P1 m S) ⟨k,p₀⟩
  refine lettering g a i w (fun j : Fin (m+1) ↦ p.c.parcel d n (S j.val))
    (fun j ↦ postage g (r _)) ?_
  filter_upwards [v] with _ v
  rw [← v]; rfl

end Pier

def postscript (f : ℝ → MeanFn) (y : Amendment) (q : Message) : Amendment :=
  ⟨hum f 0 + y.D + q.D, y.ψ⟩

def Bed.amend [JointSolver] (w : Bed) (d e : ℝ) (n : ℕ) (H : Story) (f : ℝ → MeanFn) :=
  let y := w.c.sendMail d n (H + hum f 0)
  postscript f y (w.gather true d e n (w.c.residual (H + hum f 0 + y.D)))

namespace Pier

variable [Reduced.ReducedAPI]

lemma Letter.post (g : p.Tighten d e) (a : p.ClearAir d n (H + hum f 0))
    (v : p.Shift d n (hum f 0)) {y : Hy Amendment} {q : Hy Message}
    (l : p.Letter d n (H + hum f 0) y)
    (w : p.Sewn e .nonlinear n 0 0 (H + hum f 0 + y.D) q)
    (r : Ev (Recluse q.D ∧ q.B = 0)) :
    p.Amends e n H f (postscript f y q) := by
  have a' := a.add g.hall l.bolt l.recluse
  have b := (a'.mono g.lt.le).add g.inner w.curtain.bolt (r.mono And.left)
  refine ⟨(b.dry w.through).congr (.of_forall (by intro; simp [postscript,add_assoc])),
    ((v.add l.bolt.shift).mono g.lt.le).add w.curtain.bolt.shift, ?_,?_, l.poly,
    fun ℓ i ↦ (l.phase ℓ i).mono g.lt.le,l.odd⟩
  · filter_upwards [l.recluse,r] with _ s r b
    simp [postscript,hum,(s b).1,(r.1 b).1]
  · refine (((Seen.refl (hum f 0)).add (l.seen.mono g.lt.le)).add w.curtain.seen).congr
      (.of_forall rfl) ?_
    filter_upwards [r] with _ r
    funext
    simp [postscript,hum,tagLog,r.2,replay_zero]

theorem passive [Passages] [Transit] [BandTheory] [LeakagePlus] [JointSolver] [JointTheory]
    (g : p.Tighten d e) (a : p.Dry d n H) (h : Tweak p.ω (dia d) n @f)
    (t : Ev (p.c.meanTarget d (n+1) (fun b ↦ (H b).1 + f b))) :
    p.Amends e n H f (p.bed.amend d e n H f) := by
  have b := a.start g.hall h t
  have l := b.letter g.hall
  have c := b.add g.hall l.bolt l.recluse
  have w := (c.vigil l.outer).last g (s := true) (fun _ ↦ c.bare g.hall)
  exact l.post g b (h.bolt b.row).shift w.1 (.of_forall (Bed.recluse ..))

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
