module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.PrioriEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Pulse


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Amplification

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

/-! ## The late iteration -/

section Prediction
variable [Scale]

variable [p : Params]

def overwrite (b : Program) (z : Edge) (f : Row) :=
  f + b.d.spread (z - b.Z f)

/-- Like the direct step, overwriting the projection. -/
def redo (b : Program) (a : 𝓡) (f : Row) (g v : Cloth 𝓒) (t : 𝓡) :=
  overwrite b (b.center 0 a f g v t) (step b.c b.q a f g v t)

lemma spread_zero (d : Pulse) : d.spread 0 = 0 := by funext y; simp [Pulse.spread]

lemma spread_sub (d : Pulse) (z z') : d.spread z - d.spread z' = d.spread (z - z') := by
  funext y
  simp only [Pi.sub_apply, Pulse.spread, map_sub]
  ring

variable {b : Program} {I : Set 𝓡} {a t : 𝓡} {f k : Row}
  {g v v' : Cloth 𝓒} {M : ℝ}

lemma overwrite_sub (b : Program) (hf : Loop f) (hk : Loop k) (z z') :
    overwrite b z f - overwrite b z' k =
      overwrite b (z - z') (f - k) := by
  unfold overwrite
  rw [add_sub_add_comm, spread_sub, sub_sub_sub_comm z, b.z_sub hf hk]

lemma overwrite_self (b : Program) (f) :
    overwrite b (b.Z f) f = f := by rw [overwrite, sub_self, spread_zero, add_zero]

structure Session (b : Program) (I : Set 𝓡) (a : 𝓡) (f : Row)
    (g : Cloth 𝓒) : Prop extends Late b I, Clear b where
  mem : a ∈ I
  initial : Loop f
  source : Wrap I g

variable [Separated p]

lemma z_overwrite (h : b.d.OK) (hc : Clear b)
    (hf : Loop f) (z) : b.Z (overwrite b z f) = z := by
  have sz y : b.Z (b.d.spread y) = y := by
    rw [Program.Z, hc.shift, h.Z_spread]
  rw [overwrite, b.z_add hf (b.d.spread_loop _), sz, add_sub_cancel]

namespace Session
variable (h : Session b I a f g)
include h

omit [Separated p] in
lemma raw (hv : Wrap I v) : Wrap I (step b.c b.q a f g v) :=
  h.step_wrap h.mem h.initial h.source hv

lemma observation (hv : Wrap I v) (ht : t ∈ I) :
    b.Z (redo b a f g v t) = b.center 0 a f g v t :=
  z_overwrite h.pulse h.toClear ((h.raw hv).loop ht) _

lemma fixed (hv : Ray b.c b.q 0 I g v) (ha : v a = f) :
    EqOn v (redo b a f g v) I := by
  intro t ht
  rw [redo, ← ha, ← h.prediction h.fog h.mem hv ht (.inr rfl),
    ← hv.fixed h.ord h.mem ht, overwrite_self]

lemma trace (hv : Wrap I v) (ht : t ∈ I) :
    CTraj (fun u z => b.T.gen b.s 0 u z + b.src g v u)
      (b.center 0 a f g v) (uIcc a t) :=
  (h.stable h.fog h.mem ht (.inr rfl)).duhamel_traj
    ((h.ni_src h.source hv).mono (h.ord.uIcc_subset h.mem ht)) _

/-- At a fixed point the overwriting is a no-op: predicted observation
and observation of raw step agree (compare derivatives). -/
lemma solves (hv : Wrap I v) (he : EqOn v (redo b a f g v) I) :
    Ray b.c b.q 0 I g v ∧ v a = f := by
  refine h.ray_of_fixed h.mem h.source hv (fun t ht => ?_)
  have ht' := h.trace hv ht
  have sub := h.ord.uIcc_subset h.mem ht
  let rhs u := b.Z (b.c.drive b.q v u + g u)
  have e₁ := intervalIntegral_eq_sub ((b.ni_z (h.raw hv)).mono sub) (f := rhs)
    (fun _ hu => (b.derive_z h.ord (h.raw hv) ((h.drive hv).add h.source)
      (fun _ h' y => h.deriv_step h.mem h.source hv f h' y) (sub hu)).mono sub)
  have e₂ := intervalIntegral_eq_sub ht'.ni (f := rhs) (fun u hu =>
    (ht'.deriv u hu).congr_deriv (by
      have obs : b.Z (v u) = b.center 0 a f g v u :=
        (congrArg b.Z (he (sub hu))).trans (h.observation hv (sub hu))
      unfold rhs
      rw [← obs, Program.src, Program.defect, b.z_add ((h.drive hv).loop (sub hu))
        (h.source.loop (sub hu))]
      rw [Line.drive_eq]
      abel))
  have z : b.center 0 a f g v a = b.Z f := by simp [Program.center]
  rw [e₂, z, step_start, sub_left_inj] at e₁
  rw [he ht, redo, e₁, overwrite_self]

omit [Separated p] in
lemma src_sub (hv : Wrap I v) (hv' : Wrap I v') (ht : t ∈ I) :
    b.src g v t - b.src g v' t = b.src 0 (v - v') t := by
  have hr : Ready b.d.bed (b.s t) b.q := h.at_time ht
  unfold Program.src Program.defect
  rw [add_sub_add_left_eq_sub, Pi.zero_apply, b.z_zero, zero_add,
    Pi.sub_apply, hr.sub (hv.loop ht) (hv'.loop ht),
    b.z_sub (hr.loop (hv.loop ht)) (hr.loop (hv'.loop ht)),
    b.z_sub (hv.loop ht) (hv'.loop ht)]
  have sub (x y) : b.T.gen b.s 0 t (x - y) =
      b.T.gen b.s 0 t x - b.T.gen b.s 0 t y := by
    rw [eq_sub_iff_add_eq, ← Tone.gen_add, sub_add_cancel]
  rw [sub, sub_sub_sub_comm]

lemma center_sub (hv : Wrap I v) (hv' : Wrap I v') (ht : t ∈ I) :
    b.center 0 a f g v t - b.center 0 a f g v' t =
      b.center 0 a 0 0 (v - v') t := by
  have H := h.stable h.fog h.mem ht (.inr rfl)
  have sub := h.ord.uIcc_subset h.mem ht
  have ni {v} (hv : Wrap I v) :=
    H.niOn_cflow .id (.const _) ((h.ni_src h.source hv).mono sub)
      (fun _ hu => hu) (fun _ _ => right_mem_uIcc)
  have z : cflow (b.T.gen b.s 0) a t 0 = 0 := by simpa using H.cflow_sub 0 0
  unfold Program.center
  rw [add_sub_add_left_eq_sub, b.z_zero, z, zero_add,
    ← intervalIntegral_sub (ni hv) (ni hv')]
  refine intervalIntegral_congr fun u hu => ?_
  rw [← (H.right hu).cflow_sub, h.src_sub hv hv' (sub hu)]

end Session

lemma overwrite_price (b : Program) {z : Edge}
    (hz : ‖z‖ ≤ M) (hf : Loop f) (hb : ∀ y, ‖f y‖ ≤ M) (y) :
    ‖overwrite b z f y‖ ≤ cap 701 * M := by
  have pz : ‖b.Z f‖ ≤ M := b.d.Z_norm hf.ni hb _
  rw [overwrite, Pi.add_apply]
  trop [hb y, hz, pz, b.d.spread_norm (z - b.Z f) y]

/-- The projection and full-row bounds have to be iterated together. -/
def Both (b : Program) (I : Set 𝓡) (a : 𝓡) (v : Cloth 𝓒) (M : ℝ) :=
  Price b I a v (cap 710 * M) ∧ TipPrice b I a v M

lemma both_of_within (hv : Wrap I v) (hb : Within I v M) :
    Both b I a v M := by
  constructor
  · exact price_within fun t ht y => by trop [hb t ht y]
  · intro t ht
    have z : ‖b.Z (v t)‖ ≤ M := b.d.Z_norm (hv.loop ht).ni (hb t ht) _
    trop [z]

namespace Session
variable (h : Session b I a f g)
include h

/-- Contracting in a norm combining the two prices. -/
lemma contract (hv : Wrap I v) (hv' : Wrap I v') (nn : 0 ≤ M)
    (hp : Both b I a (v - v') M) :
    Both b I a (redo b a f g v - redo b a f g v') (M * ratio) := by
  have hu : Wrap I (v - v') := hv.sub hv'
  have obs t (ht : t ∈ I) :
      ‖b.center 0 a f g v t - b.center 0 a f g v' t‖ ≤ M * ratio * b.T.cost a t := by
    rw [h.center_sub hv hv' ht]
    refine (h.center_price h.fog h.mem ht (.inr rfl) (Loop.const 0) wrap_zero hu
      (F := 0) (G := 0) (by simp) (by simp [Price]) hp.1).trans ?_
    unfold ratio; trop [nn]
  constructor
  · intro t ht y
    have hb (z) : ‖(step b.c b.q a f g v t - step b.c b.q a f g v' t) z‖ ≤
        cap 705 * M * b.T.cost a t := by
      rw [← Pi.sub_apply, h.step_sub h.mem h.source hv hv' f ht, L, one_smul]
      refine norm_intervalIntegral_le_short (((h.drive hu).time z).mono (h.ord.uIcc_subset h.mem ht))
        (short_norm (h.short a h.mem t ht)) (fun _ hr =>
          (h.motion_price hu hp.1 hp.2 h.mem ht hr z).trans ?_)
      trop [nn]
    have l := (h.raw hv).loop ht
    have l' := (h.raw hv').loop ht
    rw [Pi.sub_apply, redo, redo, overwrite_sub b l l']
    refine (overwrite_price b ((obs t ht).trans ?_) (l.sub l') hb y).trans ?_
    all_goals unfold ratio; trop [nn]
  · intro t ht
    have loop {v} (hv : Wrap I v) : Loop (redo b a f g v t) :=
      ((h.raw hv).loop ht).add (b.d.spread_loop _)
    rw [Pi.sub_apply, b.z_sub (loop hv) (loop hv'), h.observation hv ht, h.observation hv' ht]
    exact obs t ht

lemma base (pf : ∀ y, ‖f y‖ ≤ M) (pg : Within I g M) :
    Within I (redo b a f g 0) (cap 901 * M) := by
  intro t ht y
  have nn := within_nonneg pg h.mem
  have z : ‖b.center 0 a f g 0 t‖ ≤ M * b.T.cost a t := by
    apply (h.center_price h.fog h.mem ht (.inr rfl) h.initial h.source wrap_zero pf
      (price_within pg) (V := 0) (by simp [Price])).trans
    trop [nn]
  refine (overwrite_price b z ((h.raw wrap_zero).loop ht)
    (fun y => (h.step_zero h.mem h.source ht (short_norm (h.short a h.mem t ht)) pg pf y).trans
      (by trop [nn])) y).trans ?_
  trop [nn]
end Session

end Prediction

/-! ## Near-internality for parameter families -/

open Function (uncurry)
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] {V : Set Y}

/-- A nearly internal variable with a specified range. -/
structure Var (V : Set Y) (U : Set X) (x : Y → X) : Prop where
  ni : NearlyInternalOn x V
  mem : MapsTo x V U

variable {x : Y → X}

lemma Var.comp {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {W : Set Z}
    {y : Z → Y} (hx : Var V U x) (hy : Var W V y) :
    Var W U (fun p => x (y p)) :=
  ⟨hx.ni.comp hy.ni hy.mem, fun _ h => hx.mem (hy.mem h)⟩

lemma fst : Var (U ×ˢ V) U Prod.fst := ⟨NearlyInternalOn.id.fst, fun _ h => h.1⟩

lemma snd : Var (U ×ˢ V) V Prod.snd := ⟨NearlyInternalOn.id.snd, fun _ h => h.2⟩

lemma var_id : Var U U id := ⟨.id, fun _ h => h⟩

variable [Scale] {I : Set 𝓡}

lemma intervalIntegral_rect [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {a t : X → 𝓡} {f : X → 𝓡 → Y} (ha : Var U I a) (ht : Var U I t)
    (hi : ∀ i ∈ U, I.OrdConnected) (hf : NearlyInternalOn (uncurry f) (U ×ˢ I)) :
    NearlyInternalOn (fun i => intervalIntegral (a i) (t i) (f i)) U :=
  NearlyInternalOn.ci (hf.mono fun _ h =>
    ⟨h.1, (hi _ h.1).uIcc_subset (ha.mem h.1) (ht.mem h.1) h.2⟩) ha.ni ht.ni

/-- Row family, jointly nearly internal. -/
def RowNI (U : Set X) (f : X → Row) :=
  NearlyInternalOn (uncurry f) (U ×ˢ univ)

variable {f : X → Row} {a : X → 𝓡} {g v : X → Cloth 𝓒} {y t : Y → 𝓡}

lemma RowNI.pull (hf : RowNI U f) (hx : Var V U x) (hy : NearlyInternalOn y V) :
    NearlyInternalOn (fun p => f (x p) (y p)) V :=
  NearlyInternalOn.comp hf (hx.ni.prod hy) fun _ h => ⟨hx.mem h, trivial⟩

lemma RowNI.change (hf : RowNI U f) (hx : Var V U x) : RowNI V (fun p => f (x p)) :=
  hf.pull (hx.comp fst) NearlyInternalOn.id.snd

lemma eval (hv : Joint U I v) (hx : Var V U x) (ht : Var V I t) (hy : NearlyInternalOn y V) :
    NearlyInternalOn (fun p => v (x p) (t p) (y p)) V :=
  NearlyInternalOn.comp hv (hx.ni.prod (ht.ni.prod hy)) fun _ h => ⟨hx.mem h, ht.mem h, trivial⟩

lemma scan (hv : Joint U I v) (hx : Var V U x) (ht : Var V I t) :
    RowNI V (fun p => v (x p) (t p)) :=
  eval hv (hx.comp fst) (ht.comp fst) NearlyInternalOn.id.snd

variable [p : Params] {d : X → Pulse}

lemma send (h : Sent d U) (hx : Var V U x) : Sent (fun p => d (x p)) V :=
  ⟨h.ni.comp hx.ni hx.mem, fun _ hp => h.ok _ (hx.mem hp)⟩

omit [Params] in
private lemma quotient {r : X → 𝓒} (h : NearlyInternalOn r U) (z : 𝓒) :
    NearlyInternalOn (fun i => r i / z) U := by
  simp only [div_eq_mul_inv]; exact h.mul (.const _)

lemma ni_spread {z : X → Edge} {y : X → 𝓡} (h : Sent d U) (hz : NearlyInternalOn z U)
    (hy : NearlyInternalOn y U) :
    NearlyInternalOn (fun i => (d i).spread (z i) (y i)) U :=
  ((h.mask hy _).ofReal.mul (quotient hz.fst _)).add
    ((h.mask hy _).ofReal.mul (quotient hz.snd _))

lemma observe (h : Sent d U) (hf : RowNI U f) (ρ) :
    NearlyInternalOn (fun i => (d i).Z ρ (f i)) U :=
  ni_Z (fun i => (send h fst).bump NearlyInternalOn.id.snd i) hf _

lemma ni_K {s : X → State} {q : Pitch} {y : X → 𝓡}
    (h : Sent d U) (ns : NearlyInternalOn s U) (hs : ∀ i ∈ U, (s i).1.Pos)
    (hq : 0 < q.ν) (hf : RowNI U f) (hy : NearlyInternalOn y U) :
    NearlyInternalOn (fun i => K (d i).bed (s i) q (f i) (y i)) U := by
  have r {σ} (hσ : sign σ) :=
    ni_R (b := fun i => (d i).bed) (g := fun i => (d i).bed.charge (f i))
      ((send h fst).P NearlyInternalOn.id.snd) ns hs hq hσ
      (((send h fst).edge NearlyInternalOn.id.snd).smul hf) hy
  exact (NearlyInternalOn.const _).mul (ns.fst.snd.smul (quotient ((r sign_pos).add (r sign_neg)) _))

/-- A family of programs, pitch fixed. -/
structure ProgramFamily (X : Type) where
  d : X → Pulse
  s : X → Path
  q : Pitch
  m : 𝓡

def ProgramFamily.atIndex (b : ProgramFamily X) (i : X) : Program :=
  ⟨b.d i, b.s i, b.q, b.m⟩

instance : CoeFun (ProgramFamily X) (fun _ => X → Program) := ⟨ProgramFamily.atIndex⟩

structure CoeffNI (b : ProgramFamily X) (U : Set X) (I : Set 𝓡) : Prop where
  sent : Sent b.d U
  path : NearlyInternalOn (uncurry b.s) (U ×ˢ I)

variable {b : ProgramFamily X}

namespace CoeffNI
variable (h : CoeffNI b U I)
include h

lemma tone : NearlyInternalOn (fun i => (b i).T) U :=
  h.sent.ni.fst.prod (h.sent.ni.snd.fst.prod (.const (b.m, b.q.ν / mu)))

lemma state (hx : Var V U x) (ht : Var V I t) :
    NearlyInternalOn (fun p => (b (x p)).s (t p)) V :=
  h.path.comp (hx.ni.prod ht.ni) fun _ hp => ⟨hx.mem hp, ht.mem hp⟩

section
variable (line : ∀ i ∈ U, Line (b i).c b.q I)
include line

lemma motion (hv : Joint U I v) (hx : Var V U x) (ht : Var V I t) (hy : NearlyInternalOn y V) :
    NearlyInternalOn (fun p => (b (x p)).c.drive b.q (v (x p)) (t p) (y p)) V := by
  by_cases e : U.Nonempty
  · exact ni_K (d := fun p => b.d (x p)) (s := fun p => b.s (x p) (t p))
      (send h.sent hx) (h.state hx ht)
      (fun _ hp => (line _ (hx.mem hp)).pos _ (ht.mem hp))
      (line _ e.choose_spec).pitch (scan hv hx ht) hy
  exact (NearlyInternalOn.const 0).congr fun _ hp => (e ⟨_, hx.mem hp⟩).elim

lemma drive (hv : Joint U I v) :
    Joint U I (fun i => (b i).c.drive b.q (v i)) :=
  h.motion line hv fst ⟨NearlyInternalOn.id.snd.fst, fun _ p => p.2.1⟩ NearlyInternalOn.id.snd.snd

lemma raw (ha : Var U I a) (hf : RowNI U f)
    (hg : Joint U I g) (hv : Joint U I v) :
    Joint U I (fun i => step (b i).c b.q (a i) (f i) (g i) (v i)) := by
  refine (hf.pull fst NearlyInternalOn.id.snd.snd).add (intervalIntegral_rect (ha.comp fst)
    ⟨NearlyInternalOn.id.snd.fst, fun _ hp => hp.2.1⟩ (fun _ hp => (line _ hp.1).ord) ?_)
  exact (h.motion line hv (fst.comp fst) snd NearlyInternalOn.id.fst.snd.snd).add
    (eval hg (fst.comp fst) snd NearlyInternalOn.id.fst.snd.snd)
end

lemma view (hv : Joint U I v) (hx : Var V U x) (ht : Var V I t) :
    NearlyInternalOn (fun p => (b (x p)).Z (v (x p) (t p))) V :=
  observe (send h.sent hx) (scan hv hx ht) b.q.ρ

lemma replace {z : Y → Edge} (hx : Var V U x) (ht : Var V I t)
    (hy : NearlyInternalOn y V) (hz : NearlyInternalOn z V) (hv : Joint U I v) :
    NearlyInternalOn (fun p => overwrite (b (x p)) (z p) (v (x p) (t p)) (y p)) V :=
  (eval hv hx ht hy).add
    (ni_spread (d := fun p => b.d (x p)) (send h.sent hx) (hz.sub (h.view hv hx ht)) hy)

variable [Separated p] (late : ∀ i ∈ U, Late (b i) I) {z : Y → Edge}
include late

lemma gen (hx : Var V U x) (ht : Var V I t) (hz : NearlyInternalOn z V) :
    NearlyInternalOn (fun p => (b (x p)).T.gen (b (x p)).s 0 (t p) (z p)) V :=
  Tone.ni_gen (h.tone.comp hx.ni hx.mem) (h.state hx ht)
    (fun _ hp => (late _ (hx.mem hp)).tone)
    (fun _ hp => (late _ (hx.mem hp)).pos _ (ht.mem hp)) (.const 0) hz

lemma src (hg : Joint U I g) (hv : Joint U I v)
    (hx : Var V U x) (ht : Var V I t) :
    NearlyInternalOn (fun p => (b (x p)).src (g (x p)) (v (x p)) (t p)) V :=
  (h.view hg hx ht).add
    ((h.view (h.drive (fun i hi => (late i hi).toLine) hv) hx ht).sub
      (h.gen late hx ht (h.view hv hx ht)))

variable (clear : ∀ i ∈ U, Clear (b i))
include clear

lemma flow {r : Y → 𝓡} (hx : Var V U x) (hr : Var V I r) (ht : Var V I t)
    (hz : NearlyInternalOn z V) :
    NearlyInternalOn (fun p => cflow ((b (x p)).T.gen (b (x p)).s 0) (r p) (t p) (z p)) V := by
  refine NearlyInternalOn.cflow ?_ hr.ni ht.ni hz fun p hp =>
    ((late _ (hx.mem hp)).stable (clear _ (hx.mem hp)).fog
      (hr.mem hp) (ht.mem hp) (.inr rfl)).good _
  refine h.gen late (hx.comp ⟨NearlyInternalOn.id.fst, fun _ hp => hp.1⟩)
    ⟨NearlyInternalOn.id.snd.fst, fun _ hp => ?_⟩ NearlyInternalOn.id.snd.snd
  exact (late _ (hx.mem hp.1)).ord.uIcc_subset (hr.mem hp.1) (ht.mem hp.1) hp.2

variable (ha : Var U I a) (hf : RowNI U f) (hg : Joint U I g) (hv : Joint U I v)
include ha hf hg hv

lemma center (hx : Var V U x) (ht : Var V I t) :
    NearlyInternalOn (fun p => (b (x p)).center 0 (a (x p)) (f (x p)) (g (x p)) (v (x p)) (t p)) V :=
  (h.flow late clear hx (ha.comp hx) ht
    (observe (send h.sent hx) (hf.change hx) b.q.ρ)).add
    (intervalIntegral_rect (ha.comp hx) ht (fun _ hp => (late _ (hx.mem hp)).ord)
      (h.flow late clear (hx.comp fst) snd (ht.comp fst)
        (h.src late hg hv (hx.comp fst) snd)))

lemma adjusted : Joint U I (fun i => redo (b i) (a i) (f i) (g i) (v i)) := by
  have act := h.raw (fun i hi => (late i hi).toLine) ha hf hg hv
  exact h.replace fst (fst.comp snd) NearlyInternalOn.id.snd.snd
    (h.center late clear ha hf hg hv fst (fst.comp snd)) act

end CoeffNI

section Single
variable {b : Program} {a : 𝓡} {f : Row} {g : Cloth 𝓒}

def fixedProgram (b : Program) : ProgramFamily 𝓡 :=
  ⟨fun _ => b.d, fun _ => b.s, b.q, b.m⟩

lemma coeff_fixed (line : Line b.c b.q I) (ok : b.d.OK) :
    CoeffNI (fixedProgram b) univ I :=
  ⟨⟨.const _, fun _ _ => ok⟩, line.ni.liftRight⟩

variable [Separated p]

namespace Session
variable (h : Session b I a f g)
include h

lemma adjusted : MapsTo (redo b a f g) {v | Wrap I v} {v | Wrap I v} := by
  intro v hv
  have j := (coeff_fixed h.toLine h.pulse).adjusted (fun _ _ => h.toLate)
    (fun _ _ => h.toClear) ⟨.const a, fun _ _ => h.mem⟩
    (f := fun _ => f) (g := fun _ => g) (v := fun _ => v)
    h.initial.ni.liftRight h.source.ni.liftRight hv.ni.liftRight
  exact ⟨NearlyInternalOn.holdLeft j (mem_univ 0),
    fun t ht => (((h.raw hv).loop ht).add (b.d.spread_loop _)).periodic⟩

/-- Geometric decay with respect to the unweighted bounds. -/
lemma iterates :
    Iterates I (redo b a f g) (cap 901) ratio := by
  refine ⟨ratio_ok, h.adjusted, ?_⟩
  intro v v' M hv hv' hb n
  have hp := within_nonneg hb h.mem
  let F := redo b a f g
  have wrap n := MapsTo.iterate h.adjusted n
  have both : Both b I a (F^[n] v - F^[n] v') (M * ratio ^ n) := by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact both_of_within (hv.sub hv') hb
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      exact h.contract (wrap _ hv) (wrap _ hv') (by unfold ratio; positivity) ih
  intro t ht y
  exact (both.1 t ht y).trans (by trop [hp, pow_pos ratio_ok.1 n])

end Session
end Single

/-! ## Family Cauchy problems -/

section
omit [Params]

structure Seed (U : Set X) (f : X → Row) : Prop where
  ribbon : RowNI U f
  loop : ∀ i ∈ U, Loop (f i)
  bdd : ∃ M, ∀ i ∈ U, ∀ y, ‖f i y‖ ≤ M

lemma seed_cut (hv : Bundle U I v) (ha : Var U I a) :
    Seed U (fun i => v i (a i)) := by
  obtain ⟨M, hM⟩ := hv.bdd
  exact ⟨scan hv.joint var_id ha, fun i hi => (hv.wrap i hi).loop (ha.mem hi),
    M, fun i hi => hM i hi _ (ha.mem hi)⟩

lemma common (hf : Seed U f) (hg : Bundle U I g) :
    ∃ M, (∀ i ∈ U, ∀ y, ‖f i y‖ ≤ M) ∧ ∀ i ∈ U, Within I (g i) M := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨max C D, fun i hi y => le_max_of_le_left (hC i hi y),
    fun i hi t ht y => le_max_of_le_right (hD i hi t ht y)⟩

lemma restrict (hv : Bundle U I v) {J} (sub : J ⊆ I) : Bundle U J v := by
  obtain ⟨M, hM⟩ := hv.bdd
  exact ⟨NearlyInternalOn.mono hv.joint (prod_mono .rfl (prod_mono sub .rfl)),
    fun i hi => (hv.wrap i hi).mono sub, M,
    fun i hi t ht => hM i hi t (sub ht)⟩
end

lemma CoeffNI.mono (h : CoeffNI b U I) {J} (sub : J ⊆ I) : CoeffNI b U J :=
  ⟨h.sent, h.path.mono (prod_mono Subset.rfl sub)⟩

/-- Jointly NI bounded solutions exist for such inputs. -/
def Solvable (b : ProgramFamily X) (U : Set X) (I : Set 𝓡) :=
  ∀ ⦃a f g⦄, Var U I a → Seed U f → Bundle U I g →
    ∃ v, Bundle U I v ∧ ∀ i ∈ U,
      Ray (b i).c (b i).q 0 I (g i) (v i) ∧ v i (a i) = f i

namespace CoeffNI
variable [Separated p] (h : CoeffNI b U I)
include h

lemma early (e : ∀ i ∈ U, Early (b i) I) : Solvable b U I := by
  intro a f g ha hf hg
  obtain ⟨_, pf, pg⟩ := common hf hg
  obtain ⟨v, hv, ray⟩ := picard ratio_ok
    (fun i hi => (e i hi).iterates (ha.mem hi) (hf.loop i hi) (hg.wrap i hi))
    (fun i hi => (e i hi).initial (ha.mem hi) (hg.wrap i hi) (pg i hi) (pf i hi))
    (fun _ hv => h.raw (fun i hi => (e i hi).toLine) ha hf.ribbon hg.joint hv)
  exact ⟨v, hv, fun i hi => (e i hi).ray_of_fixed (ha.mem hi)
    (hg.wrap i hi) (hv.wrap i hi) (ray i hi)⟩

lemma late (l : ∀ i ∈ U, Late (b i) I) (c : ∀ i ∈ U, Clear (b i)) :
    Solvable b U I := by
  intro a f g ha hf hg
  obtain ⟨_, pf, pg⟩ := common hf hg
  have s i (hi : i ∈ U) : Session (b i) I (a i) (f i) (g i) :=
    ⟨l i hi, c i hi, ha.mem hi, hf.loop i hi, hg.wrap i hi⟩
  obtain ⟨v, hv, ray⟩ := picard ratio_ok
    (fun i hi => (s i hi).iterates)
    (fun i hi => (s i hi).base (pf i hi) (pg i hi))
    (fun _ hv => h.adjusted l c ha hf.ribbon hg.joint hv)
  exact ⟨v, hv, fun i hi => (s i hi).solves (hv.wrap i hi) (ray i hi)⟩

end CoeffNI

/-! ## Patching at the gate -/

variable {w : Span}

section
omit [Params]

lemma gate_early (h : w.gate ∈ w.I) : w.gate ∈ w.early := ⟨h, le_rfl⟩
lemma gate_late (h : w.gate ∈ w.I) : w.gate ∈ w.late := ⟨h, le_rfl⟩
lemma seasons {t} (ht : t ∈ w.I) : t ∈ w.early ∨ t ∈ w.late :=
  (le_total t w.gate).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩)

lemma Line.glue {c : Channel} {q} (h : Line c q w.I)
    (gate : w.gate ∈ w.I) {g v} (hg : Wrap w.I g)
    (l : Ray c q 0 w.early g v) (r : Ray c q 0 w.late g v)
    (ni : NearlyInternalOn (uncurry v) (w.I ×ˢ univ)) :
    Ray c q 0 w.I g v := by
  have p : Wrap w.I v := ⟨ni, fun t ht =>
    (seasons ht).elim (l.wrap.periodic t) (r.wrap.periodic t)⟩
  exact (h.ray_of_fixed gate hg p (fun _ ht =>
    (seasons ht).elim (fun u => l.fixed (h.ord.inter ordConnected_Iic) (gate_early gate) u)
      (fun u => r.fixed (h.ord.inter ordConnected_Ici) (gate_late gate) u))).1

def join (w : Span) (l r : Cloth 𝓒) (t : 𝓡) :=
  l (min t w.gate) - r w.gate + r (max t w.gate)

lemma join_left {l r} : EqOn (join w l r) l w.early :=
  fun _ ht => by rw [join, min_eq_left ht.2, max_eq_right ht.2, sub_add_cancel]

lemma join_right {l r : Cloth 𝓒} (m : l w.gate = r w.gate) :
    EqOn (join w l r) r w.late :=
  fun _ ht => by rw [join, min_eq_right ht.2, max_eq_left ht.2, m, sub_self, zero_add]

lemma joint_join {l r : X → Cloth 𝓒}
    (gate : ∀ i ∈ U, w.gate ∈ w.I) (hl : Joint U w.early l) (hr : Joint U w.late r) :
    Joint U w.I (fun i => join w (l i) (r i)) := by
  refine ((eval hl fst ⟨NearlyInternalOn.id.snd.fst.min
    (.const _), ?_⟩ NearlyInternalOn.id.snd.snd).sub
    (eval hr fst ⟨.const _, fun _ h => gate_late (gate _ h.1)⟩ NearlyInternalOn.id.snd.snd)).add
    (eval hr fst ⟨NearlyInternalOn.id.snd.fst.max (.const _), ?_⟩ NearlyInternalOn.id.snd.snd)
  · exact fun _ h => ⟨min_rec' (· ∈ w.I) h.2.1 (gate _ h.1), min_le_right ..⟩
  · exact fun _ h => ⟨max_rec' (· ∈ w.I) h.2.1 (gate _ h.1), le_max_right ..⟩

end

structure ReadyFamily (b : ProgramFamily X) (U : Set X) (w : Span) : Prop
    extends CoeffNI b U w.I where
  valid : ∀ i ∈ U, Valid w (b i)
  clear : ∀ i ∈ U, Clear (b i)

variable [Separated p]

/-- Solve in whichever season the initial time belongs to (common
across the family), then in the other season. -/
lemma ReadyFamily.whole (h : ReadyFamily b U w)
    (ha : Var U w.early a ∨ Var U w.late a)
    (hf : Seed U f) (hg : Bundle U w.I g) :
    ∃ v, Joint U w.I v ∧ ∀ i ∈ U,
      Ray (b i).c (b i).q 0 w.I (g i) (v i) ∧ v i (a i) = f i := by
  have early := (h.mono inter_subset_left).early (fun i hi => (h.valid i hi).early_all)
  have late := (h.mono inter_subset_left).late (fun i hi => (h.valid i hi).late_all) h.clear
  have gl : Bundle U w.early g := restrict hg inter_subset_left
  have gr : Bundle U w.late g := restrict hg inter_subset_left
  have gate i (hi : i ∈ U) := (h.valid i hi).span.gate
  have e : Var U w.early (fun _ => w.gate) :=
    ⟨.const _, fun _ hi => gate_early (gate _ hi)⟩
  have d : Var U w.late (fun _ => w.gate) :=
    ⟨.const _, fun _ hi => gate_late (gate _ hi)⟩
  suffices ∃ l r, Joint U w.early l ∧ Joint U w.late r ∧ ∀ i ∈ U,
      Ray (b i).c (b i).q 0 w.early (g i) (l i) ∧
      Ray (b i).c (b i).q 0 w.late (g i) (r i) ∧
      l i w.gate = r i w.gate ∧ join w (l i) (r i) (a i) = f i by
    obtain ⟨l, r, jl, jr, k⟩ := this
    have j := joint_join gate jl jr
    refine ⟨_, j, fun i hi => ?_⟩
    obtain ⟨yl, yr, m, start⟩ := k i hi
    exact ⟨(h.valid i hi).line.glue (gate i hi) (hg.wrap i hi)
      (yl.congr (fun _ _ => rfl) join_left) (yr.congr (fun _ _ => rfl) (join_right m))
      (NearlyInternalOn.holdLeft j hi), start⟩
  rcases ha with a | a
  · obtain ⟨l, jl, yl⟩ := early a hf gl
    obtain ⟨r, jr, yr⟩ := late d (seed_cut jl e) gr
    exact ⟨l, r, jl.joint, jr.joint, fun i hi =>
      ⟨(yl i hi).1, (yr i hi).1, (yr i hi).2.symm,
        (join_left (a.mem hi)).trans (yl i hi).2⟩⟩
  · obtain ⟨r, jr, yr⟩ := late a hf gr
    obtain ⟨l, jl, yl⟩ := early e (seed_cut jr d) gl
    exact ⟨l, r, jl.joint, jr.joint, fun i hi =>
      ⟨(yl i hi).1, (yr i hi).1, (yl i hi).2,
        (join_right (yl i hi).2 (a.mem hi)).trans (yr i hi).2⟩⟩

/-! ## Canonical solution

We need to launch modes independently of the ambient span.
-/

section
variable {b : Program} {a : 𝓡} {f : Row} {g v : Cloth 𝓒}

def solve (b : Program) (a : 𝓡) (f : Row) (g : Cloth 𝓒) (t : 𝓡) : Row :=
  (Classical.epsilon (fun v => Ray b.c b.q 0 (uIcc a t) g v ∧ v a = f)) t

lemma Valid.eq_solve (h : Valid w b) (hc : Clear b) (ha : a ∈ w.I)
    (hv : Ray b.c b.q 0 w.I g v) (e : v a = f) :
    EqOn (solve b a f g) v w.I := by
  intro t ht
  have sub := h.span.ord.uIcc_subset ha ht
  have hv' := hv.mono sub
  have k := Classical.epsilon_spec
    (show ∃ y, Ray b.c b.q 0 (uIcc a t) g y ∧ y a = f from ⟨v, hv', e⟩)
  exact h.unique hc ordConnected_uIcc sub left_mem_uIcc k.1 hv'
    (k.2.trans e.symm) right_mem_uIcc

lemma Valid.solution (h : Valid w b) (hc : Clear b) (ha : a ∈ w.I)
    (hf : Loop f) (hg : Wrap w.I g) (hb : Bdd w.I g) :
    Ray b.c b.q 0 w.I g (solve b a f g) ∧ solve b a f g a = f := by
  let U : Set 𝓡 := univ
  have k : ReadyFamily (fixedProgram b) U w :=
    ⟨coeff_fixed h.line h.pulse, fun _ _ => h, fun _ _ => hc⟩
  have p : Var U w.early (fun _ => a) ∨ Var U w.late (fun _ => a) :=
    (seasons ha).imp (fun l => ⟨.const _, fun _ _ => l⟩) (fun r => ⟨.const _, fun _ _ => r⟩)
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hb
  obtain ⟨v, -, hv⟩ := k.whole (f := fun _ => f) (g := fun _ => g) p
    ⟨hf.ni.liftRight, fun _ _ => hf, M, fun _ _ => hM⟩
    ⟨hg.ni.liftRight, fun _ _ => hg, N, fun _ _ => hN⟩
  obtain ⟨yr, start⟩ := hv 0 trivial
  have eq := h.eq_solve hc ha yr start
  exact ⟨yr.congr (fun _ _ => rfl) eq, (eq ha).trans start⟩
end

lemma ReadyFamily.solve_ni (h : ReadyFamily b U w)
    (ha : Var U w.early a ∨ Var U w.late a)
    (hf : Seed U f) (hg : Bundle U w.I g) :
    Joint U w.I (fun i => solve (b i) (a i) (f i) (g i)) := by
  obtain ⟨v, j, r⟩ := h.whole ha hf hg
  refine NearlyInternalOn.congr j ?_
  rintro ⟨i, t, y⟩ ⟨hi, ht, -⟩
  have m : a i ∈ w.I := ha.elim (fun e => (e.mem hi).1) (fun d => (d.mem hi).1)
  exact congrFun ((h.valid i hi).eq_solve (h.clear i hi) m (r i hi).1 (r i hi).2 ht) _

def probeFamily (x : X → Focus) (s : X → Path) (n : ℕ) : ProgramFamily X :=
  ⟨fun i => full (x i), s, harmonic n, n⟩

structure FullFamily (U : Set X) (w : Span) (x : X → Focus) (s : X → Path) : Prop
    extends Familial U w x s where
  run : ∀ i ∈ U, Run w (full (x i)) (s i)

lemma FullFamily.ready {x : X → Focus} {s} (h : FullFamily U w x s) {n} (hn : 1 ≤ n) :
    ReadyFamily (probeFamily x s n) U w :=
  ⟨⟨⟨h.focus.prod (.const _), fun i hi => (h.run i hi).pulse⟩, h.path⟩,
    fun i hi => valid_probe (h.run i hi) hn, fun i _ => probe_clear (x i) (s i) n⟩

end PressureFeedback.ShearAmplifier.Cell.Amplification

end

end OAI.MathematicalPhysics.NavierStokes
