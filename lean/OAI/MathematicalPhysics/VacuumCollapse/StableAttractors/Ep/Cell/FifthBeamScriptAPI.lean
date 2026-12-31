module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScript
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSolver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore

-- internal

/-!
# Scalar generation for beam computation

On families of cell computations the output fields are produced
by scripts as in `Script`. Use to verify invariants involving translations,
mixed coefficients, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section

open Fifth ER

variable [Epoch] {T : Type}

/-- Every scalar component on a script (with bounds too). -/
@[expose] public def Generated (c : ℋ Cell) (D : ℋ T → Prop) (f : ℋ (T → LF))
    (load : ℋ (T → Feed) → Prop) (via : ℋ ((X 4 → ℂ) → X 4 → ℂ) → Prop)
    (z : ℋ (T → Entry)) : Prop :=
  ∀ i : IdS, Ready c D (fun t => piece (z t) i) ∧
    Script c D f load via (fun t => piece (z t) i)

/-- Componentwise readiness gives common envelope bounds. -/
public theorem env_of_ready {c : ℋ Cell} {D : ℋ T → Prop} {u : ℋ (T → Entry)}
    (h : ∀ i, Ready c D (fun t => piece (u t) i)) :
    ∃ b : ℝ, ∀ t : ℋ T, D t → (view c).Env carrier 0.051 b (u t) := /-impl-/ by
  choose b hb using h
  obtain ⟨B, hB⟩ := Finite.exists_le b
  exact ⟨B, fun t ht => .pi fun i => (hb i t ht).mono (hB i)⟩

-- begin internal

section

open Filter
open Far (Charge)
open scoped Accelerate

-- Throughout the internal script proof we assume `BeamOK`,
-- including for the ancillary steps.

set_option linter.unusedSectionVars false

/-!
Ready is sustained through the script by crude bounds. The finer
contraction estimates are needed here only to pass to the limit.
We develop closure rules for scalars (Gen), pure lows (Low), entries
(Win), pure-low tensors (Plain), and finally stages (Produced).
Pointwise identities suffice at many steps; a rule for germ identities
handles smoothness qualifications in commuting pd with components.
-/

structure Cabinet (T : Type) where
  c : ℋ Cell
  D : ℋ T → Prop
  f : ℋ (T → LF)
  load : ℋ (T → Feed) → Prop
  via : ℋ ((X 4 → ℂ) → X 4 → ℂ) → Prop
  hf (t : ℋ T) (_ : D t) : BeamLF 0.051 (f t)

namespace Cabinet
open scoped Price

variable (C : Cabinet T)

abbrev here := view C.c

def Gen (s : ℋ (T → Scalar)) : Prop :=
  Ready C.c C.D s ∧ Script C.c C.D C.f C.load C.via s

def Low (h : ℋ (T → X 4 → ℂ)) : Prop :=
  C.Gen fun t => carrier.pure (h t)

def Win (u : ℋ (T → Entry)) : Prop :=
  ∀ i, C.Gen fun t => piece (u t) i

def Plain (h : ℋ (T → CTenF)) : Prop :=
  ∀ i, C.Low fun t x => h t x i

variable [BeamOK] {b : ℝ}

theorem cap : BeamCap 0.051 := ⟨by price only [(carOK (d := lfView)).small], le_rfl⟩

theorem full : Room C.here C.c 0.051 := .full _ cap

theorem pair : C.here.SubMul C.here C.here := .left

theorem ok : C.here.CarrierOK carrier eps0 := carOK

/-! ## Scalars -/

variable {C} {s s' : ℋ (T → Scalar)} {h h' : ℋ (T → X 4 → ℂ)}

namespace Gen

theorem eq (hs : C.Gen s) (he : ∀ [Cur] (t q x), s t q x = s' t q x) :
    C.Gen s' := by
  have : @s = @s' := by funext _ t q x; exact he t q x
  exact this ▸ hs

theorem approx {u : ℕ → ℋ (T → Scalar)}
    (hu : ∀ n, C.Gen (u n)) (r : Ready C.c C.D s)
    (hc : ∀ n, Close C.c C.D n (u n) s) :
    C.Gen s :=
  ⟨r, .approx (fun n => (hu n).1) (fun n => (hu n).2) hc⟩

theorem germ (hs : C.Gen s)
    (he : ∀ t : ℋ T, C.D t → ∀ q : ℋ Charge, Mem q →
      ∀ x : ℋ (X 4), C.here.has x → Ev (s t q =ᶠ[nhds x] s' t q)) :
    C.Gen s' := by
  obtain ⟨b, r⟩ := hs.1
  refine approx (fun _ => hs) ⟨b, fun t ht => ?_⟩ fun _ t ht q hq x hx => ?_
  · exact by_clips fun q hq => (env_clips (r t ht) hq).germ (he t ht q hq)
  · exact Scale.Bd.zero.congr <| (he t ht q hq x hx).mono fun h =>
      (sub_eq_zero.mpr h.self_of_nhds).symm

theorem add (hs : C.Gen s) (hs' : C.Gen s') : C.Gen (fun t => s t + s' t) := by
  refine ⟨?_, .add hs.1 hs'.1 hs.2 hs'.2⟩
  obtain ⟨b, r⟩ := hs.1
  obtain ⟨d, r'⟩ := hs'.1
  exact ⟨max b d, fun t ht =>
    ((r t ht).mono (le_max_left ..)).add ((r' t ht).mono (le_max_right ..))⟩

theorem mul (hs : C.Gen s) (hs' : C.Gen s') :
    C.Gen (fun t => carrier.mul K.val (s t) (s' t)) := by
  refine ⟨?_, .mul hs.1 hs'.1 hs.2 hs'.2⟩
  obtain ⟨b, r⟩ := hs.1
  obtain ⟨d, r'⟩ := hs'.1
  exact ⟨b + d, fun t ht => (r t ht).mul (r' t ht) C.pair C.ok cap.1⟩

theorem pd (hs : C.Gen s) (i : Fin 4) : C.Gen (fun t q => StableAttractors.pd i (s t q)) := by
  refine ⟨?_, .diff hs.1 hs.2 i⟩
  obtain ⟨b, r⟩ := hs.1
  exact ⟨_, fun t ht => (r t ht).pd (by price) i⟩

theorem diag (hs : C.Gen s) {g : ℋ Scalar} (hg : Diagonal C.c b g) :
    C.Gen (fun t => g * s t) := by
  refine ⟨?_, .diag hs.1 hs.2 hg.gentle⟩
  obtain ⟨d, r⟩ := hs.1
  exact ⟨_, fun t ht => hg.env_smul C.full.toPatch (r t ht)⟩

theorem scale (hs : C.Gen s) {a : ℋ ℂ} (ha : K.Bd b a) :
    C.Gen (fun t q x => a * s t q x) :=
  hs.diag (.const (k := fun _ => a) fun _ _ => ha)

theorem neg (hs : C.Gen s) : C.Gen (fun t => -s t) :=
  (hs.scale (K.const_bd (-1))).eq fun _ _ _ => neg_one_mul _

theorem select (hs : C.Gen s) (test : Charge → Bool) :
    C.Gen (fun t q => if test q then s t q else 0) := by
  let k (q : Charge) : ℂ := if test q then 1 else 0
  have hk (q : ℋ Charge) : K.Bd 0 (k q) := by
    by_cases h : Ev (test q)
    · exact (K.const_bd 1).congr (h.mono fun h => (ite_eq_left h).symm)
    · exact Scale.Bd.zero.congr ((Ev.not_iff.mpr h).mono fun h => (ite_eq_right h).symm)
  refine (hs.diag (.const fun q _ => hk q)).eq fun t q x => ?_
  by_cases h : test q <;> simp [k, h]

theorem low (hs : C.Gen s) : C.Low (fun t => s t .lf) := by
  classical
  refine (hs.select fun q => q == .lf).eq fun t q x => ?_
  simp only [Carrier.pure, beq_iff_eq]
  rw [show carrier.lf = Charge.lf from rfl]
  split
  · rename_i h; rw [h]
  · rfl

end Gen

/-! ## Low-only rules -/

theorem plow {E : Type} [NormedAddCommGroup E] [Cur] (h : X 4 → E) :
    carrier.pure h .lf = h := carrier.pure_lf h

namespace Low

theorem gen (hh : C.Low h) : C.Gen (fun t => carrier.pure (h t)) := hh

theorem eq (hh : C.Low h) (he : ∀ [Cur] (t : T), h t = h' t) :
    C.Low h' :=
  hh.gen.eq fun t _ _ => by rw [he t]

theorem diag {g : ℋ (X 4 → ℂ)} (hh : C.Low h) (hg : Diagonal C.c b (fun _ => g)) :
    C.Low (fun t x => g x * h t x) :=
  (hh.gen.diag hg).low.eq fun _ => by rw [Pi.mul_apply, plow]; rfl

theorem add (hh : C.Low h) (hh' : C.Low h') : C.Low (fun t => h t + h' t) :=
  (hh.gen.add hh'.gen).low.eq fun _ => by rw [Pi.add_apply, plow, plow]

theorem neg (hh : C.Low h) : C.Low (fun t => -h t) :=
  hh.gen.neg.low.eq fun _ => by rw [Pi.neg_apply, plow]

theorem pd (hh : C.Low h) (i : Fin 4) : C.Low (fun t => StableAttractors.pd i (h t)) :=
  (hh.gen.pd i).low.eq fun _ => by rw [plow]

theorem scale (hh : C.Low h) {a : ℋ ℂ} (ha : K.Bd b a) :
    C.Low (fun t x => a * h t x) :=
  hh.diag (.const (k := fun _ => a) fun _ _ => ha)

theorem one : C.Low 1 :=
  ⟨⟨0, fun _ _ => .pure carOK
      ((View.Band.const (K.const_bd 1)).restrict fun _ _ => ⟨trivial, .refl⟩)⟩,
    .one⟩

theorem of_diag {g : ℋ (X 4 → ℂ)} (hg : Diagonal C.c b (fun _ => g)) :
    C.Low (fun _ => g) :=
  (one.diag hg).eq fun _ => funext fun _ => mul_one _

theorem const (z : ℂ) : C.Low (fun _ _ => z) :=
  of_diag (.const (k := fun _ => z) fun _ _ => K.const_bd z)

theorem zero : C.Low 0 := const 0

theorem band (hh : C.Low h) :
    ∃ b, ∀ t : ℋ T, C.D t → C.here.Band 0 0.051 b (h t) := by
  obtain ⟨b, r⟩ := hh.gen.1
  exact ⟨b, fun t ht => ((r t ht).band _ low_mem).congr (Ev.all (plow _))⟩

/-- Ordinary product via carrier product, equivalent since both
factors are pure low. -/
theorem mul (hh : C.Low h) (hh' : C.Low h') : C.Low (fun t => h t * h' t) := by
  obtain ⟨a, ba⟩ := hh.band
  obtain ⟨a', ba'⟩ := hh'.band
  have prod (t : ℋ T) (ht : C.D t) :
      C.here.Env carrier 0.051 (a+a') (carrier.pure (h t * h' t)) :=
    .pure C.ok ((ba t ht).mul_right (ba' t ht))
  refine Gen.approx (fun _ => hh.gen.mul hh'.gen) ⟨_, prod⟩ fun _ t ht q hq x hx => ?_
  have u := View.Env.pure C.ok (ba t ht)
  have v := View.Env.pure C.ok (ba' t ht)
  have dif := (u.mul v C.pair C.ok cap.1).sub (prod t ht)
  have z := (dif.recover_null C.ok C.full.reg (by price)
    ((u.realize_mul v C.pair C.ok).congr (by
      evt [C.ok.realize_pure (h t), C.ok.realize_pure (h' t), C.ok.realize_pure (h t * h' t)]
        with h1 h2 h3
      rw [h1, h2, Carrier.realize_sub, h3]))) q hq
  exact (z.bd _).bare_val (d := C.here) x hx

end Low

theorem Gen.zero : C.Gen 0 :=
  (Low.zero (C := C)).gen.eq fun _ _ _ => by simp [Carrier.pure]

variable {ι : Type} [Fintype ι]

theorem pure_piece [Cur] (u : X 4 → ι → ℂ) (i : ι) (q : Charge) (x : X 4) :
    carrier.pure u q x i = carrier.pure (fun y => u y i) q x := by
  unfold Carrier.pure
  split <;> rfl

theorem Gen.pure {u : ℋ (T → X 4 → ι → ℂ)} {i : ι}
    (hu : C.Low (fun t x => u t x i)) :
    C.Gen (fun t q x => carrier.pure (u t) q x i) :=
  hu.gen.eq fun _ _ _ => (pure_piece ..).symm

/-! ## Tensor entries -/

variable {u v : ℋ (T → Entry)} {H J : ℋ (T → CTenF)}

namespace Win

theorem zero : C.Win 0 := fun _ => Gen.zero

theorem add (hu : C.Win u) (hv : C.Win v) : C.Win (fun t => u t + v t) :=
  fun i => (hu i).add (hv i)

theorem neg (hu : C.Win u) : C.Win (fun t => -u t) := fun i => (hu i).neg

theorem low (hu : C.Win u) : C.Plain (fun t => (u t).low) := fun i => (hu i).low

theorem diag (hu : C.Win u) {g : ℋ Scalar} (hg : Diagonal C.c b g) :
    C.Win (fun t => dmul g (u t)) :=
  fun i => (hu i).diag hg

theorem high (hu : C.Win u) : C.Win (fun t => (u t).high) := by
  classical
  refine fun i => ((hu i).select fun q => q != .lf).eq fun t q x => ?_
  by_cases h : q = .lf <;> simp [piece, Entry.high, h]

theorem env (hu : C.Win u) :
    ∃ b, ∀ t : ℋ T, C.D t → C.here.Env carrier 0.051 b (u t) :=
  env_of_ready fun i => (hu i).1

theorem pd (hu : C.Win u) (i : Fin 4) : C.Win (fun t q => StableAttractors.pd i (u t q)) := by
  refine fun j => ((hu j).pd i).germ fun t ht q hq x hx => ?_
  obtain ⟨_, h⟩ := hu.env
  have ub := (h t ht).band q hq
  evt [ub.uc x hx 1 le_top] with hc
  exact (hc.ev (by simp)).mono fun _ hy => pd_apply i hy.diff1 j

theorem pds (hu : C.Win u) (w : List (Fin 4)) :
    C.Win (fun t q => StableAttractors.pds w (u t q)) := by
  induction w with
  | nil => exact hu
  | cons i _ ih => exact ih.pd i

theorem diff (hu : C.Win u) (i : Fin 4) :
    C.Win (fun t => carrier.diff i (u t)) :=
  (hu.pd i).add (hu.diag ((diagonal_grad.eval i).map
    (((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp Complex.ofRealCLM)))

theorem stencil (hu : C.Win u) {s : ℋ (Entry → Scalar)}
    (hs : Stencil C.c b @s) : C.Gen (fun t => s (u t)) := by
  induction hs with
  | jet w i _ => exact hu.pds w i
  | zero => exact .zero
  | add _ _ h k => exact h.add k
  | diag _ hg _ h => exact h.diag hg

theorem slow (hu : C.Win u) : C.Win (fun t => Cell.slow (u t)) :=
  fun i => hu.stencil (stencil_slow i)

theorem drift (hu : C.Win u) : C.Win (fun t => Cell.drift (u t)) :=
  fun i => hu.stencil (stencil_drift i)

theorem trailing (hu : C.Win u) : C.Win (fun t => Cell.trailing (u t)) := by
  classical
  refine fun i =>
    ((hu.slow.high i).add ((hu.drift i).select fun q => q matches .mixed ..)).eq
      fun t q x => ?_
  cases q <;> simp [piece, Entry.high, Cell.trailing]

end Win

/-! ## Pure tensors -/

namespace Plain

theorem eq (h : C.Plain H) (he : ∀ [Cur] (t : T), H t = J t) : C.Plain J := by
  have : @H = @J := funext fun _ => funext he
  exact this ▸ h

theorem zero : C.Plain 0 := fun _ => Low.zero

theorem sub (h : C.Plain H) (j : C.Plain J) :
    C.Plain (fun t => H t - J t) := by
  simp only [sub_eq_add_neg]
  exact fun i => (h i).add (j i).neg

theorem win (h : C.Plain H) : C.Win (fun t => carrier.pure (H t)) :=
  fun i => Gen.pure (h i)

theorem pds (h : C.Plain H) (w : List (Fin 4)) :
    C.Plain (fun t => StableAttractors.pds w (H t)) :=
  (h.win.pds w).low.eq fun _ => by rw [Entry.low, plow]

theorem L (h : C.Plain H) :
    C.Plain (fun t => L0 (H t)) :=
  h.win.slow.low.eq fun _ => by rw [Entry.low, slow, plow]

end Plain

/-! ## Jets -/

theorem Plain.jet (h : C.Plain H) (i : IdI) :
    C.Low (fun t x => jetC (H t) x i) := by
  cases i with
  | g i => exact h i
  | p j i => exact h.pds [j] i
  | q j k i => exact h.pds [j, k] i
  | data => exact Low.zero

theorem Plain.scaled (h : C.Plain H) (b : ℝ) (i : IdI) :
    C.Low (fun t x => scaledJet (defl b) (jetC (H t)) x i) :=
  (h.jet i).scale ((defl_mag b).bd.pow i.weight)

variable (C) in
theorem ambient (t : ℋ T) (ht : C.D t) :
    C.here.Band 0 0.051 (-1.001) (C.f t) :=
  (C.hf t ht).good.restrict C.full.toPatch.ambient

theorem input (L : LFVal →L[ℝ] ℂ) :
    C.Low (fun t x => L (C.f t x)) :=
  ⟨⟨_, fun _ ht => .pure C.ok ((C.ambient _ ht).map L)⟩, .input L⟩

theorem Low.germ (hh : C.Low h)
    (he : ∀ t : ℋ T, C.D t → ∀ x : ℋ (X 4), C.here.has x →
      Ev (h t =ᶠ[nhds x] h' t)) :
    C.Low h' :=
  hh.gen.germ fun t ht _ _ x hx => (he t ht x hx).mono fun k => by
    unfold Carrier.pure
    split
    · exact k
    · exact .rfl

theorem input_pds (L : LFVal →L[ℝ] (ι → ℝ)) (w : List (Fin 4)) (i : ι) :
    C.Low (fun t x => (pds w (fun y => L (C.f t y)) x i : ℂ)) := by
  let M : (ι → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (.proj i)
  induction w with
  | nil => exact input (M.comp L)
  | cons j w ih =>
    refine (ih.pd j).germ fun t ht x hx => ?_
    evt [(((C.ambient t ht).map L).pds w).uc x hx 1 le_top] with hw
    exact (hw.ev (by simp)).mono fun _ hy => pd_clm j M hy.diff1

theorem input_jet (i : IdI) :
    C.Low (fun t x => jetLF (C.f t) x i) := by
  match i with
  | .g i => exact input_pds (.fst ..) [] i
  | .p k i => exact input_pds (.fst ..) [k] i
  | .q k l i => exact input_pds (.fst ..) [k, l] i
  | .data (.a i) => exact input_pds (.comp (.fst ..) (.snd ..)) [] i
  | .data (.da k i) => exact input_pds (.comp (.fst ..) (.snd ..)) [k] i
  | .data (.f i) => exact input_pds (.comp (.snd ..) (.snd ..)) [] i
  | .data .lam => exact Low.const (0 : ℝ)

theorem Plain.slot (h : C.Plain H) (b : ℝ) (i : IdI) :
    C.Low (fun t x => scaledJet (defl b) (jetF (C.f t) (H t)) x i) :=
  ((input_jet i).add (h.jet i)).scale ((defl_mag b).bd.pow i.weight)

theorem Win.jet (hu : C.Win u) (i : IdI) : C.Gen (fun t q x => jetH (u t) q x i) := by
  match i with
  | .g i => exact hu i
  | .p k i => exact hu.diff k i
  | .q k l i => exact (hu.diff l).diff k i
  | .data _ => exact Gen.zero

theorem Win.slot (hu : C.Win u) (b : ℝ) (i : IdI) :
    C.Gen (fun t q x => scaledJet (defl b) (jetH (u t) q) x i) :=
  (hu.jet i).scale ((defl_mag b).bd.pow i.weight)

theorem base (b : ℝ) (i : IdI) :
    C.Low (fun _ x => scaledJet (defl b) baseInp x i) :=
  (Low.of_diag (diagonal_base.eval i)).scale ((defl_mag b).bd.pow i.weight)

theorem den : C.Low (fun _ => denRecip) :=
  Low.of_diag diagonal_den

/-! ## Wave remainder expressions -/

open ER.Rem

variable {σ : Type}

theorem express {x : ℋ (T → σ → Scalar)} (p : Expr σ)
    (hx : ∀ i, C.Gen (fun t => x t i)) :
    C.Gen (fun t => carrier.eval K.val (x t) p) := by
  induction p with
  | zero => exact Gen.zero
  | const q => exact (Low.const q).gen
  | atom i => exact hx i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem expressLow {x : ℋ (T → X 4 → σ → ℂ)} (p : Expr σ)
    (hx : ∀ i, C.Low (fun t y => x t y i)) :
    C.Low (fun t y => p.val (x t y)) := by
  induction p with
  | zero => exact Low.zero
  | const q => exact Low.const (algebraMap ℚ ℂ q)
  | atom i => exact hx i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Plain.post {Q : ℋ (T → CTenF)} (hd : C.Plain H) (hj : C.Plain J)
    (hq : C.Plain Q) (b : ℝ) :
    C.Plain (fun t => Cell.post (defl b) (C.f t) (H t) (J t) (Q t)) := by
  refine fun i => (expressLow (expr i) ?_).scale (defl_up b)
  intro s
  match s with
  | .base k => exact base b k
  | .d => exact den
  | .pert (.f k) => exact hd.slot b k
  | .pert (.last (.h k)) => exact hj.scaled b k
  | .pert (.last (.q k)) => exact (hq k).scale (defl_sq b).bd

theorem Win.pre (hu : C.Win u) (hd : C.Plain H) :
    C.Win (fun t => Cell.pre (C.f t) (H t) (u t)) := by
  refine fun i => (express (expr i) ?_).scale (defl_up 1)
  intro s
  match s with
  | .base k => exact Gen.pure (base 1 k)
  | .d => exact den.gen
  | .pert (.f k) => exact Gen.pure (hd.slot 1 k)
  | .pert (.last (.h k)) => exact hu.high.slot 1 k
  | .pert (.last (.q k)) =>
      exact Gen.pure ((hu.low k).scale (defl_sq 1).bd)

/-! ## The two inverses and iteration step -/

theorem Win.flow (hu : C.Win u) : C.Win (fun t => C.c.primitive (u t)) := by
  obtain ⟨b, hb⟩ := hu.env
  exact fun i => ⟨⟨_, fun t ht => (evolve_env C.full.fine (hb t ht)).apply i⟩,
    Script.flow (fun j => (hu j).1) (fun j => (hu j).2) i⟩

structure Load (C : Cabinet T) (a : ℋ (T → Feed)) : Prop where
  small (t : ℋ T) (_ : C.D t) : disk C.c 0.051 (a t)
  yes : C.load a

variable {a a' : ℋ (T → Feed)}

theorem Load.feed (l : C.Load a) : C.Win (fun t => C.c.liftIn (a t)) :=
  fun i => ⟨⟨_, fun t ht => (incoming_env C.full.fine (l.small t ht)).apply i⟩,
    Script.feed l.yes i⟩

theorem Win.inverse (hu : C.Win u) (l : C.Load a) :
    C.Win (fun t => C.c.leadingSolve (a t) (u t)) :=
  (hu.diag diagonal_direct).add ((hu.diag diagonal_forced).flow.add l.feed)

theorem Win.update (hu : C.Win u) (l : C.Load a) (hd : C.Plain H) :
    C.Win (fun t => C.c.update (a t) (C.f t) (H t) (u t)) :=
  (hu.trailing.add (hu.pre hd)).neg.inverse l

def Tools (C : Cabinet T) : Prop :=
  ∀ p : Pel, C.via (fun z => C.c.el p z)

theorem Low.tool (hh : C.Low h) (w : C.Tools) (p : Pel) :
    C.Low (fun t => C.c.el p (h t)) := by
  have r := Script.tool hh.gen.1 hh.gen.2 (w p)
  simp only [plow] at r
  obtain ⟨b, hb⟩ := hh.band
  exact ⟨⟨_, fun t ht =>
    .pure C.ok ((elReady _).op_band p (by price only [looseZ]) (hb t ht))⟩, r⟩

theorem Plain.correct (h : C.Plain H) (w : C.Tools) :
    C.Plain (fun t => C.c.correction (H t)) :=
  fun i => (h i).tool w .W

theorem Plain.filter (h : C.Plain H) (w : C.Tools) :
    C.Plain (fun t => C.c.filtered (H t)) :=
  fun i => (h i).tool w .S

theorem Plain.update (d : C.Plain H) (r : C.Plain J) (w : C.Tools) :
    C.Plain (fun t => C.c.updateLow (C.f t) (H t) (J t)) :=
  (d.sub ((r.correct w).L.sub (r.filter w))).sub
    (Plain.zero.post (r.correct w) ((r.sub (r.filter w)).sub d) 0.06)

/-! ## Iterates -/

structure Produced (C : Cabinet T) (s : ℋ (T → Stage)) : Prop where
  act : C.Win (fun t => (s t).act)
  cmp : C.Win (fun t => (s t).cmp)
  drv : C.Plain (fun t => (s t).R)

theorem produces {s : ℋ (T → Stage)} (h : C.Produced s)
    (l : C.Load a) (m : C.Load a') (w : C.Tools) :
    C.Produced (fun t => C.c.pic (C.f t) (a t) (a' t) (s t)) where
  act := h.act.update l (h.drv.correct w)
  cmp := h.cmp.update m .zero
  drv := (h.act.low.sub h.cmp.low).update h.drv w

theorem stages (l : C.Load a) (m : C.Load a') (w : C.Tools) (n : ℕ) :
    C.Produced (fun t => C.c.iter (C.f t) (a t) (a' t) n) := by
  induction n with
  | zero => exact ⟨Win.zero, Win.zero, Plain.zero⟩
  | succ n ih => simp only [iter_succ]; exact produces ih l m w

/-- No low tools needed to produce the raw solution. -/
theorem comparisons (m : C.Load a') (n : ℕ) :
    C.Win (fun t => (C.c.iter (C.f t) (a t) (a' t) n).cmp) := by
  induction n with
  | zero => exact Win.zero
  | succ n ih => simp only [iter_succ]; exact ih.update m .zero

theorem pages (l : C.Load a) (m : C.Load a') (w : C.Tools) (r : FieldTag) (n : ℕ) :
    C.Win (fun t => C.c.page (C.c.iter (C.f t) (a t) (a' t) n) r) := by
  have p := stages l m w n
  match r with
  | .act => exact p.act
  | .cmp => exact p.cmp
  | .bound => exact (p.drv.correct w).win
  | .driver => exact p.drv.win
  | .rem => exact (p.drv.sub (p.drv.filter w)).win

/-! ## Limits -/

theorem page_sub [Cur] (c : Cell) (s t : Stage) (r : FieldTag) :
    c.page (s - t) r = c.page s r - c.page t r := by
  have h (a b : CTenF) : carrier.pure (a - b) = carrier.pure a - carrier.pure b := by
    funext q
    simp only [Carrier.pure, Pi.sub_apply]
    split <;> simp
  match r with
  | .act | .cmp => rfl
  | .driver => exact h s.R t.R
  | .bound =>
      exact (congrArg _ (correct_sub c s.R t.R)).trans (h ..)
  | .rem =>
      exact (congrArg _ (leftover_sub c s.R t.R)).trans (h ..)

theorem limit (l : C.Load a) (m : C.Load a') (r : FieldTag)
    (w : ∀ n, C.Win (fun t => C.c.page (C.c.iter (C.f t) (a t) (a' t) n) r)) :
    C.Win (fun t => C.c.page (C.c.last (C.f t) (a t) (a' t)) r) := by
  have h (t : ℋ T) (ht : C.D t) :=
    tickets (C.hf t ht) (l.small t ht) (m.small t ht)
  have go (n : ℕ) : ∃ j : ℕ, Tickets.floorhead 20 - j*z + 3 ≤ -n := by
    obtain ⟨j, hj⟩ := (late (Tickets.floorhead 20) (-n-3)).exists
    exact ⟨j, le_sub_iff_add_le.mp hj⟩
  choose j hj using go
  intro i
  refine Gen.approx (fun n => w (j n) i) ?_ fun n t ht q hq x hx => ?_
  · exact ⟨_, fun t ht =>
      (((h t ht).value.1.restrict C.full.under).page C.full r).apply i⟩
  · have d := (h t ht).converges (j n)
    have g := (((d.restrict C.full.under).page C.full r).mono (hj n)).congr
      (Ev.all (page_sub ..))
    exact (((g.apply i).band q hq).bd.bare_val (d := C.here) x hx).neg.congr (Ev.all (neg_sub ..))

theorem large {e : ℝ} {f : ℋ LF} (h : BeamLF e f) : BeamLF 0.051 f :=
  ⟨cap, h.good.widen h.cap.2⟩

end Cabinet
end

-- end internal

variable [BeamOK] {c : ℋ Cell} {D : ℋ T → Prop} {e : ℝ}
  {f : ℋ (T → LF)} {u v : ℋ (T → Feed)}
  {load : ℋ (T → Feed) → Prop} {via : ℋ ((X 4 → ℂ) → X 4 → ℂ) → Prop}

-- Keep the Ok parameter parallel to other solver APIs.

set_option linter.unusedVariables false

/-- Script generation for the joint solver. To restrict the scripts
claiming the output, set `load` to allow only the given feed families
and `via` to allow only the elliptic operators. -/
public theorem solve_generated (hc : Ev c.Ok)
    (hf : ∀ t : ℋ T, D t → BeamLF e (f t))
    (hu : ∀ t : ℋ T, D t → disk c e (u t))
    (hv : ∀ t : ℋ T, D t → disk c e (v t))
    (lu : load u) (lv : load v) (pel : ∀ p : Pel, via (fun g => c.el p g))
    (r : FieldTag) :
    Generated c D f load via (fun t => c.solve (f t) (u t) (v t) r) := /-impl-/ by
  let C : Cabinet T := ⟨c, D, f, load, via, fun t ht => Cabinet.large (hf t ht)⟩
  have l : C.Load u :=
    ⟨fun t ht => Fed.mono (hu t ht) (hf t ht).cap.2 le_rfl, lu⟩
  have m : C.Load v :=
    ⟨fun t ht => Fed.mono (hv t ht) (hf t ht).cap.2 le_rfl, lv⟩
  exact Cabinet.limit l m r (Cabinet.pages l m pel r)

/-- Script generation for the raw solver. No elliptic operators needed. -/
public theorem raw_generated (hc : Ev c.Ok)
    (hf : ∀ t : ℋ T, D t → BeamLF e (f t))
    (hu : ∀ t : ℋ T, D t → disk c e (u t))
    (lu : load u) :
    Generated c D f load via (fun t => c.raw (f t) (u t)) := /-impl-/ by
  let C : Cabinet T := ⟨c, D, f, load, via, fun t ht => Cabinet.large (hf t ht)⟩
  have l : C.Load u :=
    ⟨fun t ht => Fed.mono (hu t ht) (hf t ht).cap.2 le_rfl, lu⟩
  exact Cabinet.limit l l .cmp (Cabinet.comparisons l)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
