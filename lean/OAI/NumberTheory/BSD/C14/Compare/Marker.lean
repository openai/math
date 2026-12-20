module

public import OAI.NumberTheory.BSD.C14.Compare.Reflect
public import OAI.NumberTheory.BSD.C14.Compare.Leak
import OAI.NumberTheory.BSD.C14.Dual.Segment
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Single marker reduction

During the finite lifting argument we already work on a loom including
the spectators. All gating and mixing will be absorbed in a single
`Marker`, a family of compatible cuts with one fraction, sampling
designated cuts in the loom (`Measures`).

This file also sets up the slot test process and its relation to
the leakage calculation.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 80000

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Compare

variable {L : Type*} [RankLat L] {x : F L} {M : L} {b : ℝ}

/-- Exact cut after boosting on the marker. -/
lemma cut_boost (hb : 0 < b) (t : ℝ) :
    cut (cadd x (dil b (indic M))) t = cut x t ⊔ cut x (t - b) ⊓ M := by
  set R := cut x t ⊔ cut x (t - b) ⊓ M
  unfold indic
  apply le_antisymm
  · rw [cadd_comm]
    refine ((simple_ind _).dil _).rec_cut_cadd _ _ (· ≤ R) ?_ (fun _ _ => sup_le)
    intro a
    rw [cut_dil_ind, inf_comm]
    split
    · exact inf_le_left.trans ((antitone_cut x (by cash : t ≤ t-a)).trans le_sup_left)
    split
    · exact (inf_le_inf (antitone_cut x (by cash : t-b ≤ t-a)) le_rfl).trans le_sup_right
    · exact inf_le_right.trans bot_le
  · apply sup_le
    · simpa only [cut_dil_ind, le_refl, ↓reduceIte, inf_top_eq, add_zero] using
        inf_le_cut_cadd x (dil b (ind M)) t 0
    · simpa only [cut_dil_ind, hb.not_ge, le_refl, ↓reduceIte, sub_add_cancel] using
        inf_le_cut_cadd x (dil b (ind M)) (t-b) b

lemma boost_cap {s z : ℝ} (h : InCap s z x) (hb : 0 < b) :
    InCap s (z + b) (cadd x (dil b (indic M))) := by
  constructor
  · rw [anchor_le_iff, cut_boost hb, h.cut_top le_rfl, top_sup_eq]
  · rw [le_anchor_iff]
    intro t ht
    rw [cut_boost hb, h.cut_bot (by cash : z < t), h.cut_bot (by cash : z < t-b),
        bot_inf_eq, sup_bot_eq]

end OAI.NumberTheory.BSD.C14.Compare

namespace OAI.NumberTheory.BSD.C14.Loom

open Compare Wire

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B : Box}

variable (X B)

/-- All gate mixing is absorbed in such a marker. -/
structure Marker where
  θ : ℝ
  slot : X.Core B
  tape (w : ℝ) : (X.tape w).DCut
  split : X.Split slot
  fraction (w : ℝ) : len (tape w) = θ * (X.tape w).rank
  eval (w : ℝ) : (X.eval B w).fiber.dmap (X.read B w slot) ≤ tape w
  rad (q : pr) {a w : ℝ} (h : a ≤ w) : (X.trad q h).fiber.dmap (tape w) ≤ tape a

namespace Marker
variable {X B} (M : X.Marker B) (f : X.Flags)

/-- Sampling conditions for the given good nonnegative f. -/
structure Measures : Prop where
  level (t : ℝ) : Samples (V.place p) M.θ (X.slot B 0) (cut (f B) t) M.slot
  early (w : ℝ) : Samples (V.place p) M.θ (X.tape w) (X.early f w) (M.tape w)
  tail (w d : ℝ) : Samples (V.place p) M.θ (X.tape d)
    (X.wire.tail d (X.early f w)) (M.tape d)
  pulse (d : ℝ) (hd : 0 ≤ d) (t : ℝ) : Samples (V.place p) M.θ (X.tape d)
    (cut (X.reflect f (.tape d hd)) t) (M.tape d)

/-- Slot benchmark (J). -/
def charge (P : ℝ) : F (X.Core B) :=
  shift (cadd (f B) (dil P (indic M.slot))) (-P)

/-- Cost target (D). -/
def target (d : ℝ) (hd : 0 ≤ d) : F (X.tape d).DCut :=
  cadd (X.reflect f (.tape d hd)) (dil B.m (indic (M.tape d)))

open HeckeWeil.JM

/-- Fairness with slack b. -/
def Fair (P : ℝ) (U : X.Core B) (b : ℝ) : Prop :=
  ∀ {C} (h : Divide.Sub C B),
    value (U ⊓ X.part h.le) (X.reflect f (.slot B)) -
      value (U ⊓ X.part h.le) (M.charge f P) ≤ b * len (X.part h.le)

lemma charge_raise (P a : ℝ) : M.charge (X.raise f a) P = shift (M.charge f P) a := by
  rw [charge, X.raise_eq, cadd_shift_left, shift_shift, charge, shift_shift, add_comm]

variable [A.Ambient] [TapeResults] (ok : X.OK) {f} (hf : X.GoodFlag f)
include ok hf

lemma target_raise (d : ℝ) (hd : 0 ≤ d) (a : ℝ) :
    M.target (X.raise f a) d hd = shift (M.target f d hd) a := by
  rw [target, hf.reflect_raise ok, cadd_shift_left, target]

lemma len_target (d : ℝ) (hd : 0 ≤ d) :
    len (M.target f d hd) = (X.tape d).rank * (X.mean f + B.m * M.θ) := by
  rw [target, len_cadd, hf.len_reflect ok, len_dil B.m_pos.le, indic, len_ind, M.fraction]
  change (X.tape d).rank * _ + _ = _
  ring

lemma Fair.raise {P b : ℝ} {U : X.Core B} (h : M.Fair f P U b) (a : ℝ) :
    M.Fair (X.raise f a) P U b := by
  intro C s
  rw [hf.reflect_raise ok, charge_raise, value_shift, value_shift, add_sub_add_right_eq_sub]
  exact h s

end Marker

/-- Bundled problem data in the positive regime, with mesh length n
chosen long enough. -/
structure Audit where
  ok : X.OK
  f : X.Flags
  good : X.GoodFlag f
  M : X.Marker B
  measures : M.Measures f
  U : X.Core B
  split : X.Split U
  T : ℝ
  Tpos : 0 < T
  P : ℝ
  Ppos : 0 < P
  depth : T ≤ B.depthLo p P
  above : X.Above f P
  bias : ℝ
  bias_nn : 0 ≤ bias
  fair : M.Fair f P U bias
  d : ℝ
  hd : 0 ≤ d
  n : ℕ
  bound : ℝ
  below : X.Below f bound
  large : bound + B.m < tick d n

namespace Audit
variable {X B} (a : X.Audit B)

abbrev H := X.early a.f

abbrev w := tick a.d

abbrev N := a.w a.n

abbrev Λ : F (X.Core B) := X.reflect a.f (.slot B)

abbrev echo : F (X.tape a.d).DCut := X.reflect a.f (.tape a.d a.hd)

abbrev J := a.M.charge a.f a.P

abbrev D := a.M.target a.f a.d a.hd

lemma cut_J (s : ℝ) :
    cut a.J s = cut (a.f B) (s + a.P) ⊔ cut (a.f B) s ⊓ a.M.slot := by
  rw [J, Marker.charge, cut_shift, sub_neg_eq_add, cut_boost a.Ppos, add_sub_cancel_right]

lemma J_le : a.J ≤ a.f B := by
  refine le_iff_cut.mpr fun t => ?_
  rw [a.cut_J]
  exact sup_le (antitone_cut _ (le_add_of_nonneg_right a.Ppos.le)) inf_le_left

lemma cut_D (s : ℝ) :
    cut a.D s = cut a.echo s ⊔ cut a.echo (s - B.m) ⊓ a.M.tape a.d :=
  cut_boost B.m_pos s

lemma above_zero : X.Above a.f 0 := a.above.mono a.Ppos.le

lemma positive : 0 ≤ a.f := X.above_zero _ |>.mp a.above_zero

lemma cap_J : InCap 0 a.N a.J := by
  have h : InCap a.P a.bound (a.f B) := ⟨a.above _, a.below _⟩
  exact ((boost_cap h a.Ppos).shift (-a.P)).mono (by cash)
    (by unfold N w; cash only [a.large, B.m_pos])

section
variable [A.Ambient] [TapeResults]

lemma sharp : Sharp a.H (X.antenna B) (X.rho * X.mean a.f) :=
  a.good.sharp a.ok a.positive B

lemma Λ_reply : a.Λ = (X.antenna B).reply a.H :=
  a.good.reflect_of_pos a.ok a.positive (.slot B)

lemma echo_eq : a.echo = X.wire.echo a.H a.d :=
  a.good.reflect_of_pos a.ok a.positive (.tape a.d a.hd)

lemma cap_Λ : InCap 0 a.bound a.Λ :=
  a.good.reflect_cap a.ok a.above_zero a.below _

lemma cap_D : InCap 0 a.N a.D :=
  (boost_cap (a.good.reflect_cap a.ok a.above_zero a.below _) B.m_pos).mono le_rfl a.large.le

end

/-! ## Test process -/

/-- Survivors. -/
def live (i : ℕ) : X.Core B :=
  (X.antenna B).live a.H a.U (a.w i)

/-- Test lift for step i. -/
def Y (i : ℕ) : (X.tape a.d).DCut :=
  (X.antenna B).report a.H a.U (a.w i) (a.w (i+1)) a.d

def Z (i : ℕ) : (X.tape (a.w (i+1))).DCut :=
  (X.antenna B).augment a.H (a.live i) (a.w (i+1))

def L (i : ℕ) : (X.tape a.d).DCut :=
  X.wire.tail a.d (a.H (a.w (i+1)))

variable (i : ℕ)

lemma step : a.w i ≤ a.w (i+1) := tick_le a.hd i

lemma step_d : a.d ≤ a.w (i+1) := le_tick a.hd i

lemma step_eq : a.w i + a.d = a.w (i+1) := (tick_succ ..).symm

lemma read_live :
    X.read B (a.w i) (a.live i) =
      X.read B (a.w i) a.U ⊓ (X.eval B (a.w i)).fiber.dcomap (a.H (a.w i)) := by
  rw [live, Antenna.live, a.ok.read_inf, a.ok.read_antenna_dcomap]

lemma Z_eq : a.Z i = a.H (a.w (i+1)) ⊔
    (X.eval B (a.w (i+1))).fiber.dmap (X.read B (a.w (i+1)) (a.live i)) := by
  rw [Z, Antenna.augment, X.antenna_dmap]

/-- Test step fork. -/
def fork : ForkPair (X.tape (a.w (i+1))) (X.tape (a.w i)) (X.tape a.d) :=
  ⟨X.trad r (a.step i), X.trad p (a.step_d i)⟩

lemma L_eq : a.L i = (a.fork i).fiber.tail (a.H (a.w (i+1))) :=
  X.wire.tail_eq (a.step i) (a.step_d i) (a.step_eq i) _

lemma Y_eq : a.Y i = (a.fork i).fiber.tail (a.Z i) :=
  X.wire.tail_eq (a.step i) (a.step_d i) (a.step_eq i) _

section
variable [A.Ambient] [TapeResults]

lemma live_step :
    X.read B (a.w (i+1)) (a.live (i+1)) =
      X.read B (a.w (i+1)) (a.live i) ⊓
        (X.eval B (a.w (i+1))).fiber.dcomap (a.H (a.w (i+1))) := by
  rw [← a.ok.read_antenna_dcomap, ← a.ok.read_inf]
  exact congrArg _ (a.sharp.live_live a.U (a.step i)).symm

lemma pref_H :
    (a.fork i).pre.fiber.dmap (a.H (a.w (i+1))) = a.H (a.w i) :=
  a.sharp.song.pref (a.step i)

lemma pref_Z :
    (a.fork i).pre.fiber.dmap (a.Z i) = a.H (a.w i) :=
  a.sharp.pref_augment a.U (a.step i)

lemma live_le : a.live i ≤ a.U ⊓ cut a.Λ (a.w i - B.m) := by
  rw [a.Λ_reply]
  exact le_inf ((X.antenna B).live_le ..) (a.sharp.live_reply ..)

lemma live_zero : a.live 0 = a.U := by
  rw [live, w, tick_zero, a.sharp.live_zero]

lemma live_end : a.live a.n = ⊥ := by
  refine le_bot_iff.mp ((a.live_le _).trans (inf_le_right.trans_eq ?_))
  exact a.cap_Λ.cut_bot (lt_sub_iff_add_lt.mpr a.large)

lemma L_le : a.L i ≤ cut a.echo (a.w i) := by
  rw [a.echo_eq]
  have h := a.sharp.tail_echo a.hd (a.step_d i)
  rwa [show a.w (i+1) - a.d = a.w i from tick_ann ..] at h

lemma Y_le : a.Y i ≤ cut a.echo (a.w i - B.m) := by
  rw [a.echo_eq]
  have h := a.sharp.report_echo a.U (a.w i) (a.w (i+1)) a.hd
  rwa [show a.w (i+1) - a.d = a.w i from tick_ann ..] at h

lemma len_Y :
    len (a.Y i) - len (a.L i) = len (a.live i) - len (a.live (i+1)) :=
  sub_eq_of_eq_add' (a.sharp.len_report _ (a.step i) (a.step_d i) (a.step_eq i))

lemma sum_Y :
    ∑ i ∈ Finset.range a.n, len (a.Y i) = X.rho * X.mean a.f + len a.U :=
  a.sharp.sum_report _ a.hd
    (a.good.len_early a.ok a.positive (tick_nn a.hd _) (a.below.mono
      ((le_add_of_nonneg_right B.m_pos.le).trans a.large.le)))
    a.live_end

end

/-! ## Leakage inequality for one step -/

end Audit

/-- Slot specialization in local cuts. -/
def ink (t w : ℝ) (U : X.Core B) : ((V.place p).RL t (X.slot B w)).DCut :=
  (V.place p).dspec t _ (X.read B w U)

lemma ink_mono (t w : ℝ) : Monotone (X.ink B t w) :=
  (V.place p).dspec_mono t _ |>.comp (X.read_mono ..)

namespace Audit
variable {X B} (a : X.Audit B)

/-- Bars for early cuts. -/
def blurry (t w : ℝ) := (V.place p).dspec t (X.tape w) (a.H w)

/-- Two constraints on the evaluation of a slot cut at width w. -/
structure Checks {t w : ℝ} (h : a.T ≤ t) (W : ((V.place p).RL t (X.slot B w)).DCut) : Prop where
  initial : (tint (V.place p) t (X.eval B w)).dmap W ≤ a.blurry t w ⊔ init (V.place p) h (X.tape w)
  marked : (tint (V.place p) t (X.eval B w)).dmap W ≤
    a.blurry t w ⊔ (V.place p).dspec t (X.tape w) (a.M.tape w)

/-- Specialization defect for step i. -/
def defect (t : ℝ) (i : ℕ) : ℝ :=
  let u := a.w (i+1)
  len (X.ink B t u (a.live i) ⊓
    (tint (V.place p) t (X.eval B u)).dcomap (a.blurry t u)) - len (X.ink B t u (a.live (i+1)))

/-- Leakage at step i. -/
def leakage (i : ℕ) : ℝ :=
  gap ((V.place p).dspec a.T (X.tape _) (a.Y i))
    ((V.place p).dspec a.T (X.tape _) (cut a.D (a.w i)))

variable {t : ℝ}

lemma leak_step [A.Ambient] [TapeResults] (i : ℕ) (h : a.T ≤ t)
    {W : ((V.place p).RL t (X.slot B (a.w (i+1)))).DCut} (hw : a.Checks h W)
    (joint : ((a.fork i).red (V.place p) t).Joint)
    (onto : Onto (V.place p) t (a.fork i).pre (a.H (a.w (i+1)))) :
    len (W ⊓ X.ink B t (a.w (i+1)) (a.live i)) -
      len (W ⊓ X.ink B t (a.w (i+1)) (a.live (i+1))) ≤
      a.defect t i + (a.T * (len (a.live i) - len (a.live (i+1))) - a.leakage i) := by
  rw [← a.len_Y, leakage, a.L_eq, a.Y_eq]
  refine leak_bound a.Tpos h joint onto
    (a.live_step i).le (a.Z_eq i).ge ((a.pref_Z i).trans (a.pref_H i).symm)
    (a.M.rad r (a.step i)) (a.M.rad p (a.step_d i))
    (a.measures.early _) ?_ ?_ (a.measures.pulse _ a.hd (a.w i - B.m))
    ?_ ?_ ?_ hw.initial hw.marked
  · rw [a.pref_H]; exact a.measures.early _
  · rw [← a.L_eq]; exact a.measures.tail _ _
  · rw [← a.L_eq, a.cut_D]; exact (a.L_le i).trans le_sup_left
  · rw [← a.Y_eq]; exact a.Y_le i
  · rw [a.cut_D]; exact le_sup_right

variable {z : ℝ}
  {W W' : ((V.place p).RL t (X.slot B z)).DCut} {h : a.T ≤ t}

variable {a}

lemma Checks.sup (hw : a.Checks h W) (hw' : a.Checks h W') : a.Checks h (W ⊔ W') := by
  constructor <;> rw [Hom.dmap_sup]
  · exact sup_le hw.initial hw'.initial
  · exact sup_le hw.marked hw'.marked

end Audit

lemma tint_comp (v : A.Place) (t : ℝ) {P Q R : A.Bundle} (f : P ⟶ᵦ Q) (g : Q ⟶ᵦ R) :
    tint v t (g ∘ᵦ f) = tint v t g ∘ₒ tint v t f :=
  (v.redL t).map_comp _ _

namespace OK
variable {X B} (ok : X.OK)
include ok

lemma len_ink (t w : ℝ) (U : X.Core B) :
    len (X.ink B t w U) = max t 0 * len U := by
  rw [ink, (V.place p).len_dspec, ok.len_read]

variable {t z y : ℝ} (l : y ≤ z) (inj : Function.Injective (tint (V.place p) t (X.srad B r l)).dapply)
include inj

lemma project_ink (U : X.Core B) :
    (tint (V.place p) t (X.srad B r l)).dmap (X.ink B t z U) = X.ink B t y U := by
  apply eq_of_len_eq
  · exact (V.place p).dmap_dspec_le t _ (ok.srad_read U l).le
  · rw [Hom.len_dmap_of_injective inj, ok.len_ink, ok.len_ink]

lemma len_project_ink (U : X.Core B) (W : ((V.place p).RL t (X.slot B z)).DCut) :
    len ((tint (V.place p) t (X.srad B r l)).dmap W ⊓ X.ink B t y U) = len (W ⊓ X.ink B t z U) := by
  rw [← ok.project_ink l inj, ← Hom.dmap_inf_of_injective inj,
      Hom.len_dmap_of_injective inj]

end OK

namespace Audit

open Finset (range)
variable {X B} (a : X.Audit B) {t z y : ℝ}

lemma project_blurry [A.Ambient] [TapeResults] (l : y ≤ z) :
    (tint (V.place p) t (X.trad r l)).dmap (a.blurry t z) ≤ a.blurry t y :=
  (V.place p).dmap_dspec_le t _ (a.sharp.song.pref l).le

lemma Checks.project [A.Ambient] [TapeResults] {a : X.Audit B}
    {W : ((V.place p).RL t (X.slot B z)).DCut} {h : a.T ≤ t} (hw : a.Checks h W) (l : y ≤ z) :
    a.Checks h ((tint (V.place p) t (X.srad B r l)).dmap W) := by
  constructor <;>
    rw [← Hom.comp_dmap, ← tint_comp, ← a.ok.eval_rad, tint_comp, Hom.comp_dmap]
  · apply (Hom.dmap_mono _ hw.initial).trans
    rw [Hom.dmap_sup]
    exact sup_le_sup (a.project_blurry l) (dmap_init ..)
  · apply (Hom.dmap_mono _ hw.marked).trans
    rw [Hom.dmap_sup]
    exact sup_le_sup (a.project_blurry l) ((V.place p).dmap_dspec_le t _ (a.M.rad r l))

/-! ## Recovering slot costs -/

/-- Upper slot cut for a test's budget. -/
def allowance (i : ℕ) : X.Core B :=
  a.U ⊓ cut a.Λ (a.w i - B.m)

/-- Paying by the benchmarks. -/
def account (i : ℕ) : X.Core B :=
  a.U ⊓ cut a.J (a.w i)

/-- Right-mesh-sampled benchmark rate sum. -/
def income : ℝ :=
  ∑ i ∈ range a.n, a.d * X.rate (a.account (i+1))

lemma account_zero : a.account 0 = a.U := by
  rw [account, w, tick_zero, a.cap_J.cut_top le_rfl, inf_top_eq]

/-- Successful recovery: a subcut of specialization, meeting both
constraints, and with the specified length budget. -/
def Win (h : a.T ≤ t) : Prop :=
  ∃ W : ((V.place p).RL t (X.slot B a.N)).DCut,
    W ≤ X.ink B t a.N a.U ∧ a.Checks h W ∧ a.T * len a.U + a.income ≤ len W

variable [A.Ambient] [TapeResults]

lemma leak_sum (h : a.T ≤ t) (win : a.Win h)
    (joint : ∀ i, ((a.fork i).red (V.place p) t).Joint)
    (onto : ∀ i, Onto (V.place p) t (a.fork i).pre (a.H (a.w (i+1))))
    (inj : ∀ {y z} (l : y ≤ z), Function.Injective (tint (V.place p) t (X.srad B r l)).dapply) :
    a.income + ∑ i ∈ range a.n, a.leakage i ≤ ∑ i ∈ range a.n, a.defect t i := by
  obtain ⟨W,hw,ch,b⟩ := win
  let g (i) := len (W ⊓ X.ink B t a.N (a.live i))
  let l (i) := len (a.live i)
  have g₀ : g 0 = len W := by unfold g; rw [a.live_zero, inf_eq_left.mpr hw]
  have g₁ : g a.n = 0 := by
    unfold g; rw [a.live_end, ink, X.read_bot, (V.place p).dspec_bot, inf_bot_eq, DCut.len_bot]
  have l₀ : l 0 = len a.U := by unfold l; rw [a.live_zero]
  have l₁ : l a.n = 0 := by unfold l; rw [a.live_end, DCut.len_bot]
  have step (i) (hi : i ∈ range a.n) :
      g i - g (i+1) ≤ a.defect t i + (a.T * (l i - l (i+1)) - a.leakage i) := by
    have y : a.w (i+1) ≤ a.N := tick_mono a.hd (Finset.mem_range.mp hi)
    have r := a.leak_step i h (ch.project y) (joint i) (onto i)
    rw [a.ok.len_project_ink y (inj y), a.ok.len_project_ink y (inj y)] at r
    exact r
  have s := Finset.sum_le_sum step
  rw [Finset.sum_range_sub', g₀, g₁, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_range_sub', l₀, l₁] at s
  linarith only [s, b]

end Audit

end OAI.NumberTheory.BSD.C14.Loom

/-!
# The slot recovery cut

Write `q` for the p-radix. Build a subcut W of specialization of the
audit input, at final width and long duration. At each s=iΔ (0 through
final mesh point) contribute from the account (input intersect charged
level) the part whose q^s image lands in the initial T-duration.
We prove:

* Length grows by at least Δ × rate(account) per step, by the long kernel
  formula on the remaining duration.
* Each contribution evaluates into early + initial duration, by reception
  on the remaining duration.
* And into early + marker. Indeed q^(s+P) kills the contribution. Taking
  this kernel preserves the join of specialized score-level (s+P) with
  marker: specialization is exact there and rate modular, so again use
  long kernel length.

Thus W witnesses successful recovery.
-/

/-! ## Initial-duration windows -/

namespace OAI.NumberTheory.BSD.C14.Compare

variable {A : AC} [A.Tensor] {B P S : A.Bundle}
  {v : A.Place} {T z t : ℝ}

private lemma dcomap_init (hT : 0 ≤ T) (hz : 0 ≤ z) (e : t = T + z) (h : T ≤ t)
    (f : P ⟶ᵦ B) :
    (tint v t f).dcomap (init v h P) = v.advance hT hz e B (tint v z f).dker := by
  rw [init, v.drange_shorterL, ← v.advance_bot hT hz e, tint, v.dcomap_redL_advance]
  rfl

lemma len_window (hT : 0 ≤ T) (hz : 0 ≤ z) (e : t = T + z) (h : T ≤ t)
    (f : P ⟶ᵦ B) (U : B.DCut) :
    len (v.dspec t B U ⊓ (tint v t f).dcomap (init v h P)) =
      T * len U + len (v.dspec z B U ⊓ (tint v z f).dker) := by
  rw [dcomap_init hT hz e]
  have g := v.gap_advance hT hz e B (v.dspec z B U) (tint v z f).dker
  rw [v.advance_dspec, gap_eq_sup, sup_assoc,
    sup_eq_right.mpr (v.first_le_advance ..), ← gap_eq_sup, gap_eq, gap_eq,
    v.len_dspec, v.len_dspec, max_eq_left (hT.trans h), max_eq_left hz] at g
  cash only [g,e]

lemma recv_window (hT : 0 ≤ T) (hz : 0 ≤ z) (e : t = T + z) (h : T ≤ t)
    (f : P ⟶ᵦ B) (g : S ⟶ᵦ B) (U : B.DCut) (H : S.DCut)
    (r : (tint v z g).dmap (v.dspec z B U ⊓ (tint v z f).dker) ≤ v.dspec z S H) :
    (tint v t g).dmap (v.dspec t B U ⊓ (tint v t f).dcomap (init v h P)) ≤
      v.dspec t S H ⊔ init v h S := by
  have k := v.advance_mono hT hz e B (Hom.dmap_le_iff_le_dcomap.mp r)
  rw [dcomap_init hT hz e, Hom.dmap_le_iff_le_dcomap, init, v.drange_shorterL,
    ← v.advance_dspec hT hz e, show tint v t g = (v.redL t).map g.obj from rfl, v.dcomap_redL_advance]
  refine le_trans ?_ k
  rw [v.advance_inf, v.advance_dspec]
  exact inf_le_inf le_sup_left le_rfl

/-- Initial part killed if the arrow is zero at duration T. -/
lemma init_dead (h : T ≤ t) (f : P ⟶ᵦ B) (hf : tint v T f = 0) :
    init v h B ≤ (tint v t f).dker := by
  rw [init, ← Hom.dmap_eq_bot, ← Hom.dmap_top, ← Hom.comp_dmap, tint, v.shorterL_natural]
  unfold tint at hf
  rw [hf, Hom.comp_dmap, (Hom.dmap_eq_bot _ _).mpr
    (show ⊤ ≤ (0 : v.RL T P ⟶ₒ v.RL T B).dker from DCut.le_def.mpr (by
      simp only [Hom.mem_dker, Hom.zero_dapply]; intros; trivial)), Hom.dmap_bot]

lemma tint_zero (h : T ≤ t) (f : P ⟶ᵦ B) (hf : f.red v t = 0) : tint v T f = 0 := by
  have k : (v.redL t).map f.obj = 0 :=
    (congrArg (v.wrapRHom t P t B) hf).trans (map_zero _)
  have l := v.shorterL_natural h f.obj
  rw [k] at l
  apply Hom.ext
  intro x
  obtain ⟨y,rfl⟩ := v.shorterL_surjective h P.obj x
  simpa using congrArg (fun g => g y) l.symm

end OAI.NumberTheory.BSD.C14.Compare

namespace OAI.NumberTheory.BSD.C14.Loom

open Compare Wire

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B : Box}

open Filter

namespace Audit

variable (a : X.Audit B) {s t : ℝ}
local notation "v" => V.place p

/-- Marker contribution gate at exponent s. -/
def door (h : a.T ≤ t) (hs : 0 ≤ s) : ((v).RL t (X.slot B a.N)).DCut :=
  (tint v t (X.srad B p (sub_le_self a.N hs))).dcomap (init v h _)

/-- Kernel restriction at exponent s. -/
def piece (t) (hs : 0 ≤ s) (U : X.Core B) : ((v).RL t (X.slot B a.N)).DCut :=
  X.ink B t a.N U ⊓ (tint v t (X.srad B p (sub_le_self a.N hs))).dker

lemma door_mono {s' : ℝ} (h : a.T ≤ t) (hs : 0 ≤ s) (hg : s ≤ s') :
    a.door h hs ≤ a.door h (hs.trans hg) := by
  rw [door, door, ← a.ok.srad_comp B p (sub_le_sub_left hg a.N) (sub_le_self a.N hs),
    tint_comp, Hom.comp_dcomap]
  exact Hom.dcomap_mono _ (Hom.dmap_le_iff_le_dcomap.mp (dmap_init ..))

lemma door_killed (h : a.T ≤ t) (hs : 0 ≤ s) :
    a.door h hs ≤ (tint v t (X.srad B p (sub_le_self a.N (add_nonneg hs a.Ppos.le)))).dker := by
  have l : a.N - (s+a.P) ≤ a.N - s :=
    sub_le_sub_left (le_add_of_nonneg_right a.Ppos.le) _
  rw [door, ← Hom.dcomap_bot, ← a.ok.srad_comp B p l (sub_le_self a.N hs), tint_comp,
    Hom.comp_dcomap, Hom.dcomap_bot]
  refine Hom.dcomap_mono _ (init_dead h _ (tint_zero ?_ _ (a.ok.lower B p l)))
  rw [show (a.N - s) - (a.N - (s+a.P)) = a.P by ring]
  exact a.depth

lemma piece_mono (hs : 0 ≤ s) (t : ℝ) : Monotone (a.piece t hs) :=
  fun _ _ h => inf_le_inf (X.ink_mono B _ _ h) le_rfl

def swatch (s : ℝ) : X.Core B := cut (a.f B) s

section
variable [A.Ambient] [TapeResults]
lemma receive_piece (hs : 0 ≤ s) (ht : 0 < t) :
    (tint v t (X.eval B a.N)).dmap (a.piece t hs (a.swatch s)) ≤ a.blurry t a.N := by
  rcases hs.eq_or_lt with e | pos
  · suffices k : (tint v t (X.srad B p (sub_le_self a.N hs))).dker = ⊥ by
      rw [piece, k, inf_bot_eq, Hom.dmap_bot]
      exact bot_le
    have l (x) (h : x ≤ a.N) (g : x = a.N) :
        (tint v t (X.srad B p h)).dker = ⊥ := by
      subst x
      rw [a.ok.srad_id, tint, AC.Bundle.id_obj, AddFun.map_id, ← Hom.dcomap_bot, Hom.id_dcomap]
    exact l _ _ (by rw [← e, sub_zero])
  · exact (a.ok.early_receives a.f a.N).recv B pos ht

end

/-- Recovery inputs on rates and local invertibility. -/
structure Fluid : Prop where
  project (t : ℝ) (l : 0 ≤ a.N) :
    Function.Injective (tint v t (X.srad B r l)).dapply
  ker {U} (hu : X.Stable U) {s} (hs : 0 ≤ s) :
    ∀ᶠ t in atTop, len (a.piece t hs U) = s * X.rate U
  modular {U W : X.Core B} (hu : X.Stable U) (hw : X.Stable W) :
    X.rate (U ⊓ W) + X.rate (U ⊔ W) = X.rate U + X.rate W

lemma stable_swatch (s : ℝ) : X.Stable (a.swatch s) := by
  obtain ⟨_,g⟩ := a.good.good s
  exact g.stable B

lemma stable_account (i : ℕ) : X.Stable (a.account i) := by
  rw [account, a.cut_J]
  exact a.split.toStable.inf a.ok ((a.stable_swatch _).sup
    ((a.stable_swatch _).inf a.ok a.M.split.toStable))

variable {a} (fl : a.Fluid)

namespace Fluid
include fl

lemma meet_ink (ht : 0 < t) (s : ℝ) :
    X.ink B t a.N (a.swatch s ⊓ a.M.slot) =
      X.ink B t a.N (a.swatch s) ⊓ X.ink B t a.N a.M.slot := by
  have l : 0 ≤ a.N := tick_nn a.hd _
  have inj := fl.project t l
  have il : Function.LeftInverse _ (tint v t (X.srad B r l)).dmap :=
    Hom.dcomap_dmap_of_injective inj
  apply il.injective
  rw [Hom.dmap_inf_of_injective inj, a.ok.project_ink l inj,
    a.ok.project_ink l inj, a.ok.project_ink l inj]
  simp only [ink, a.ok.read_zero]
  exact (a.measures.level s).meet_eq ht

lemma meet_piece (ht : 0 < t) (hs : 0 ≤ s) :
    a.piece t hs (a.swatch s ⊓ a.M.slot) =
      a.piece t hs (a.swatch s) ⊓ a.piece t hs a.M.slot := by
  rw [piece, piece, piece, fl.meet_ink ht]
  exact (inf_inf_inf_comm .. |>.trans (by rw [inf_idem])).symm

lemma join_piece (hs : 0 ≤ s) :
    ∀ᶠ t in atTop, a.piece t hs (a.swatch s ⊔ a.M.slot) =
      a.piece t hs (a.swatch s) ⊔ a.piece t hs a.M.slot := by
  have U := a.stable_swatch s
  have M := a.M.split.toStable
  filter_upwards [eventually_gt_atTop 0, fl.ker U hs, fl.ker M hs, fl.ker (U.inf a.ok M) hs,
    fl.ker (U.sup M) hs] with t ht hu hm hi hj
  symm
  apply eq_of_len_eq (sup_le (a.piece_mono hs t le_sup_left) (a.piece_mono hs t le_sup_right))
  rw [fl.meet_piece ht] at hi
  cash only [hu, hm, hi, hj, fl.modular U M,
    len_val (a.piece t hs (a.swatch s)) (a.piece t hs a.M.slot)]

end Fluid

variable (a)

lemma w_nn (i : ℕ) : 0 ≤ a.w i := tick_nn a.hd i

def chunk (h : a.T ≤ t) (i : ℕ) :=
  X.ink B t a.N (a.account i) ⊓ a.door h (a.w_nn i)

lemma chunk_le (h : a.T ≤ t) (i : ℕ) :
    a.chunk h i ≤ X.ink B t a.N a.U ⊓ a.door h (a.w_nn i) :=
  inf_le_inf (X.ink_mono B t a.N (show a.account i ≤ a.U from inf_le_left)) le_rfl

lemma chunk_init (h : a.T ≤ t) (i : ℕ) :
    a.chunk h i ≤ X.ink B t a.N (a.swatch (a.w i)) ⊓ a.door h (a.w_nn i) :=
  inf_le_inf (X.ink_mono B t a.N (inf_le_right.trans (cut_mono a.J_le _))) le_rfl

lemma chunk_piece (h : a.T ≤ t) (i : ℕ) :
    a.chunk h i ≤ a.piece t (add_nonneg (a.w_nn i) a.Ppos.le)
      (a.swatch (a.w i + a.P) ⊔ a.M.slot) := by
  have hJ : cut a.J (a.w i) ≤ a.swatch (a.w i + a.P) ⊔ a.M.slot := by
    rw [a.cut_J]
    exact sup_le_sup le_rfl inf_le_right
  exact inf_le_inf (X.ink_mono B t a.N (inf_le_right.trans hJ)) (a.door_killed h _)

namespace Fluid
variable {a}
include fl

lemma len_door (hs : 0 ≤ s) {U} (hu : X.Stable U) :
    ∀ᶠ t in atTop, ∀ h : a.T ≤ t,
      len (X.ink B t a.N U ⊓ a.door h hs) = a.T * len U + s * X.rate U := by
  have tend : Tendsto (· - a.T) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [tend.eventually (fl.ker hu hs)] with t k h
  rw [ink, door, len_window a.Tpos.le (sub_nonneg.mpr h) (add_sub_cancel _ _).symm,
    a.ok.len_read, ← k]
  rfl

variable [A.Ambient] [TapeResults]

lemma checks (i : ℕ) : ∀ᶠ t in atTop, ∀ h : a.T ≤ t, a.Checks h (a.chunk h i) := by
  filter_upwards [eventually_gt_atTop a.T,
    fl.join_piece (add_nonneg (a.w_nn i) a.Ppos.le)] with t ht j h
  constructor
  · exact (Hom.dmap_mono _ (a.chunk_init h i)).trans
      (recv_window a.Tpos.le (sub_nonneg.mpr h) (add_sub_cancel _ _).symm h
        _ _ _ _ (a.receive_piece (a.w_nn i) (sub_pos.mpr ht)))
  · apply (Hom.dmap_mono _ (a.chunk_piece h i)).trans
    rw [j, Hom.dmap_sup]
    exact sup_le_sup (a.receive_piece _ (a.Tpos.trans ht))
      ((Hom.dmap_mono _ inf_le_left).trans ((v).dmap_dspec_le t _ (a.M.eval _)))

open Finset (range)

lemma recover (n : ℕ) : ∀ᶠ t in atTop, ∀ h : a.T ≤ t,
    ∃ W, W ≤ X.ink B t a.N a.U ⊓ a.door h (a.w_nn n) ∧ a.Checks h W ∧
      a.T * len a.U + ∑ i ∈ range n, a.d * X.rate (a.account (i+1)) ≤ len W := by
  induction n with
  | zero =>
    filter_upwards [fl.checks 0, fl.len_door (a.w_nn 0) (a.stable_account 0)] with t chk l h
    refine ⟨_, a.chunk_le h 0, chk h, ?_⟩
    rw [chunk, l, a.account_zero, w, tick_zero, zero_mul, Finset.sum_range_zero]
  | succ n ih =>
    have U := a.stable_account (n+1)
    filter_upwards [ih, fl.checks (n+1), fl.len_door (a.w_nn n) U,
      fl.len_door (a.w_nn (n+1)) U] with t ih chk l r h
    obtain ⟨W,u,c,b⟩ := ih h
    refine ⟨_, ?_, c.sup (chk h), ?_⟩
    · exact sup_le (u.trans (inf_le_inf le_rfl (a.door_mono h _ (a.step n)))) (a.chunk_le ..)
    · have m : W ⊓ a.chunk h (n+1) ≤ X.ink B t a.N (a.account (n+1)) ⊓ a.door h (a.w_nn n) :=
        le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (u.trans inf_le_right))
      have l₁ := (len_mono m).trans_eq (l h)
      have l₂ : len (a.chunk h (n+1)) = _ := r h
      rw [← a.step_eq n, add_mul] at l₂
      rw [Finset.sum_range_succ]
      linarith only [l₁, l₂, b, len_val W (a.chunk h (n+1))]

lemma win : ∃ t, ∃ h : a.T ≤ t, a.Win h := by
  obtain ⟨t,h,h'⟩ := ((eventually_ge_atTop a.T).and (fl.recover a.n)).exists
  obtain ⟨W,u,c,b⟩ := h' h
  exact ⟨t, h, W, u.trans inf_le_left, c, b⟩

end Fluid
end Audit

end OAI.NumberTheory.BSD.C14.Loom
