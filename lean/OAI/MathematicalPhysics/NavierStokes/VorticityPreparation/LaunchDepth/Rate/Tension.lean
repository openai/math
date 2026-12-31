module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Performance
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Ball
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Read
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Slots

/-!
# Reading off bad tests

Weight −3 is given also to the independent tension parameter: we
substitute a multiple, with compensating inverse in the tangent
output. The multiple is a third power of the transverse rate.

Without the bad-output hypotheses we use weight-erased semantics.
This gives preservation of lacing and spectral dependence at top
weight.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth.Rate

open Analysis.AsymptoticField Asymptotic.Wind Set Reader

variable [Scale]
variable {e : EvalParams} {s : Single} {d : Excursion.Drum} {K : Screen}

/-! ## Inputs and output notes -/

def act (K : Screen) (e : EvalParams) (d : Excursion.Drum) (F : 𝓡 → Force) (μ : Mask) :=
  (K.reader d.cap μ 0).diskAction e F

/-- Allowed one-parameter force family. -/
structure Material (e : EvalParams) (T : Bool → Thread) (F : 𝓡 → Force) : Prop where
  disk : Force.Disk e F
  lace {z} : ‖z‖ < 1 → (F z).Laced T
  guard : (F 0).Guard T

/-- Allowed one-parameter launch family. -/
structure Launch (e : EvalParams) (T : Bool → Thread) (w : 𝓡 → State) : Prop where
  disk : State.Disk e w
  lace {z} : ‖z‖ < 1 → (w z).Laced T

/-- Degree-n output in given test. -/
def note (K : Screen) (e : EvalParams) (d : Excursion.Drum)
    (F : 𝓡 → Force) (w : 𝓡 → State) (j : Reader.TestDisk) (n : ℕ)
    (μ : Mask) (U : Excursion.Schedule Excursion.Spot) : 𝓡 :=
  (act K e d F μ).coeff U w j n

/-- Expected weights: unrestricted generally; strictly negative
if measuring bad components on planar data at zero tension. -/
def Target (F : 𝓡 → Force) (w : 𝓡 → State) (j : Reader.TestDisk) (g : Weight) : Prop :=
  g = ⊤ ∨ (g = -1 ∧ j.bad ∧ (w 0).Planar ∧ (F 0).a = 0)

/-! ## Reading off clock coefficients in disc-output tests -/

namespace Setup

variable [NearlyInternal.ColKernelTheory] (h : Setup e s d K)

include h

omit [NearlyInternal.ColKernelTheory] in
lemma reader (μ) : (K.reader d.cap μ 0).OK e :=
  h.ok.reader μ (NearlyInternalOn.const _)

variable {F : 𝓡 → Force} (hF : Force.Disk e F)
variable {w : 𝓡 → State} (hw : State.Disk e w)
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
include hF

lemma act_laws (μ) : (act K e d F μ).Laws :=
  (h.reader μ).diskAction_laws hF

include hw

lemma disk {U} (hU : d.Fits U) {u : 𝓡} (hu : ‖u‖ < 1) (μ) :
    State.Disk e ((act K e d F μ).sig U u w) :=
  Action.Laws.maps (h.act_laws hF μ) hU hu hw

variable {S : Shade I} {μ : I → Mask} {U : I → Excursion.Schedule Excursion.Spot}

lemma fit_note {j : TestDisk} {n} (hn : 0 < n)
    (fit : ∀ i, d.Fits (U i)) {g}
    (out : ∀ u : 𝓡, ‖u‖ < 1 →
      S.fit (fun i => j.eval ((act K e d F (μ i)).sig (U i) u w - w)) g) :
    S.fit (fun i => note K e d F w j n (μ i) (U i)) g := by
  let f i u := normalizer e * j.eval ((act K e d F (μ i)).sig (U i) u w)
  have hd i : BDisc (f i) 1 := Action.Laws.disc (h.act_laws hF _) (fit i) hw j
  refine (S.variation_iff hd).mp (fun u hu =>
    S.congr (S.const_mul (normalizer e) (out u hu)) fun i => ?_) n hn.ne'
  have zero : f i 0 = normalizer e * j.eval w := (h.act_laws hF _).zero (fit i) hw j
  rw [zero]
  have e' := j.eval_sub (h.disk hF hw (fit i) hu (μ i)) hw
  exact (congrArg (normalizer e * ·) e').trans (mul_sub ..)

lemma fit_slice {n} (hn : 0 < n)
    (fit : ∀ i, d.Fits (U i)) {g}
    (out : ∀ u : 𝓡, ‖u‖ < 1 → ∀ z : 𝓡, ‖z‖ < 1 → ∀ j : Test,
      S.fit (fun i => j.eval (hear K e d (μ i) 0 (U i) (F z) (w z) u - w z)) g)
    (j : TestDisk) :
    S.fit (fun i => note K e d F w j n (μ i) (U i)) g := by
  refine h.fit_note hF hw hn fit (fun u hu => ?_)
  let y i := (act K e d F (μ i)).sig (U i) u w - w
  have hv z (hz : ‖z‖ < 1) (j : Test) : S.fit (fun i => j.eval (y i z)) g := out u hu z hz j
  have h₀ := hv 0 (by simp)
  have ht j : S.fit (fun i => (TestDisk.tangent j).eval (y i)) g := by
    simp only [TestDisk.eval_tangent]
    have dy i : State.Disk e (y i) := (h.disk hF hw (fit i) hu _).sub hw
    exact S.fit_dcoeff (fun i => (dy i).test j) (fun z hz => hv z hz j) 1
  cases j with
  | zero j => exact h₀ j
  | tangent j => exact ht j
  | high j z hz => exact S.sub (S.sub (hv z hz j) (h₀ j)) (S.const_mul z (ht j))

end Setup

/-! ## Scaling the tension parameter -/

variable {T : Bool → Thread} {F : 𝓡 → Force} {w : 𝓡 → State}

section

lemma tiny : ‖(0 : 𝓡)‖ < 1 := by simp

private lemma disc_W (hF : Material e T F) (b p) :
    BDisc (fun z => (F z).W b p) 1 :=
  (hF.disk.plot.W b p).bdisc fun _ hz => ((hF.disk.ok hz).bW b).bound p

private lemma disc_d (hF : Material e T F) (b p) :
    BDisc (fun z => (F z).d b p) 1 :=
  (hF.disk.plot.d b p).bdisc fun _ hz => ((hF.disk.ok hz).bd b).bound p

private lemma near {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] [CompleteSpace X] {f : 𝓡 → X}
    (hf : BDisc f 1) {z : 𝓡} (hz : ‖z‖ < 1) : ‖f z - f 0‖ ≤ ‖z‖ := by
  simpa using hf.norm_sub_le hz tiny

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Shade I}

/-- Substituting an argument of weight -3. Just test at zero. -/
private lemma scaled {A} {f : 𝓡 → 𝓡} (hf : BDisc f A) {g : Weight}
    (lo : -3 ≤ g) (h₀ : S.fit (fun _ => f 0) g)
    {x : I → 𝓡} (wt : S.fit x (-3)) {r} (hr : r < 1) (hx : ∀ i, ‖x i‖ ≤ r) :
    S.fit (fun i => f (x i)) g := by
  refine S.substitute (fun _ => hf) (fun n => ?_) hr hx
  cases n with
  | zero => simpa using h₀
  | succ n =>
    simp only [pow_succ]
    have base := S.pow0 (S.mono wt (by decide)) n
    exact S.mul_const (S.mul_le base wt (by simpa)) _

omit [Scale] in
private lemma range (part) (j) :
    (-3 : Weight) ≤ ↑(weight part j) ∧ weight part j ≤ 0 := by
  cases part <;> fin_cases j <;> decide

private lemma horizontal {v : AsymptoticVector3} (hv : v 2 = 0) (j) :
    S.holds (fun _ => v j) (weight .x j) := by
  rcases eq_or_ne j 2 with rfl | h
  · rw [hv]; exact S.zero _
  · have : weight .x j = 0 := by fin_cases j <;> simp at h <;> decide
    rw [this]; exact S.const _

private lemma data (hF : Material e T F) (hw : Launch e T w)
    (wt : Colored (fun _ => S.byPt) (fun _ => w 0) 0)
    (wa : ∀ b p, S.fit (fun _ => (F 0).a b p) (-3))
    {x : I → 𝓡} (ni : NearlyInternal x) (wx : S.fit x (-3))
    {r} (hr : r < 1) (hx : ∀ i, ‖x i‖ ≤ r) :
    Data e S T (fun i => F (x i)) (fun i => w (x i)) := by
  have lt i := (hx i).trans_lt hr
  refine
    { force := fun i => hF.disk.ok (lt i)
      state := fun i => hw.disk.ok (lt i)
      ni_F := hF.disk.ni.comp ni (fun _ _ => lt _)
      ni_w := hw.disk.ni.comp ni (fun _ _ => lt _)
      lace_F := fun i => hF.lace (lt i)
      lace_w := fun i => hw.lace (lt i)
      wt := fun b part j p => scaled (hw.disk.test ⟨b, p, part, j⟩)
        (by rw [add_zero]; exact (range ..).1) (wt b part j p) wx hr hx
      a := fun b p => scaled
        ((hF.disk.plot.a b p).bdisc (fun _ hz => ((hF.disk.ok hz).ba b).bound p))
        le_rfl (wa b p) wx hr hx
      d := fun b p => scaled (disc_d hF b p) (by decide) (S.const _) wx hr hx
      W := ?_
      base := ⟨_, hF.disk.ok tiny, hF.guard, _, hr, fun i b p =>
        (max_le (near (disc_W hF b p) (lt i)) (near (disc_d hF b p) (lt i))).trans (hx i)⟩ }
  intro b p j
  have hd := disc_W hF b p
  refine scaled ((hd.disc.apply j).bdisc (fun _ hz =>
    (norm_le_pi_norm _ _).trans (hd.norm_le hz))) (range ..).1 ?_ wx hr hx
  exact horizontal (hF.guard.horizontal b p) j

variable {μ : I → Mask} {U : I → Excursion.Schedule Excursion.Spot}

namespace Concert

variable (c : Concert s d S μ U)

private def erase : Concert s d S.erased μ U :=
  { c with
    spectral :=
      { wid := S.mono c.spectral.wid le_top
        wid_inv := S.mono c.spectral.wid_inv le_top
        len := S.mono c.spectral.len le_top
        len_inv := S.mono c.spectral.len_inv le_top
        size := S.mono c.spectral.size le_top
        size_inv := S.mono c.spectral.size_inv le_top }
    slot := by
      intro q hq
      obtain ⟨a, h₁, h₂, h₃⟩ := c.slot q hq
      exact ⟨a, h₁, h₂, S.mono h₃ le_top⟩ }

include c in
/-- Preserve lacing, and top-weight spectral control under a concert. -/
lemma general [NearlyInternal.ColKernelTheory] [Nonempty I] (h : Setup e s d K)
    (hF : Material e T F) (hw : Launch e T w)
    {u : 𝓡} (hu : ‖u‖ < 1) {z : 𝓡} (hz : ‖z‖ < 1) :
    let y i := hear K e d (μ i) 0 (U i) (F z) (w z) u
    (∀ j : Test, S.fit (fun i => j.eval (y i - w z)) ⊤) ∧ ∀ i, (y i).Laced T := by
  have input := data (S := S.erased) hF hw
    (fun b k j p => S.mono (S.const (Test.eval ⟨b, p, k, j⟩ (w 0))) le_top)
    (fun _ _ => S.mono (S.const _) le_top)
    (show NearlyInternal (fun _ : I => z) from NearlyInternalOn.const z)
    (S.mono (S.const _) le_top) hz (fun _ => le_rfl)
  obtain ⟨col, lace⟩ := c.erase.propagate h input hu
  exact ⟨fun ⟨b, p, k, j⟩ => col b k j p, lace⟩

/-- Scale for a planar launch. -/
private def factor (i) := s.wid (c.h.gap i) ^ 3

private lemma factor_le (i) : ‖c.factor i‖ ≤ 1 := by
  rw [factor, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (s.norm_wid_le _)

private lemma ni_factor : NearlyInternal c.factor :=
  (s.ni_wid.after c.valid.ni).pow _

private lemma off (j : Test) (hj : j.off) :
    weight j.part j.i = -3 := by
  obtain ⟨b, p, _ | _, i⟩ := j <;> fin_cases i <;> simp [Test.off] at hj <;> rfl

private lemma planar (y : State) (hy : y.Planar) : Colored (fun _ => S.byPt) (fun _ => y) 0 := by
  intro b part j p
  change S.holds (fun _ => Test.eval ⟨b, p, part, j⟩ y) _
  rw [add_zero]
  cases part with
  | x => exact horizontal (hy.1 b p) j
  | n =>
    by_cases h : j = 2
    · have : weight .n j = 0 := by rw [h]; decide
      rw [this]; exact S.const _
    · simp only [Test.eval, hy.2 b p j h]
      exact S.zero _

variable [NearlyInternal.ColKernelTheory] [Nonempty I]
variable (h : Setup e s d K) (hF : Material e T F) (hw : Launch e T w)
variable (plan : (w 0).Planar) (relax : (F 0).a = 0)

include c h hF hw plan relax

private lemma bad_pass {u : 𝓡} (hu : ‖u‖ < 1) {z : 𝓡} (hz : ‖z‖ < 1) (j : Test) :
    S.holds (fun i => j.eval ((((act K e d F (μ i)).sig (U i) u w) - w) (c.factor i * z)))
      (weight j.part j.i + -1) := by
  have wf : S.fit c.factor (-3) := S.pow c.spectral.wid 3
  have input := data hF hw (planar (S := S) _ plan)
    (by rw [relax]; exact fun _ _ => S.zero _)
    (c.ni_factor.mul (NearlyInternalOn.const z)) (S.mul_const wf _) hz
    (fun i => (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (c.factor_le i)))
  exact (c.propagate h input hu).1 j.room j.part j.i j.point

private lemma bad_output {u : 𝓡} (hu : ‖u‖ < 1) {j : TestDisk} (hj : j.bad) :
    S.fit (fun i => j.eval (((act K e d F (μ i)).sig (U i) u w) - w)) (-1) := by
  cases j with
  | high => exact False.elim hj
  | zero j =>
    have v := c.bad_pass h hF hw plan relax hu tiny j
    simp only [mul_zero] at v
    exact S.mono v (WithTop.coe_le_coe.mpr (add_le_of_nonpos_left (range ..).2))
  | tangent j =>
    let y i := (act K e d F (μ i)).sig (U i) u w - w
    have dy i : State.Disk e (y i) := (h.disk hF.disk hw.disk (c.fits i) hu _).sub hw.disk
    have osc := S.fit_dcoeff (fun i => ((dy i).test j).scale (c.factor_le i))
      (fun _ hz => c.bad_pass h hF hw plan relax hu hz j) 1
    rw [off j hj] at osc
    refine S.congr (S.mul (S.pow c.spectral.wid_inv 3) osc) (fun i => ?_)
    change _ = (TestDisk.tangent j).eval (y i)
    rw [dcoeff_scale_any (fun z => j.eval (y i z)), TestDisk.eval_tangent,
      pow_one, smul_eq_mul, factor, inv_pow, inv_mul_cancel_left₀]
    exact pow_ne_zero _ (s.wid_pos (c.valid.fits_gap i)).ne'

omit plan relax

/-- Concert note with desired weight. -/
lemma song {j g} (hg : Target F w j g) {n} (hn : 0 < n) :
    S.fit (fun i => note K e d F w j n (μ i) (U i)) g := by
  rcases hg with rfl | ⟨rfl, bad, pl, h₀⟩
  · exact h.fit_slice hF.disk hw.disk hn c.fits
      (fun _ hu _ hz => (c.general h hF hw hu hz).1) j
  · exact h.fit_note hF.disk hw.disk hn c.fits (fun _ hu => c.bad_output h hF hw pl h₀ hu bad)

end Concert

end

/-!
## An artificial hole after the schedule depths

By such a concert we read off launch preservation for any symmetrized
schedule.
-/

namespace Setup

variable (h : Setup e s d K) {U : Excursion.Schedule Excursion.Spot}

include h

private lemma cap_pos : 0 < d.cap := by
  have hp := h.valid.d_pos
  have hn := h.valid.j_big.pos.trans_le h.valid.j_le
  transfer i [hp, hn]; positivity

private lemma virtual (hU : d.Fits U) (hs : d.w.Sym U) :
    Nonempty (Concert s d (Shade.pass (I := 𝓡)) (fun _ => Mask.clear) (fun _ => U)) := by
  let b := d.w.d * d.j
  have a : Polar.Accord d s := ⟨h.valid, h.m⟩
  have le : d.j ≤ d.N + d.j := by transfer i; omega
  have fit := h.cap.add (a.fits le)
  have stretch := a.stretch le (c := 1) (mul_one _).ge
  let a : Hole 𝓡 := ⟨d.cap, h.cap_pos, fun _ => b⟩
  have after (i) : CyclicOver d U (a.stop i) d.cap :=
    ⟨⟨_, (mul_add ..).symm⟩, ⟨_, rfl⟩, le_rfl,
      fun j _ _ => by transfer k [hs]; exact hs _⟩
  refine ⟨
    { h := a
      n := U.length
      valid := ⟨NearlyInternalOn.const _, ⟨_, fit, fun _ => le_rfl⟩, ⟨_, stretch, fun _ => le_rfl⟩⟩
      spectral := by constructor <;> trivial
      ni_mask := NearlyInternalOn.const _
      ni := NearlyInternalOn.const _
      fits := fun _ => hU
      length := fun _ => rfl
      left := fun _ => cyclic_all hs
      right := after
      slot := fun q hq => ?_ }⟩
  let v := atSlot U q
  have hv := valid_slot hU hq
  have lt : v.depth < a.s := hv.depth
  refine ⟨v.depth, ⟨fun h => (lt.not_ge h).elim, fun _ _ _ => rfl⟩,
    ⟨⟨NearlyInternalOn.const _, hv.angle.after NearlyInternalOn.id.snd, NearlyInternalOn.const _⟩,
      fun _ => hv, fun i => ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, trivial⟩
  exact (a.ins_low i lt).symm

variable [NearlyInternal.ColKernelTheory]

/-- Launch preservation for any symmetric schedule. -/
lemma launch (hF : Material e T F) (hw : Launch e T w)
    (hU : d.Fits U) (hs : d.w.Sym U) {u : 𝓡} (hu : ‖u‖ < 1) :
    Launch e T (((K.reader d.cap Mask.clear 0).diskAction e F).sig U u w) := by
  obtain ⟨c⟩ := h.virtual hU hs
  exact ⟨h.disk hF.disk hw.disk hU hu _, fun hz => (c.general h hF hw hu hz).2 0⟩

end Setup
end VorticityPreparation.LaunchDepth.Rate

end

end OAI.MathematicalPhysics.NavierStokes
