module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.Scalar
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.ProbeFourierCoefficientsOfSymbols
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeSplittingAtPivot
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Traverse
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Relay Vertical
open scoped FastCol Matrix.Norms.Elementwise Matrix

variable [Scale] {w : World Index}

private abbrev shear := (17 : Index)
private abbrev spike := Relay.probe

/-! ## Microphone: an individual probe harmonic at a label -/

structure Mic (_ : Brief w) where
  θ : Relay.Ang
  m : ℕ

namespace Mic

variable {d : Brief w} (M : Mic d) {t y : 𝓡}

open Asymptotic.Prism
section

/-- Setting the shear angle to y. -/
def point (t y : 𝓡) : Relay.Pt :=
  (t, d.x, Panel.track M.θ y)

theorem slide (t y z : 𝓡) :
    M.point t (y + z) = M.point t y + z • ea shear := by
  simp [point, Panel.track, ea, add_sub_right_comm y, add_assoc, ← Pi.single_smul, Pi.single_add]

theorem point_eq (t y) : M.point t y = M.point t 0 + y • ea shear := by
  simpa using M.slide t 0 y

theorem mem (ht : t ∈ d.span) (y) : M.point t y ∈ w.S :=
  ⟨d.sub ht, d.hx, trivial⟩

end

def hear (t y : 𝓡) : w.Sym →L[𝓡] 𝓒 :=
  lineCF d.ok spike (M.point t y) M.m

def mode (a : w.Sym) (t y : 𝓡) : 𝓒 := M.hear t y a
def modes (a : DifferentialLayer.Vec w.Sym) (t y : 𝓡) : Vertical.C3 := fun i => M.mode (a i) t y

theorem mode_reg (a : w.Sym) : RegularOn (fun p => M.mode a p.1 p.2) (d.span ×ˢ univ) := by
  refine (lineCF_reg d.ok spike M.m a).comp (f := fun p : 𝓡 × 𝓡 => M.point p.1 p.2)
    ?_ (fun _ h => M.mem h.1 _)
  simp only [M.point_eq _ (Prod.snd _)]
  exact (RegularOn.id.fst.prod (.const _)).add (RegularOn.id.snd.smul (.const _))

theorem mode_periodic (ht : t ∈ d.span) (a : w.Sym) : Function.Periodic (M.mode a t) 1 := by
  intro y
  unfold mode hear
  rw [M.slide, one_smul, lineCF_loop _ _ (M.mem ht y)]

theorem mode_deriv (ht : t ∈ d.span) (a : w.Sym) (y) :
    HasDerivAt (M.mode a t) (M.mode (w.daAngle shear a) t y) y := by
  simpa only [← M.point_eq] using! lineCF_deriv d.ok spike (M.mem ht 0) M.m shear a y

theorem mode_probe (ht : t ∈ d.span) (a : w.Sym) (y) :
    M.mode (w.daAngle spike a) t y = cfreq 1 M.m * M.mode a t y :=
  lineCF_probe d.ok spike (M.mem ht y) (natCast_mem _ _) a

theorem modes_le {a : DifferentialLayer.Vec w.Sym} {C : ℝ}
    (h : ∀ θ, ‖A.vec (w.here (t, d.x, θ)) a‖ ≤ C) (y) :
    ‖M.modes a t y‖ ≤ C :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i =>
    norm_lineCF_le _ _ _ _ (fun z => by rw [point, line_mk]
                                        exact (pi_norm_le_iff_of_nonempty _).mp (h _) i)

theorem deriv_modes (ht : t ∈ d.span) (a : DifferentialLayer.Vec w.Sym) :
    deriv (M.modes a t) = M.modes (fun i => w.daAngle shear (a i)) t :=
  funext (fun y => (hasDerivAt_pi.mpr (fun i => M.mode_deriv ht (a i) y)).deriv)

theorem ribbon (a) : Principal.Ribbon d.span (M.mode a) where
  reg t ht := (M.mode_reg a).comp (f := fun y => (t, y)) (.prod (.const t) .id)
    fun _ _ => ⟨ht, trivial⟩
  periodic _ ht := M.mode_periodic ht a
  ni := (M.mode_reg a).ni

theorem ribbons (a) : Principal.Ribbon d.span (M.modes a) :=
  .pi fun i => M.ribbon (a i)

theorem modes_add (a b) (t y) :
    M.modes (a + b) t y = M.modes a t y + M.modes b t y :=
  funext fun _ => map_add (M.hear t y) _ _

theorem hear_mul (ht : t ∈ d.span) {a : w.Sym} (ha : A.Indep spike a) (b) (y) :
    M.hear t y (a * b) = (a (w.here (t, d.x, Panel.track M.θ y)) : 𝓒) * M.hear t y b :=
  lineCF_mul d.ok spike _ (d.ok.indep_iff.mp ha _ (M.mem ht y)) b

theorem mode_prim (ht : t ∈ d.span) (a : w.Sym) (y) :
    M.mode (A.prim a) t y = intervalIntegral w.start t (fun s => M.mode a s y) :=
  lineCF_prim d.ok spike (M.mem ht y) _ a

theorem modes_prim (ht : t ∈ d.span) (a : DifferentialLayer.Vec w.Sym) (y) :
    M.modes (fun i => A.prim (a i)) t y = intervalIntegral w.start t (fun s => M.modes a s y) := by
  have hn : NearlyInternalOn (fun s => M.modes a s y) (uIcc w.start t) :=
    (M.ribbons a).ni.comp (f := fun s => (s, y)) (.prod .id (.const _))
      fun _ hs => ⟨ordConnected_Icc.uIcc_subset ⟨le_rfl, ht.1.trans ht.2⟩ ht hs, trivial⟩
  exact funext fun i => (M.mode_prim ht (a i) y).trans
    (intervalIntegral_clm hn (ContinuousLinearMap.proj i))

theorem modes_mulVec (ht : t ∈ d.span) {G : DifferentialLayer.Mat3 w.Sym}
    (h : DifferentialLayer.MPred (A.Indep spike) G)
    (a) (y) :
    M.modes (G *ᵥ a) t y =
      cMat (A.mat (w.here (t, d.x, Panel.track M.θ y)) G) *ᵥ M.modes a t y := by
  funext i
  change M.hear t y (∑ j, G i j * a j) = _
  unfold Matrix.mulVec dotProduct
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => M.hear_mul ht (h i j) _ _

theorem invert (d : Brief w) (ht : t ∈ d.span)
    {θ : Relay.Ang} {a : w.Sym} (hz : A.avg spike a = 0)
    (hs : StdBandR (fun z => a (w.here (t, d.x, θ + Pi.single spike z))))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m : ℕ, 0 < m → ‖(⟨θ, m⟩ : Mic d).mode a t (θ shear)‖ ≤ B) :
    ‖a (w.here (t, d.x, θ))‖ ≤ B := by
  let p : Relay.Pt := (t, d.x, θ)
  let g := fun z => (line spike p a z : 𝓒)
  have band : StdBand g := by simpa only [g, p, line_mk]
  have pos (n : ℕ) : ‖pcf 1 g n‖ ≤ B := by
    change ‖lineCF d.ok spike p n a‖ ≤ B
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [Nat.cast_zero, lineCF_zero _ _ (show p ∈ w.S from ⟨d.sub ht, d.hx, trivial⟩), hz]
      simpa
    · simpa [mode, hear, point, Panel.track] using h n hn
  suffices ‖g 0‖ ≤ B by simpa [g, p]
  refine band.norm_le (fun m => ?_) _
  cases m with
  | ofNat n => simpa using pos n
  | negSucc n =>
    have e := pcf_star band.niOn (P := 1) (Int.negSucc n)
    rw [show (fun z => star (g z)) = g by ext; simp [g]] at e
    rw [e, norm_star]
    simpa using pos (n + 1)

end Mic

namespace Nib
open Real (exp)
open scoped Matrix
private abbrev endSlot := (16 : Fin (16 + 1))

variable [p : Params]

/-! ## Through a resonant slot: projection and estimate -/

structure Duplex (s : Score w 16) (F : DifferentialLayer.Defo w.Sym)
    (d : Brief w) (e : AsymptoticVector2) : Prop where
  ok : s.OK
  angles : s.angles endSlot = {17, spike}
  shear_wave (θ) : ∀ t ∈ d.span, A.vec (d.atPt t θ) (s.wave 17) = Vertical.wave e
  probe (θ) : ∀ t ∈ d.span, A.vec (d.atPt t θ) (s.wave spike) = mk3 (ShearAmplifier.probe • e) 0
  dual : s.Dual endSlot (p.B 812.8)
  quiet : DifferentialLayer.DPred (A.Indep spike) F
  bound : (Gauge.norm _).defo.B F (p.B 812.82)
  stable (θ) (m : ℕ) : 0 < m → Tine ⟨w.start, d.stop⟩ (Vertical.wave e) (twist e m 0)
    (fun t y => A.mat (d.atPt t (Panel.track θ y)) (DifferentialLayer.gram F))
    (fun t y => A.mat (d.atPt t (Panel.track θ y)) (DifferentialLayer.beta F))
    (fun t => exp (d.pay t)) (fun _ _ => 1)

variable {s : Score w 16} {F : DifferentialLayer.Defo w.Sym} {d : Brief w} {e : AsymptoticVector2}

namespace Duplex

variable (h : Duplex s F d e) (M : Mic d) {t : 𝓡}
include h

private theorem fast (ht : t ∈ d.span) (a : w.Sym) (j) (y) :
    M.hear t y (s.fast endSlot j a) =
      cVec (Vertical.wave e) j * M.mode (w.daAngle 17 a) t y +
      cI * (cVec (twist e M.m 0) j * M.mode a t y) := by
  rw [s.fast_apply, h.angles, Finset.sum_pair (by decide), map_add,
    M.hear_mul ht ((h.ok.label_wave _ _).indep spike),
    M.hear_mul ht ((h.ok.label_wave _ _).indep spike)]
  change cVec (A.vec (d.atPt t (Panel.track M.θ y)) (s.wave 17)) j *
    M.mode _ t y + cVec (A.vec (d.atPt t (Panel.track M.θ y)) (s.wave spike)) j * M.mode _ t y = _
  have eξ : twist e M.m 0 = (2 * cpi * M.m : 𝓡) • mk3 (ShearAmplifier.probe • e) 0 := by
    change inj2 (((M.m : 𝓡) * mu) • e) = _ • inj2 (ShearAmplifier.probe • e)
    rw [← map_smul, smul_smul, ShearAmplifier.mu]
    rw [mul_left_comm (M.m : 𝓡), mul_assoc (2 * cpi) (M.m : 𝓡)]
  rw [h.shear_wave _ _ ht, h.probe _ _ ht, M.mode_probe ht, eξ]
  congr 1
  simp only [cfreq, cVec_apply, div_one, Pi.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def _ cI, map_mul _ (2 * cpi * M.m)]
  ring

private theorem div (ht : t ∈ d.span) {a}
    (ha : s.rapidDiv endSlot a = 0) (y) :
    cI * (cVec (twist e M.m 0) ⬝ᵥ M.modes a t y) +
      cVec (Vertical.wave e) ⬝ᵥ deriv (M.modes a t) y = 0 := by
  have q := congrArg (M.hear t y) ha
  simp only [Score.rapidDiv, map_zero, map_sum, h.fast M ht, Finset.sum_add_distrib,
    ← Finset.mul_sum] at q
  rw [M.deriv_modes ht, add_comm]
  exact q

private theorem sound (ht : t ∈ d.span) (a : DifferentialLayer.Vec w.Sym) (φ : w.Sym) (y) :
    cMat (A.mat (d.atPt t (Panel.track M.θ y)) (DifferentialLayer.gram F)) *ᵥ M.modes a t y +
      cMat (A.mat (d.atPt t (Panel.track M.θ y))
        (DifferentialLayer.beta F)) *ᵥ M.modes (A.prim ∘ a) t y +
      ((cI * M.mode φ t y) • cVec (twist e M.m 0) +
        deriv (M.mode φ t) y • cVec (Vertical.wave e))
    = M.modes (sail F a + DifferentialLayer.grad (s.fast endSlot) φ) t y := by
  have inv := h.ok.indep_inv endSlot spike
  rw [(M.mode_deriv ht φ y).deriv, sail, M.modes_add, M.modes_add,
    M.modes_mulVec ht (inv.gram h.quiet), M.modes_mulVec ht (inv.beta h.quiet)]
  congr 1
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = M.hear t y ((s.fast _ j) φ)
  rw [h.fast M ht]
  ring

private theorem mode_stable (hm : 0 < M.m) {a φ c} (ha : s.rapidDiv endSlot a = 0)
    (hb : d.fee.vec.B (sail F a + DifferentialLayer.grad (s.fast endSlot) φ) c)
    (ht : t ∈ d.span) (y) :
    ‖M.modes a t y‖ ≤ exp (p.B 811.82 + c + d.pay t) := by
  rw [Real.exp_add, Real.exp_add]
  refine h.stable M.θ M.m hm (M.modes a) (M.modes (A.prim ∘ a))
    (M.modes (sail F a + DifferentialLayer.grad (s.fast endSlot) φ)) (M.mode φ)
    (M.ribbons _) (M.ribbons _) (M.ribbons _) (M.ribbon _)
    ?_ (fun _ ht => h.div M ht ha)
    (fun _ ht => h.sound M ht a φ) (exp c) ?_ t ht y
  · intro t ht y
    simp only [one_smul]; exact M.modes_prim ht a y
  · intro t ht y
    rw [← Real.exp_add]
    exact M.modes_le (fun θ => d.vector.mp hb t ht θ) y

variable [Separated p]

private theorem mode (hm : 0 < M.m) {a φ r}
    (hb : d.fee.vec.B (sail F a + DifferentialLayer.grad (s.fast endSlot) φ) r)
    (hr : d.fee.B (s.rapidDiv endSlot a) r)
    (ht : t ∈ d.span) (y) :
    ‖M.modes a t y‖ ≤ exp (p.B 812.9 + r + d.pay t) := by
  obtain ⟨v, hv, _, hv'⟩ := d.lift h.ok h.dual hr
  have fee : d.fee.vec.B (sail F (a - v) + DifferentialLayer.grad (s.fast endSlot) φ)
    (p.B 812.83 + r) := by
    rw [sail_sub, sub_add_eq_add_sub]
    exact (hb.mono (by lintrop [])).sub ((d.payload h.bound hv).mono (by lintrop []))
  have ha : s.rapidDiv endSlot (a - v) = 0 := by rw [Score.rapidDiv_sub, hv', sub_self]
  rw [← sub_add_cancel a v, M.modes_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    ((h.mode_stable M hm ha fee ht y).trans ?_)
    (M.modes_le (fun θ => d.vector.mp (hv.mono ?_) t ht θ) y))
  · trop []
  · lintrop []

theorem resonant :
    Relay.Resonant w d.x (s.cell endSlot) F spike (fun t => exp (d.pay t))
      d.stop (exp (p.B 812.9)) := by
  intro Z R hz sane eq B pos fee
  have b : d.fee.state.B R (Real.log B) :=
    d.state.mpr fun t ht => by rw [Real.exp_add, Real.exp_log pos]; exact fee t ht
  rw [←eq] at b
  have cost : d.fee.vec.B (sail F Z.1 + DifferentialLayer.grad (s.fast endSlot) (-Z.2))
    (Real.log B) := by
    have neg : DifferentialLayer.grad (s.fast endSlot)
      (-Z.2) = -(DifferentialLayer.grad (s.fast endSlot) Z.2) :=
      funext fun _ => map_neg ..
    rw [neg, ← sub_eq_add_neg]
    exact b.1
  intro t ht θ
  suffices ‖A.vec (d.atPt t θ) Z.1‖ ≤ exp (p.B 812.9 + Real.log B + d.pay t) by
    rw [Real.exp_add, Real.exp_add, Real.exp_log pos] at this
    exact this
  exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
    Mic.invert d ht (hz.1 i) (sane i t (d.sub ht) d.x d.hx θ)
      (Real.exp_pos _).le fun m hm =>
      (pi_norm_le_iff_of_nonempty _).mp (h.mode ⟨θ, m⟩ hm cost b.2 ht (θ 17)) i

end Duplex

/-! ## Transfer to a cast flight -/

open FinalInsertion Helm
open scoped Topology

variable [Separated p] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Writer] [FinalInsertion.Radio] [FinalInsertion.Chosen]
  [Helm]

/-- One-dimensional forward stability through the aperture lanes. -/
@[expose] public def Axle : Prop := ∀ x ∈ deck.lanes, ∀ θ,
  let e := ship.reed.axis (x 2)
  let panel := panel Chosen.flight x
  ∀ t ∈ deck.span, ∀ m : ℕ, 0 < m →
    Tine ⟨deck.start, t⟩ (Vertical.wave e) (twist e m 0)
      (fun t y => panel.G 17 (Panel.track θ y) t)
      (fun t y => panel.B 17 (Panel.track θ y) t)
      (fun t => exp (ship.rise t x))
      (fun _ _ => 1)

variable {stop : 𝓡}

public theorem Axle.admits (axle : Axle) (b) (hend : stop ∈ deck.span) :
    Admits ship deck (FinalInsertion.score true) Chosen.flight b stop := by
  intro w s f hc x hx
  let d : Brief w := {
    x := x
    stop := stop
    pay := fun t => ship.rise t x
    hx := by rw [hc.W]; exact hc.lanes hx
    final := hc.stop_mem
    mono := (ship.rise_mono x).monotoneOn _
    ok := hc.world
  }
  have center := hc.ready.center
  refine Duplex.resonant (d := d) (e := ship.reed.axis (x 2)) {
    ok := hc.ready.solo.ok
    angles := by
      ext i
      simpa [hc.slot] using (Master.slot_eq_last (i := i))
    shear_wave := fun θ _ ht => hc.normal hx 17 θ (d.sub ht)
    probe := fun θ _ ht => hc.normal hx spike θ (d.sub ht)
    dual := hc.ready.solo.dual _
    quiet := center.F_quiet _
    bound := center.F_le _
    stable := ?_
  }
  intro θ m hm
  have ax := axle x hx θ stop hend m hm
  rw [← hc.start] at ax
  refine ax.congr ?_ ?_
  · intro t ht y
    symm
    rw [DifferentialLayer.gram, A.mat_mul, A.mat_transpose]
    exact congrArg (fun M : AsymptoticMatrix3 => Mᵀ * M)
      (hc.F (x, Panel.track θ y) hx 17 (d.sub ht))
  · intro t ht y
    symm
    exact hc.B (x, Panel.track θ y) hx 17 (d.sub ht)

end Nib
end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
