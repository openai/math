module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketWake
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemoryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintTip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotNodes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- end internal

/-!
# Proof of the printing reset estimates

Both full and framed actions operate linearly on printed changes, modulo
negligible; adding the bias correction preserves this. Full-action estimates
at a patch rely directly on the branch symbol API: the extra bias adds only
to the second term of the symbol. The framed action uses instead the
aligned-trajectory API (`TipGlass`). Finally subtract carried values and
the additive frame response to get the propagation mismatch.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

namespace ResetProof

open scoped Accelerate
open Fifth Packet ER
open scoped Matrix.Norms.Elementwise

section
open scoped Price VDom
variable [Epoch]

lemma dir_smul {l : ℋ LF} (hl : PrintDir l) {c : ℋ ℝ} (hc : K.Bd 0 c) :
    PrintDir (c • l) := by
  simpa only [zero_add] using! hl.const_smul hc

local notation "μ" => (0.001 : ℝ)
local notation "G" => (printGlass false 0 0)

open PrintTip

variable {u : ℋ Change} {s s' : ℋ LF}

section Combo

/- Common part of the linearity argument. Here T can be either the full action
at a patch point or the framed action. B adds in the scalar bias. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Linear (T : ℋ (Change → E)) : Prop where
  add' {u v : ℋ Change} : Wash μ u → Wash μ v → K.Negl (T (u + v) - (T u + T v))
  smul' {u : ℋ Change} {c : ℋ ℝ} : Wash μ u → K.Bd 0 c → K.Negl (T (c • u) - c • T u)
  cong {u v : ℋ Change} : Wash μ u → Wash μ v → Same u v → K.Negl (T u - T v)

def op [Cur] (T : Change → E) (B : E) (i : ℤ) (s : LF) :=
  T (printChange i s) + printBias i s • B

omit [Epoch] in
lemma negl_bias {B : ℋ E} (hB : K.Modt B) {r : ℋ ℝ} (hr : K.Negl r) :
    K.Negl (r • B) := by vdom [hB, hr]

variable [PrintKit]

lemma sized (i : ℋ ℤ) (hs : PrintDir s) : Wash μ (printChange i s) :=
  fun _ hx => PrintKit.change_sym i hs hx

variable [FaceKit] {T : ℋ (Change → E)} (hT : Linear T) {B : ℋ E} (hB : K.Modt B)
include hT hB

lemma Linear.add (i : ℋ ℤ) (hs : PrintDir s) (hs' : PrintDir s') :
    K.Negl (op T B i (s+s') - (op T B i s + op T B i s')) := by
  have hu := sized i hs
  have hv := sized i hs'
  have h := hT.cong (sized i (show PrintDir (s+s') from hs.add hs')) (hu.add hv)
    (fun x hx => Scale.Negl.zero.congr (by
      evt [PrintKit.change_add i hs hs' hx] with h
      rw [h]; exact (sub_self _).symm))
  refine ((h.add (hT.add' hu hv)).add
    (negl_bias hB (FaceKit.bias_add i hs hs'))).congr (.all ?_)
  intro
  unfold op
  rw [sub_smul, add_smul]
  abel

lemma Linear.smul (i : ℋ ℤ) (hs : PrintDir s) {c : ℋ ℝ} (hc : K.Bd 0 c) :
    K.Negl (op T B i (c • s) - c • op T B i s) := by
  have hu := sized i hs
  have h := hT.cong (sized i (dir_smul hs hc)) (hu.smul hc)
    (fun x hx => Scale.Negl.zero.congr (by
      evt [PrintKit.change_smul i hs hx] with h
      rw [h]; exact (sub_self _).symm))
  refine ((h.add (hT.smul' hu hc)).add
    (negl_bias hB (FaceKit.bias_smul i hs hc))).congr (.all ?_)
  intro
  unfold op
  rw [sub_smul, mul_smul, smul_add]
  abel

lemma Linear.sync {τ : RefTime} (hs : PrintDir s) (hs' : PrintDir s')
    (he : τ.Agrees lfView s s') {i : ℋ ℤ} (hi : τ.has (mark i)) :
    K.Negl (op T B i s - op T B (i + τ.epochs) s') := by
  have h := hT.cong (sized i hs) (sized (i + τ.epochs) hs')
    (fun _ hx => PrintKit.change_sync hs hs' he hi hx)
  refine (h.add (negl_bias hB (FaceKit.bias_sync hs hs' he i hi))).congr (.all ?_)
  intro
  unfold op
  rw [sub_smul]
  abel

end Combo

/-! ## Full action -/

section Full
variable {r : ℝ}
local notation "S" => (Scope.mk K r)
variable {P : Patch ⟨K, r⟩}
local notation "Mat" => (Matrix (Fin 2) (Fin 2) ℂ)

structure PatchHyp (P : Patch S) : Prop where
  world {x : ℋ (X 4)} : P.near x → Canon.World x
  slope : z ≤ P.d
  fit : P.Fits G
  max : μ < (S).maxChange
  small : r ≤ 0.01

lemma patchHyp [Ladder] (hr : r = p ∨ r = q) (hw : Canon.World P.z.1)
    (hd : z ≤ P.d) (h : P.Fits G) : PatchHyp P where
  world := world_near hr hw
  slope := hd
  fit := h
  max := by
    have h' : 0 < r := P.pos
    change μ < 1e6 * (r+1)
    linarith only [h']
  small := by rcases hr with rfl | rfl <;> price only

namespace PatchHyp

variable (H : PatchHyp P)
include H

lemma field (hu : Wash μ u) : P.Field μ u :=
  hu.field H.slope H.world

lemma ord : μ + 1 * P.ℓ ≤ 2 := by
  have h : P.ℓ ≤ 1.04*r := P.upper
  linarith only [h, H.small]

lemma linear {h : ℋ ℝ} (hh : (S).Small h) :
    Linear (fun u => (S).back G u h P.z) where
  add' hu hv := H.fit.back_add H.max (H.field hu) (H.field hv) hh
  smul' hu hc := H.fit.back_smul H.max (by simpa using H.max) (H.field hu) hc hh
  cong hu hv he := hu.back_congr hv he H.slope H.world H.fit H.max hh

omit H
omit [Epoch] in
lemma augment {m : ℝ} {a : ℋ (ℝ → PS.Z4 → Mat)} {f g : ℋ (PS.Z4 → Mat)} {b : ℋ Mat}
    (hm : m ≤ 2) (ha : P.TwoTerm m a f g) (hb : K.Bd 1.06 b) (hr : r ≤ 0.01) :
    P.TwoTerm 2 (fun h => a h + h • (fun _ => b)) f (g + (fun _ => b)) where
  zero := by simpa only [zero_smul, add_zero] using ha.zero
  error := by
    intro h hh
    simp only [add_sub_right_comm]
    have w : K.Bd (2 - 0.79*r) (h • b) := by
      change K.Bd (0.03*r) h at hh
      vdom [hb, hr, hh]
    intro y hy
    exact ((ha.error hh).weaken (sub_le_sub_right hm _) y hy).add (Gauge.Sym.const w.dom)
  one := by
    intro y hy
    refine (ha.one y hy).congr (.all ?_)
    intro
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [Scale.pcoeff_add, Scale.pcoeff_arc_smul, ite_eq_left rfl, add_sub_add_right_eq_sub]
  error2 := by
    intro h hh
    simp only [smul_add, ← add_assoc, add_sub_add_right_eq_sub]
    exact (ha.error2 hh).weaken (sub_le_sub_right hm _)

def biasMat [Cur] (i : ℤ) (s : LF) : Mat := (4*printBias i s) • 1
def base (h : ℝ) : Mat := (4*h) • 1

lemma split [Cur] (i : ℤ) (s : LF) :
    reset r i s = fun h y => (S).back G (printChange i s) h y + h • biasMat i s := by
  funext h y
  rw [reset, biasMat, smul_smul]
  rw [show 4*h*printBias i s = h*(4*printBias i s) by ring]

lemma split_op [Cur] (i : ℤ) (s : LF) (h : ℝ) (y : PS.Z4) :
    reset r i s h y = op (fun u => (S).back G u h y) (base h) i s := by
  rw [reset, op, base, smul_smul, mul_comm (4*h)]

lemma split_sub [Cur] (i : ℤ) (s : LF) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cx (A + (4*printBias i s) • 1) = cx A + biasMat i s := by
  ext j k
  simp [biasMat, cx, Matrix.one_apply, Complex.real_smul, apply_ite Complex.ofReal]

lemma bd_bias [FaceKit] (i : ℋ ℤ) (hs : PrintDir s) :
    K.Bd 1.06 (biasMat i s) := by
  unfold biasMat
  vdom [FaceKit.bias i hs]

omit [Epoch] in
lemma modt_base {h : ℋ ℝ} (hh : (S).Small h) :
    K.Modt (base h) := by
  change K.Bd (0.82*r) h at hh
  unfold base
  vdom [hh]

include H

lemma est [PrintKit] [FaceKit] : ResetEst r P where
  sym := by
    intro i s hs h hh
    simp only [split]
    have a := ((S).regular_back H.max).sym H.fit (H.field (sized i hs)) hh
    have b : K.Bd 2 (h • biasMat i s) := by
      change K.Bd (0.82*r) h at hh
      vdom [hh, H.small, bd_bias i hs]
    exact fun y hy => (a.weaken H.ord y hy).add (Gauge.Sym.const b.dom)
  lead := by
    intro i s hs
    simp only [split, split_sub]
    exact augment (by simpa only [one_mul] using H.ord)
      (H.fit.lead_back H.max (H.field (sized i hs))) (bd_bias i hs) H.small
  hplot := by
    intro i s hs h hh
    simp only [split]
    have f := H.field (sized i hs)
    exact (((S).regular_back H.max).plot (W := fun _ => printChange i s) H.fit.arc
      (fun _ _ => f) (fun x hx => .const_bd (f x hx).kval) hh).add
        (hh.1.smul (.const_bd (bd_bias i hs)))
  dil := by
    intro i s hs h t hh hp ht
    have a := ((S).regular_back H.max).dil H.fit (H.field (sized i hs)) hh hp ht
    simpa only [split, mul_smul, smul_add, add_sub_add_right_eq_sub, Real.rpow_one] using! a
  add := by
    intro i s s' hs hs' h hh
    simp only [split_op]
    exact (H.linear hh).add (modt_base hh) i hs hs'
  smul := by
    intro i s hs c hc h hh
    simp only [split_op]
    exact (H.linear hh).smul (modt_base hh) i hs hc
  sync := by
    intro τ s s' hs hs' he i hi h hh
    simp only [split_op]
    exact (H.linear hh).sync (modt_base hh) hs hs' he hi

end PatchHyp
end Full

/-! ## Framed action -/

section Frame

variable [Ladder]

lemma frame_linear (hg : TipGlass z 0 G) : Linear (fun u => FVec.back G u 0) where
  add' hu hv := Scale.Negl.zero.congr (by
    evt [hg.reset_add hu.tip hv.tip] with e
    rw [e, sub_self])
  smul' := by
    intro u c hu _
    exact Scale.Negl.zero.congr (by
      evt [hg.reset_smul hu.tip c] with e
      rw [e, sub_self])
  cong hu hv he := hu.low_congr hv he hg

section
omit [Ladder]

def row : FVec := FVec.mk 0 4

lemma frame_split [Cur] (h : TenF) (i : ℤ) :
    rFrame h i = op (fun u => FVec.back G u 0) row i (linLowLF h) := by
  funext j
  cases j <;> simp [rFrame, op, row, resetF, FVec.low, FVec.mk, mul_comm]

lemma row_modt : K.Modt row := by vdom

lemma pre {h : ℋ TenF} (hh : PrintReady h) : (workV 20).Band 2 1 0 h :=
  hh.mono le_rfl (by norm_num) le_rfl

lemma dir [LFKit] {h : ℋ TenF} (hh : PrintReady h) : PrintDir (linLowLF h) :=
  (LFKit.linLowLF_band (pre hh) le_rfl).weaken
    (fun _ _ => ⟨trivial, .refl⟩) (by decide) le_rfl (by norm_num)

end

lemma frame_ok [LFKit] [PrintKit] [FaceKit] (hg : TipGlass z 0 G) : ResetMap rFrame where
  bd := by
    intro h hh i
    simp only [frame_split, op]
    have e : μ + (cfg.N + 3) * z ≤ 10 := by
      change μ + (Epoch.num alpha_stage + 3) * z ≤ 10
      price only
    vdom [(hg.reset_bd (sized i (dir hh)).tip).mono e, FaceKit.bias i (dir hh)]
  add := by
    intro h h' hh hh' i
    simp only [frame_split]
    refine ((frame_linear hg).add row_modt i (dir hh) (dir hh')).congr ?_
    evt [LFKit.linLowLF_add (pre hh).cap (pre hh').cap] with e
    rw [e]
  smul := by
    intro h hh c hc i
    simp only [frame_split]
    refine ((frame_linear hg).smul row_modt i (dir hh) hc).congr ?_
    evt [LFKit.linLowLF_smul (pre hh).cap c] with e
    rw [e]
  sync := by
    intro τ h h' hh hh' he i hi
    simp only [frame_split]
    exact (frame_linear hg).sync row_modt (dir hh) (dir hh')
      (fun x _ => LFKit.linLowLF_agrees (pre hh).cap (pre hh').cap he x trivial) hi
  plot := by
    intro h hh hp i
    have d := fun t ht => dir (hh t ht)
    have p : lfView.Plot .arc (fun t => linLowLF (h t)) := fun x _ =>
      LFKit.linLowLF_plot (fun t ht => (pre (hh t ht)).cap) hp x trivial
    simp only [frame_split, op]
    refine .add (hg.reset_plot (W := fun t => printChange i (linLowLF (h t)))
      (fun t ht => (sized i (d t ht)).tip)
      (fun _ hx => PrintKit.change_plot i (l := fun t => linLowLF (h t)) d p (world_tip hx))) ?_
    exact (FaceKit.bias_plot i (l := fun t => linLowLF (h t)) d p).smul (.const row_modt)

end Frame

/-! ## Propagation mismatch -/

lemma c_bd {C : ℝ} (h : Ev (Gear C)) : K.Bd 0 (carry 1) := by
  vdom [h.mono (fun g => g.carry_bound 1)]

lemma c_negl (hc : K.Bd 0 (carry 1)) {x y z : ℋ FVec}
    (hx : K.Negl x) (hy : K.Negl y) (hz : K.Negl z) :
    K.Negl (-(x - carry 1 y - z)) := by
  have a : K.Negl (carry 1 y) := fun d => by simpa only [zero_add] using! hc.clm_apply (hy d)
  exact ((hx.sub a).sub hz).neg

lemma gap_ok (hc : K.Bd 0 (carry 1))
    (F : ResetMap rFrame) (D : ResetMap (fun h => addDrive h (scaleCoeff h))) :
    ResetMap frameGap where
  bd := by
    intro h hh i
    unfold frameGap frameJump
    have a : K.Bd 10 (carry 1 (rFrame h (i-1))) := by
      simpa only [zero_add] using! hc.clm_apply (F.bd hh (i-1))
    exact (((F.bd hh i).sub a).sub (D.bd hh i)).neg
  add := by
    intro h h' hh hh' i
    refine (c_negl hc (F.add hh hh' i) (F.add hh hh' (i-1)) (D.add hh hh' i)).congr (.all ?_)
    intro
    unfold frameGap frameJump
    rw [map_sub, map_add]
    abel
  smul := by
    intro h hh r hr i
    refine (c_negl hc (F.smul hh hr i) (F.smul hh hr (i-1)) (D.smul hh hr i)).congr (.all ?_)
    intro
    unfold frameGap frameJump
    simp only [map_sub, map_smul, smul_neg, smul_sub]
    abel
  sync := by
    intro τ h h' hh hh' he i hi
    have hj : τ.has (mark (i-1)) := hi.epoch (.all (by intro; omega))
    refine (c_negl hc (F.sync hh hh' he i hi) (F.sync hh hh' he (i-1) hj)
      (D.sync hh hh' he i hi)).congr (.all ?_)
    intro
    unfold frameGap frameJump
    rw [map_sub, show i-1+τ.epochs = i+τ.epochs-1 by abel]
    dsimp only
    abel
  plot := by
    intro h hh hp i
    exact (((F.plot hh hp i).sub ((F.plot hh hp (i-1)).clm hc.modt)).sub (D.plot hh hp i)).neg

end

end ResetProof

-- end internal

/-- Symbol and low-action properties of printing resets. -/
public theorem resetKit : Usually ResetKit := /-impl-/ by
  open Fifth Packet ResetProof in
  generic e =>
    have : Ladder := demand% ladder
    have : FlightFilm := demand% flightFilm
    have : PrintKit := demand% printKit
    have : FaceKit := demand% faceKit
    have : LFKit := demand% lfKit
    obtain ⟨_, hg⟩ := demand% gears
    have F := frame_ok PrintTip.print_tip
    exact ⟨fun hr hw hd h => (patchHyp hr hw hd h).est, F,
      gap_ok (c_bd hg) F (demand% addDrive_ok)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
