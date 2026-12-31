module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlashInputs
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlash
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLeaf
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Theorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBareProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinalKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI

-- end internal

/-!
# The sender flash calculation

Proves `flashKit` and `flashInputs`. Send.3: realization of flash properties by
bare rows at the final gates with input convention positive fundamental. Also supplies lemmas for the comparison on those same rows with actual steps, including the particular
translated plot bound there. Here:

* Identify final cubic row slots, labels, screen correspondence.
* Transport glyphs to tokens by this linear correspondence, propagate
  bounds through the token and locate nonvanishing and positive traces.
* Combine two masks and one text (with one mask optionally replaced by
  a drive); multilinearity, sync, plot, translated plot and cap estimates
  at final bare output, and localization (also with varying last mask).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

open Fifth

-- begin internal

namespace Burst
open scoped Price VDom

open Fifth.Send Scale
open scoped Accelerate

class Bench [Epoch] : Prop extends Designed, Printers, FinalKit,
    SplitGood, BareTwist, ScatterLaw where
  active {t : ℋ Token} : Token.Valid t → Installed t.layout → Token.Active t

lemma bench : Usually Bench := by
  generic e =>
    have wire := demand% Token.active
    have : Designed := demand% designed
    have : Printers := demand% printers
    have : FinalKit := demand% finalKit
    have : SplitGood := demand% splitGood
    have : BareTwist := demand% bareTwist
    have : ScatterLaw := demand% scatterLaw
    exact ⟨wire _⟩

/-! ## Row combinatorics -/

def leaf (f : Fibre) (u : Bool) (j : Fin 3) : Addr := (j.val+1)::f.key u

abbrev row (f : Fibre) (u : Bool) := f.starGate.recipe.row (f.key u)

lemma leaf_inj (f : Fibre) (u : Bool) : Function.Injective (leaf f u) :=
  fun _ _ e => Fin.ext (Nat.succ.inj (List.cons.inj e).1)

lemma leaf_eq (f : Fibre) (u : Bool) (j : Fin 3) : (row f u).leaf j = leaf f u j :=
  f.leaf _ _

lemma inputs_eq (f : Fibre) (u : Bool) :
    (row f u).inputs = Finset.univ.image (leaf f u) :=
  congrArg (Finset.image · Finset.univ) (funext (leaf_eq f u))

lemma leaf_drive (f : Fibre) (u : Bool) (j : Fin 3) :
    leaf f u j = driveLeaf ↔ flashUses f u ∧ j = 1 := by
  have h := f.leaf_drive (f.key u) j
  rw [f.leaf] at h
  rw [leaf, h, Fibre.key]
  unfold flashUses
  cases f.doubled && !u <;> simp

/-- Input address `i`, identified with the `j`th slot of the row. -/
def AtLeaf (f : ℋ Fibre) (u : ℋ Bool) (i : ℋ Addr) (j : Fin 3) : Prop :=
  Ev (i = leaf f u j)

variable {f : ℋ Fibre} {u : ℋ Bool} {i : ℋ Addr} {j : Fin 3}

lemma parse {i : ℋ Addr} (hi : Ev (i ∈ (row f u).inputs)) :
    ∃ j, AtLeaf f u i j := by
  unfold AtLeaf
  apply Ev.exists_finite.mp
  evt [hi]
  obtain ⟨j, h⟩ := ((row f u).mem_inputs _).mp hi
  exact ⟨j, h.symm.trans (leaf_eq ..)⟩

lemma atLeaf (f : ℋ Fibre) (u : ℋ Bool) (j : Fin 3) :
    AtLeaf f u (leaf f u j) j := Ev.all rfl

lemma AtLeaf.mem (h : AtLeaf f u i j) : Ev (i ∈ (row f u).inputs) := by
  evt [h]
  rw [h, ← leaf_eq]
  exact (row f u).leaf_mem j

lemma AtLeaf.driven (h : AtLeaf f u i j) (he : Ev (i = driveLeaf)) :
    Ev (flashUses f u = true) ∧ j = 1 := by
  have h' : Ev (flashUses f u = true ∧ j = 1) := by
    evt [h, he]
    exact (leaf_drive ..).mp (h.symm.trans he)
  obtain ⟨hu, hj⟩ := Ev.and_iff.mp h'
  exact ⟨hu, Ev.const_iff.mp hj⟩

lemma AtLeaf.control (h : AtLeaf f u i 1) (hu : Ev (flashUses f u = true)) :
    Ev (i = driveLeaf) := by
  evt [h, hu]
  exact h.trans ((leaf_drive ..).mpr ⟨hu, rfl⟩)

/-- Leaf-by-leaf costs, as in the beat calculation. -/
lemma aggregate {P : (ℋ Addr) → ℝ → Prop} (cost : Fin 3 → ℝ)
    (h : ∀ (j : Fin 3) (i : ℋ Addr), AtLeaf f u i j → P i (cost j)) :
    RowCost (row f u) (∑ j, cost j) P := by
  let b : ℋ (Addr → ℝ) := Function.extend (leaf f u) cost (fun _ => 0)
  have he [Cur] (j : Fin 3) : b (leaf f u j) = cost j :=
    (leaf_inj f u).extend_apply ..
  refine ⟨b, Ev.all ?_, fun i hi => ?_⟩
  · intro _ _
    rw [inputs_eq, Finset.sum_image (leaf_inj f u).injOn]
    simp only [he, le_refl]
  · obtain ⟨j, hj⟩ := parse hi
    refine ⟨_, ?_, h j i hj⟩
    evt [hj]
    exact hj.symm ▸ he j

variable [Epoch]

lemma mem_key (f : ℋ Fibre) (u : ℋ Bool) :
    Ev (f.key u ∈ (finalGate f).recipe.keys) :=
  Ev.all (f.key_mem u)

lemma prints (f : ℋ Fibre) : Ev ((finalGate f).Prints [] f.sender) := by
  evt []
  refine ⟨?_, rfl⟩
  change _ ∈ f.starGate.outs
  rw [f.outs, Finset.mem_singleton]

lemma printing (f : ℋ Fibre) : Ev ((finalGate f).Printing []) :=
  (prints f).mono fun h => ⟨_, h⟩

lemma drive_consumes (f : ℋ Fibre) (he : Ev (i = driveLeaf)) :
    Ev ((finalGate f).consumes i = driveSock f.spout) :=
  he.mono fun h => ite_eq_left h

def Fitted (f : ℋ Fibre) : Prop := Ev (f ∈ fibres)

structure SocketAt (f : ℋ Fibre) (i : ℋ Addr) : Prop where
  fitted : Fitted f
  input : Ev (i ∈ (finalGate f).ins)

/-- A token-fed input slot. -/
structure Slot (f : ℋ Fibre) (i : ℋ Addr) : Prop extends SocketAt f i where
  ne : Ev (i ≠ driveLeaf)

lemma slot_iff (hf : Fitted f) : Slot f i ↔ Ev (i ∈ f.slots) := by
  simp only [Fibre.slots, Finset.mem_erase, Ev.and_iff]
  exact ⟨fun h => ⟨h.ne, h.input⟩, fun h => ⟨⟨hf, h.2⟩, h.1⟩⟩

lemma SocketAt.port (h : SocketAt f i) : Ev (i ∈ (finalGate f).ports) :=
  h.input.mono fun hi => Finset.mem_union_left _ hi

lemma SocketAt.cases (h : SocketAt f i) : Slot f i ∨ Ev (i = driveLeaf) := by
  by_cases he : Ev (i = driveLeaf)
  · exact .inr he
  exact .inl ⟨h, Ev.not_iff.mpr he⟩

lemma Slot.consumes (h : Slot f i) :
    Ev ((finalGate f).consumes i = (senderToken f i).out) :=
  h.ne.mono fun he => ite_eq_right he

lemma AtLeaf.socket (h : AtLeaf f u i j) (hf : Fitted f) : SocketAt f i := by
  refine ⟨hf, ?_⟩
  evt [h]
  rw [h]
  exact f.mem_ins.mpr ⟨_, f.key_mem u, j, f.leaf ..⟩

lemma AtLeaf.slot (h : AtLeaf f u i j) (hf : Fitted f) (hne : j ≠ 1) : Slot f i :=
  (h.socket hf).cases.resolve_right fun he => hne (h.driven he).2

section
variable [Bench]

namespace Fitted
variable (hf : Fitted f)
include hf

lemma aboard : OnBoard (finalGate f) := final_onBoard hf

lemma aux (u : ℋ Bool) : BareAux (finalGate f) (f.key u) :=
  ScatterLaw.printing hf.aboard (mem_key f u) (printing f)

lemma bare (u : ℋ Bool) (n : ℋ ℤ) :
    BareLaws false (finalGate f) (f.key u) z id id
      (fun e => (finalGate f).bare e n (f.key u)) :=
  BareTwist.bare hf.aboard (mem_key f u) n (.printing (printing f))

lemma screen (u : ℋ Bool) : SingleScreen 0 (finalGate f) (f.key u) finalScreen :=
  (FinalKit.law hf).screen (mem_key f u)

lemma screenOK : ScreenOK (finalGate f) finalScreen :=
  (hf.screen true).toScreenOK

lemma tone (hi : AtLeaf f u i j) :
    Ev (∀ n : ℤ, (row f u).tone n i = Far.sign j * n) := by
  evt [hf.aboard.valid.clear.wf, hi, mem_key f u] with hw hi hk
  intro n
  rw [hi, ← leaf_eq]
  exact (hw.row _ hk).tone_leaf n j

end Fitted

lemma Slot.active (h : Slot f i) : Token.Active (senderToken f i) :=
  let hw := FinalKit.law h.fitted
  let hs := (slot_iff h.fitted).mp h
  Bench.active (hw.valid hs) (hw.installed hs)

end

/-! ## Screen correspondence and token pullback -/

def lift [Cur] (f : Fibre) (v : X 3) : X 4 :=
  (((finalGate f).label []).screen finalScreen).mv v

def onLeaf [Cur] (f : Fibre) (i : Addr) (v : X 3) : X 3 :=
  ((finalGate f).label i).proj.mv (lift f v)

def inkLin [Cur] (f : Fibre) (i : Addr) : X 3 →L[ℝ] X 3 :=
  H.val⁻¹ • quartet.out.proj.clm.comp
    ((((finalGate f).label i).screen finalScreen).clm)

/-- Slot payload corresponding to a glyph in physical output labels. -/
def ink [Cur] (f : Fibre) (i : Addr) (J : Glyph) : Token.Scalar :=
  fun w => J (inkLabel f i w)

/-- The linear token receipt from `ink`. -/
def pull [Cur] (f : Fibre) (i : Addr) (e : LF) (n : ℤ) (J : Glyph) : Profile :=
  (senderToken f i).linear e n (ink f i J)

lemma outPort (f : ℋ Fibre) : Ev ([] ∈ (finalGate f).ports) :=
  (prints f).mono fun h => Finset.mem_union_right _ h.1

variable {x x' c c' : ℝ} {v w : ℋ (X 3)} {J J' : ℋ Glyph}

section
variable [Bench]

namespace Fitted
variable (hf : Fitted f)
include hf

lemma reg (hi : Ev (i ∈ (finalGate f).ports)) :
    Label.Reg K ((finalGate f).label i) :=
  hf.aboard.valid.clear.label hi

lemma screen_bd (hi : Ev (i ∈ (finalGate f).ports)) :
    K.Bd 0 (((finalGate f).label i).screen finalScreen) :=
  (hf.reg hi).screen_bd hf.screenOK.bd (hf.screenOK.lo hi)

lemma lift_tangent (v : ℋ (X 3)) : Ev (finalScreen ⬝ᵥ lift f v = 0) :=
  (hf.screenOK.pos (outPort f)).mono fun h => Label.dot_screen h.ne' _

lemma project (v : ℋ (X 3)) : Ev (onLeaf f [] v = v) :=
  (hf.reg (outPort f)).ok.mono fun h => h.proj_screen ..

lemma lift_fine (hv : K.Fine x v) : K.Fine x (lift f v) :=
  (hf.screen_bd (outPort f)).mvFine hv

end Fitted

namespace SocketAt
variable (h : SocketAt f i)
include h

lemma fine (hv : K.Fine x v) : K.Fine x (onLeaf f i v) :=
  (h.fitted.reg h.port).proj.mvFine (h.fitted.lift_fine hv)

/-- On the screen, going through any input port reads the right label. -/
lemma roundtrip (v : ℋ (X 3)) :
    Ev (inkLabel f i (onLeaf f i v) = H.val⁻¹ • v) := by
  evt [(h.fitted.reg h.port).ok, h.fitted.screenOK.pos h.port, h.fitted.lift_tangent v,
    h.fitted.project v, (FinalKit.law h.fitted).out] with ho hp ht he heq
  rw [inkLabel, onLeaf, ho.screen_proj hp.ne', ht, zero_div, zero_smul, sub_zero, ← heq]
  exact congrArg _ he

lemma ink_bd (hv : K.Bd x v) : K.Bd (x - a) (inkLabel f i v) := by
  have hH : K.Mag a H.val := by simpa only [mul_one] using H_mag.mp H.val_mag
  unfold inkLabel
  rw [sub_eq_add_neg, add_comm]
  exact hH.inv.bd.smul (Bd.mv₀ (K.const_bd _) ((h.fitted.screen_bd h.port).mv₀ hv))

lemma target (hj : Glyph.Good x c J) :
    Token.Target (x - a) c (ink f i J) := by
  intro w
  change K.Sym _ _ (fun v => J (inkLin f i v)) w
  refine (hj (inkLin f i w)).comp (f := fun v => inkLin f i v)
    (.of_linear (inkLin f i) ?_)
  intro j k
  have bv := h.ink_bd (K.const_bd (axis (X 3) j))
  rw [zero_sub] at bv
  exact ((K.pow_mag x).bd.mul (bv.coord k)).dom

end SocketAt
end

variable {e e' : ℋ LF} {n : ℋ ℤ}

/-- Low background at fixed flash-top. -/
def Back (e : ℋ LF) := LFGood flashTop 1.008 e

abbrev Cap (x : ℝ) := z ≤ x ∧ x ≤ flashTop

lemma background (he : LFGood x 1.008 e) (hx : x ≤ flashTop) : Back e :=
  he.mono le_rfl hx le_rfl

lemma dac_sharp (he : LFGood x 1.008 e) : Dac.SharpLF (x - a) e := by
  rwa [Dac.SharpLF, sub_add_cancel]

lemma Back.dac (h : Back e) : Dac.SharpLF (flashTop - a) e := dac_sharp h

lemma steady (he : LFGood x 1.008 e) : lfView.Plot .arc (fun _ => e) :=
  fun y hy => by
    have h := he.bd y hy
    change K.g.Dom (e y) (1 * K.val ^ (-1.008 : ℝ)) at h
    simp only [one_mul] at h
    exact .const (Bd.of_dom h).modt

/-- Tiny loss allowed in the token cost bound (for passing from split to unsplit). -/
abbrev shaving : ℝ := 0.000001

section
lemma top_eq : flashTop = 0.2 * m := rfl
variable [Ladder]

lemma cap_top : Cap flashTop := ⟨by price only [top_eq], le_rfl⟩

lemma Cap.low (hx : Cap x) : Dac.Low (x-a) := ⟨by price only [hx.1], by price only [hx.2, top_eq]⟩

lemma Cap.test (hx : Cap x) : z ≤ x ∧ x ≤ 0.051 := ⟨hx.1, by price only [hx.2, top_eq]⟩

lemma Back.full (h : Back e) : LFGood 0.051 1.001 e :=
  (show LFGood _ _ _ from h).mono le_rfl (by price only [top_eq]) (by price only)

lemma Back.screen (h : Back e) : LFGood (a + χ/4) 1.001 e :=
  (show LFGood _ _ _ from h).mono le_rfl (by price only [top_eq]) (by price only)

variable [Bench]
namespace Slot
variable (h : Slot f i)
include h

omit [Ladder] in
lemma targetTop (hj : Glyph.Good flashTop c J) :
    Token.Target Token.band c (ink f i J) :=
  (h.target hj).mono (sub_le_self _ a_pos.le) le_rfl

lemma fit (hx : Cap x) (he : LFGood x 1.008 e) (n : ℋ ℤ) (hj : Glyph.Good x c J) :
    Fit ((finalGate f).consumes i) 0.91 (x-a) c (pull f i e n J) := by
  have hraw := h.active.linear.fit hx.low (dac_sharp he) n hx.low.1
    (by price only [hx.2, top_eq]) (h.target hj)
  rw [add_zero, max_self] at hraw
  exact (hraw.shift (by price only)).congr_socket (h.consumes.mono Eq.symm)

lemma rapid (hx : Cap x) (he : LFGood x 1.008 e) (n : ℋ ℤ) (hj : Glyph.Good x c J) :
    K.Rapid (x-a) (c - shaving) (pull f i e n J) :=
  let hh := h.fit hx he n hj
  hh.rapid.renew (hh.toSplit.pays (by price only))

lemma add (he : Back e) (n : ℋ ℤ)
    (hj : Glyph.Good flashTop c J) (hj' : Glyph.Good flashTop c' J') :
    K.Similar (pull f i e n (J+J')) (pull f i e n J + pull f i e n J') :=
  h.active.linear.add cap_top.low he.dac n (h.targetTop hj) (h.targetTop hj')

lemma smul (he : Back e) (n : ℋ ℤ)
    (hj : Glyph.Good flashTop c J) {α : ℋ ℂ} (ha : K.Modt α) :
    K.Similar (pull f i e n (α • J)) (α • pull f i e n J) :=
  h.active.linear.smul cap_top.low he.dac n (h.targetTop hj) ha

lemma local_zero (he : Back e) (n : ℋ ℤ)
    (hj : Glyph.Good flashTop c J) (v : ℋ (X 3))
    (hz : ∀ y : ℋ (X 3), K.Bd (-Dac.M) (y - v) → K.Negl (J (inkLabel f i y))) :
    K.Negl (pull f i e n J v) := by
  have h₀ := h.active.linear.local_zero cap_top.low he.dac n (h.targetTop hj) v hz
  simpa only [Mat.one_mv] using! h₀

lemma sync (he : Back e) (he' : Back e')
    (hj : Glyph.Good flashTop c J) (hj' : Glyph.Good flashTop c' J')
    {τ : RefTime} (ha : τ.Agrees lfView e e') (hn : τ.has (mark n)) (hs : K.Similar J J') :
    K.Similar (pull f i e n J) (pull f i e' (n + τ.epochs) J') := by
  have hd : Glyph.Good flashTop (min c c') (J-J') :=
    (hj.mono le_rfl (min_le_left ..)).sub (hj'.mono le_rfl (min_le_right ..))
  have hb := h.add he n hd hj'
  simp only [sub_add_cancel] at hb
  refine hb.trans (.trans (g := pull f i e n J') ?_ ?_)
  · intro v
    simpa only [Pi.add_apply, add_sub_cancel_right] using!
      h.local_zero he n hd v (fun y _ => hs _)
  · exact h.active.linear.sync cap_top.low he.dac he'.dac ha _ hn (h.targetTop hj')

lemma plots {e : ℋ (ℝ → LF)} {k : PlotKind} {J : ℋ (ℝ → Glyph)}
    (he : ∀ t : ℋ ℝ, K.PlotDom k t → Back (e t)) (hp : lfView.Plot k e) (n : ℋ ℤ)
    (hj : ∀ t : ℋ ℝ, K.PlotDom k t → Glyph.Good flashTop c (J t)) (ha : K.Plots k J) :
    K.Plots k (fun t => pull f i (e t) n (J t)) :=
  h.active.linear.plot cap_top.low (fun t ht => (he t ht).dac) hp n
    (fun t ht => h.targetTop (hj t ht))
    (fun w => ha (inkLabel f i w))

/-- Pass a translated plot through a token via screen correspondence. -/
lemma move (hx : Cap x) (he : LFGood x 1.008 e) (n : ℋ ℤ)
    {J : ℋ (ℝ → Glyph)}
    (hj : ∀ t : ℋ ℝ, K.Bd 0 t → Glyph.Good flashTop c (J t))
    (hv : K.Fine (x - a) v)
    (hp : K.Plots .arc (fun t y => J t (y + H.val⁻¹ • t • v))) :
    K.Plots .arc (fun t w => pull f i e n (J t) (w + t • onLeaf f i v)) := by
  have ht : K.Plots .arc (fun t w => ink f i (J t) (w + t • onLeaf f i v)) := by
    have ht' : K.Plots .arc (fun t w => J t (inkLin f i w + H.val⁻¹ • t • v)) :=
      fun w => hp (inkLin f i w)
    refine ht'.congr fun t _ => ?_
    evt [h.roundtrip v] with heq
    change inkLin f i (onLeaf f i v) = _ at heq
    funext w
    change _ = J t (inkLin f i _)
    rw [map_add, map_smul, heq, smul_comm]
  have htr := h.active.linear.translate hx.low (fun _ _ => dac_sharp he) (steady he) n
    (fun t ht => h.targetTop (hj t ht)) _ (h.fine hv) ht
  simpa only [Mat.one_mv] using! htr

omit [Ladder] in
lemma nominal (hj : Glyph.Good flashTop c J) (he : Ev (e = 0)) (n : ℋ ℤ)
    (hw : K.Fine 0 w) :
    K.Negl (((finalGate f).consumes i).pos (pull f i e n J) (onLeaf f i w)
      - J (H.val⁻¹ • w)) := by
  have hle : Ev (‖onLeaf f i w‖ ≤ (senderToken f i).radius) := by
    vdom [h.fine hw, h.active.radius, h.active.positive]
  apply (h.active.nominal n (h.targetTop hj) _ hle).congr
  evt [he, h.consumes, h.roundtrip w] with he hc hr
  rw [he, hc, ← hr]
  rfl

end Slot

/-- Nonzero bare output forces glyph support on *each* token leaf. -/
lemma touch (hs : Slot f i) (he : Back e) {F : ℋ (Addr → Profile)}
    (hok : LeafOK (finalGate f) (f.key u) (χ/4) F)
    (hw : ¬ K.Negl ((finalGate f).bare e n (f.key u) F w))
    (hi : Ev (i ∈ (row f u).inputs))
    (hj : Glyph.Good flashTop c J)
    (hFi : Ev (F i = pull f i e n J)) :
    ∃ y : ℋ (X 3), K.Bd (-0.8*m) (y - H.val⁻¹ • w) ∧ ¬ K.Negl (J y) := by
  obtain ⟨v, hv, hnv⟩ := (hs.fitted.bare u n).screen
    ((hs.fitted.screen u).mono (by price only)) he.screen hok hw hi
  change K.Bd _ (v - onLeaf f i w) at hv
  by_contra! hz
  apply hnv
  apply (hs.local_zero he n hj v ?_).congr (hFi.mono fun h => congrFun h.symm _)
  intro y hy
  have hy' : K.Bd (-Dac.M) (y - onLeaf f i w) :=
    hy.sub_tri (hv.mono (by price only))
  apply hz
  apply ((hs.ink_bd hy').mono (by price only)).congr
  evt [hs.roundtrip w] with hr
  rw [← hr]
  exact (inkLin f i).map_sub ..

end

/-! ## Ideal row inputs -/

def select (j : Fin 3) (J : Glyph) : Glyph := if j = 0 then J else 1

omit [Epoch] in
lemma good_select (hj : Glyph.Good x c J) (j : Fin 3) :
    Glyph.Good x (if j = 0 then c else 0) (select j J) := by
  unfold select
  by_cases h : j = 0
  · simpa only [ite_eq_left h]
  · simp only [ite_eq_right h]
    exact Token.Target.one

variable {d d' : ℋ Profile} {p p' : ℝ}

lemma drive_eq (hi : Ev (i = driveLeaf)) :
    Ev (d = flashLeaves e d f n J i) := hi.mono fun h => Eq.symm (ite_eq_left h)

lemma AtLeaf.token_eq (hi : AtLeaf f u i j) (hs : Slot f i) :
    Ev (pull f i e n (select j J) = flashLeaves e d f n J i) := by
  evt [hi, hs.ne] with hi hn
  symm
  rw [flashLeaves, finalFeedPos, ite_eq_right hn, pull]
  refine congrArg _ ?_
  rw [hi]
  fin_cases j <;> rfl

section
variable [Ladder] [Bench]

lemma AtLeaf.fit (hi : AtLeaf f u i j) (hf : Fitted f) (he : Back e)
    (hd : Ev (flashUses f u = true) →
      Fit (driveSock f.spout) 0.91 (flashTop - a) 0 d)
    (hj : Glyph.Good flashTop c J) (n : ℋ ℤ) :
    Fit ((finalGate f).consumes i) 0.91 (flashTop - a) (if j = 0 then c else 0)
      (flashLeaves e d f n J i) := by
  rcases (hi.socket hf).cases with hs | heq
  · exact (hs.fit cap_top he n (good_select hj j)).congr (hi.token_eq hs)
  · obtain ⟨hu, rfl⟩ := hi.driven heq
    exact ((hd hu).congr (drive_eq heq)).congr_socket ((drive_consumes f heq).mono Eq.symm)

omit [Ladder] [Bench] in
lemma change_socket {s t : ℋ Socket} (h : Provenance s e n c d)
    (he : Ev (t = s)) (hd : Ev (d = d')) : Provenance t e n c d' := by
  intro g hg a ha ht
  obtain ⟨hl, v, hv, hu⟩ := h hg ha (by evt [ht, he]; exact ht.trans he)
  exact ⟨hl, v, hv, hu.trans (.of_eq hd)⟩

lemma AtLeaf.provenance (hi : AtLeaf f u i j) (hf : Fitted f) (he : Back e)
    (hd : Ev (flashUses f u = true) → Provenance (driveSock f.spout) e n 0 d)
    (hj : Glyph.Good flashTop 0 J) :
    Provenance ((finalGate f).consumes i) e n 0 (flashLeaves e d f n J i) := by
  intro g hw a ha
  rcases (hi.socket hf).cases with hs | heq
  · have hg := good_select hj j
    rw [ite_self] at hg
    exact change_socket (hs.active.provenance cap_top.low he.dac n (hs.targetTop hg))
      hs.consumes (hi.token_eq hs) hw ha
  · exact change_socket (hd (hi.driven heq).1) (drive_consumes f heq) (drive_eq heq) hw ha

omit [Ladder] [Bench] [Epoch] in
lemma continuous_zero (hj : K.Rapid 0 0 J) (hv : K.Fine 0 v) :
    K.Fine 0 (J v - J 0) := by
  obtain ⟨r, hr, hb⟩ := hv.exists_bd
  have h : K.Bd (-r) (v - 0) := by simpa only [sub_zero]
  have hs (w : ℋ (X 3)) : K.Sym 0 0 J w := by
    simpa only [View.all, one_mul, neg_zero] using hj.band.sym le_rfl w trivial
  exact fine_iff.mpr ⟨r, hr, (h.wander_lip fun w _ => (hs w).drift).mono (by simp)⟩

omit [Ladder] [Bench] [Epoch] in
lemma persists {w y : ℋ ℂ} (h : K.Lo 0 y) (he : K.Fine 0 (w-y)) : K.Lo 0 w := by
  unfold Fine at he
  rw [neg_zero] at he
  simpa only [add_sub_cancel] using h.add he

omit [Ladder] in
lemma AtLeaf.positive (hi : AtLeaf f u i j) (hf : Fitted f) (he : Ev (e = 0))
    (hd : Ev (flashUses f u = true) →
      Fit (driveSock f.spout) 0.91 0 0 d ∧ K.Lo 0 ((driveSock f.spout).pos d 0))
    (hj : Glyph.Good flashTop c J) (hw : K.Fine 0 w)
    (hp : K.Lo 0 (J (H.val⁻¹ • w))) (n : ℋ ℤ) :
    K.Lo 0 (((finalGate f).consumes i).pos (flashLeaves e d f n J i) (onLeaf f i w)) := by
  rcases (hi.socket hf).cases with hs | heq
  · have hg : K.Lo 0 (select j J (H.val⁻¹ • w)) := by
      by_cases h : j = 0
      · simpa only [select, ite_eq_left h]
      · simp only [select, ite_eq_right h, Pi.one_apply]
        exact (K.const_mag one_ne_zero).lo
    have hl := persists hg (hs.nominal (good_select hj j) he n hw).fine
    apply hl.congr
    evt [hs.consumes, hi.token_eq (J := J) (e := e) (d := d) (n := n) hs] with hc ht
    rw [hc, ht]
  · obtain ⟨hr, hl⟩ := hd (hi.driven heq).1
    apply (persists hl (continuous_zero hr.rapid_pos ((hi.socket hf).fine hw))).congr
    evt [drive_consumes f heq,
      drive_eq (f := f) (e := e) (d := d) (n := n) (J := J) heq] with hc ht
    rw [hc, ← ht]

/-- Bare row formula, with provenance for constraint damping and positive-helicity
lower bounds on nominal LF. -/
lemma inputs : FlashInputs where
  row {f} hf u n {e} he {d} hd {c J} hj := by
    change Fitted f at hf
    refine ⟨finalGate f, f.key u, finalScreen, flashLeaves e d f n J, ?_⟩
    exact {
      aboard := hf.aboard
      key := mem_key f u
      cubic := .all rfl
      outs := .all f.outs
      prints := prints f
      port := .all rfl
      screen := (hf.screen u).mono (by price only)
      formula := .all rfl
      row := (aggregate (fun j => if j = 0 then c else 0)
        (fun _ _ hi => hi.fit hf he hd hj n)).mono (by simp)
      inputs := by
        rintro rfl i hi
        obtain ⟨_, ha⟩ := parse hi
        simpa only [ite_self] using ha.fit hf he hd hj n
      provenance := by
        rintro rfl hp i hi
        obtain ⟨_, ha⟩ := parse hi
        exact ha.provenance hf he hp hj
      positive := by
        intro he₀ hp w hw hpos i hi
        obtain ⟨_, ha⟩ := parse hi
        exact ha.positive hf he₀ hp hj hw hpos n }

end

/-! ## Flash law -/

abbrev testWidth : ℝ := 0.051 - a

def inputCost (p c : ℝ) (j : Fin 3) :=
  (if j = 0 then c else if j = 1 then min p 0 else 0) - shaving

lemma cap (h : FlashData x p c e d J) : Cap x := ⟨h.lo, h.hi⟩

lemma back (h : FlashData x p c e d J) : Back e := background h.lf h.hi

lemma text (h : FlashData x p c e d J) : Glyph.Good flashTop c J :=
  h.good.mono h.hi le_rfl

lemma modtGain : K.Modt (K.val ^ (χ/2)) := (K.pow_mag _).bd.modt

section
variable [Ladder] [Bench]

lemma input_rapid (h : FlashData x p c e d J) (hf : Fitted f) (n : ℋ ℤ)
    (hi : AtLeaf f u i j) :
    K.Rapid (x-a) (inputCost p c j) (flashLeaves e d f n J i) := by
  rcases (hi.socket hf).cases with hs | heq
  · apply ((hs.rapid (cap h) h.lf n (good_select h.good j)).congr (hi.token_eq hs)).mono le_rfl
    unfold inputCost; split
    · exact le_rfl
    · split
      · exact sub_le_sub_right (min_le_right ..) _
      · exact le_rfl
  · apply (h.drive.congr (drive_eq heq)).mono le_rfl
    obtain ⟨_, rfl⟩ := hi.driven heq
    exact le_trans (sub_le_self _ (show 0 ≤ shaving by unfold shaving; norm_num)) (min_le_left ..)

lemma ok_at (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ)
    (hx : x-a ≤ x') : LeafOK (finalGate f) (f.key u) x' (flashLeaves e d f n J) := by
  intro i hi
  obtain ⟨_, ha⟩ := parse hi
  exact ⟨_, (input_rapid h hf n ha).mono hx le_rfl⟩

lemma ok (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ) :
    LeafOK (finalGate f) (f.key u) testWidth (flashLeaves e d f n J) :=
  ok_at h hf u n (sub_le_sub_right (cap h).test.2 a)

/-- Cap and cost: sharpen the rough estimate via screen glide. -/
lemma output_rapid (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ) :
    K.Rapid (x-a) (c + min p 0 - 0.0002) (flashAux e d f u n J) := by
  have hb := (hf.aux u).bare.rough (back h).full n (u := flashLeaves e d f n J)
    (aggregate (inputCost p c) (fun _ _ hi =>
      (input_rapid h hf n hi).mono (sub_le_sub_right (cap h).test.2 a) le_rfl))
  have hb' := (hf.bare u n).cap (cap h).test
    ((hf.screen u).mono (cap h).low.1).glideRow (h.lf.mono le_rfl le_rfl (by price only))
    (ok_at h hf u n le_rfl) hb
  apply (hb'.smul (K.pow_mag (χ/2)).bd).mono le_rfl
  rw [Fin.sum_univ_three]
  change _ ≤ c - shaving + (min p 0 - shaving) + (0 - shaving) - _ - _
  unfold shaving
  price only

lemma locality (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ)
    (hz : ∀ y : ℋ (X 3), K.Bd (-0.8*m) (y - H.val⁻¹ • w) → K.Negl (J y)) :
    K.Negl (flashAux e d f u n J w) := by
  simp only [flashAux, Pi.smul_apply]
  suffices h0 : K.Negl ((finalGate f).bare e n (f.key u) (flashLeaves e d f n J) w) by
    vdom [modtGain, h0]
  by_contra hn
  have hi := atLeaf f u 0
  have hs := hi.slot hf (by decide)
  obtain ⟨y, hy, hm⟩ := touch hs (back h) (ok_at h hf u n (by price only [top_eq, h.hi])) hn hi.mem
    (text h) ((hi.token_eq hs).mono Eq.symm)
  exact hm (hz y hy)

end

lemma first_eq [Cur] (f : Fibre) (u : Bool) (e : LF) (d : Profile) (n : ℤ) (J : Glyph) :
    flashLeaves e d f n J (leaf f u 0) = pull f (leaf f u 0) e n J := by
  have hne : leaf f u 0 ≠ driveLeaf := by
    rw [Ne, leaf_drive]
    simp
  rw [flashLeaves, finalFeedPos, ite_eq_right hne]
  rfl

lemma off_first (hi : Ev (i ∈ (row f u).inputs)) (hne : Ev (i ≠ leaf f u 0)) :
    K.Similar (flashLeaves e d f n J i) (flashLeaves e d f n J' i) := by
  apply Similar.of_eq
  evt [hi, hne]
  obtain ⟨j, he⟩ := ((row f u).mem_inputs _).mp hi
  change Fin 3 at j
  rw [leaf_eq] at he
  rw [← he] at hne ⊢
  fin_cases j
  · exact False.elim (hne rfl)
  · rfl
  · rfl

lemma off_drive (hne : Ev (i ≠ driveLeaf)) :
    K.Similar (flashLeaves e d f n J i) (flashLeaves e d' f n J i) :=
  .of_eq (hne.mono fun hn => by simp only [flashLeaves, finalFeedPos, ite_eq_right hn])

omit [Epoch] in
lemma drive_leaf (hu : Ev (flashUses f u = true)) : AtLeaf f u driveLeaf 1 :=
  ((atLeaf f u 1).control hu).mono Eq.symm

section
variable [Ladder] [Bench]

lemma output_add (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ)
    (hj : Glyph.Good x c' J') :
    K.Similar (flashAux e d f u n (J + J'))
      (flashAux e d f u n J + flashAux e d f u n J') := by
  have h' : FlashData x p c' e d J' := { h with good := hj }
  have hadd : FlashData x p (min c c') e d (J+J') :=
    { h with
      good := (h.good.mono le_rfl (min_le_left ..)).add (hj.mono le_rfl (min_le_right ..)) }
  simp only [flashAux, ← smul_add]
  apply Similar.smul _ modtGain
  have hi := atLeaf f u 0
  refine (hf.aux u).bare.add (back h).full n (ok hadd hf u n)
    (ok h hf u n) (ok h' hf u n) hi.mem ?_
    (fun _ hl hn => ⟨off_first hl hn, off_first hl hn⟩)
  simp only [first_eq]
  exact (hi.slot hf (by decide)).add (back h) n (text h) (text h')

lemma output_drive_add (h : FlashData x p c e d J) (hf : Fitted f) (n : ℋ ℤ)
    (hd : K.Rapid (x-a) p' d') (hu : Ev (flashUses f u = true)) :
    K.Similar (flashAux e (d + d') f u n J)
      (flashAux e d f u n J + flashAux e d' f u n J) := by
  have h' : FlashData x p' c e d' J := { h with drive := hd }
  have hadd : FlashData x (min p p') c e (d+d') J :=
    { h with
      drive := (h.drive.mono le_rfl (min_le_left ..)).add (hd.mono le_rfl (min_le_right ..)) }
  simp only [flashAux, ← smul_add]
  apply Similar.smul _ modtGain
  refine (hf.aux u).bare.add (back h).full n (ok hadd hf u n)
    (ok h hf u n) (ok h' hf u n) (drive_leaf hu).mem ?_
    (fun _ _ hn => ⟨off_drive hn, off_drive hn⟩)
  exact .refl

variable {α : ℋ ℂ}

lemma output_scalar (h : FlashData x p c e d J) (hf : Fitted f)
    (h' : FlashData x p' c' e d' J') (hi : AtLeaf f u i j)
    (hs : Far.sign j = 1) (ha : K.Modt α)
    (hit : K.Similar (flashLeaves e d' f n J' i) (α • flashLeaves e d f n J i))
    (miss : ∀ l : ℋ Addr, Ev (l ∈ (row f u).inputs) → Ev (l ≠ i) →
      K.Similar (flashLeaves e d' f n J' l) (flashLeaves e d f n J l)) :
    K.Similar (flashAux e d' f u n J') (α • flashAux e d f u n J) := by
  have hb := (hf.aux u).bare.smul (back h).full n (ok h' hf u n)
    (ok h hf u n) hi.mem ha hit miss
  apply (hb.smul modtGain).congr (.all rfl)
  evt [hf.tone hi] with ht
  have he : (finalGate f).inputScalar true (f.key u) i α = α := by
    change (if true && (row f u).tone 1 i < 0 then _ else _) = _
    rw [ht, hs]
    rfl
  rw [he, smul_comm]
  rfl

lemma output_drive_smul (h : FlashData x p c e d J) (hf : Fitted f) (n : ℋ ℤ)
    (ha : K.Modt α) (hu : Ev (flashUses f u = true)) :
    K.Similar (flashAux e (α • d) f u n J) (α • flashAux e d f u n J) := by
  obtain ⟨_, ha⟩ := ha
  exact output_scalar h hf { h with drive := h.drive.smul ha }
    (drive_leaf hu) rfl ha.modt .refl (fun _ _ hn => off_drive hn)

lemma output_smul (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ)
    (ha : K.Modt α) :
    K.Similar (flashAux e d f u n (α • J)) (α • flashAux e d f u n J) := by
  obtain ⟨_, ha⟩ := ha
  have hi := atLeaf f u 0
  refine output_scalar h hf { h with good := h.good.smul ha }
    hi rfl ha.modt ?_ (fun _ hl hn => off_first hl hn)
  simp only [first_eq]
  exact (hi.slot hf (by decide)).smul (back h) n (text h) ha.modt

omit [Ladder] in
lemma output_sync [BeamOK] (h : FlashData x p c e d J) (hf : Fitted f) (u : ℋ Bool)
    (h' : FlashData x' p' c' e' d' J')
    {τ : RefTime} (hn : τ.has (mark n))
    (he : τ.Agrees lfView e e') (hd : Ev (flashUses f u = true) → K.Similar d d')
    (hj : K.Similar J J') :
    K.Similar (flashAux e d f u n J) (flashAux e' d' f u (n + τ.epochs) J') := by
  unfold flashAux
  apply Similar.smul _ modtGain
  refine (hf.aux u).bare.sync (back h).full (back h').full n
    (ok h hf u n) (ok h' hf u _) (τ := τ) ?_ ?_ ?_
  · change τ.has (mark (n + 0))
    simpa only [add_zero]
  · rintro y ⟨c, _, hv⟩
    exact he y (Cell.view_sub c _ hv).1
  · intro i hi
    obtain ⟨j, ha⟩ := parse hi
    rcases (ha.socket hf).cases with hs | hz
    · have ht : K.Similar (select j J) (select j J') := by
        by_cases hj' : j = 0
        · simpa only [select, ite_eq_left hj']
        · simp only [select, ite_eq_right hj']; exact .refl
      exact (hs.sync (back h) (back h') (good_select (text h) j)
        (good_select (text h') j) he hn ht).congr (ha.token_eq hs) (ha.token_eq hs)
    · exact (hd (ha.driven hz).1).congr (drive_eq hz) (drive_eq hz)

lemma output_plots (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ)
    {e : ℋ (ℝ → LF)} {d : ℋ (ℝ → Profile)} {J : ℋ (ℝ → Glyph)} {k : PlotKind}
    (h : ∀ t : ℋ ℝ, K.PlotDom k t → FlashData x p c (e t) (d t) (J t))
    (he : lfView.Plot k e) (hd : K.Plots k d) (hj : K.Plots k J) :
    K.Plots k (fun t => flashAux (e t) (d t) f u n (J t)) := by
  unfold flashAux
  apply Plots.smul _ (.const modtGain)
  refine (hf.aux u).bare.plots (fun t ht => (back (h t ht)).full) n
    (c := min c (min p 0) - shaving) ?_ he ?_
  · intro t ht i hi
    obtain ⟨_, ha⟩ := parse hi
    apply (input_rapid (h t ht) hf n ha).mono
      (sub_le_sub_right (cap (h t ht)).test.2 _)
    unfold inputCost
    apply sub_le_sub_right
    split
    · exact min_le_left ..
    · apply (min_le_right ..).trans
      split
      · exact le_rfl
      · exact min_le_right ..
  · intro i hi
    obtain ⟨j, ha⟩ := parse hi
    rcases (ha.socket hf).cases with hs | hz
    · have hp : K.Plots k (fun t => select j (J t)) := by
        by_cases he : j = 0
        · simpa only [select, ite_eq_left he]
        · simp only [select, ite_eq_right he]
          exact fun _ => K.plot_const _ _
      exact (hs.plots (fun t ht => back (h t ht)) he n
        (fun t ht => good_select (text (h t ht)) j) hp).congr fun _ _ => ha.token_eq hs
    · exact hd.congr fun _ _ => drive_eq hz

/-- Moving tangentially to the screen. -/
lemma output_move (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ)
    (hx : Cap x) (he : LFGood x 1.008 e) (hd : K.Rapid (x-a) p d)
    {J : ℋ (ℝ → Glyph)}
    (hj : ∀ t : ℋ ℝ, K.Bd 0 t → Glyph.Good flashTop c (J t))
    (hv : K.Fine (x-a) v)
    (hp : K.Plots .arc (fun t y => J t (y + H.val⁻¹ • t • v))) :
    K.Plots .arc (fun t w => flashAux e d f u n (J t) (w + t • v)) := by
  have data (t : ℋ ℝ) (ht : K.Bd 0 t) : FlashData flashTop p c e d (J t) :=
    ⟨cap_top.1, le_rfl, background he hx.2, hd.mono (sub_le_sub_right hx.2 _) le_rfl,
      hj t ht⟩
  have hl := hf.lift_fine hv
  have hg := ((hf.screen u).mono hx.low.1).glideRow
  have bare := (hf.bare u n).twist hx.test (fun _ _ => he.mono le_rfl le_rfl (by price only))
    (steady he) hl (hg.shift hl (hf.lift_tangent v))
    (u := fun t => flashLeaves e d f n (J t))
    (fun t ht => ok (data t ht) hf u n)
  simp only [flashAux, Pi.smul_apply]
  apply Plots.smul _ (.const modtGain)
  refine twists_plain.mp ((bare ?_).vel (hf.project v))
  intro i hi
  change K.Twists (onLeaf f i v) 0 _
  obtain ⟨j, ha⟩ := parse hi
  rcases (ha.socket hf).cases with hs | hz
  · have hp' : K.Plots .arc (fun t y => select j (J t) (y + H.val⁻¹ • t • v)) := by
      by_cases he : j = 0
      · simpa only [select, ite_eq_left he]
      · simp only [select, ite_eq_right he, Pi.one_apply]
        exact fun _ => K.plot_const _ _
    have ht := hs.move hx he n (fun t ht => good_select (hj t ht) j) hv hp'
    exact (twists_plain.mpr ht).congr fun _ _ => ha.token_eq hs
  · exact (hd.twists hx.low.1 ((ha.socket hf).fine hv)).congr fun _ _ => drive_eq hz

omit [Ladder] in
lemma law [BeamOK] (hf : Fitted f) (u : ℋ Bool) (n : ℋ ℤ) : FlashLaw f u n where
  rapid h := output_rapid h hf u n
  local_zero h _ := locality h hf u n
  add h := output_add h hf u n
  smul h := output_smul h hf u n
  drive_add h := output_drive_add h hf n
  drive_smul h := output_drive_smul h hf n
  sync h := output_sync h hf u
  plots := output_plots hf u n
  move := fun {_} hx {_} he {_ _} hd {_ _} hj {_} hv hp => output_move hf u n hx he hd hj hv hp

end

end Burst

open Burst

-- end internal

public theorem flashKit : Usually FlashKit := /-impl-/ by
  generic e =>
    have : Bench := demand% bench
    have : BeamOK := demand% beamOK
    exact ⟨fun hf => Burst.law hf⟩

public theorem flashInputs : Usually FlashInputs := /-impl-/ by
  generic e =>
    have : Bench := demand% bench
    have : Ladder := demand% ladder
    exact inputs

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
