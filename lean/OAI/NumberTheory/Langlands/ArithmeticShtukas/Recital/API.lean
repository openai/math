module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Stems.Sung
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantabile
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI

/-! # Recital: ABI for horizontal cyclotomic row directions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open CategoryTheory.Langlands

section
open LatticeModifications ArithmeticIntersections Meters EN

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {p : Nat.Primes}

variable {r : KitRep finiteKit (FB C)} {G : Geo finiteKit}

/-- Mark all local digit motions on *bounded annuli*. -/
def Motion (t : Tour p C) (M : PhysicalModel p G) (V : Vocal r G) : Prop :=
  ∀ {S U}, Guitar S U → Annular U →
  ∀ (D : ALab finiteKit) [Digit.PPower p.val D]
    (u : Cyc.K p → Digit.DShell p D), Digit.MovesOn S U u →
    ∀ h : FB.Active (r.wire D.lab), Jensen.MarkOn (FB.system C) U (t.raw S U)
      (fun z => h.row.asCell.symm (V.draw (M.read D (u z))))

variable [TensorMeasured (FG C)] {N : Ac.{0}} [Tensor N]
  {S : WireSys N} {F : TFun N (FB C)}
  {s : Soundcheck p S F}

/-- Separator witnesses, w.r.t. horizontal cuts. -/
def Separates (t : s.Stems) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i j : s.I, t.lag i = 0 → t.lag j = 0 →
    PadicInt.toZModPow n (t.amp i).val ≠ PadicInt.toZModPow n (t.amp j).val →
    ∃ (X : N) (x : S.pred X), (t.rung n).mem x ∧ s.Has x ∧ s.still i x ≠ s.still j x

end
open LatticeModifications ArithmeticIntersections Meters EN

/-- Horizontal cyclotomic row theorem. -/
class API : Prop where
  perform [GenericKit.{0}] [LMS.CompletionTheory.{0}] [VelocityKit.{0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [TensorMeasured (FG C)]
    {N : Ac.{0}} [Tensor N] {S : WireSys N} [S.Complete] {F : TFun N (FB C)}
    {p : Nat.Primes} {s : Soundcheck p S F} {t : s.Stems}
    {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    {N₀ : Sky finiteKit B.R} [N₀.Grouped] [N₀.Good] {T : PlaceTower}
    {Q : Sky.Screen B N₀ (Physical.script T)} {w : ℝ} {e : (B.prime p).Eval}
    (hq : Q.Valid Set.univ Physical.rate w)
    (hp : Player (Physical.model (Q.eval e)) w)
    (hs : s.Valid) {r : KitRep finiteKit N}
    {V : Vocal (r.seq F.core) (N₀.fiber e)} (hv : V.Good)
    {u : Tour p C} (hu : u.Valid) (he : s.toMixer = u.mixer)
    (hm : Motion u (Physical.model (Q.eval e)) V)
    (ht : t.Sung B N₀ e r.wire V.draw) :
    Separates t ∧ ∀ f, s.Shows f →
      Cantabile f (Physical.model (Q.eval e)) r.wire V.draw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
