module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Tools
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Service
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Launch
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Recover
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Central
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Static

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness Frames FrameBridge Filter Topology

universe uI uL

private theorem excess_le {L : Type*} [RankLat L] (unit : total L = 1)
    {d : Deg L ℝ} (h : d.EFin) (z : F L) (U : L) (r : d.Reg U) :
    d.deg U - pair (indic U) z ≤ dist d.opt z := by
  have small : size (indic U) ≤ 1 := by
    rw [size_indic, Real.sqrt_le_one]
    exact (len_le_total U).trans_eq unit
  rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm]
  apply (sub_le_sub (h.deg_le_pair r) le_rfl).trans
  exact (le_of_abs_le (abs_pair_sub_left ..)).trans (mul_le_of_le_one_right dist_nonneg small)

section
variable {v : Dims kindBlocks} {O : Orchard.{uI,uL} v} {n : ℕ}

private def readFrame (S : O.Band) (c : FChain S.L)
    (Z : Subst v (jointDims n)) : Frame S n where
  Z := Z
  chain := c
  residual p :=
    dist ((S.h.grade c).test p.sq).opt (c.center (fun i => p.sq.dot (S.h.means c i)))

private theorem readGood [Tools.{uL}] {S : O.Band} {c : FChain S.L}
    (unit : total S.L = 1) (strict : c.Strict) (reg : S.h.ChainReg c)
    (g : (S.h.grade c).EIGood O.euler) (Z : Subst v (jointDims n)) :
    (readFrame S c Z).Good where
  pos := strict.mass_pos
  reg i b := by cases b; exact reg.lo i; exact reg.hi i
  continuous k := (Tools.opt g k).dist (WProd.continuous_central.comp
    (continuous_pi fun i => Form.continuous_dot (Form.continuous_sq ..) continuous_const))
  bound p U hu := by
    let cut : c.Gr := WProd.mk fun i => ⟨U i, (hu i).1, (hu i).2.1⟩
    have reg : ((S.h.grade c).test p.sq).Reg cut := fun i => (hu i).2.2
    apply le_trans _ (excess_le (c.total_gr.trans unit) (g.test p.sq_nonneg)
      (c.center (fun i => p.sq.dot (S.h.means c i))) cut reg)
    rw [Deg.deg_test, Deg.deg_grade, map_sum, c.pair_center, ← Finset.sum_sub_distrib]
    simp only [WProd.get_indic, len_indic]
    exact le_rfl

end

namespace Launchpad

variable {r d : ℕ} {O : Orchard (launchDims r)} {S : O.Band}
  (p : Launchpad S) (c : FChain S.L) (w : Col r d)

private theorem rho (x : Test d) :
    (readFrame S c (readout w)).rho x =
      p.data.residual c x.idx (Frames.eval w (pm x.idx x.vec)) := by
  simp only [Frame.rho, readFrame, p.readout_test]
  rfl

private theorem gram (x y : Test d) :
    (readFrame S c (readout w)).gram x y =
      p.data.gram c x.idx y.idx
        (Frames.eval w (pm x.idx x.vec)) (Frames.eval w (pm y.idx y.vec)) := by
  rw [Frame.gram]
  have test (z) :
      (((readFrame S c (readout w)).Z).probe z).sq =
        p.data.test z.idx (Frames.eval w (pm z.idx z.vec)) :=
    p.readout_test w z
  rw [test, test]
  rfl

private theorem cgram (x y : Test d) :
    (∑ a, O.w a *
      (Law.eval ((readFrame S c (readout w)).color a) x *
        Law.eval ((readFrame S c (readout w)).color a) y)) =
      p.data.cgram (Frames.eval w (pm x.idx x.vec)) (Frames.eval w (pm y.idx y.vec)) := by
  simp only [Frame.color, readFrame, p.readout_color]
  rfl

end Launchpad
open Launchpad

variable {R : ℕ → ℕ} {O : ∀ i, Orchard.{uI,uL} (launchDims (R i))}

private theorem promising [Tools.{uL}] {l : Filter ℕ} {d : ℕ}
    {S : ∀ i, (O i).Band} {p : ∀ i, Launchpad (S i)}
    {α : ℝ} {M : ℕ → ℝ}
    {c : ∀ i, FChain (S i).L} {w : ∀ i, Col (R i) d}
    (b : ∀ i, (O i).Basic)
    (good : ∀ i, (S i).Good)
    (h : Output l kindBlocks.κ (fun i => (p i).data) α M c w) :
    Promising l (α * 4) (fun j => 1 + M j + M j)
      (fun i => readFrame (S i) (c i) (readout (w i))) where
  good i := readGood (good i).total (h.graded i).strict (h.graded i).reg (h.graded i).good _
  moment j k x y := by
    filter_upwards [h.moment j x y, h.moment j y x] with i a e
    exact (p i).moment_bound (b i) _ _ _ _ _ _ a e
  residual x := (h.residual x.idx (pm x.idx x.vec)).congr (fun i => ((p i).rho ..).symm)
  covariance x y := by
    have e := h.covariance x.idx y.idx (pm x.idx x.vec) (pm y.idx y.vec)
    rw [J_pm, J_pm_same, mul_zero, zero_mul, add_zero, ← mul_assoc] at e
    refine e.congr fun i => ?_
    rw [(p i).gram, (p i).cgram]

public theorem assemble [Tools.{uL}] [Orchard.Swing.{uI,uL}] [Extraction.{uL}] :
    TwoLaws.{uI,uL} := by
  constructor
  intro l hl R hr O good calls C _ _ _ _ K γ n τ hK hg large small seed
  have b (i) := (good i).basic
  choose π slope launch using seed
  choose P S see band recov strong using fun i =>
    Orchard.Swing.produce (good i) hK (launch i) _ (tests_countable _)
  choose p num valid bounds using fun i =>
    exists_good (hr i) (b i) (band i) (Tools.width_nonneg _) (slope i) hK (strong i)
  have input : Input l kindBlocks.κ (fun i => (p i).data) := {
    valid := valid
    kappa := fun _ _ => rfl
    large := large.congr fun i => (num i).symm
    bounds := ⟨100*K, γ, fun i => |τ i|, by linarith only [hK], hg, by simpa using small.abs,
      .of_forall fun i => ⟨abs_nonneg _, bounds i⟩⟩ }
  obtain ⟨α,M,ha,out⟩ := Extraction.extract hl input
  refine ⟨_,_,mul_pos ha (by norm_num : (0:ℝ) < 4),
    one_le_inflate (fun j => 1 + M j + M j), fun d hd => ?_⟩
  obtain ⟨c,w,-,h⟩ := out d hd (fun _ => Set.univ) (fun _ => dense_univ)
  obtain ⟨a,r⟩ := (promising b band h).recover hl b calls see recov
  exact ⟨a, r.finish calls⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Law
