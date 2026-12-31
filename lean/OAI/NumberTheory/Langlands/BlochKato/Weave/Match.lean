module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SparkClass
import OAI.NumberTheory.Langlands.BlochKato.Weave.Shade
import OAI.NumberTheory.Langlands.BlochKato.Weave.Splinters
import OAI.NumberTheory.Langlands.BlochKato.Valve
import OAI.NumberTheory.Langlands.BlochKato.World.Bare
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.Mark.Rename

/-!
# Sparking patterns for D9
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands Combinatorics.Langlands

open ArithmeticIntersections Packet Mark World Descent

section Action

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

lemma gt_smul {G : Type} [Group G] [ActsOnScores G] [MulAction G L] [RankAction G L]
    (g : G) (x : Score2 L) (t) : (g • x).gt t = g • x.gt t :=
  (RankAction.map L g).gt_mapScore ..

variable [MulAction Circuit L] [RankAction Circuit L]
variable {ι : Type}

def spin (c : Circuit) (A : CellFrame L ι) := A.map (RankAction.iso L c)

lemma spin_resolve {A : CellFrame L ι} {f : ι → ℝ} {φ : ℝ → ℝ} {x}
    (h : Resolves A f φ x) (c : Circuit) :
    Resolves (spin c A) f φ (c • x) := by
  intro u
  change RankAction.iso L c (A _) = _
  simp_rw [h u, OrderIso.map_iInf, RankAction.iso_apply, gt_smul]

end Action

lemma ignite {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [MulAction Sym L] [RankAction Sym L] [MulAction Circuit L] [RankAction Circuit L]
    {h : Heat L} (l : h.Law) {s} (hs : IsReg s) :
    ConeOpposite (h.line s 1).val (h.line s (-1)).val := by
  apply ConeOpposite.of_dist_eq
  · change dist (h.line s 1) 0 = dist (h.line s (-1)) 0
    simpa [l.line_zero hs] using (l.dist_line (-1) 0 hs).symm
  · change dist (h.line s 1) (h.line s (-1)) = 2 * dist (h.line s 1) 0
    exact (l.dist_line 1 (-1) hs).trans (by norm_num)

open Lab Stitch Section

section Cloth

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  [HaveMarker]
  {Y Z : ALab finiteKit}
  {p : Pulse (C.G k) (C.A k) Y Z}
  {q : Dial W.Ext} {c : C.A k → Circuit} {R : ℝ} {φ : ℝ → ℝ}

def coat (p : Pulse (C.G k) (C.A k) Y Z) (R : ℝ) (q : Dial W.Ext)
    (c : C.A k → Circuit) : W.Pattern (C.A k) where
  age := Kit.groove p
  I _ := q.ι
  frame j := spin (c j) q.frame
  val _ := pitch q
  lift _ := R - q.up.mean
  width _ := 2*R

lemma coat_temp (j) :
    (coat p R q c).temp j = c j • played q :=
  Score2.ext (by funext t; rfl)

variable {x : Centered W.Ext} {y : Score2 W.Ext} (hq : Focus R φ x.val y q)

include hq

lemma coat_valid (hp : Strip p) : (coat p R q c).Valid where
  nn := hp.nn
  short := hp.short
  sep := hp.sep
  center j := by
    rw [coat_temp, Score2.toScore_smul, Score.mean_smul, hq.zero]
  lift _ := by
    change R - q.up.mean ∈ Set.Icc _ (2*R)
    obtain ⟨h,g⟩ := hq.mean
    constructor <;> linarith
  bound _ m := by
    change R - q.up.mean - (q.f m - q.up.mean) ∈ Set.Icc _ (2*R)
    obtain ⟨h,g⟩ := hq.bounds m
    constructor <;> linarith

variable {u : Set Wire} (hx : Supports u x.val) (hy : Supports u y)
    (hc : ∀ j, Supports u (c j))

include hx hy hc

lemma backcloth (j s) : Supports u (spin (c j) q.frame s) := by
  intro g hg
  change g • c j • q.frame s = _
  rw [smul_circuit_smul, hc j g hg, q.fixed_part hq.trims g (hx g hg) (hy g hg)]
  rfl

variable {i : Bool}

lemma image (hp : Strip p) (P : Pack) (hu : Local u) (d : P.wire ∉ u)
    (e : Equiv.Perm (C.A k)) (f : C.A k → Profile (C.A k))
    (pull : ∀ g, (f g).pull (C.label k) = (turn (!i) (Kit.groove p (e g))).toProfile) :
    (coat p R q c).stitches.slim W.fresh.emb (!i) W.stage 0 P =
      W.flareSlot P f (sweep R φ) (fun g => c (e g) • x) := by
  change (⨆ j : C.A k, ((coat p R q c).pin j).slim _ _ _ _ _) = _
  rw [← e.iSup_comp]
  unfold World.flareSlot
  apply iSup_congr
  intro g
  let j := e g
  let U t := W.stage.slot P (.single 0 ((R - t).toNNReal • (f g).pull (C.label k)))
  have anti : Antitone U := by
    intro t t' le
    refine W.stage.mds.mono P (Finsupp.single_le_single.mpr ?_)
    intro z
    exact mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (sub_le_sub_left le R)))
      (Profile.nonneg _ z)
  have supU t : Supports {P.wire} (U t) := by
    intro σ h
    rw [show U t = W.stage.slot P _ from rfl, ← W.stage.slot_smul, P.supports σ h]
  have supX t : Supports u ((c j • x.val).gt t) := by
    intro σ h
    rw [← gt_smul, smul_circuit_smul, hc j σ h, hx σ h]
  have sh := shade W.fresh.emb (.singleton P.wire) hu (Set.disjoint_singleton_left.mpr d)
    anti supU (spin_resolve hq.resolves (c j)) (backcloth hq hx hy hc j) supX
  refine Eq.trans ?_ (sh.trans ?_)
  · unfold Stitch.slim
    apply iSup_congr
    intro m
    have eq : ((coat p R q c).pin j).f m =
        ((R - q.f m).toNNReal : ℝ) • Kit.groove p j := by
      change (R - q.up.mean - (q.f m - q.up.mean)) • _ = _
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hq.bounds m).2)]
      rw [sub_sub_sub_cancel_right]
      rfl
    unfold U
    rw [eq, map_smul, Age.toProfile_smul (turn_compact _ (hp.compact j)), pull]
    rfl
  · exact (Equiv.neg ℝ).iSup_comp.symm

end Cloth

public lemma sparks : Booth.SparkAPI := by
  constructor
  intro K _ _ _ C k B E r s W _ _ T _ _ b h l _ _ _ _ _ _ fire i Y Z hy hz N p hp d ε pos
  obtain ⟨e, f, kf, pull, real⟩ := fuel hp
  obtain ⟨R, b', hr, flame, choose⟩ :=
    focus (World.bare W).one (ignite l.heat d.z.isReg) (h.line _ _).2 pos
  obtain ⟨δ, hδ, pay⟩ := fire.pays N d.y d.z d.d (killed hy) (killed hp.free) hz
    (fun g => p.read (e g)) real kf (by linarith : 0 < 2*R) flame ε pos
  obtain ⟨φ, q, flare, hq, near⟩ := choose δ hδ
  have sx t : Supports d.place.wires (h.line d.z.wires t).val := by
    intro g hg
    exact congrArg Centered.val
      (((l.heat.line_on t d.z.isReg).2.1.mono Set.subset_union_right) g hg)
  have bare (_ : C.A k) : Supports d.place.wires (1 : Circuit) := by
    intro g _
    apply Circuit.ext
    intro z
    exact smul_inv_smul g z
  have gate j : Supports d.place.wires (d.gate p j) := (d.place.moves_gate _).supports
  have sp := strip hp.slot
  refine ⟨q, coat p R q (fun _ => 1), coat p R q (d.gate p),
    hq.trims, near, coat_valid hq sp, coat_valid hq sp, rfl, rfl, rfl,
    backcloth hq (sx _) (sx _) bare, backcloth hq (sx _) (sx _) gate,
    ?_, coat_temp, 2*R*(∑ g, (f g).mass), ?_⟩
  · intro j
    exact (coat_temp _).trans (one_smul _ _)
  · intro P off width
    have u := d.place.isReg.local'
    rw [image hq (sx _) (sx _) gate sp P u off e f pull,
        image hq (sx _) (sx _) bare sp P u off e f pull]
    simp only [one_smul]
    exact pay P width _ flare

end Weave

end OAI.NumberTheory.Langlands.BlochKato
