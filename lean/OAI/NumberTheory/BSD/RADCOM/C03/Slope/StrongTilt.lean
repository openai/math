module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Tilt
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlag
import OAI.NumberTheory.BSD.RADCOM.Pressure.Strong
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Strong transport of tilts

On a grid, flag pairings are penalties plus a linear term.
Thus pressure-preservation implies slope-preservation with all tilts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {U : C.Cut} {V : D.Cut} {ι : Type*}

/-- Penalties for flag tilt, on a common grid. -/
def Pens.ofFlags (g : Levels) (x : ι → U.Flag) : Pens (ι × Fin g.n) C.Cut where
  w ij := g.jump ij.2
  tgt ij := (x ij.1).atCut (g ij.2.succ)

lemma Pens.nonneg_ofFlags (g : Levels) (x : ι → U.Flag) :
    (ofFlags g x).Nonneg := fun ij => (g.jump_pos ij.2).le

lemma Pens.le_ofFlags (g : Levels) (x : ι → U.Flag) (ij) :
    (ofFlags g x).tgt ij ≤ U := F.atCut_le ..

variable {c : ℝ} {f : C.Cut → D.Cut} {k : U.Flag → V.Flag}

lemma Pens.ofFlags_map (v : Via c f k) (g : Levels) (x : ι → U.Flag) :
    ofFlags g (fun i => k (x i)) = (ofFlags g x).map f := by
  refine Pens.ext rfl (funext fun ij => ?_)
  exact v.cut (x ij.1) (g ij.2.succ)

lemma Sheet.Via.levels_supports (v : Via c f k) {g : Levels} {x : U.Flag} (hx : g.Supports x) :
    g.Supports (k x) := by
  intro s t h
  apply Subtype.ext
  change (k x).atCut _ = (k x).atCut _
  rw [v.cut, v.cut]
  exact congrArg f (congrArg Subtype.val (hx h))

variable {g : Levels}

lemma _root_.OAI.NumberTheory.ShaFiniteness.Levels.Supports.pair_atCut {x : U.Flag} (h : g.Supports x) (X : Set.Iic U) :
    pair x (indic X) =
      g.lo * len X.val + ∑ i, g.jump i * len (X.val ⊓ x.atCut (g i.succ)) := by
  simp only [inf_comm X.val]
  exact h.pair_ind_eq X

variable [Fintype ι]

lemma Pens.loss_ofFlags {x : ι → U.Flag} (hx : ∀ i, g.Supports (x i)) (X : Set.Iic U) :
    (ofFlags g x).loss X.val =
      (Fintype.card ι * g.hi) * len X.val - ∑ i, pair (x i) (indic X) := by
  simp only [loss, ofFlags, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib,
    (hx _).pair_atCut, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, g.sum_jump, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

namespace Deg

variable {d : Deg C.Cut ℝ} {e : Deg D.Cut ℝ}

lemma H_tilt_eq_P (le : ∀ ⦃X⦄, d.Reg X → X ≤ U) {x : ι → U.Flag}
    (hx : ∀ i, g.Supports (x i)) (t : ℝ) :
    (d.tilt x).H t = d.P (Pens.ofFlags g x) (Fintype.card ι * g.hi - t) := by
  unfold P H
  refine congrArg sSup (Set.image_congr fun X hX => ?_)
  rw [score, deg_tilt_of_le _ _ (le hX), score]
  simp only [penalize]
  have heq := Pens.loss_ofFlags hx ⟨X, le hX⟩
  dsimp only at heq
  rw [heq]
  ring

lemma FullOn.H_tilt_transport (hd : d.FullOn U) (he : e.FullOn V)
    (v : Via c f k) {a : ℝ}
    (h : ∀ {n : ℕ} (p : Pens (ι × Fin n) C.Cut),
      p.Nonneg → (∀ i, p.tgt i ≤ U) → ∀ t,
      e.P (p.map f) t = a * d.P p t)
    (x : ι → U.Flag) (t : ℝ) :
    (e.tilt (fun i => k (x i))).H t = a * (d.tilt x).H t := by
  have ck : Continuous (fun y : ι → U.Flag => fun i => k (y i)) :=
    continuous_pi fun i => v.continuous_map.comp' (continuous_apply i)
  refine congrFun (Continuous.ext_on (dense_pi Set.univ (fun _ _ => dense_simple))
    ((he.continuous_H_tilt t).comp' ck)
    ((continuous_const (y := a)).mul (hd.continuous_H_tilt t)) ?_) x
  intro y hy
  obtain ⟨g, hg⟩ := exists_common_levels (x := y) (fun i => hy i trivial)
  dsimp only [Pi.mul_apply]
  rw [H_tilt_eq_P (fun _ => he.le) (fun i => v.levels_supports (hg i)),
      H_tilt_eq_P (fun _ => hd.le) hg, Pens.ofFlags_map v]
  exact h _ (Pens.nonneg_ofFlags g y) (Pens.le_ofFlags g y) _

end Deg

namespace Coh.Strong
variable {W V : Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric]
    (F : W.Strong V) {A : W.C.Ob} {X : W.G.Ob}

lemma H_tilt (ha : W.Bundle A) (he : W.η.ob A = X) (x : ι → X.Flag) (t : ℝ) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).H t =
      ((W.D A).tilt x).H t := by
  subst X
  have : F.g.ClosedSub := ⟨fun _ _ ↦ Sheet.Map.Total.all _⟩
  have : F.g.LengthPreserving := .of_rk fun _ _ ↦ F.rk _
  have hd := (F.bundle ha).fullOn
  rw [F.eta_ob] at hd
  refine Eq.trans (ha.fullOn.H_tilt_transport hd
    (F.g.via_flag (Sheet.Map.Total.all _)).toVia ?_ x t) (one_mul _)
  intro _ p hp le s
  rw [one_mul]
  exact F.P ha hp le s

lemma slope_tilt (ha : W.Bundle A) (he : W.η.ob A = X) (x : ι → X.Flag) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).slope =
      ((W.D A).tilt x).slope := by
  unfold Deg.slope
  rw [funext (F.H_tilt ha he x)]

end Coh.Strong
end OAI.NumberTheory.BSD.RADCOM
