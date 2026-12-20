module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Loss
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Service
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Kernel

open scoped Classical
open Filter

variable {J K : Type} [Fintype K]

def oneEmb (j : J) : Unit ↪ J := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩

private lemma peel_one (A : HMat J) (G : QMat J K) (C : HMat K) (j : J)
    (hc : 0 < A.diagonal j) :
    Sweep.Peel ((A.select (oneEmb j)).block (QMat.select (oneEmb j) * G) C) ()
      1 (A.diagonal j) (G.adj * QMat.unitCol j) C := by
  refine ⟨hc, Empty, inferInstance, .ofIsEmpty, ?_, 1, 0,
    C.aug (G.adj * QMat.unitCol j) (A.diagonal j), ?_, HMat.posDef_one, HMat.det_one.symm,
    HMat.schur_zero ..⟩
  · simp [Set.mem_range]
  · have hu : QMat.unitCol j = (QMat.select (oneEmb j)).adj := by
      ext i x : 1
      simp [oneEmb, QMat.unitCol_apply, QMat.select_apply, eq_comm, apply_ite star]
    rw [hu, ← QMat.adj_mul]
    ext x y : 2
    rcases x with e|x
    · cases e
    rcases y with e|y
    · cases e
    rcases x with x|x <;> rcases y with y|y <;>
      simp [Sweep.peelMap, HMat.aug, HMat.coe_diagonal, oneEmb]

variable (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib]

lemma pin_ker_le {I : Type} [Fintype I]
    {d : Desk} (f : I ↪ d.I) (B : Solo I K) (R : Pins I) (t : R.J ↪ Shade)
    (hd : d.P.base.PosDef) (hs : Sep (pinTint d.paint) t)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hA : (R.res (d.seen f)).PosDef) :
    let X := d.seen f
    len (d.sectionCut s f (B.mixed R t) ⊓ (pinArr s d B R t (fun _ => p)).ker) ≤
      len (d.core s) * ∑ j : R.J,
        Sweep.bill s.bareVol s.a p ((R.res X).diagonal j)
          ((B.cross R X).adj * QMat.unitCol j) (B.res s.a X) := by
  dsimp only
  rw [Finset.mul_sum]
  apply ker_sum s (fun _ => 0) 1 _ _ _ _ (pin_typed s f B R t hs _)
    (by rw [pinArr_one, src_pinArr])
  intro S j h
  have hk : Keep S j (oneEmb j) () := ⟨rfl, fun _ => h.fresh⟩
  have hpeel := peel_one _ (B.cross R (d.seen f)) (B.res s.a (d.seen f)) j (hA.diagonal_pos j)
  rw [← res_select, ← cross_select] at hpeel
  apply (pin_loss_le s f B R t hd hs hk (fun _ => p) hp hpeel).trans
  rw [one_pow, mul_one]

lemma eventually_ker_pin [s.PPLaw] [Sweep.Service]
    {J D : Type} [Fintype J] [Fintype D]
    {A : HMat J} {G : QMat J D} {C : HMat D} (h : (HMat.block A G C).PosDef)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hd : ∀ j, (C.schur G.adj A).diagonal j ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop, ∀ {I : Type} [Fintype I] (M : QMat I J),
    let R : Pins I := ⟨J, M⟩
    ∀ {P Q : Pins I} {t : PinSplit P R Q} {α c d} (_ : t.Pair α c d)
      (B : Solo I (D × Fin n)) {X : HMat I},
    c.Weighs X →
    R.res X = A →
    B.cross R X = G * (repMat D n).adj →
    B.res s.a X = repDiag s.a n C →
    let g := (c.board s).id * s.pinProject R (pinTint α) (fun _ => p) * (s.tray B.atom).id
    len ((B.section s Q).eval d ⊓ g.ker) ≤ ε * len (c.core s) := by
  have ht := tendsto_finsetSum Finset.univ
    (fun j _ => s.sweepLaw.bill_rep h hp.1 j (hd j))
  rw [Finset.sum_const_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn
  intro I _ M R P Q t α c d k B X w hA hG hC
  dsimp only
  rw [B.eval_install s k]
  have he := seen_eq w
  have hA' := (HMat.posDef_block_iff.mp h).1
  have hp' : (R.res (c.seen c.incl.anc)).PosDef := by rwa [he, hA]
  refine (pin_ker_le s c.incl.anc B R _ w.pos k.adds.tint_sep hp hp').trans ?_
  rw [he, hA, hG, hC, QMat.adj_mul, QMat.adj_adj, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hn (Cut.len_nonneg _)

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
