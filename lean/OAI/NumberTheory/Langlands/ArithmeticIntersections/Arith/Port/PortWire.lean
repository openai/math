module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Port.PortBands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Subrealization

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt

/-!
A subrealization preserves the relevant data on ultralimits: wires, maximal profit,
degree on rational cuts.
-/

@[expose] public section

noncomputable section
open scoped OAI.NumberTheory.Langlands.Ac
open Filter Topology
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Port

variable {I : Type} {U : UFrame I} {R S : Arith}
variable {R' S' : Arith}
variable [LMS.CompletionTheory.{0}] [BsClosed R] [Coherent R] [Coherent R']
variable (p : Passage U (fun _ => R) S) (q : Passage U (fun _ => R') S')
  (d : Subrealization R R')

@[instance_reducible]
def there : Sender q (manifest p) where
  via := d.F.toTFun
  ui A := by
    refine ui_dom ((here p).ui A) (fun i => (d.rank _).le) ?_
    intro i t
    let B := A.1 i
    change (d.F.bundle B).escape _ ≤ (bsBundle B).escape _
    simp only [Bundle.escape, Bundle.dNeg, Bundle.dPlus_eq_profit, d.profit, d.rank, d.deg,
      le_refl]

theorem tilt (A : (manifest p).cat) (t : ℝ) :
    Bundle.tiltSup ((there p q d).ship A) [] t = Bundle.tiltSup ((here p).ship A) [] t :=
  tendsto_nhds_unique (((there p q d).bridge A).tendsto_tiltSup_nil tendsto_const_nhds)
    ((((here p).bridge A).tendsto_tiltSup_nil tendsto_const_nhds).congr fun i => by
      change (bsBundle _).tiltSup _ _ = (d.F.bundle _).tiltSup _ _
      simp only [Bundle.tiltSup_nil, Bundle.dPlus_eq_profit, d.profit])

private theorem inherits (A : R.Bs) (X : (bsBundle A).Cut) (ε t : ℝ)
    (h : ∀ Y, (bsBundle A).d Y ≤ (bsBundle A).d X + (ε + t * dist X Y : ℝ))
    (Z : (d.F.bundle A).Cut) :
    (d.F.bundle A).d Z ≤ (bsBundle A).d X + (2*ε + |t| * dist Z (d.cut X) : ℝ) := by
  have ne : (bsBundle A).d X ≠ ⊥ := by
    intro hbot
    specialize h ⊥
    rw [hbot, Bundle.d_bot, EReal.bot_add] at h
    exact not_le_of_gt (by simp) h
  have hh := EReal.coe_toReal ((bsBundle A).d_ne_top X) ne
  rw [← hh, ← EReal.coe_add, ← add_assoc]
  refine d.d_le_add _ _ _ _ _ (abs_nonneg _) hh.symm (fun Y => ?_) Z
  rw [add_assoc, EReal.coe_add, hh, dist_comm]
  exact (h Y).trans (by gcongr; exact le_abs_self _)

omit [LMS.CompletionTheory] in
private theorem addlim {α : Type} {l : Filter α} {f : α → EReal} {g : α → ℝ} {r : EReal} {t : ℝ}
    (h : Tendsto f l (𝓝 r)) (k : Tendsto g l (𝓝 t)) :
    Tendsto (fun i => f i + ↑(g i)) l (𝓝 (r + ↑t)) :=
  Tendsto.comp (EReal.continuousAt_add (p := (r,↑t)) (by simp) (by simp))
    (h.prodMk_nhds (EReal.tendsto_coe.mpr k))

private theorem d_same {A : I → R.Bs} {B : S.Bundle} {D : S'.Bundle}
    {b : Bridge p (fun i => bsBundle (A i)) B}
    {c : Bridge q (fun i => d.F.bundle (A i)) D}
    {X : ∀ i, (bsBundle (A i)).Cut} {Y Y'}
    (h : b.Recover X Y) (k : c.Cut (fun i => d.cut (X i)) Y') :
    D.d Y' = B.d Y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Z,hZ,lim⟩ := k.lower
    obtain ⟨δ,_,pos,l⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    have hh := addlim (tendsto_const_nhds (x := B.d Y)) (l.const_mul 2)
    rw [mul_zero, EReal.coe_zero, add_zero] at hh
    refine ge_of_tendsto' hh fun n => ?_
    obtain ⟨t,ht⟩ := h.stable _ (pos n)
    have hg := (tendsto_const_nhds (x := 2*δ n)).add ((hZ.tendsto_dist k).const_mul |t|)
    rw [dist_self, mul_zero, add_zero] at hg
    refine le_of_tendsto_of_tendsto lim (addlim h.degree hg) ?_
    exact ht.mono fun i hi => inherits d _ _ _ _ hi _
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    refine k.le_d ?_
    exact (h.degree.eventually (lt_mem_nhds hr)).mono fun _ hi => le_trans (le_of_lt hi) (d.d_le _)

private theorem tight {A : I → R.Bs} {X : ∀ i, (bsBundle (A i)).Cut}
    (h : Tight U (R := fun _ => R) (fun i => bsBundle (A i)) X) :
    Tight U (R := fun _ => R') (fun i => d.F.bundle (A i)) (fun i => d.cut (X i)) := by
  refine (tight_iff _).mpr fun ε hε => ?_
  obtain ⟨r,Y,k⟩ := (tight_iff _).mp h _ hε
  exact ⟨r, fun i => d.cut (Y i), k.mono fun i hi =>
    ⟨hi.1.trans (d.d_le _), (d.dist_cut ..).trans_lt hi.2⟩⟩

variable {L : Arith} {m : Map S L}

theorem wire (l : ALim U (fun _ => R) m) [IsDense S] :
    ∃ w : (here l.pass).dst.Emb (there l.pass q d).dst,
      ∀ ⦃A : (manifest l.pass).cat⦄ (Y : (here l.pass).dst.pred A),
        Bundle.d ((here l.pass).ship A) Y ≠ ⊥ →
        Bundle.d ((there l.pass q d).ship A) (w Y) = Bundle.d ((here l.pass).ship A) Y := by
  have : IsDense l.pass.T := inferInstanceAs (IsDense S)
  let s := here l.pass
  let t := there l.pass q d
  have surj (A) (Y : s.dst.pred A) :
      ∃ X Y', s.Sends X Y ∧ t.Sends (A := A) (fun i => d.cut (X i)) Y' := by
    obtain ⟨X,hX⟩ := (s.bridge A).exists_Cut Y
    obtain ⟨Y',hY⟩ := (t.bridge A).exists_Cut_of_tight (tight d (A := A.1) hX.tight)
    exact ⟨X,Y',hX,hY⟩
  obtain ⟨w,k⟩ := passes_of_surj s t d.wire surj
  refine ⟨w, fun A Y hY => ?_⟩
  obtain ⟨X,h⟩ := (s.bridge A).exists_recover (B := s.ship A) (Bundle.d_ne_bot.mp hY)
  exact d_same _ _ d (A := A.1) h (k h.cut)
