module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SlotBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Firm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.JetLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-!
# Vertical axes from toric tapes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric
variable {B : Base} {L : ℝ}

/-- Bundle of data used for component theorem. -/
structure Yard (B : Base) (L : ℝ) where
  jet : Jets B L
  laws : jet.Laws
  places : B.P.Valid

namespace Yard
variable (Y : Yard B L) (a : Shape) (I : Box L) (w : ℝ) (i : ℕ)

abbrev tape := Y.jet.tape a
abbrev slot := (Y.tape a).S
abbrev pkt := Y.jet.pkt a

lemma valid : (Y.tape a).Valid where
  toLaws := Y.laws.tape _
  places := Y.places

lemma rank : (Y.slot a I w).rank = a.mult * I.mass := by
  rw [(Y.valid a).rankS,Y.laws.mult]

lemma pkt_rank (P x) :
    rk (Y.pkt a I w i P x) = (Y.slot a I w).rank * a.frac i x := by
  have h := Y.laws.rank a I w {i} (fun _ => P) (fun _ => x)
  rw [Jets.rect, Finset.inf_singleton,Finset.prod_singleton] at h
  exact h

lemma frac (x) :
    a.frac i x = max 0 (min (a i : ℝ) x) / a i := by
  have m : Monotone (fun x : ℝ => x / a i) :=
    fun _ _ h => div_le_div_of_nonneg_right h (a.cast_pos i).le
  change max _ _ = (_ ⊔ (_ ⊓ _)) / _
  rw [m.map_sup,m.map_inf,zero_div,div_self (a.cast_pos i).ne']

variable {ι : Type} [Fintype ι]

lemma stencil (s : Stencil (a i) ι) :
    ∃ d : Site → ℝ, ∃ T : Finset Site, (∑ P ∈ T, a.frac i (d P)) = 1 ∧
      ∀ P ∈ T, ∃ j, s.pt j = P ∧ s.d j = d P := by
  classical
  let d := Function.extend s.pt s.d (fun _ => 0)
  have e j : d (s.pt j) = s.d j := s.inj.extend_apply ..
  have g j : a.frac i (s.d j) = s.d j / a i := by
    rw [frac, min_eq_right (s.le _),max_eq_right (s.nn _)]
  refine ⟨d, Finset.univ.image s.pt, ?_, ?_⟩
  · rw [Finset.sum_image s.inj.injOn]
    simp only [e,g,←Finset.sum_div,s.sum, div_self (a.cast_pos i).ne']
  · rintro P p
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp p
    exact ⟨_,rfl,(e _).symm⟩

variable [Coherent B.R]

def axis : MDS (Y.slot a I w).gen where
  w := a i
  pos := a.cast_pos _
  pkt := Y.pkt a I w i
  mono _ := Y.laws.mono ..
  mass P x := by
    rw [pkt_rank,frac,mul_comm,Sb.rk_top]
    rfl
  fill s := by
    obtain ⟨d,T,e,t⟩ := stencil a i s
    have z := Y.laws.mds a I w i T d e.le
    rw [e,mul_one] at z
    have zz : rk (⊤ : (Y.slot a I w).Cut) = rk (T.sup fun P => Y.pkt a I w i P (d P)) := by
      rw [Sb.rk_top]
      exact z.symm
    refine top_unique (le_trans (eq_of_le_of_rk_ge le_top
      zz.le).ge ?_)
    refine Finset.sup_le (fun P p => ?_)
    obtain ⟨j,b,c⟩ := t P p
    rw [←c, ←b]
    exact le_iSup_of_le j le_rfl

lemma rel (x) : (Y.axis a I w i).rel x = a.frac i x := (frac a i x).symm

lemma cross {i j} (n : i ≠ j) :
    (Y.axis a I w i).Cross (Y.axis a I w j) := by
  intro P x
  refine MDS.stable_of _ _ (fun Q y => ?_)
  have g := Y.laws.rank a I w {i,j} (fun k => if k = j then P else Q)
    (fun k => if k = j then x else y)
  simp [Jets.rect,n] at g
  change rk (Y.pkt a I w i Q y ⊓ Y.pkt a I w j P x) =
    _ * rk (Y.pkt a I w j P x)
  rw [rel,pkt_rank,mul_left_comm]
  exact g

variable {I K : Box L}

omit [Coherent B.R] in
lemma window (k : K ≤ I) (P x) :
    ((Y.tape a).resG I K w).push (Y.pkt a K w i P x) =
      Y.pkt a I w i P x ⊓ ((Y.tape a).resG I K w).range := by
  unfold tape pkt
  rw [←Y.laws.res a w i P x k, Mor.push_pull]

lemma stable (k : K ≤ I) :
    (Y.axis a I w i).Stable ((Y.tape a).resG I K w).range := by
  refine MDS.stable_of _ _ (fun P x => ?_)
  rw [rel]
  change rk (Y.pkt _ _ _ _ _ _ ⊓ _) = _
  rw [←window _ _ _ _ k]
  have m := (Y.valid a).resG_monic k w
  calc
    _ = rk (Y.pkt a K w i P x) := (len _).sb_push_monic m _
    _ = _ := by
      rw [pkt_rank,mul_comm]
      exact congrArg _ ((len _).rk_monic m).symm

variable [ETape.StructureAPI]

lemma tile (x y) {h} (k : h ≤ I.age) :
    (Y.axis a I w i).Stable ((SlotBand.panel (Y.valid a) I w).tile x y h) :=
  (SlotBand.panel (Y.valid a) I w).tile_induction x y h k _
    (fun _ _ _ _ => keeps_bot _)
    (fun _ j _ _ _ => Y.stable _ _ _ j)

end Yard

lemma MDS.external_of {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
    {a : MDS X} {b : Shutter X} (h : a.Stable b.lit) (k : a.Stable b.dim) :
    a.External b := by
  intro P x
  obtain ⟨Q,n⟩ : ∃ Q, P ≠ Q :=
    (em (P = .infinity)).elim (fun g => ⟨.origin,by rw [g]; simp⟩) (fun g => ⟨_,g⟩)
  have g : (a.flip n x).Compat b := ⟨h.flip ..,k.flip ..⟩
  exact g.symm.1

namespace Yard
variable (Y : Yard B L) (a : Shape) {I : Box L} (w : ℝ) (i : ℕ)
  [ETape.StructureAPI]

abbrev base (r : Tax I) := SlotBand.pattern (Y.valid a) w r

lemma fit [Coherent B.R] (r : Tax I) : (Y.axis a I w i).Fit (Y.base a w r) where
  age _ := Y.tile _ _ _ _ _ (r.le _)
  band _ := MDS.external_of (Y.tile _ _ _ _ _ le_rfl) (Y.tile _ _ _ _ _ le_rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
