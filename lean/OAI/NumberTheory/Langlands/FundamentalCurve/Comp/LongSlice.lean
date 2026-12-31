module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PlanFare
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Peel

/-! Long axis reduction -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type} [Fintype ι]
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}
open scoped Ac
variable {L : ℝ} (Y : Yard B L) (e : ι ↪ ℕ)

lemma Motif.band (m : Motif C ι) (v : Loom A.gen ι) (x t) :
    ((v.base.band.pre x).map (ambL A C)).Keeps (m.cut v t) := by
  repeat' refine keeps_iSup (fun _ => ?_)
  rw [← amb_inf A C]
  refine Keeps.inf ?_ (ambL_keeps ..)
  exact Keeps.map _ (Keeps.inf (keeps_iInf (fun i => (v.fit i).band x ..))
    (v.base.keeps ..))


namespace Yard

open CategoryTheory.Langlands

variable [ETape.StructureAPI] {I : Box L} {a b : Shape} {e}
variable (w : ℝ) (r : Tax I) (m : Motif C ι)
variable (ha : Short e a) (hb : Short e b)
  (ka : m.Woven (Y.loom e a w r)) (kb : m.Woven (Y.loom e b w r))
include ha hb ka kb

lemma proj_cut (f : Slice a b) (t) :
    (Y.jet.projSG f I w ⊗ₐ aid C.gen).push (m.cut (Y.loom e a w r) t) =
      m.cut (Y.loom e b w r) t := by
  have inj : Function.Injective Site.ofDyad := by
    intro x y; simp [Site.ofDyad]
  have o x : Site.ofDyad x ≠ Site.infinity := by simp [Site.ofDyad]
  apply le_antisymm
  · rw [Mor.push_le_iff]
    refine ka.generate inj o fun u n j y z p => ?_
    rw [← Mor.push_le_iff,Sb.push_tensor,Y.proj_foot f w r _ ha hb,Mor.aid_push]
    exact m.add_cut _ n (fun _ => o _) p
  refine kb.generate inj o fun u n j y z p => ?_
  refine le_trans ?_ (Mor.push_mono _ (m.add_cut _ n (P:=Site.ofDyad ∘ j) (fun _ => o _) (y:=y) (t:=z) p))
  rw [Sb.push_tensor,Y.proj_foot f w r _ ha hb,Mor.aid_push]

omit ka kb in
private lemma ker (f : Slice a b) :
    (Y.jet.projSG f I w ⊗ₐ aid C.gen).ker = ⨆ i,
      ((lace (Y.loom e a w r) m.toRack).pair i).shade Station.zero
        (f.lo (e i)) ((f.lo (e i) : ℝ)+b (e i)) := by
  let l := ambL (Y.slot a I w) C
  have eq : (Y.jet.projSG f I w ⊗ₐ aid C.gen).ker = l ((Y.jet.projSG f I w).ker) :=
    ((tRight_exact C.gen).sub_ker _).symm
  rw [eq, Y.ker_proj f I w ha hb, outside, l.map_iSup]
  refine iSup_congr fun i => ?_
  rw [map_sup]
  have hh : (f.hi (e i) : ℝ) = a (e i) - ((f.lo (e i) : ℝ)+b (e i)) := by
    simp [Slice.hi]
  rw [hh]
  rfl

variable {n : ℕ} (f : (ι → Fin (n+1)) → Slice a b)
  (lo : ι → Fin (n+1) → ℝ)
  (each : ∀ j i, ((f j).lo (e i) : ℝ) = lo i (j i))
  (left : ∀ i, lo i 0 ≤ 0)
  (right : ∀ i, (a (e i) : ℝ) ≤ lo i (Fin.last n)+b (e i))
  (gap : ∀ i (j : Fin n),
    lo i j.succ + m.width i / r.freq.lo < lo i j.castSucc + b (e i))
include each left right gap

lemma recover (t) :
    (⨅ j, (Y.jet.projSG (f j) I w ⊗ₐ aid C.gen).pull (m.cut (Y.loom e b w r) t)) =
      m.cut (Y.loom e a w r) t := by
  apply le_antisymm
  · refine (lace (Y.loom e a w r) m.toRack).peel Station.zero lo
      (fun i j => lo i j+b (e i)) left right gap
      (fun i => Reel.tilt_keeps _ _ (fun _ => ka.stripe ..) (fun x => m.band ..))
      (fun j => iInf_le_of_le j ?_)
    rw [← Y.proj_cut w r m ha hb ka kb (f j),Mor.pull_push,Y.ker w r m ha hb]
    simp only [each,le_refl]
  refine le_iInf fun j => ?_
  rw [← Mor.push_le_iff,Y.proj_cut w r m ha hb ka kb]

variable [B.R.NeutralTensor] [PNT.DiscBound]

lemma wide_bill (k : C.Neutral) (wide : I.mass < w) (hw : w ≤ 2*I.age) {t P}
    (p : Bill ((Y.slot b I w).tensor C) (m.cut (Y.loom e b w r) t) P) :
    Bill ((Y.slot a I w).tensor C) (m.cut (Y.loom e a w r) t)
      (((Y.slot a I w).tensor C).rank * rent I.band I.age 0 0 +
       ((n:ℝ)+1)^(Fintype.card ι) * P) := by
  classical
  have h := (Y.bill_slot a I w 0 le_rfl hw).tensor (bill_zero k)
  rw [← amb_inf (Y.slot a I w) C, map_top,map_top,top_inf_eq,zero_mul,
    add_zero,Sb.rk_top,mul_right_comm] at h
  have q := bill_screen (f:=fun j => Y.jet.projSG (f j) I w ⊗ₐ aid C.gen)
    (fun _ => Arith.Bundle.Integral.tensor ⟨_,rfl⟩ C.integral_aid)
    (Y.debit_tensor b wide k) h (fun _ => p)
  rw [Y.recover w r m ha hb ka kb f lo each left right gap,
    top_inf_eq,Finset.sum_const, Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at q
  rw [show ((Y.slot a I w).tensor C).rank = (Y.slot a I w).rank * C.rank from
    B.R.rank_tensor ..]
  exact q

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
