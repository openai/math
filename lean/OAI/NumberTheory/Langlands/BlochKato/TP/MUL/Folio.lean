module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Match
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedSource

/-!
# Stitching on signed slices

We use the Light film on a slice through a signed-null twist
and read the Match API in these terms. A Stitched tuple can be
increased in widths; its congruences can then be used in the pie
gap estimate.

This file works at a single row of a single size; no transfer or
asymptotic reasoning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Folio

open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {P : Packets K} {E : Point} {R : Rates K}

variable (S : Signed P E) (x y : ℕ) (c : Comb K)

def ker (F : Profile K) := S.J x y (Reads F)

def joint (a b : Pole K) (F : Profile K) (d) :=
  ker S x y F d ⊔ S.W (d - mark x a) ⊔ S.W (d - mark y b)

def bad (a b : Pole K) (d) :=
  S.W d ⊓ ⨅ i, joint S x y a b (c.F i) d

def Wide (r : ℝ) (d : Paint K) : Prop :=
  r < S.bed.w d x ∧ r < S.bed.w d y

def fee : Paint K :=
  mark (if c.side then y else x) (Pole.pin K c.fee)

def Stitched (d : Paint K) (v : c.I → S.A) (w : S.A) : Prop :=
  w ∈ S.W d ∧ ∀ i, w - v i ∈ ker S x y (c.F i) d

private abbrev film (d : Paint K) := (S.slice d).film x y

variable {S x y c} {d e : Paint K}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private lemma w : (film S x y d).w 0 = S.W d := by
  change S.W (d + rect 0) = _
  rw [map_zero,add_zero]

private lemma z (F : Profile K) : (film S x y d).z F 0 = ker S x y F d := by
  change (S.slice d).J x y _ 0 = _
  rw [Signed.slice_J, map_zero, add_zero]
  rfl

private lemma f : (film S x y d).f 0 = (S.weight d).coeff {x,y} := by
  change ((S.slice d).weight 0).coeff _ = _
  rw [Signed.slice_weight, map_zero, add_zero]

private lemma joint_eq (a b : Pole K) (F : Profile K) :
    (film S x y d).joint a b F 0 = joint S x y a b F d := by
  unfold joint Film.joint
  rw [z]
  change (_ ⊔ S.W (d + rect (0 - _)) ⊔ S.W (d + rect (0 - _))) = _
  rw [map_sub,map_zero,map_sub,map_zero,zero_sub,zero_sub, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rfl

private lemma bad_eq (a b : Pole K) :
    (film S x y d).bad c a b 0 = bad S x y c a b d := by
  unfold Film.bad bad
  simp_rw [w,joint_eq]
  rfl

private lemma pay :
    (film S x y d).w (0 - (film S x y d).cut c.bill) =
      S.W (d - fee x y c) := by
  change S.W (d + rect (0 - _)) = _
  rw [map_sub,map_zero, ← add_sub_assoc, add_zero]
  unfold Film.cut fee Comb.bill
  cases c.side <;> simp <;> rfl

private lemma stitching (v : c.I → S.A) (s : S.A) :
    (film S x y d).Stitch c 0 v s ↔ Stitched S x y c d v s := by
  unfold Film.Stitch Stitched
  simp_rw [w,z]
  rfl

private lemma wide {r} (h : Wide S x y r d) : (film S x y d).Wide r 0 := by
  change r < ((S.slice d).weight 0).w x ∧ r < ((S.slice d).weight 0).w y
  rw [Signed.slice_weight, map_zero, add_zero]
  exact h

end

variable (hs : S.OK R.catalog.pulse) (api : MatchAPI R)
include hs api

private lemma matches_zero (hd : P.Null d) (xy : x ≠ y) :
    (film S x y d).Match R :=
  api ((hs.slice hd).litPulse xy)

variable (xy : x ≠ y) (hd : P.Null d) (hc : c.OK R)
include xy hd hc

theorem stitch (t : Wide S x y c.r d) (v : c.I → S.A)
    (hv : ∀ i, v i ∈ S.W (d - fee x y c)) :
    ∃ w, Stitched S x y c d v w := by
  obtain ⟨w,u⟩ := (matches_zero hs api hd xy).stitch hc (wide t) v
    (fun i => by rw [pay]; exact hv i)
  exact ⟨w,(stitching ..).mp u⟩

theorem anchor {a b : Lace K} {v : c.I → S.A} {w z : S.A}
    (t : Wide S x y (Film.slack c a.total b.total) d)
    (hw : Stitched S x y c d v w) (hz : z ∈ S.W d)
    (joint : ∀ i j k, Spots (a.cell j) (b.cell k) (c.F i) →
      z - v i ∈ joint S x y (a.pole j) (b.pole k) (c.F i) d) :
    w - z ∈ bad S x y c a.total b.total d := by
  rw [← bad_eq]
  apply (matches_zero hs api hd xy).anchor hc (wide t) ((stitching ..).mpr hw)
  · rw [Folio.w]; exact hz
  · intro i j k g
    rw [joint_eq]; exact joint _ _ _ g

theorem cost {a b : Pole K} {r : ℝ}
    (t : Wide S x y (1 + Film.slack c a b) d)
    (ha : a ⊓ c.bill false = 0) (hb : b ⊓ c.bill true = 0)
    (hr : 0 ≤ r) (loss : c.loss ≤ r) :
    E.h (bad S x y c a b d : Set S.A) (joint S x y a b c.P d)
      ≤ ENNReal.ofReal r * E.length (S.W d) := by
  have k : Wide S x y (Film.slack c a b) d :=
    ⟨(lt_add_of_pos_left _ one_pos).trans t.1,(lt_add_of_pos_left _ one_pos).trans t.2⟩
  obtain ⟨le,p,-,gap⟩ := (matches_zero hs api hd xy).pie hc ha hb (wide k)
  rw [bad_eq] at le p gap
  rw [joint_eq] at le gap
  rw [f] at gap
  change (E.length (bad S x y c a b d)).toReal -
    (E.length (joint S x y a b c.P d)).toReal ≤ _ at gap
  have e := E.h_add_length (show joint S x y a b c.P d ≤ bad S x y c a b d from le)
  have fin := ENNReal.add_ne_top.mp (e.trans_ne p.finite)
  have ea := (congrArg ENNReal.toReal e.symm).trans (ENNReal.toReal_add fin.1 fin.2)
  rw [ea,add_sub_cancel_right] at gap
  rw [hs.length hd, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_toReal fin.1]
  refine ENNReal.ofReal_le_ofReal (gap.trans ?_)
  rw [(S.weight d).vol_two xy, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ((S.weight d).coeff_nn _)
  have n : 0 ≤ Pole.width a + Pole.width b := add_nonneg
    (Pole.width_nonneg (ha.ge.trans inf_le_left)) (Pole.width_nonneg (hb.ge.trans inf_le_left))
  refine mul_le_mul loss ?_ n hr
  have m : Pole.width a + Pole.width b ≤ Film.slack c a b := by
    unfold Film.slack; linarith only [n,hc.nonneg]
  exact (m.trans k.1.le).trans ((le_max_left _ 0).trans
    (le_mul_of_one_le_right (le_max_right _ _) (((le_add_of_nonneg_right
      (n.trans m)).trans t.2.le).trans (le_max_left _ 0))))

omit xy hc api

theorem ker_mono (F) (he : P.Null e) (l : d ≤ e) :
    ker S x y F d ≤ ker S x y F e := by
  have k (x a) := hs.mono (hd.sub (P.null_mark x a)) (he.sub (P.null_mark x a))
    (sub_le_sub l le_rfl)
  unfold ker Signed.J
  exact inf_le_inf (hs.mono hd he l) (iInf_mono fun _ => iInf_mono fun _ =>
    iInf_mono fun _ => sup_le_sup (k ..) (k ..))

theorem Stitched.mono {v w} (h : Stitched S x y c d v w)
    (he : P.Null e) (l : d ≤ e) :
    Stitched S x y c e v w :=
  ⟨hs.mono hd he l h.1,fun i => ker_mono hs hd _ he l (h.2 i)⟩

include xy

theorem ker_sat (test : TestAPI K)
    (F : Profile K) (p : Seam K) (hb : ∃ T, p.InBox T) (eqn : ∀ z, F z = p z) :
    ker S x y F d ≤ S.bar.sat S.W (d - seam x y p) := by
  have hp : 0 ≤ p := fun z => (F.nonneg z).trans (eqn z).le
  unfold ker
  rw [show F = p.profile hp hb by ext z; exact eqn z, test.signed hs hd xy]
  exact hs.J_sat hd xy hp

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Folio
