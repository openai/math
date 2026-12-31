module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fringe

/-! Blend rotated motifs with auxiliary cuts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} [Coherent B.R]
open Shutter Toric
variable {A C : B.R.Bundle} {ι : Type}
variable {J : Type*} [Fintype ι]

namespace Blend
open Motif

variable (r : Rack C.gen ι) (D : B.R.Bundle)
  (g : J → ι → DyadRoot) (k : J → D.Cut)

def petal (j : J) := fringe D (plain (r.twist (g j))) (k j)

def bud : Motif (C.tensor D) ι where
  toRack := r.map (ambL C D)
  span P t := ⨆ j, ⨆ s<t, (petal r D g k j).span P s
  mono_span _ _ _ l :=
    iSup_mono fun _ => iSup₂_le fun s a => le_iSup₂_of_le s (a.trans_le l) le_rfl

local notation "p" => petal r D g k
local notation "b" => bud r D g k

lemma span (j P) {s t} (l : s < t) :
    (p j).span P s ≤ (b).span P t :=
  le_iSup_of_le j (le_iSup₂_of_le s l le_rfl)

lemma spread {P} {t u : ℝ} {X : A.Cut} {Y}
    (h : ∀ t', t' < u → X.tensor ((b).span P t') ≤ Y)
    (j) (l : t < u) : X.tensor ((p j).span P t) ≤ Y := by
  obtain ⟨w,m,n⟩ := exists_between l
  exact (Sb.tensor_mono le_rfl (span r D g k j _ m)).trans (h w n)

variable (v : Loom A.gen ι)

lemma cut (e) : (b).cut v e = ⨆ j, (p j).cut v e := by
  refine le_antisymm ((b).cut_le v (fun _ n _ o _ _ q => ?_)) (iSup_le fun j =>
    (p j).cut_le v fun _ n _ o _ _ q =>
      spread r D g k (fun _ l => (b).add_cut v n o (lt_sub_iff_add_lt'.mp l)) j
        (lt_sub_iff_add_lt'.mpr q))
  simp only [bud,tensor_iSup,iSup_le_iff]
  exact fun j _ l => le_iSup_of_le j ((p j).add_cut v n o (by linarith))

lemma woven (m : ∀ j, Matching v (r.twist (g j))) : (b).Woven v := by
  have h (j) : (p j).Woven v := (woven_plain _ _ (m j)).fringe ..
  refine ⟨?_,?_,?_,?_⟩
  · intro e Q l P o u t price n q y w
    rw [cut,iSup_le_iff] at l
    simp only [bud,tensor_iSup,iSup_le_iff]
    exact fun j _ a => (h j).lower (l j) o n (by linarith) w
  · intro _ _ _ i o _ big _ _ w
    rw [cut]
    exact iSup_le fun j => (h j).upper i o big fun _ n _ _ q =>
      spread r D g k (fun _ l => w _ n _ _ (lt_sub_iff_add_lt'.mp l)) j
        (lt_sub_iff_add_lt'.mpr q)
  · intro _ _ _ i o _ _ w
    rw [cut]
    exact iSup_le fun j => (h j).generate i o fun _ n _ _ _ q =>
      spread r D g k (fun _ l => w _ n _ _ _ (lt_sub_iff_add_lt'.mp l)) j
        (lt_sub_iff_add_lt'.mpr q)
  · intro i t e
    rw [cut]
    exact keeps_iSup fun j => (h j).stripe i t e

lemma shape (P : ι → Site) (t j z) (l : ∑ i, z i < t) :
    (r.shape (fun i => (P i).rotate (g j i)) z).tensor (k j) ≤ (b).span P t :=
  (Sb.tensor_mono (shape_plain (r.twist (g j)) P z) le_rfl).trans (span r D g k j P l)

lemma formula (P t) :
    (b).span P t = ⨆ j, ⨆ z, ⨆ (_ : ∀ i, 0 ≤ z i), ⨆ (_ : ∑ i, z i < t),
      (r.shape (fun i => (P i).rotate (g j i)) z).tensor (k j) := by
  refine le_antisymm (iSup_le fun j => iSup₂_le fun _ l => ?_)
    (iSup₂_le fun j z => iSup₂_le fun _ h => shape r D g k P t j z h)
  simp only [petal,fringe,plain,iSup_tensor,iSup_le_iff]
  intro z h
  by_cases n : ∀ i, 0 ≤ z i
  · exact le_iSup₂_of_le j z (le_iSup₂_of_le n (h.trans_lt l) le_rfl)
  push Not at n
  obtain ⟨i,m⟩ := n
  have e : (r.twist (g j)).shape P z = ⊥ :=
    bot_unique (iInf_le_of_le i (MDS.bot _ _ m.le).le)
  rw [e,Sb.bot_tensor]; exact bot_le

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Blend
