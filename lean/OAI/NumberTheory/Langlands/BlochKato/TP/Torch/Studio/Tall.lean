module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Exact slot push through tall rows

Reduce by finite-coefficient projection to a square row that is Plenty
at a single finite place. Apply Full RowTests for slot injectivity on
one segment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticGeometry.Langlands

open ArithmeticIntersections First OrdFrame Filter _root_.NumberField
open scoped Ac NNReal

variable {o : OrdFrame} {Λ : PlaceTower} {F : GField}
variable {l m : o.Axes} {p : Nat.Primes}

def SurjAt (p : Nat.Primes) (A : Mat F m m) : Prop :=
  ∀ᶠ i in o.U.f, Function.Surjective
    ((A i).map (algebraMap (𝓞 F) (AinfOrder p F))).mulVec

def Tall (p : Nat.Primes) (A : Mat F l m) : Prop :=
  ∃ P : Mat F m l, Bound P 0 ∧ SurjAt p (fun i => P i * A i)

variable {V W : o.Width} {f : Profile F.G}
variable {n : ℕ} (h : F ≤ Λ.K n) (v : AbovePrime (Λ.K n) p)

lemma SurjAt.plenty {B : Mat F m m} (hs : SurjAt p B) (f : Profile F.G) (H : ℝ) :
    Plenty (through Λ h v) B f H := by
  refine ⟨fun _ => 0, ?_, hs.mono fun i hi _ _ x => ?_⟩
  · exact trend_const ..
  · obtain ⟨y,rfl⟩ := hi x
    exact ⟨y,fun j => by simp⟩

lemma slot_trim (V : o.Width) (hf : f.Step) :
    ∃ f' ≤ f, (f' : Profile F.G).Step ∧ f'.mass = min V.w f.mass := by
  rcases le_or_gt f.mass V.w with hv|hv
  · exact ⟨_,le_rfl,hf,(min_eq_right hv).symm⟩
  · have hp := V.nonneg.trans_lt hv
    let t : ℝ≥0 := ⟨V.w / f.mass, div_nonneg V.nonneg hp.le⟩
    have ht : (t : ℝ) ≤ 1 := (div_le_one hp).mpr hv.le
    refine ⟨t • f, fun x => mul_le_of_le_one_left (f.nonneg x) ht, hf.smul t, ?_⟩
    rw [Profile.mass_smul,min_eq_left hv.le]
    exact div_mul_cancel₀ _ hp.ne'

variable {M : Machine o Λ} (full : M.Full)

lemma seg_len (M : Machine o Λ) {X} (S : Sb (M.gen X)) :
    (len _).sb (M.sp n v.val S 0 1) = rk S := by
  rw [(M.sp_strict _ _ _).len zero_le_one, sub_zero, one_mul]
  rfl

lemma seg_check (M : Machine o Λ) {X Y} (r : Mor X Y)
    (S : Sb (M.gen X)) (T : Sb (M.gen Y))
    (hrt : (M.gen.map r).push S ≤ T)
    (hker : M.sp n v.val S 0 1 ⊓ (((M.win n v.val).map r).seg 0 1).ker = ⊥) :
    rk S ≤ rk T := by
  rw [← seg_len v M, ← seg_len v M T]
  rw [← (len _).sb_push_add (((M.win n v.val).map r).seg 0 1), hker,
    Length.sb_bot, add_zero]
  exact (len _).sb_mono (M.sp_natural _ _ _ hrt _ _)

include full h v


lemma Tall.push {A : Mat F l m} (hs : Tall p A) (ha : Bound A (W.w - V.w))
    (hw : V.w ≤ W.w) (hf : f.Step) :
    (M.gen.map (row W V A)).push (M.slot F l W f) = M.slot F m V f := by
  refine eq_of_le_of_rk_ge (full.row_slot ha hf) ?_
  obtain ⟨P,hp,hb⟩ := hs
  obtain ⟨g,hg,hg',hm⟩ := slot_trim V hf
  have hv : g.mass ≤ V.w := hm.le.trans (min_le_left ..)
  have e : rk (M.slot F m V f) = rk (M.slot F m W g) := by
    rw [full.slot_rank hf, full.slot_rank hg', min_eq_right (hv.trans hw), hm]
  rw [e]
  have hB := hp.mul ha
  rw [zero_add] at hB
  refine seg_check v M (row W V (fun i => P i * A i)) _ _ ?_
    ((full.rowTests h v).mono hB hg' (hv.trans hw) hv zero_le_one (hb.plenty h v ..))
  rw [← row_mul W W V _ _ ha (add_sub_cancel ..).le, AF.map_seq, Mor.seq_push]
  rw [← sub_self W.w] at hp
  apply Mor.push_mono
  apply (full.row_slot hp hg').trans
  exact sup_eq_right.mp (by rw [← full.slot_sup hg' hf, sup_eq_right.mpr hg])

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
