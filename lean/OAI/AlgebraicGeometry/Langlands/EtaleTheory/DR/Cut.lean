module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Connect

/-! # Filtration and exact sequences -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory Raw

variable {R : Type} [CommRing R] {X : Over (spec R)} {I J L : Band} {i : ℕ}

structure Cut (I J L : Band) : Prop where
  left : J ≤ I
  right : L ≤ J
  high (i : ℕ) : I.sees i → J.sees i
  low : J.lo ≤ L.lo
  split (i : ℕ) : J.sees i → (L.sees i ↔ i < I.lo)

lemma cut_tail (a b : ℕ) (h : a ≤ b) : Cut (tail b) (tail a) (short a b) where
  left := tail_le h
  right := ⟨le_rfl, fun _ _ => trivial⟩
  high _ _ := trivial
  low := le_rfl
  split _ _ := Iff.rfl

lemma cut_full (p : ℕ) : Cut (tail p) full (head p) := cut_tail _ _ (Nat.zero_le _)

variable {U : Spc} (u : U ⟶ spec R)

lemma down_surj (l : J ≤ I) (hl : I.lo ≤ i) :
    Function.Surjective (((down R l).app u).f i) := by
  intro b
  refine ⟨(record u b).sectionOf hl,read_ext u fun w _ _ x => ?_⟩
  rw [read_down _ _ _ _ w, Record.read_sectionOf _ _ _ (l.2 _ w)]; rfl

lemma down_inj (l : J ≤ I) (hu : I.sees i → J.sees i) :
    Function.Injective (((down R l).app u).f i) := by
  intro a b e
  apply read_ext; intro w _ _ x
  rw [← read_down l _ _ a (hu w), ← read_down l _ _ b (hu w), e]

lemma down_ses (h : Cut I J L) :
    Cx.SES ((down R h.left).app u) ((down R h.right).app u) := by
  intro i
  refine ⟨down_inj u _ (h.high i), ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      by_cases hl : I.lo ≤ i
      · exact down_surj u _ hl _
      · exact ⟨0, (map_zero _).trans (down_inj u h.right
          (fun w => (h.split i w).mpr (by omega)) (by rw [ha,map_zero]))⟩
    · rintro ⟨b,rfl⟩
      by_contra hn
      have hw := (active_on u hn).2
      have hb := (active_on u (ne_zero_of_map (ne_zero_of_map hn))).1
      exact ((h.split _ (h.right.2 _ hw)).mp hw).not_ge hb
  · intro b
    by_cases hb : b = 0
    · exact ⟨0,(map_zero _).trans hb.symm⟩
    · exact down_surj u _ (h.low.trans (active_on u hb).1) _

lemma zip_ses (h : Cut I J L) : Cx.SES (zip h.left u) (zip h.right u) :=
  have e : Coeff.LocalSES zariski ((down R h.left).pull u) ((down R h.right).pull u) :=
    Coeff.localSES_of fun _ v _ => down_ses (v ≫ u) h
  e.R

lemma lower_exact (h : Cut I J L) (X : Over (spec R)) (i : ℕ) :
    Function.Exact (lower h.left X i) (lower h.right X i) :=
  (zip_ses X.hom h).exact_middle i

lemma mem_Fil (p) (x : H full X i) :
    x ∈ Fil X i p ↔ lower (head_full p) X i x = 0 :=
  (lower_exact (cut_full p) X i x).symm

lemma run_zero (hi : i < I.lo) (a : (run I u).X i) : a = 0 := by
  refine Coeff.R_term_zero (A := (forms I R).pull u) (S := zariski) ?_ a
  intro j hj _ v _ b
  by_contra hb
  exact hi.not_ge ((active_on (v ≫ u) hb).1.trans hj)

lemma H_zero (hi : i < I.lo) (a : H I X i) : a = 0 := by
  induction a using Cx.induction (run I X.hom) with
  | cls a ha =>
    obtain rfl := run_zero _ hi a
    exact Cx.cls_zero _

lemma lower_bij (h : Cut I J L) (X : Over (spec R)) (hi : i+1 < I.lo) :
    Function.Bijective (lower h.right X i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (lower_exact h X i x).mp hx
    rw [H_zero (by omega) y, map_zero]
  · intro z
    exact ((zip_ses X.hom h).exact_right i z).mp (H_zero (X:=X) hi _)

lemma head_full_bij (X : Over (spec R)) (p) (h : i+1 < p) :
    Function.Bijective (lower (head_full p) X i) :=
  lower_bij (cut_full p) X h

lemma cst_H (r : R) (X : Over (spec R)) :
    (r • unit X : H full X 0) = (run full X.hom).cls _ (d_cst r X.hom) := by
  change (times full r X.hom).H 0 ((run full X.hom).cls _ (d_cst 1 X.hom)) = _
  rw [Cx.Hom.H_cls]
  apply Cx.cls_congr
  rw [← times_left]
  exact (times_right full 1 X.hom 0 _).trans (by rw [times_one]; rfl)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
