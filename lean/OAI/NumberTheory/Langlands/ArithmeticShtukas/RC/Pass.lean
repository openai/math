module

public import OAI.NumberTheory.Langlands.Law.Ink.Basic
public import OAI.NumberTheory.Langlands.MorMetric
import Mathlib.Analysis.Normed.Group.Uniform

/-! # Moving equation-only pass certificates -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law Ink

variable {C : Ac.{0}} {X Y : C} {b e : Mor X X} {d p : Mor Y Y}

private theorem square_inv (f : Mor X Y) (i : IsoA X X) (j : IsoA Y Y)
    (h : i.hom ≫ₐ f = f ≫ₐ j.hom) :
    i.inv ≫ₐ f = f ≫ₐ j.inv := by
  apply j.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, ← h]
  simp

theorem pass_onto [Abel C] (h : Pass b e) {f : Mor X Y} (hf : f.Epic)
    (hb : b ≫ₐ f = f ≫ₐ d) (he : e ≫ₐ f = f ≫ₐ p)
    (r : (row d p).Epic → (row d p).IsIso) :
    Pass d p := by
  obtain ⟨i,hi⟩ := h
  have hc := comm_row hb he
  have j : (row d p).IsIso := by
    apply r
    apply Mor.Epic.of_seq (f := f)
    rw [← hc]
    exact i.epic.seq hf
  refine ⟨j,hf.cancel.mp ?_⟩
  have ha : (aid _ - e) ≫ₐ f = f ≫ₐ (aid _ - p) := by
    rw [Mor.sub_seq,Mor.seq_sub,he,Mor.aid_seq,Mor.seq_aid]
  rw [← Mor.seq_assoc,← ha,Mor.seq_assoc,← Mor.seq_assoc f,
    ← square_inv f i.iso j.iso hc,Mor.seq_assoc,← hb,← Mor.seq_assoc i.iso.inv,
    ← Mor.seq_assoc,hi,Mor.zero_seq,Mor.seq_zero]


variable [Abel C]

theorem pass_iso (h : Pass b e) (i : IsoA X Y)
    (hb : b ≫ₐ i.hom = i.hom ≫ₐ d) (he : e ≫ₐ i.hom = i.hom ≫ₐ p) :
    Pass d p := by
  apply pass_onto h i.hom_epic hb he
  intro _
  obtain ⟨a,_⟩ := h
  have w := a.seq i.hom_isIso
  rw [comm_row hb he] at w
  exact w.of_seq_right i.hom_isIso

variable [Measured C]

theorem pass_len (h : Pass b e) (he : e ≫ₐ e = e) :
    (len C).rk b = (len C).rk e := by
  obtain ⟨i,hi⟩ := h
  let u := i.iso.inv ≫ₐ b
  have w : row b e ≫ₐ e = b ≫ₐ e := by
    rw [row,Mor.add_seq,Mor.sub_seq,Mor.aid_seq,Mor.seq_assoc,he,sub_self,add_zero]
  have x : u ≫ₐ e = e := by
    unfold u
    rw [Mor.seq_assoc,← w]
    exact i.iso.inv_hom_seq _
  have y : u = e ≫ₐ u := by
    rwa [Mor.sub_seq,Mor.aid_seq,sub_eq_zero] at hi
  rw [← (len C).rk_epic_seq i.iso.inv_epic]
  change (len C).rk u = _
  apply le_antisymm
  · rw [y]
    exact (len C).rk_seq_le_left ..
  · rw [← x]
    exact (len C).rk_seq_le_left ..

private theorem row_dist (f g e : Mor X X) :
    dist (row f e) (row g e) ≤ dist f g := by
  rw [row,row,dist_add_right]
  exact Mor.dist_seq_left ..

private theorem len_dist (f g : Mor X X) :
    |(len C).rk f - (len C).rk g| ≤ dist f g := by
  rw [← Real.dist_eq,← Mor.norm_eq, ← Mor.norm_eq]
  exact dist_norm_norm_le ..

theorem near_witness {A H : Ac.{0}} {ι : Type} [Fintype ι] {U : A} {Z : H}
    {S : BiAF H A C} {z : ι → Mor Z Z} {k : Ink ι U}
    {f : Mor (S Z U) (S Z U)}
    (h : Pass f (k.E S Z)) {ε : ℝ} (he : dist (k.B S z) f ≤ ε) :
    k.Near S z ε := by
  constructor
  · rw [← pass_len h (k.E_idem S)]
    exact (len_dist ..).trans he
  · obtain ⟨i,_⟩ := h
    have t := (len_dist _ _).trans ((row_dist (k.B S z) f (k.E S Z)).trans he)
    rw [(len C).rk_monic i.monic] at t
    rw [k.D_eq]
    exact t


theorem near_beside {A H : Ac.{0}} {ι : Type} [Fintype ι] {U : A} {Z : H}
    {S : BiAF H A C} {z : ι → Mor Z Z} {k : Ink ι U}
    (h : Pass b e) (i : IsoA (S Z U) X) {c : Mor X X} {ε : ℝ}
    (he : k.E S Z ≫ₐ i.hom = i.hom ≫ₐ e)
    (hc : k.B S z ≫ₐ i.hom = i.hom ≫ₐ c)
    (hd : dist c b ≤ ε) :
    k.Near S z ε := by
  have t : Pass (i.hom ≫ₐ b ≫ₐ i.inv) (k.E S Z) := by
    apply pass_iso h i.symm
    · simp
    · apply i.hom_isIso.cancel_right.mp
      simp [he]
  apply near_witness t
  have w : k.B S z = i.hom ≫ₐ c ≫ₐ i.inv := by
    apply i.hom_isIso.cancel_right.mp
    simp [hc]
  rw [w]
  exact (Mor.dist_seq_right ..).trans ((Mor.dist_seq_left ..).trans hd)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
