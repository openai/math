module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Margins

/-! # The unary operation expense bounds -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
open Cap ED Scale
variable {c : D.U} {x : Q} {a : Intpt} {t : ℝ}

/-- Destination page of a unary command centered at a. -/
def verso (c : D.U) (x : Q) (a : Intpt) :=
  c + D.fare x.1 ((inkRate bonus a * aperture x.2) • Pin.H)

private theorem verso_le : c ≤ verso c x a :=
  le_add_of_nonneg_right (D.fare_nonneg _ (smul_nonneg
    (mul_nonneg ((rates_inkRate bonus_nonneg).nonneg a) (aperture_pos _).le)
    Pin.H_nonneg))

theorem Bound.verso (hc : D.Bound c) : D.Bound (Desk.verso c x a) :=
  hc.add (by rfl)

variable [RadAPI]

private theorem read_clasp (hc : D.Bound c) (hw : D.ref x = aperture x.2)
    (ht : 0 ≤ t) (ht' : t ≤ D.ref x) :
    Clasp c (verso c x a) (D.low x) (D.jet x a) (D.ref x - t) t := by
  have n : Notch a 0 := ⟨le_rfl,zero_le_one,.inl rfl⟩
  have eq : D.margin x 0 = D.low x := by rw [margin,trim_zero]
  rw [← eq]
  refine n.clasp verso_le hc.verso.dry (sub_nonneg.mpr ht') ht
    (by rw [sub_add_cancel]; exact (hc.verso.frame x).span) ?_
  rw [eq,sub_add_cancel]
  have hd := (hc.frame x).span
  by_cases ha : a = 0
  · subst a
    rw [verso,(rates_inkRate bonus_nonneg).zero,zero_mul,zero_smul,map_zero,add_zero]
    exact cut_beam ((D.low_ok x).tri (D.jet_ok x 0)).scene hd (D.ref_pos x).le
  rw [verso,← hw,mul_comm (inkRate _ _),mul_smul,map_smul,map_smul,fare_H]
  exact read_beam (p := stamp x a) ((D.low_ok x).tri (D.jet_ok x a)).scene hd
    (D.ref_pos x).le ((D.waste_stamp x a).trans
      (smul_le_smul_of_nonneg_right (readFee_le ha bonus_nonneg) (D.H_nonneg _)))

private theorem put_clasp (hc : D.Bound c) (hw : D.ref x = aperture x.2)
    (ht : 0 ≤ t) (ht' : t ≤ D.ref x) {ρ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Clasp c (verso c x 1) (D.margin x ρ) (D.jet x 1) (D.ref x - t) t := by
  have n : Notch 1 ρ := ⟨hl,hu,.inr one_ne_zero⟩
  refine n.clasp verso_le hc.verso.dry (sub_nonneg.mpr ht') ht
    (by rw [sub_add_cancel]; exact (hc.verso.frame x).span) ?_
  rw [sub_add_cancel]
  have f := (n.margin_ok (x := x)).tri (D.jet_ok x 1)
  intro I hi
  apply (put_beam D.pairs f.scene hl hu (hc.frame x).span (D.ref_pos x).le hi).trans
  rw [verso,← hw,mul_comm (inkRate _ _),mul_smul,map_smul,map_smul,fare_H]
  exact f.reg.cone_mono le_rfl (add_le_add le_rfl (smul_le_smul_of_nonneg_left
    (smul_le_smul_of_nonneg_right put_rate (D.H_nonneg _)) (D.ref_pos x).le)) le_rfl

omit [RadAPI] in
private theorem in_band {l ρ : ℝ} (hc : D.Bound c)
    (ht : t ≤ D.ref x) (hl : 0 ≤ ρ) (hu : ρ ≤ 1)
    (he : (D.ref x - t) * ρ = l)
    {G : Coef} {v : D.Folio G}
    (hv : v ∈ test (D.margin x ρ) c (D.ref x - t)) :
    v ∈ D.initial x (l+t) ∧ v ∈ D.finalFreq x l := by
  have hv := (unary_test (D.trim_nonneg x hl hu) (sub_nonneg.mpr ht)).mp hv
  constructor
  · refine ⟨_,hv,?_⟩
    rw [sub_eq_add_neg c,roofline_add,(hc.frame x).roof]
    simp [trim]
    linarith
  · exact final_iff.mpr ⟨_,hv,by simp [trim,hc.dry x, he]⟩

omit [RadAPI] in
private theorem portion {s l : ℝ} (hl : 0 ≤ l) (he : l ≤ s) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ s*ρ=l := by
  rcases eq_or_lt_of_le (hl.trans he) with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  · exact ⟨l/s, div_nonneg hl h.le, (div_le_one h).mpr he, by field_simp⟩

variable (pack : Pack.Statement)
variable [D.Cursor] [D.Supply] [Algebra K0 D.R] [Quartic] [Package]
variable [D.B.Scalar] [SMulCommClass K0 D.E.R D.R]
variable (m : ℕ) [NeZero m] (i j : ℕ)
include pack

private theorem read_tab (hc : D.Bound c)
    (ht : 0 ≤ t) (ht' : t ≤ aperture j) :
    D.Tab m i (D.key i j (.read a t)) c (verso c (i,j) a) 21 1 := by
  have w := Supply.width (D := D) (i,j)
  have le : t ≤ D.ref (i,j) := w.ge.trans' ht'
  apply (read_clasp (a:=a) hc w ht le).tab pack hc.verso.dry.damp
  intro v u _ huv hr
  rw [run_action (D.read_plays i j a t)]
  exact (D.edges ..).spec (low_initial (hc.verso.frame _).roof le huv)
    (div_final hc.verso.dry.damp hr)

private theorem put_tab (hc : D.Bound c) {l}
    (h : FitsMark j l t) :
    D.Tab m i (D.key i j (.put l t)) c (verso c (i,j) 1) 21 1 := by
  have w := Supply.width (D := D) (i,j)
  have g := h
  obtain ⟨hl,ht,he⟩ := h
  change D.ref (i,j) = aperture j at w
  rw [← w] at he
  have le : t ≤ D.ref (i,j) := by linarith
  obtain ⟨_,ha,hb,hρ⟩ := portion hl (le_sub_iff_add_le.mpr he)
  apply (put_clasp hc w ht le ha hb).tab pack hc.verso.dry.damp
  intro v u _ huv hr
  rw [run_action (D.put_plays i g)]
  have hfg := in_band hc.verso le ha hb hρ huv
  exact (Orders.port ..).spec ((place.target_strip ..).mpr (strip_fix hfg.2 hfg.1))
    (div_final hc.verso.dry.damp hr)

variable [D.Mobile]

private theorem read_tab' (hc : D.Bound c) :
    D.Tab m i (D.key i j (.read a t)) c (verso c (i,j) a) 21 1 := by
  have h := D.penRel i
  rcases le_total t 0 with ht|ht
  · rw [h.bot j a ht,← h.bot j a le_rfl]
    exact read_tab pack m i j hc le_rfl (aperture_pos _).le
  rcases le_total (aperture j) t with ht'|ht'
  · rw [h.top j a ht',← h.top j a le_rfl]
    exact read_tab pack m i j hc (aperture_pos _).le le_rfl
  · exact read_tab pack m i j hc ht ht'

theorem pearls (ball : ∀ c, Expense.Ball D.E (D.penBall m c)) : D.Pearls m i where
  ball := ball
  nib x n c hc := by
    cases n with
    | read a t => exact read_tab' pack m i x hc
    | put l t =>
      change D.Tab m i (D.key i x (.put l t)) c (verso c (i,x) 1) 21 1
      by_cases h : FitsMark x l t
      · exact put_tab pack m i x hc h
      · rw [(D.penRel i).bad h,← (D.penRel i).bot x 1 le_rfl]
        exact read_tab' pack m i x hc

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
