module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Set
universe u

section

variable {C : Sheet} {γ : Type} [Finite γ] {f : C.Fil γ} {a b x : C.Cut}

private lemma StackIcc (s : C.Stack γ) [C.Ab]
    (ha : s.Split a) (hb : s.Split b) (hx : x ∈ Icc a b) :
    s.echelon x ∈ Icc a b :=
  ⟨ha.echelon_eq.symm.trans_le (s.echelon_mono hx.1),
    (s.echelon_mono hx.2).trans_eq hb.echelon_eq⟩

namespace Sheet.Fil

private lemma pull_Icc (f : C.Fil γ) (hx : x ∈ Icc a b) (i) :
    f.pull i x ∈ Icc (f.pull i a) (f.pull i b) :=
  ⟨f.pull_mono i hx.1, f.pull_mono i hx.2⟩

private lemma Valid.exists_split_Icc (hf : f.Valid) (ha : f.stack.Split a)
    (hb : f.stack.Split b) {y : γ → C.Cut}
    (hy : ∀ i, y i ∈ Icc (f.pull i a) (f.pull i b)) :
    ∃ x ∈ Icc a b, f.stack.Split x ∧ ∀ i, f.pull i x = y i := by
  obtain ⟨x, hx, he⟩ := hf.exists_split
    (fun i => (f.lo_le_pull i a).trans (hy i).1) (fun i => (hy i).2.trans (f.pull_le_hi i b))
  exact ⟨x, ⟨(hf.le_iff ha.le_full hx).mpr fun i => (hy i).1.trans_eq (he i).symm,
    (hf.le_iff hx.le_full hb).mpr fun i => (he i).trans_le (hy i).2⟩, hx, he⟩

private lemma Valid.dist_split [C.Length] [Fintype γ] (hf : f.Valid)
    (ha : f.stack.Split a) (hb : f.stack.Split b) :
    dist a b = ∑ i, dist (f.pull i a) (f.pull i b) := by
  simp only [Cut.dist_eq, d1, gap]
  rw [hf.len_split_sub (ha.inf hb) ha, hf.len_split_sub (hb.inf ha) hb,
    ← Finset.sum_add_distrib]
  simp_rw [hf.pull_inf _ ha hb, hf.pull_inf _ hb ha]

end Sheet.Fil
end

namespace C11

section

variable {D : Coh} [D.Here] {γ : Type} [Finite γ] {f : D.G.Fil γ}
  {s : γ → ℝ} {a b : D.G.Cut} {A B : D.C.Ob}

private noncomputable abbrev hor (B : D.C.Ob) (a b : D.G.Cut) :=
  (D.D B).restrict (· ∈ Icc a b)

private lemma hor_closed (ha : D.Reg B a) (hab : a ≤ b) : (hor B a b).ClosedLaw :=
  ha.bundle.good.closedLaw.restrict_Icc ⟨_, ha, le_rfl, hab⟩

namespace BundleGrade

variable (h : BundleGrade f s A B)
include h

private lemma split_lo (ha : f.stack.Split a) (hb : f.stack.Split b)
    (ra : D.Reg B a) (hab : a ≤ b) (t : ℝ) :
    f.stack.Split ((hor B a b).lo t) := by
  have hB := hor_closed ra hab
  let x := (hor B a b).lo t
  obtain ⟨⟨hx, hi⟩, hs⟩ := hB.lo_opt t
  have hl : x ≤ f.gr.full := hi.2.trans hb.le_full
  have hr : (hor B a b).Reg (f.stack.echelon x) :=
    ⟨(h.echelon hx).1, StackIcc _ ha hb hi⟩
  have e : x = f.stack.echelon x := by
    refine eq_of_len_eq (hB.lo_le ⟨hr, (hB.score_le_H t hr).antisymm ?_⟩)
      (f.stack.len_echelon hl).symm
    rw [← hs, Deg.score, Deg.score, f.stack.len_echelon hl]
    exact sub_le_sub (h.echelon hx).2 le_rfl
  change f.stack.Split x
  exact e.symm ▸ f.stack.split_echelon hl

variable [Coh.ChartTheory]

private lemma score [Fintype γ] {x : D.G.Cut} (hx : f.stack.Split x)
    (rx : D.Reg B x) (t : ℝ) :
    (hor B a b).score t x = ∑ i,
      ((hor A (f.pull i a) (f.pull i b)).score (t - s i) (f.pull i x)
        - (D.D A).score (t - s i) (f.lo i)) := by
  change D.deg B x - t * len x = _
  rw [h.deg ⟨hx, (h.reg_split hx).mp rx⟩, Deg.gradeFil_deg,
    h.valid.len_split hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Deg.score, hor, Deg.restrict, smul_eq_mul]
  ring

private lemma pull_lo (ha : f.stack.Split a) (hb : f.stack.Split b)
    (ra : D.Reg B a) (hab : a ≤ b) (t : ℝ) (i : γ) :
    f.pull i ((hor B a b).lo t) =
      (hor A (f.pull i a) (f.pull i b)).lo (t - s i) := by
  let := Fintype.ofFinite γ
  let x := (hor B a b).lo t
  have hx : f.stack.Split x := h.split_lo ha hb ra hab t
  have hB := hor_closed ra hab
  have hA (j) := hor_closed ((h.reg_split ha).mp ra j) (f.pull_mono j hab)
  have hi (j) := (hA j).lo_opt (t - s j)
  obtain ⟨y, hyI, hy, he⟩ := h.valid.exists_split_Icc ha hb (fun j => (hi j).1.2)
  have ry : (hor B a b).Reg y := by
    refine ⟨(h.reg_split hy).mpr (fun j => ?_), hyI⟩
    rw [he]
    exact (hi j).1.1
  obtain ⟨⟨rx, hxI⟩, sx⟩ := hB.lo_opt t
  let d (j) := hor A (f.pull j a) (f.pull j b)
  have rx' (j) : (d j).Reg (f.pull j x) :=
    ⟨(h.reg_split hx).mp rx j, f.pull_Icc hxI j⟩
  let sc (u : D.G.Cut) (j) := (d j).score (t - s j) (f.pull j u)
    - (D.D A).score (t - s j) (f.lo j)
  have step (j) (_ : j ∈ Finset.univ) : sc x j ≤ sc y j := by
    unfold sc d
    rw [he, (hi j).2]
    exact sub_le_sub ((hA j).score_le_H _ (rx' j)) le_rfl
  have scLe := Finset.sum_le_sum step
  have sy : (hor B a b).score t y = (hor B a b).H t := by
    refine (hB.score_le_H t ry).antisymm ?_
    rw [← sx, h.score hx rx, h.score hy ry.1]
    exact scLe
  refine ((f.pull_mono i (hB.lo_le ⟨ry, sy⟩)).trans_eq (he i)).antisymm
    ((hA i).lo_le ⟨rx' i, ?_⟩)
  rw [← sx, h.score hx rx, h.score hy ry.1] at sy
  have eq := (Finset.sum_eq_sum_iff_of_le step).mp sy.symm i (Finset.mem_univ _)
  unfold sc d at eq
  rw [he, (hi i).2, sub_left_inj] at eq
  exact eq

end BundleGrade
end

open Diag

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} {L : Joint U T D} [Shifted L]
  {G : QGroup} {P γ : Type} [Zero P] [Finite γ] {f : D.G.Fil γ}
  {t : P → Z G → P} {σ : P → γ → ℝ} {r r' : Realize G F L P}
  {w : Words f.base P} {w' : Words f.gr P}
  [Pack.Theory.{u}] [FreeUl U] [Coh.ChartTheory]

private lemma lift_prefix {s z : γ → ℝ} {A A' B B' : D.C.Ob} {Q Q' : Pack F L}
    {v : D.G.Cut → Prop} {a b : D.G.Cut}
    (h : BundleGrade f s A A') (k : BundleGrade f s B B')
    (g : PackGrade f z Q Q') (hn : Q'.NL)
    (ha : f.stack.Split a) (hb : f.stack.Split b)
    (ra : D.Reg A' a) (rb : D.Reg B' a) (hab : a ≤ b)
    (old : ∀ i, (D.D A).PrefixDistance (D.D B) v Q.Wit (f.pull i a) (f.pull i b)) :
    (D.D A').PrefixDistance (D.D B')
      (fun x => f.stack.Split x ∧ ∀ i, v (f.pull i x)) Q'.Wit a b := by
  let := Fintype.ofFinite γ
  intro u X Y C hC hw ε hp
  have hx : f.stack.Split X := h.split_lo ha hb ra hab u
  have hy : f.stack.Split Y := k.split_lo ha hb rb hab u
  have hl := hC.2.trans hb.le_full
  have hr := StackIcc _ ha hb hC
  have hs := f.stack.split_echelon hl
  have hv := (g.wit hs).mp (g.echelon hn hw)
  let C' := f.stack.echelon C
  let δ := ε / (Fintype.card γ + 1 : ℝ)
  have cell (i) : ∃ w ∈ Icc (f.pull i a) (f.pull i b), v w ∧
      dist (f.pull i X) w ≤ dist (f.pull i X) (f.pull i C')
        + dist (f.pull i Y) (f.pull i C') + δ := by
    have ex : f.pull i X = _ := h.pull_lo ha hb ra hab u i
    have ey : f.pull i Y = _ := k.pull_lo ha hb rb hab u i
    rw [ex, ey]
    exact old i _ _ (f.pull_Icc hr i) (hv i) δ (by unfold δ; positivity)
  choose w wi wv wd using cell
  obtain ⟨Z, zi, hz, e⟩ := h.valid.exists_split_Icc ha hb wi
  have bound {x} (hs : f.stack.Split x) : dist x C' ≤ dist x C := by
    simpa only [hs.echelon_eq] using f.stack.dist_echelon hs.le_full hl
  refine ⟨Z, zi, ⟨hz, fun i => (e i).symm ▸ wv i⟩, ?_⟩
  have small : (∑ _i : γ, δ) ≤ ε := by
    unfold δ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]
    rw [div_le_iff₀ (by positivity)]
    rw [mul_add, mul_one, mul_comm ε]; exact le_add_of_nonneg_right hp.le
  refine le_trans ?_ (add_le_add (add_le_add (bound hx) (bound hy)) small)
  rw [h.valid.dist_split hx hz, h.valid.dist_split hx hs, h.valid.dist_split hy hs,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [e]; exact wd i

lemma RealStep.prefixes (h : RealStep f t σ w w' r r')
    {v : Vis f.base} (ht : ∀ p, t p 1 = p)
    (old : r.Prefixes w v) :
    r'.Prefixes w' (v.grade f) where
  prefixDistance {I} _ _ _ p B a b ha hb hab := by
    let A := (f.base.word I).colsCol B.I
    let g := (f.power I).toCol B
    let m : I → WaveMode G ι P := fun i => .H (p i)
    let n : I → WaveMode G ι P := fun i => .V (p i) 1
    have em : WaveCfg.probes U t m = p := rfl
    have en : WaveCfg.probes U t n = p := by ext; simp [n, ht]
    have hm := (h.amp B m).bundle
    have hn := (h.amp B n).bundle
    rw [em] at hm
    rw [en] at hn
    have hp := (h.amp B fun _ => .blank).pack (fun _ => trivial)
    have x := ((h.grade.toCol_same p B).iff _).mp ha
    have y := ((h.grade.toCol_same p B).iff _).mp hb
    exact lift_prefix (v := v.mem A) hm hn hp (h.valid.ampPack_blank B) x.1 y.1
      (h.agreement.reg B m ha)
      (h.agreement.reg B n (by rw [en]; exact ha)) hab
      (fun i => old.prefixDistance p A (x.2 i) (y.2 i) (g.pull_mono i hab))

end C11
end OAI.NumberTheory.BSD.RADCOM
