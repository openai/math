module
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.GradeSig
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Grade

namespace OAI.NumberTheory.BSD.RADCOM.Deg
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

variable {L : Type*} [RankLat L] {d h : Deg L ℝ} {vis : Set L} {β c : ℝ} {k : FChain L}

private theorem cmpGrade
    (q : d.Compare h vis β c)
    (hd : d.EBase) (hh : h.EBase)
    (rd : d.ChainReg k) (rh : h.ChainReg k)
    (hv : ⊥ ∈ vis)
    (he : ∀ s, (d.grade k).fd (k.center s) = (h.grade k).fd (k.center s)) :
    (d.grade k).Compare (h.grade k) (k.grOn vis) β c := by
  intro A T H a t₀ g t ε ht ht' hε
  -- Translate to flags suitable for concatenation.
  obtain ⟨s,cA,cT,cH⟩ : ∃ s,
      k.CanCatF (WProd.translate s A) ∧ k.CanCatF (WProd.translate s T) ∧
      k.CanCatF (WProd.translate s H) := by
    obtain ⟨e,he⟩ := k.exists_strictAnti
    obtain ⟨u, hu⟩ := ((FChain.eventually_canCatF_translate a.simple.capped he).and
      ((FChain.eventually_canCatF_translate t₀.simple.capped he).and
        (FChain.eventually_canCatF_translate g.simple.capped he))).exists
    exact ⟨_,hu⟩
  obtain ⟨P,p,hP⟩ := q (hd.finReg_cat cA (a.grade_translate s))
    (cT.simpleOn_catF (k.simpleOn_translate s vis t₀) hv)
    (hh.finReg_cat cH (g.grade_translate s)) ht ht' hε
  rw [hd.fd_cat cA, hh.fd_cat cH, cA.dist_catF_catF cT, cH.dist_catF_catF cT,
    a.fd_grade_translate hd rd, g.fd_grade_translate hh rh, ← he,
    WProd.dist_translate, WProd.dist_translate, dist_comm P, cA.dist_catF] at hP
  -- Use the reverse-translated graded output. Compare and cancel offsets.
  let P' := WProd.translate (-s) (k.gradeF P)
  have p' := (hd.finReg_grade rd p).grade_translate (-s)
  refine ⟨P',p',?_⟩
  have e : k.gradeF P = WProd.translate s P' := by
    unfold P'
    rw [WProd.translate_translate, neg_add_cancel, WProd.zero_translate]
  rw [e, WProd.dist_translate, dist_comm A P'] at hP
  have le := hd.le_fd_grade rd p
  rw [e, p'.fd_grade_translate hd rd] at le
  linarith only [hP, mul_le_mul_of_nonneg_left le (show 0 ≤ 1+t by positivity)]

private theorem shiftPenalty (s : k.ι → ℝ) (X Y : F k.Gr) {u v r w : ℝ}
    (e : u - v = r) (hr : 0 < r) (hw : w = 2*r) :
    dist (WProd.translate (u • s) X) (WProd.translate (v • s) Y) ^ 2 / w =
      dist X Y ^ 2 / w + (pair (k.center s) X - pair (k.center s) Y)
        + r/2 * size (k.center s) ^ 2 := by
  have hp (Z : F k.Gr) :
      pair Z (k.center (r • s)) = r * pair Z (k.center s) := by
    rw [k.pair_center, k.pair_center]
    simp [Finset.mul_sum, mul_assoc]
  have hs : size (k.center (r • s)) ^ 2 = r^2 * size (k.center s) ^ 2 := by
    rw [k.size_center_sq, k.size_center_sq]
    simp [Finset.mul_sum, mul_pow, mul_left_comm]
  rw [← WProd.dist_translate (-(v • s)), WProd.translate_translate,
    WProd.translate_translate, add_neg_cancel, WProd.zero_translate, ← sub_eq_add_neg,
    ← sub_smul, e, dist_comm _ Y, dist_sq_eq, dist_comm X Y, dist_sq_eq,
    WProd.pair_translate, WProd.size_translate_sq, hp, hp, hs, pair_comm (k.center s) X,
    pair_comm (k.center s) Y, hw]
  field_simp
  ring

private theorem fdc (hd : d.EBase) (rd : d.ChainReg k)
    {X} (hx : (d.grade k).FinReg X) (s : k.ι → ℝ) (u : ℝ) :
    (d.grade k).fd (WProd.translate (u • s) X) =
    (d.grade k).fd X + u * (d.grade k).fd (k.center s) := by
  rw [hx.fd_grade_translate hd rd, hd.fd_center rd, hd.fd_center rd]
  simp [Finset.mul_sum, mul_assoc]

private theorem cmpShift
    (q : (d.grade k).Compare (h.grade k) (k.grOn vis) β c)
    (hb : 0 < β)
    (hd : d.EBase) (hh : h.EBase)
    (rd : d.ChainReg k) (rh : h.ChainReg k)
    (he : ∀ s, (d.grade k).fd (k.center s) = (h.grade k).fd (k.center s))
    (s : k.ι → ℝ) :
    ((d.grade k).charge (k.center s) 1).Compare
      ((h.grade k).charge (k.center s) 1) (k.grOn vis) β
      (c + (1-β) * (2 * (d.grade k).fd (k.center s) + size (k.center s)^2)) := by
  intro A T H a t₀ g t ε ht ht' hε
  change (d.grade k).FinReg A at a
  change (h.grade k).FinReg H at g
  obtain ⟨P,p,hP⟩ := q (a.grade_translate ((1:ℝ) • s)) (k.simpleOn_translate (t • s) vis t₀)
    (g.grade_translate (((1-2*β)*t) • s)) ht ht' hε
  refine ⟨P,p,?_⟩
  have pa := shiftPenalty s A P (u := 1) (v := 0) (sub_zero 1) one_pos
    (show (2:ℝ) = 2 * 1 by norm_num)
  rw [zero_smul, WProd.zero_translate] at pa
  rw [fdc hd rd a, fdc hh rh g, ← he, dist_comm (WProd.translate _ H),
    shiftPenalty s T H (r := 2*β*t) (by ring) (by positivity) (by ring),
    shiftPenalty s A T rfl (by linarith) rfl, dist_comm P, pa] at hP
  rw [((hd.eBase_grade rd).adm a).fd_charge, ((hh.eBase_grade rh).adm g).fd_charge,
    ((hd.eBase_grade rd).adm p).fd_charge, dist_comm H, dist_comm P]
  simp only [smul_eq_mul, mul_one]
  linear_combination hP

public theorem compareGrade : CompareGrade where
  theorem_all {L _ d h vis β c k} q hb hd hh rd rh hv he := by
    have hc (s) : (d.grade k).fd (k.center s) = (h.grade k).fd (k.center s) := by
      rw [hd.fd_center rd, hh.fd_center rh]
      exact Finset.sum_congr rfl fun i _ => by rw [he _ (rd.hi i), he _ (rd.lo i)]
    have q' : (d.grade k).Compare (h.grade k) (k.grOn vis) β c :=
      cmpGrade q hd hh rd rh (hv _ hd.bot) hc
    refine ⟨q', ?_, fun s => ?_⟩
    · exact q'.energy_le hb (fun i => hv _ (rd.lo i)) (fun i => hv _ (rd.hi i))
        (hd.eBase_grade rd) (hh.eBase_grade rh)
    · have e : ∑ i, (2 * s i * (d.deg (k.hi i) - d.deg (k.lo i)) + s i ^ 2 * k.mass i)
            = 2 * (d.grade k).fd (k.center s) + size (k.center s)^2 := by
        rw [hd.fd_center rd, k.size_center_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
      rw [e]
      exact @cmpShift L _ d h vis β c k q' hb hd hh rd rh hc s

end
end OAI.NumberTheory.BSD.RADCOM.Deg
