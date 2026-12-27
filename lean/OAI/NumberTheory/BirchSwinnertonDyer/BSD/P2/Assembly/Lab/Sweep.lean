module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Ember
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pool


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}

namespace Lab
open Real

variable (l : Lab p r) {Q A B : Pole} {v : Sector} {d : ℝ}

lemma pole_resize (D : FreqBox) (i : Tint) {b : ℝ} (hb : 0 < b * D.h) :
    (D.resize _ hb).pole i = b • D.pole i := by
  cases i <;> rw [FreqBox.pole,FreqBox.pole,smul_smul] <;> rfl

/-- The locus along which the duration test applies. -/
lemma arc (hq : 0 ≤ Q) (hp : Q.IsPin) (h : Direct (p.W-Q.width) v d A B) :
    0 < d ∧ 0 < B ∧ B.IsAnchor ∧
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in l.u, ∀ t : ℝ, 0 < t → ∀ b : ℝ,
      0 < b → (b-1)*k = d-t →
        (l.reg n).loc.le v t ((l.reg n).cut (Q+A)) ((l.reg n).cut (Q + b • B)) := by
  have pos (b : FreqBox) (i : Tint) : 0 < b.pole i := by
    apply lt_of_le_of_ne (b.pole_nonneg i)
    intro e
    simpa [← e] using b.width_pole_pos i
  cases h with
  | @cross a i D C u band lt act =>
    have hw := (mul_pos C.pos (logPeriod_pos _)).trans_le act
    let c := min (exp D.x) (exp C.x) * logPeriod a.prime
    have hc : 0 < c := mul_pos (lt_min (exp_pos _) (exp_pos _)) (logPeriod_pos _)
    refine ⟨mul_pos hc (sub_pos.mpr lt),pos D _,D.isAnchor_pole _,_,mul_pos hc D.pos,?_⟩
    filter_upwards [l.period hq hp hw,l.growsTint a.tint] with n per hn t ht b hb e
    let R := D.resize _ (mul_pos hb D.pos)
    have eq : R.crossDur a.prime C = t := by
      change _ = c * (C.h - D.h) - t at e
      change c * (C.h - b*D.h) = t
      linarith only [e]
    have hlt : R.h < C.h :=
      sub_pos.mp (pos_of_mul_pos_right (show 0 < R.crossDur a.prime C from eq.trans_gt ht) hc.le)
    rw [← eq, ← pole_resize D _ (mul_pos hb D.pos)]
    exact per.cross a i R C u hn band hlt act
  | @digit a x u s hu lt hw =>
    have hn := hu.trans lt
    refine ⟨mul_pos (exp_pos _) (sub_pos.mpr lt),
      (smul_nonneg hu.le (a.pool_nonneg x)).lt_of_ne
        (smul_ne_zero hu.ne' (a.pool_pos x).ne').symm,
      (a.pool_isAnchor x).smul _,_, mul_pos (exp_pos x) hu,?_⟩
    filter_upwards [l.period hq hp (hn.trans_le hw),l.growsTint a.tint]
      with n per ok t ht b hb e
    have eq : exp x * (s-b*u) = t := by linarith only [e]
    have hlt := sub_pos.mp (pos_of_mul_pos_right (eq.trans_gt ht) (exp_pos _).le)
    rw [← eq, smul_smul]
    exact per.digit a x ok (mul_pos hb hu) hlt hw

variable [∀ i, (p.P i).IsArith]

public lemma sweep (hq : 0 ≤ Q) (hp : Q.IsPin) (h : Direct (p.W-Q.width) v d A B) :
    0 < d ∧ ∃ z, l.tr.Rec z ∧
      (l.tr.send z).level (-d) ⊓ l.sheet.cut Q = l.sheet.cut (Q+B) ∧
      ∀ᶠ n in l.u,
        (l.reg n).cut (Q+A) ≤ (l.reg n).cut Q ∧ z n ≤ 0 ∧
        ∀ t : ℝ, 0 < t → (l.reg n).loc.le v t ((l.reg n).cut (Q+A))
          ((z n).level (-t) ⊓ (l.reg n).cut Q) := by
  obtain ⟨hd,pos,anc,k,hk,arc⟩ := l.arc hq hp h
  have Br := l.anchor anc pos
  have Bk := (Br.shift (-1)).scale k
  have hj := Bk.shift (-d)
  refine ⟨hd,_,hj.inf (.zero _),?_,?_⟩
  · rw [l.tr.send_inf hj (.zero _),l.tr.send_shift Bk.uniform,
      l.tr.send_scale (Br.uniform.shift _),l.tr.send_shift Br.uniform]
    simp [hd.le,Score.level_scale _ hk]
    refine ((l.lever_depth pos Br 1).pair.inf (l.cut_pair hq)).eq
      (l.cut_pair (add_nonneg hq pos.le)) (.of_forall fun n => ?_)
    simp [splitCut _ hp anc, inf_comm]
  · filter_upwards [arc,l.growsPole Q,l.growsPole A,l.growsPole B] with n hn ql al bl
    let R := l.reg n
    have le := R.cut_anti hq ql (ql.add al) (le_add_of_nonneg_right h.nn.1)
    refine ⟨le,inf_le_right,fun t ht => ?_⟩
    simp [ht.le,Score.level_scale _ hk, ← sub_eq_neg_add]
    rw [R.depth_level pos bl, inf_comm, ← splitCut _ hp (anc.smul _)]
    let f := (d-t)/k+1
    rcases le_or_gt f 0 with hf|hf
    · rw [posPart_eq_zero.mpr hf,zero_smul,add_zero]
      exact (l.tests n).le_of_le le
    · rw [posPart_of_nonneg hf.le]
      exact hn t ht f hf (by simp [f, hk.ne'])

end Lab
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
