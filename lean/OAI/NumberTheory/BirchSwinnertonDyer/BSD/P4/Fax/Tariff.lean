module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Hop

/-!
# Fixed tariffs

A hop across a beam (or just its guard) can be budgeted
at affine cost with slope bounded by the right boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open Postal
variable {K J d e : Cut ℝ} {c cut : ℝ}

open Real

namespace Beam

@[simp] private lemma pan_one (E : Seam) : pan E 1 = E := by
  ext ⟨t,g⟩
  simp

variable {l : ℝ} (a : Beam E.val l)
include a

private lemma guard (p : Nat.Primes) (u : Cut ℝ) :
    ∃ v : Cut ℝ, Bridges p E u v :=
  ⟨time (reach E p l u),by simpa using a.bridge (p := p) zero_lt_one u.2 (le_max_left _ 0)⟩

private lemma rev : Beam (revCut E).val (-l-log 2) := by
  refine ⟨(revCut E).2,fun z hz => ?_⟩
  change 0 < E.val.transpose z at hz

  obtain ⟨x,y⟩ : l ≤ -z.t ∧ -z.t ≤ l+log 2 :=
    a.range z⁻¹ ((mul_pos_iff_of_pos_left (exp_pos _)).mp hz)
  constructor <;> linarith

lemma tariff (m : Msg) (e : Cut ℝ) (hc : 0 ≤ c)
    {σ : ℝ} (rate : exp (l + log 2) ≤ σ) :
    ∃ (d : Cut ℝ) (cut A : ℝ), 0 ≤ cut ∧ 0 ≤ A ∧
      ∀ U V : Cut ℝ, A + σ * U.val ≤ V.val →
        Bridges m.p E U V ∧ Nonempty (Hop m E e V c d U cut) := by
  obtain ⟨pre,g⟩ := a.rev.guard m.p e
  let cut := max 0 (log 1 + low E l)
  have pos : 0 ≤ cut := le_max_left ..
  have h := a.fly (A := m.A) (p := m.p) zero_lt_one zero_le_one
    (show _ ≤ cut from le_max_right ..) le_rfl
  rw [pan_one] at h
  obtain ⟨fare,B,f⟩ := h
  let d : Cut ℝ := pre + ⟨fare,f.fare⟩
  let A := max 0 (reach E m.p l d)
  refine ⟨d,cut+c,A,add_nonneg pos hc,le_max_left ..,fun U V h => ?_⟩
  have step (s : Cut ℝ) (le : s ≤ U+d) : Bridges m.p E s V := by
    have b : reach E m.p l s ≤ A + σ * U.val := by
      refine le_trans ?_ (add_le_add (le_max_right ..) (mul_le_mul_of_nonneg_right rate U.2))
      dsimp only [reach]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith [show s.val ≤ U.val+d.val from le]
    simpa using a.bridge zero_lt_one s.2 (b.trans h)
  refine ⟨step U (show U.val ≤ _ from le_add_of_nonneg_right d.2),
    ⟨pre,⟨fare,f.fare⟩,⟨B,f.pos⟩,rfl,?_,f.pay,?_,g,step _ le_rfl⟩⟩
  · intro u
    refine Pole.apart_def.mpr (fun x => ?_)
    rcases (Pole.atBase_nonneg (.finite m.p) x).eq_or_lt with e|e
    · exact .inl (mul_eq_zero_of_right u.val e.symm)
    exact .inr (f.off x e)
  · intro z hz
    obtain ⟨x,y⟩ := f.forward z hz
    exact ⟨x.trans (exp_le_exp.mpr (le_add_of_nonneg_right hc)), by linarith⟩

end Beam

lemma rose (F : Level) (v : ℝ) (pos : 0 < v) :
    ∃ E, Narrow F E ∧ Beam E.val 0 ∧ E.val.nu = v ∧
      ∀ z, 0 < E.val z → z.t ∈ Set.Icc 0 (log 2 / 2) := by
  obtain ⟨E,h,a,f,l⟩ := runway F 0
  obtain ⟨a,f,l⟩ := scaled a.nonneg f l (by linarith [log_pos (by norm_num : (1:ℝ) < 2)]) (div_pos pos h)
  refine ⟨⟨_,a.nonneg⟩,⟨a.span.compact a.nonneg,f,a.span⟩,a,?_,l⟩
  change ((v / E.nu) • E).nu = _
  simp [h.ne']

namespace Msg.Bind
variable (b)

open P3

private lemma rate : exp (-(b.w.deg * Phase.period m.p) - 3 * log 2 / 4 + log 2) ≤ 1/4 := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  have k : log 2 ≤ Phase.period m.p := log_le_log (by norm_num) (by exact_mod_cast m.p.2.two_le)
  have d : (4:ℝ) ≤ b.w.deg := by exact_mod_cast b.degree
  have := mul_le_mul d k h.le (by linarith)
  apply le_trans (b := exp (-(log 2 + log 2)))
  · rw [exp_le_exp]; linarith
  norm_num [exp_neg,exp_add,exp_log]

lemma budget (v : ℝ) (pos : 0 < v) (L : Cut ℝ) :
    ∃ E D c cut, Narrow b.F E ∧ E.val.nu = v ∧ Narrow b.F D ∧ 0 ≤ c ∧ 0 ≤ cut ∧
      ∀ H J (p : Pace L H J c), ∃ K e s d,
        Whirl b E D K p ∧ Nonempty (Hop m E e K s d J cut) ∧ Nonempty (Hop m D 0 H 0 e K s) := by
  obtain ⟨E,n,r,q,rose⟩ := rose b.F v pos
  obtain ⟨u,g⟩ := r.guard m.p L
  obtain ⟨D,w,k,x⟩ := results.cross n rose b.w b.mem L u g
  obtain ⟨e,s,B,s0,b0,blue⟩ := k.tariff m 0 (le_refl _) b.rate
  obtain ⟨d,cut,A,c0,a0,red⟩ := r.tariff m e s0 (show _ ≤ 2 by norm_num [exp_log])
  let a := A + u.val
  have big : A ≤ a := le_add_of_nonneg_right u.2
  have pos : 0 ≤ a := a0.trans big
  refine ⟨E,D,B+a/4,cut,n,q,w,by positivity,c0,?_⟩
  let toll (t : Cut ℝ) : Cut ℝ := ⟨a + 2 * t.val, add_nonneg pos (mul_nonneg (by norm_num) t.2)⟩
  have r' (t) := red t (toll t) (add_le_add big le_rfl)
  have k' (t v : Cut ℝ) (h : B+a/4+t.val/2 ≤ v.val) := blue (toll t) v (by
    change B + 1/4 * (a + 2 * t.val) ≤ v.val; linarith)
  intro H J p
  refine ⟨toll J,e,s,d,⟨⟨u,?_,x⟩,?_⟩,(r' J).2,(k' J H p.cost).2⟩
  · change u.val ≤ A + u.val + 2 * J.val
    linarith [J.2]
  · intro t v h _ g
    exact ⟨toll t,
      show a+2*t.val ≤ a+2*J.val by linarith [show t.val ≤ J.val from h],
      (r' t).1,(k' t v g).1⟩

end Msg.Bind
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
