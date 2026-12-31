module

import OAI.NumberTheory.Langlands.PrimeBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BenchSurvey
public import OAI.NumberTheory.Langlands.Search.Engine
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.Search.Spark
import OAI.NumberTheory.Langlands.PNT.Over
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-! # Matching to a distant band -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot

open First Pave Search PNT

variable {o : OrdFrame} {T : PlaceTower} {F : GField} {M : Machine o T}
    {m : o.Axes} {W : o.Width} {g n : ℕ} (P : Plot M F m W g n)
    {S : Type} [CompleteLattice S] [Ranked S] {H : Score P.L → Score S}
    {h : S → EReal} {Λ : ℝ}

@[expose] public def Stamp (c : F.G) (d : Block) (s : Fin g → P.site)
    (r : Fin g → ℝ) (y : ℝ) (f : Score P.L) : Prop :=
  ∃ s', (c = 1 → (P.b 1).Marked s → (P.b 1).Marked s') ∧
    f = P.simplex 1 {d with x := y} s' r

variable {P}

private lemma empty (hb : IsBudget h) {err pred} : canPay H h 0 err pred := by
  refine ⟨Empty,inferInstance,isEmptyElim,isEmptyElim,isEmptyElim,
    isEmptyElim,by simp,isEmptyElim,?_⟩
  intro u v a b hab
  simpa using hb.submod u v

private lemma spark (hm : M.Motor Λ H h) (hb : IsBudget h) (k : ℕ) :
    ∃ e : ℝ → ℝ, (∀ ε, 0 < e ε) ∧
      Spark H h (fun v : FinPlace (T.K k) => v.toPlace.weight)
        (fun v α ε f g => 0 < α ∧ 0 < ε ∧ f.InRange 0 1 ∧ g.InRange 0 1 ∧ M.Match k v α (e ε) f g) := by
  classical
  choose e he ht using fun ε => hm.pay_error k (if 0 < ε then ε else 1) (by split <;> positivity)
  refine ⟨e,he,?_⟩
  intro B ε pred hB
  rcases B.s.eq_empty_or_nonempty with he | ⟨v,hv⟩
  · rw [Batch.total,he,Finset.sum_empty]
    exact empty hb
  have hε := let ⟨_,_,hfg,_⟩ := (hB v hv).2; hfg.2.1
  specialize ht ε
  rw [ite_eq_left hε] at ht
  refine ht B.s (fun v => B.α v) _ _ (fun v => let ⟨_,_,hfg,_⟩ := (hB v v.property).2; hfg.1) ?_ ?_
  · rw [Batch.total, ← Finset.sum_attach, Finset.attach_eq_univ]
  · intro v
    obtain ⟨f,g,⟨_,_,hf,hg,hm⟩,hw⟩ := (hB v v.property).2
    exact ⟨f,g,hf,hg,hw,hm⟩

public lemma Valid.postcard [Chebotarev] (hp : P.Valid)
    (hm : M.Motor Λ H h) (hb : IsBudget h)
    (c : F.G) {d : Block} (hd : d.Good (W.w * F.d)) (s) {r} (hr : 0 ≤ r) :
    Search.Pitch H h (d.h / F.d) (P.simplex c d s r) (P.Stamp c d s r) := by
  classical
  obtain ⟨k,i,pitch⟩ := hp.pitch
  obtain ⟨e,he,spark⟩ := spark hm hb k
  let l (v : FinPlace (T.K k)) := GField.res i (v.arFrob ℚ)
  have hl : OverLabels (GField.incl i) ∅ Set.univ l :=
    OverLabels.project _ _ (GField.incl_res i)
  have law := Chebotarev.standard.over hl c⁻¹
  rw [show pointWeight Set.univ l c⁻¹ = Set.indicator {v | l v = c⁻¹}
    (fun v => v.toPlace.weight) from by
    funext v
    simp [pointWeight,Set.indicator]] at law
  rw [div_eq_mul_inv]
  apply spark.pitch law hd.h_pos.le d.x
  intro ε he'
  filter_upwards [pitch c d hd s r hr _ (he ε)] with v hv hv'
  change l v = _ at hv'
  obtain ⟨s', hs, hg⟩ := hv (by change c * l v = 1; rw [hv', mul_inv_cancel])
  have ha := mul_pos (mul_pos hd.h_pos (Real.exp_pos d.x)) (logPrime_pos v.p)
  refine ⟨_, ⟨s',hs,rfl⟩, ⟨ha, he',?_,?_,hg⟩, ⟨ha, he',?_,?_,hg.symm⟩⟩ <;>
    exact Pavement.simplex_inRange ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot
