module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Balance
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bud
public import OAI.NumberTheory.Langlands.Recording.HasDotPerm.DotPermAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle.Valid.SlotBook
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Wings
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.WardScore
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.AuditChain
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Mark
import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Start
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
First half of Calibration: A
* Use nearly constant recorder success probability on K=Fin 2 per position.
* Fisher bound uses all keys (4×positions incl right).
* The ledger mass is grade length itself.
* On a small cube it evolves with active keys at common log rate,
  inherited by the conditional recorder guide.
* Mean subject to Dini loss from trace via audit, with log rate correction.
* Recorder L² discrepancy to guide small; hence can find near-complete
  accuracy too, still a Strong match.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var Gap Recording MatchRecord

variable {M : ModeAlg} {N C : Ac.{0}} [Abel N] [Measured N] [LengthComplete N]
variable [Abel C] [Measured C] [LengthComplete C]
variable {I σ : Type} {l : ℕ}

section

lemma Tracking.strong [Finite σ] [Fintype I] [DecidableEq I]
    {m : Match I σ} {X : σ → N} {Y : σ → C} {d : FlagChain (Sb (bipro X)) l}
    {e : FlagChain (Sb (bipro Y)) l} {s : Fin l → ℝ} {n : ℕ} {H : ℝ}
    (h : Tracking d e) (h' : Strong m (d.score s) n H) :
    len C (bipro Y) = len N (bipro X) ∧ Strong m (e.score s) n H := by
  obtain ⟨_,_,_,L,h⟩ := h
  have hrel : (Ward.Link.family L).Rel (d.score s) (e.score s) := fun _ => h _
  have he := (Ward.Link.family L).length
  refine ⟨he.symm,h'.one,h'.pos,he ▸ h'.mass,h'.active,e.step_score _,
    (hrel.inRange ..).mp h'.range,?_,(hrel.eventLoss ..).mp h'.loss,?_⟩
  · rw [← hrel.bitCost]
    exact h'.bit
  · simpa only [merit, hrel.width] using h'.test

namespace First

open Pivot

variable [Tensor N] [TensorMeasured N] [Tensor C]
variable {S : Stage M N C} (O : Oracle S)
variable [Finite σ] [Fintype I] (D : Drive) (m : Match I σ)
variable {X : σ → N} (d : FlagChain (Sb (bipro X)) l)

omit [Measured N] [LengthComplete N] [Measured C] [LengthComplete C] [Fintype I] [TensorMeasured N] in
lemma valid (y : Keys I → Noise) (i j) : (O.pairs y i j).Valid :=
  O.layer_valid ..

abbrev chain (z : Roll I) (y : Keys I → Noise) :=
  printChain m d (valid O y) z

abbrev pairs (x : Keys I → ℝ) := O.pairs (D.echo x)

variable (s : Fin l → ℝ)

def ledger (z : Roll I) : Ledger (Keys I) l where
  v := wind (W z)
  loc := D.loc M (W z)
  rank x j := (len N).sb ((chain O m d z (D.echo x)).cut j)
  mass x := len N (bipro (out m (pairs O D x) X z))
  target x := referenceSum m (pairs O D x) (d.score s) z

variable {O}

omit [LengthComplete C] in
lemma mass (ho : O.Valid) (z) (x) :
    (ledger O D m d s z).mass x / len N (bipro X) =
      weight m (pairs O D x) X z :=
  (ho.weight ..).symm

omit [Measured C] [LengthComplete C] in
lemma miss (O : Oracle S) (hs : Antitone s) (z) (x) :
    (ledger O D m d s z).miss s x =
      (grade m (pairs O D x) (d.score s) z).nmean -
        conditioned m (pairs O D x) (d.score s) z := by
  rw [Ledger.miss, grade_mean (P := pairs O D x) m d hs (valid _ _), conditioned_eq, ← sub_div]
  rfl

variable [TensorMeasured C] {D} {τ : ℝ}

omit [LengthComplete C] in
lemma equalized (ho : O.Valid) (ht : O.Tune D τ) (z) :
    (ledger O D m d s z).Equalized := by
  let := Fintype.ofFinite (Fiber m z)
  have h (a : Fiber m z) : Breath (wind (W z)) (D.loc M (W z))
      (fun x => len N (out m (pairs O D x) X z a)) :=
    ho.out_breath _ _ _ ht z a (suits a)
  have hm : Breath (wind (W z)) (D.loc M (W z)) (ledger O D m d s z).mass := by
    simp only [ledger, Length.apply_bipro]
    exact Breath.sum h _
  have htar := Breath.target h (fun a => guide (d.score s) a.1.1) Finset.univ
  refine ⟨wind_sq _,ht.valid.cont_loc _,hm.c,?_,fun _ => ht.valid.dir_loc _,
    hm.alt,hm.d,?_,fun i => ?_,?_,?_⟩
  · simp only [ledger, referenceSum, finsum_eq_sum_of_fintype]
    exact htar.1
  · simp only [ledger, referenceSum, finsum_eq_sum_of_fintype]
    exact htar.2
  · exact (ho.continuous_cut _ _ _ (Both.ordered _) z (d.cut i)).comp ht.valid.cont
  · simp only [ledger, FlagChain.cut_zero, Length.sb_bot, implies_true]
  · intro x
    simp only [ledger, FlagChain.cut_last]
    exact (len N).sb_top _

variable [DecidableEq I]

def Blossom (S : Stage M N C) (m : Match I σ) (s : Fin l → ℝ) (n : ℕ) (H ε b : ℝ) : Prop :=
  ∃ (Y : σ → C) (w : Ctx Noise) (_ : Nonempty w.pos) (r : Roots S w Y)
    (e : FlagChain (Sb (bipro Y)) l),
    r.Valid ∧ Voucher m r ε ∧ Strong m (e.score s) n H ∧
      (∀ j, r.Regular (e.cut j)) ∧ -b * len C (bipro Y) ≤ tally s (r.trace ∘ e.cut)

/-- Printer through active slots, then PP promotion at a single point.
Trace vector always certifies; on "good" records gives a full blossom. -/
lemma ticket (ho : O.Valid) (hb : Balanced S) (ht : O.Tune D τ)
    {ε} (he : τ ≤ ε) (hm : m.A = Finset.univ) (z) (x) :
    ∃ b, (ledger O D m d s z).Audit (D.rate M) x b ∧
      ∀ n H, z ∈ good m (pairs O D x) (d.score s) desired n H →
      ∀ c, -c * (ledger O D m d s z).mass x ≤ tally s b →
      Blossom S (outMatch m desired z) s n H ε c := by
  let H := Hall.window (W z) (D.echo x)
  have hi : Function.Injective H.tags.lab := Hall.window_inj ..
  have him : Finset.univ.image H.tags.lab = W z := by
    convert! Hall.window_image (W z) (D.echo x) using 2
  obtain ⟨_,ha,hc⟩ := H.printer ho.toPlaybook X (rep m (Fin 2)) (labels m _) hi z
    (fun a => (suits a).aligned _)

  obtain ⟨Y,r,e,hr,hfee,htrack,hreg,hd⟩ := Ink.audit_chain (mask := H.eval)
    (d := chain O m d z) ho ht.valid (Hall.eval_window _ _) him hi ha
    (fun j => hc (d.cut j))

  refine ⟨r.trace ∘ e.cut, ⟨?_,?_,fun i => hb.trace_nonpos hr (hreg i),hd⟩, ?_⟩
  · rw [Function.comp_apply,e.cut_zero,hb.trace_bot hr]
  · rw [Function.comp_apply,e.cut_last,hb.trace_top hr]
  intro n H' hg c hpay
  have hs : Strong (outMatch m desired z) ((chain O m d z (D.echo x)).score s) n H' := by
    rw [chain, score_print]
    exact hg
  obtain ⟨hlen,hstrong⟩ := htrack.strong hs
  refine ⟨Y,_,?_,r,e,hr,voucher hm _ hi (D.echo x)
    (fun _ _ => (ht.u ..).trans he) (fun _ _ => (ht.v ..).trans he) hfee, hstrong,hreg,?_⟩
  · obtain ⟨k,hk⟩ := exists_live hm hs.active
    rw [← him] at hk
    obtain ⟨i,_⟩ := Finset.mem_image.mp hk
    exact ⟨i⟩
  · rw [hlen]
    exact hpay

lemma select [Nonempty I] (ho : O.Valid) (hb : Balanced S) (ht : O.Tune D τ)
    {ε} (he : τ ≤ ε) (hs : Antitone s)
    (hm : m.A = Finset.univ) (hX : 0 < len N (bipro X))
    {η c δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (bound : 36 * δ < D.rate M * η * c)
    {n : ℕ} {H : ℝ}
    (h : ∀ x, let P := pairs O D x
      Close m P (d.score s) δ ∧
      c ≤ ∑ z, (good m P (d.score s) desired n H).indicator (weight m P X) z) :
    ∃ z, Blossom S (outMatch m desired z) s n H ε (η * √(Fintype.card I)) := by
  classical
  choose b ha hp using ticket m d s ho hb ht he hm
  refine Exists.elim (Ledger.select (ledger O D m d s) hX (ht.valid.pos_rate M)
    hs (equalized _ _ _ ho ht) ha ?_ hδ (mul_nonneg hη.le (Real.sqrt_nonneg (Fintype.card I)))
    (c := c) ?_ ?_ (good := fun x => (good m (pairs O D x) (d.score s) desired n H).toFinset) ?_)
      (by rintro x ⟨z,hz,_,hpay⟩; exact ⟨z,hp z x n H (Set.mem_toFinset.mp hz) _ hpay⟩)
  · intro x
    let := Fintype.ofFinite σ
    simp_rw [mass D m d s ho]
    exact Record.sum_weight _ _ _ _ (valid _ _) (ho.pos _) hX

  · rw [show (Fintype.card (Keys I) : ℝ) = 2^2 * Fintype.card I by simp [Keys, Seat]; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    linarith [mul_lt_mul_of_pos_right bound (Real.sqrt_pos.mpr this)]
  · intro x
    simpa only [Close, mass D m d s ho, miss D m d s O hs] using (h x).1
  · intro x
    simpa only [mass D m d s ho, indicator_sum] using (h x).2

end First
end

open First

variable [Tensor N] [TensorMeasured N] [Tensor C] [TensorMeasured C]
variable [QLinear N] [HasDotPerm.{0}] [MatchRecord.Law]
variable {S : Stage M N C} {O : Oracle S}

public theorem buds (hsep : Separating N) (ho : O.Valid) (hb : Balanced S) : Buds S := by
  obtain ⟨H,hH,seed⟩ := MatchRecord.start
  obtain ⟨τ,hτ,H',hH',c,hc,pass⟩ := MatchRecord.Law.pass (Fin 2)
    ho.interior.1 ho.interior.2.le hH
  refine ⟨H',hH.trans hH',?_⟩
  intro ε η hε hη n₀
  obtain ⟨D,ht⟩ := ho.tune (lt_min hτ hε)
  obtain ⟨δ,hδ,bound⟩ : ∃ δ > 0, 36 * δ < D.rate M * η * c := by
    have := mul_pos (mul_pos (ht.valid.pos_rate M) hη) hc
    exact ⟨_ / 40, div_pos this (by norm_num), by linarith⟩
  obtain ⟨β,hβ,start⟩ := pass δ hδ
  obtain ⟨k,test⟩ := ho.test hβ
  obtain ⟨n₁,record⟩ := start k
  obtain ⟨n,hn,I,σ,_,_,_,_,X,m,F,hF,hm⟩ := seed hsep (max n₀ n₁)
  obtain ⟨l,d,s,_,hs,eq,_⟩ := hF.finite.exists_point
  change d.score s = F at eq
  subst F

  have hit : ∃ z, Blossom S (outMatch m desired z) s n H' ε (η * √(Fintype.card I)) := by

    refine First.select m d s ho hb ht (min_le_right ..) hs.antitone hm hF.mass hη hδ bound ?_
    intro x
    obtain ⟨ha,good⟩ := record (le_trans (le_max_right ..) hn) ho.battery hF
      (pairs O D x) (ho.pos _) (valid _ _) (test _ _)
    refine ⟨ha, good desired ?_⟩
    intro a i _ k
    rw [pairs, ho.fraction]
    exact (ht.close ..).trans (min_le_left ..)

  obtain ⟨z,Y,w,_,r,e,hr,hv,he,reg,hpay⟩ := hit
  have hw : Wing m Finset.univ := by intro a i; simp [hm]
  exact ⟨n,le_trans (le_max_left ..) hn,I,Fiber m z,
    inferInstance,inferInstance,inferInstance,Fintype.ofFinite _,
    outMatch m desired z,_,Y,w,inferInstance,r,l,e,s,
    hw.out _ _,hr,hv,hs.antitone,he,reg,hpay⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
