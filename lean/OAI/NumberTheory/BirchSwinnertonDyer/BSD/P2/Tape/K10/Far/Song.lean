module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Ring

/-!
# Interpolation to Borel and the fuse rules

For the three-profile estimate on a long and short interval
we use the estimate for stripes, exactness on meets and mass
approximation. To handle the pointwise duration constraints in
the Borel case, allow upper semicontinuous minorants of the inputs;
this controls the cost in mass of shrinking the target. Then
those inputs admit good outer step approximations simultaneously
with steps made using sample points of the shrunk target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
open scoped Profile.MassTopology
open Real

variable {A : Arith} [Shifts A] [H.Good A]
variable (G : Germ) (T : Tape A) [T.Good] (w : ℝ)
variable {p q r : Profile} {b d : ℝ}


lemma Rings.step (hd : 0 ≤ d) {h : d ≤ b} {F : Level} {m : Mesh} (S : Step F m)
    (each : ∀ i, 0 < S.h i → Rings G T w h p q ((m.stripe i).packet (S.h i))) :
    Rings G T w h p q S.prof := by
  rcases S.supp.eq_empty_or_nonempty with he|hne
  · rw [S.prof_eq_zero he]
    exact rings_zero G T w h _ _
  rw [S.prof_eq_sup hne (Finset.Subset.refl _)]
  have all : ∀ i ∈ S.supp, 0 ≤ (m.stripe i).packet (S.h i) ∧
      Rings G T w h p q ((m.stripe i).packet (S.h i)) :=
    fun i hi => ⟨Stripe.packet_nonneg _ (S.nn i),each i ((S.mem_supp i).mp hi)⟩
  exact (Finset.sup'_induction hne (fun i => (m.stripe i).packet (S.h i))
    (p := fun r => 0 ≤ r ∧ Rings G T w h p q r)
    (fun _ h₁ _ h₂ => ⟨le_sup_of_le_left h₁.1,Rings.sup hd h₁.1 h₂.1 h₁.2 h₂.2⟩) all).2

section Shrink

/-- Geometric inequalities for the shrink step; lowercase denotes
original heights, uppercase input heights are minorants, and C
is a step output height. -/
private lemma shrink_bounds {F : Level} (I : Stripe F) {δ : ℝ} (hδ : I.len ≤ δ)
    {z} (hz : z ∈ closure I.set) {u U v V a C : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hu' : U ≤ u) (hv' : V ≤ v)
    (hC : 0 < C)
    (shrink : C ≤ max (exp (-δ) * (U+V) - exp δ * (u+v-a)) 0)
    (cond : 0 < a → (u+v) * z.R ≤ b ∧ d ≤ (u+v-a) * z.R)
    (hd : 0 ≤ d) :
    exp I.y * (exp (-δ) * U + exp (-δ) * V) ≤ b ∧
      d ≤ exp I.x * (exp (-δ) * U + exp (-δ) * V - C) := by
  rw [← mul_add]
  have hs := (le_max_iff.mp shrink).resolve_right hC.not_ge
  have hvu := add_nonneg hu hv
  have ha : 0 < a := by
    by_contra! hn
    have e : exp (-δ) * (U+V) ≤ exp δ * (u+v-a) :=
      mul_le_mul (exp_le_exp.mpr (by linarith only [I.len_pos,hδ]))
        ((add_le_add hu' hv').trans (by linarith only [hn])) hvu (exp_pos _).le
    exact (hC.trans_le hs).not_ge (sub_nonpos.mpr e)
  obtain ⟨lo,hi⟩ := cond ha
  have hv'': 0 ≤ u+v-a :=
    (mul_nonneg_iff_of_pos_right (exp_pos _)).mp (hd.trans hi)
  obtain ⟨⟨hx,hy⟩,_⟩ := (I.mem_closure z).mp hz
  unfold Stripe.len at hδ
  constructor
  · rw [← mul_assoc, ← exp_add, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (c := z.R)
      (exp_le_exp.mpr (by linarith only [hx,hδ])) hvu) ?_
    exact (mul_le_mul_of_nonneg_right (add_le_add hu' hv') (exp_pos _).le).trans lo
  · calc
      d ≤ (u+v-a) * exp (I.x + δ) := hi.trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hy,hδ])) hv'')
      _ ≤ _ := by
        rw [exp_add, mul_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_sub_comm.mp hs) (exp_pos _).le

private lemma rings_shrink (hd : 0 ≤ d) (h : d ≤ b)
    (cond : ∀ z, 0 < r z →
      (p z + q z) * z.R ≤ b ∧ d ≤ (p z + q z - r z) * z.R)
    (hw : 0 < w)
    {P Q : Profile} (hP : P.Usc) (hQ : Q.Usc) (pp : P ≤ p) (qq : Q ≤ q)
    {δ : ℝ} (hδ : 0 < δ) :
    Rings G T w h P Q ((exp (-δ) • (P+Q) - exp δ • (p+q-r)) ⊔ 0) := by
  let R := (exp (-δ) • (P+Q) - exp δ • (p+q-r)) ⊔ 0
  have rn : 0 ≤ R := le_sup_right
  obtain ⟨F,pF,qF,rF⟩ : ∃ F, P.AtLevel F ∧ Q.AtLevel F ∧ R.AtLevel F := by
    obtain ⟨K,k⟩ := P.level
    obtain ⟨L,l⟩ := Q.level
    obtain ⟨M,m⟩ := R.level
    obtain ⟨N,kn,ln⟩ := directed_of LE.le K L
    obtain ⟨F,nf,mf⟩ := directed_of LE.le N M
    exact ⟨_,k.mono (kn.trans nf),l.mono (ln.trans nf),m.mono mf⟩
  obtain ⟨S,tr,sample⟩ := Profile.exists_steps rn rF Mesh.tendsto_test
  obtain ⟨M,hM⟩ := (exp (-δ) • (P+Q)).bounded
  refine Rings.close hd hP.nonneg hQ.nonneg rn
    (fun _ => Step.prof_nonneg _) (fun _ => Step.prof_nonneg _) (fun _ => Step.prof_nonneg _)
    (hP.tendsto_outer_mass pF Mesh.tendsto_test)
    (hQ.tendsto_outer_mass qF Mesh.tendsto_test) tr ?_
  have small := ((Mesh.tendsto_test.div_const F.degree).const_mul M)
  rw [zero_div, mul_zero] at small
  filter_upwards [Mesh.tendsto_test.eventually_le_const hδ,
    small.eventually_le_const hw] with n hm hs
  apply Rings.step G T w hd
  intro i hi
  let I := (Mesh.test n).stripe i
  obtain ⟨z,hz,hc⟩ := sample n i
  have u := hP.nonneg z
  have v := hQ.nonneg z
  obtain ⟨long,short⟩ := shrink_bounds I (by simpa [I] using hm) hz u v
    (pp z) (qq z) hi hc (cond z) hd
  have u' := mul_nonneg (exp_pos (-δ)).le u
  have v' := mul_nonneg (exp_pos (-δ)).le v
  have size : (exp (-δ) * P z + exp (-δ) * Q z) * I.κ ≤ w := by
    rw [← mul_add]
    have hz' : exp (-δ) * (P z + Q z) ≤ M := le_trans (le_abs_self _) (hM z)
    refine (mul_le_mul_of_nonneg_right hz' I.κ_pos.le).trans ?_
    simpa [I, Stripe.κ] using hs
  have incl (X : Profile) (hX : X.Usc) : I.packet (exp (-δ) * X z) ≤
      (hX.outer F (Mesh.test n)).prof := by
    refine le_trans (Stripe.packet_mono le_rfl ?_ ((hX.outer F _).nn i))
      ((hX.outer F _).packet_le i)
    rw [hX.outer_h]
    exact (mul_le_of_le_one_left (hX.nonneg z) (exp_le_one_iff.mpr (neg_nonpos.mpr hδ.le))).trans
      (hX.le_sample I hz)
  exact (rings_packet_small G T w I u' v' hi.le long short hd h size).widen
    (I.packet_nonneg u') (I.packet_nonneg v') (incl _ hP) (incl _ hQ)

private lemma minorSeq (hp : 0 ≤ p) :
    ∃ P : ℕ → Profile, Tendsto P atTop (𝓝 p) ∧ (∀ n, (P n).Usc) ∧ ∀ n, P n ≤ p := by
  obtain ⟨F,hF⟩ := p.level
  choose P l _ u dist using fun n => Profile.exists_usc hp hF (Mesh.test n).pos
  exact ⟨P,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist i).le) Mesh.tendsto_test),u,l⟩


end Shrink

theorem interpolation (hd : 0 ≤ d) (h : d ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (cond : ∀ z, 0 < r z →
      (p z + q z) * z.R ≤ b ∧ d ≤ (p z + q z - r z) * z.R) :
    Rings G T w h p q r := by
  rcases le_or_gt w 0 with hw|hw
  · have e : (⊤ : Cut (T.obj w)) = ⊥ := by
      rw [← T.kernel_zero w]
      exact (T.kernel_eq_bot_iff _ le_rfl).mpr (by simpa)
    have k (p') : T.kernel w p' = ⊤ :=
      le_antisymm le_top (e.trans_le bot_le)
    intro s
    suffices ringAt G T w d s r = ⊤ by rw [this]; exact le_top
    cases s <;> simp [ringAt, k, Germ.bar_top]
  obtain ⟨P,tp,uP,pp⟩ := minorSeq hp
  obtain ⟨Q,tq,uQ,qq⟩ := minorSeq hq
  have δ := Mesh.tendsto_test
  have : IsTopologicalAddGroup Profile := SeminormedAddCommGroup.toIsTopologicalAddGroup
  have : ContinuousSub Profile := IsTopologicalAddGroup.to_continuousSub
  have tr := ((δ.neg.rexp.smul (tp.add tq)).sub
    (δ.rexp.smul (tendsto_const_nhds (x := p+q-r)))).sup_nhds (tendsto_const_nhds (x := 0))
  rw [neg_zero, exp_zero, one_smul, one_smul, sub_sub_cancel, sup_of_le_left hr] at tr
  exact Rings.close hd hp hq hr (fun i => (uP i).nonneg) (fun i => (uQ i).nonneg)
    (fun _ => le_sup_right) tp tq tr (Eventually.of_forall fun i =>
      rings_shrink G T w hd h cond hw (uP i) (uQ i) (pp i) (qq i) (Mesh.test i).pos)

lemma after_right (p : Profile) (θ : TimeAxis) (n : ℝ) :
    after (p.right θ) θ n = p.right (low n) := by
  simp [after, Profile.right_right]

private lemma fusion (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (cond : ∀ x, 0 < r x → d ≤ (p x + q (x * G.θ⁻¹) - r x) * x.R) (s) :
    G.bar d (fun n => T.kernel w p ⊓ T.kernel w (q.right (low n))) ≤ ringAt G T w d s r := by
  obtain ⟨M,hM⟩ := (p + q.right G.θ).bounded_R
  have h := le_max_left d M
  refine le_trans ?_ (interpolation G T w hd h hp
    (show 0 ≤ q.right G.θ by simpa using hq) hr (fun z hz => ⟨?bound,cond z hz⟩) s)
  case bound =>
    rw [mul_comm]
    exact le_max_of_le_right ((le_abs_self _).trans (hM z))
  have V := T.visible_kernel w hp
  have U := (T.cheap_kernel w hq).visible
  have I n := V.inf (U n)
  rw [← G.π_bar h I]
  apply G.π_mono
  simp only [ringAt, after_right]
  exact le_inf (G.bar_mono _ I (fun _ => V) (fun _ => inf_le_left))
    (G.bar_mono _ I U (fun _ => inf_le_right))

lemma Song.fuse {b} (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (cond : ∀ x, 0 < r x → b ≤ (p x + q (x * G.θ⁻¹) - r x) * x.R) :
    G.bar b (fun n => T.kernel w p ⊓ T.kernel w (q.right (low n))) ≤
      G.bar b (fun _ => T.kernel w r) := by
  simpa only [ringAt] using fusion G T w hb hp hq hr cond Side.high

lemma Song.fuse_low {b} (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (cond : ∀ x, 0 < r x → b ≤ (p (x * G.θ) + q x - r x) * (x * G.θ).R) :
    G.bar b (fun n => T.kernel w p ⊓ T.kernel w (q.right (low n))) ≤
      G.bar b (fun n => T.kernel w (r.right (low n))) := by
  simpa only [ringAt, after_right] using fusion G T w hb hp hq
    (show 0 ≤ r.right G.θ by simpa using hr) (fun x hx => by
      simpa [Profile.right_apply] using cond (x * G.θ⁻¹) hx) Side.low

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
