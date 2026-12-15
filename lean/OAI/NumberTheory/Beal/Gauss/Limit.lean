module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit

/-!
## Compactness of price sets

Code in this file **adapted** from `OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Limit.lean` in this repository.
Modification: relax the "tracks" hypothesis to convergence (or just boundedness
for existence of limits), with a kernel inequality to handle the transition.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

private lemma kernel [Fintype X] [Fintype Y] (P : FlexPrice S v)
    {L : Layout S X} {M : Layout S Y} {T : X → A} {U : Y → A}
    {f : X × Y → A} (hf : (L.prod M).Pure f)
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    P.val M U ≤ P.val L T + soft 0 (fun z => logBot (v (f z))) := by
  have hf' : P.val (L.prod M) f ≤ soft 0 (fun z => logBot (v (f z))) := by
    cases isEmpty_or_nonempty (X × Y) with
    | inl _ =>
      rw [P.val_eq_bot.mpr (Subsingleton.elim f 0)]
      exact bot_le
    | inr _ =>
      obtain ⟨z,hz⟩ := Finite.exists_max (fun z => v (f z))
      rw [P.val_pure hf z hz]
      exact le_soft le_rfl (fun z => logBot (v (f z))) z
  refine le_trans ?_ (add_le_add le_rfl hf')
  rw [← P.val_tmul, funext h]
  exact (P.val_contract_le M L (fun z => T z.2 * f (z.2,z.1))).trans <|
    P.val_le_of_pull ((M.local_snd L).prod ((M.local_snd L).prod (M.local_fst L))) (fun _ => rfl)

private lemma av_limit {u : Ultrafilter I} (m : Model u φ)
    (hb : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) :
    ∃ v : AbsoluteValue A ℝ, ∀ x, Tendsto (fun i => w i (φ i x)) u (𝓝 (v x)) := by
  have ha (x) : ∃ a, Tendsto (fun i => w i (φ i x)) u (𝓝 a) := by
    obtain ⟨b,hb⟩ := hb x
    have he : ∀ᶠ i in u, w i (φ i x) ∈ Set.Icc 0 b :=
      hb.mono fun i hi => ⟨(w i).nonneg _,hi⟩
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (u.map (fun i => w i (φ i x))) (le_principal_iff.mpr he)
    exact ⟨a,ha⟩
  choose f hf using ha
  have fm (x y) : f (x*y) = f x * f y :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
      ((m.mul x y).mono fun i hi => by simp only [hi,map_mul])
  have f1 : f 1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
      (m.one.mono fun i hi => by simp only [hi,map_one])
  refine ⟨⟨⟨f,fm⟩,fun x => ge_of_tendsto' (hf x) (fun i => (w i).nonneg _),?_,?_⟩,hf⟩
  · intro x
    change f x = 0 ↔ _
    constructor
    · intro hz
      by_contra h
      rw [← mul_inv_cancel₀ h, fm, hz, zero_mul] at f1
      exact zero_ne_one f1
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (m.zero.mono fun i hi => by simp only [hi,map_zero])
  · intro x y
    apply le_of_tendsto_of_tendsto (hf _) ((hf x).add (hf y))
    filter_upwards [m.add x y] with i hi
    rw [hi]
    exact (w i).add_le _ _

private def flexPrice [l.NeBot] (m : Model l φ)
    (tr : ∀ x, Tendsto (fun i => w i (φ i x)) l (𝓝 (v x)))
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    apply le_of_tendsto_of_tendsto (tr (x+y)) ((tr x).max (tr y))
    filter_upwards [m.add x y] with i hi
    rw [hi]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        apply le_of_tendsto_of_tendsto' ((continuous_logBot.tendsto _).comp (tr (T x))) (hp L T)
        intro i
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _)
      (((continuous_logBot.tendsto _).comp (tr c)).add (hp L T)) ?_
    filter_upwards [eventually_all.mpr fun x => m.mul c (T x)] with i h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, Function.comp_apply]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    let := Fintype.ofFinite Y
    have h0 : soft 0 (fun z => logBot (v (f z))) ≤ 0 := by
      rw [soft_zero]
      apply Finset.sup_le
      intro z _
      exact (logBot_mono (v.nonneg _) (hv z)).trans logBot_one.le
    refine le_trans ?_ (add_le_of_nonpos_right h0)
    refine le_of_tendsto_of_tendsto (hp M U) ((hp L T).add
      (((continuous_soft le_rfl).tendsto _).comp (tendsto_pi_nhds.mpr
        (fun z => (continuous_logBot.tendsto _).comp (tr (f z)))))) ?_
    filter_upwards [m.pure hf, m.transfer h] with i hi h'
    exact kernel (P i) hi h'

public theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (hbdd : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) (P : ∀ i, Price W (w i)) :
    ∃ v, ∃ Q : Price W v, (∀ x, Tendsto (fun i => w i (φ i x)) u (𝓝 (v x))) ∧
      Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  obtain ⟨v,tr⟩ := av_limit m hbdd
  choose d hd using hbdd
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (d (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [eventually_all.mpr fun x => hd (T x)] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        (logBot_mono ((w i).nonneg _) (hi x)).trans (hb ⟨x,rfl⟩))⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨v,{
    toFlexPrice := flexPrice m tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, tr, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))

end OAI.NumberTheory.Beal.Gauss
