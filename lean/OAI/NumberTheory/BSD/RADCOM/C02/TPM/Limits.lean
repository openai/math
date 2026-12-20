module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Quote

/-!
# Limits of prices and laws
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {K S X : Type} [Field K] [Finite X] {ι : Type*}

namespace OAI.NumberTheory.RankCircuits.QPrice

variable {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

def Converges (f : Filter ι) (qs : ι → QPrice S v na k) (p : QPrice S v na k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T),
    Tendsto (fun i => (qs i).real L T) f (𝓝 (p.real L T))

variable {f : Filter ι} {qs : ι → QPrice S v na k} {p : QPrice S v na k}

lemma Converges.width (h : Converges f qs p) (s : Finset S) :
    Tendsto (fun i => (qs i).width s) f (𝓝 (p.width s)) := (h ..).div_const _

lemma Converges.dist (h : Converges f qs p) (a b : S) :
    Tendsto (fun i => (qs i).dist a b) f (𝓝 (p.dist a b)) := h.width _

lemma Converges.pull (h : Converges f qs p) {S' : Type} (r : S' → S) :
    Converges f (fun i => (qs i).pull r) (p.pull r) := fun _ _ => h ..

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis in
lemma limit_of_pointwise [f.NeBot]
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T),
      ∃ c : ℝ, Tendsto (fun i => (qs i).real L T) f (𝓝 c)) :
    ∃ p, Converges f qs p := by
  let c {X : Type} [Finite X] (L : Layout S X) T := (h L T).choose
  let val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ :=
    if T = 0 then ⊥ else ↑(c L T)
  have hval {X : Type} [Finite X] (L : Layout S X) (T) :
      Tendsto (fun i => (qs i).val L T) f (𝓝 (val L T)) := by
    by_cases ht : T = 0
    · simp [ht, val]
    simp only [val, ite_eq_right ht, (qs _).val_eq_real _ ht]
    exact WithBot.continuous_coe.continuousAt.tendsto.comp (h L T).choose_spec
  have hw (s : Finset S) : ∃ w : ℝ, Tendsto (fun i => (qs i).width s) f (𝓝 w) :=
    ⟨_, ((h ..).choose_spec).div_const _⟩
  refine ⟨{
    val := val
    val_eq_bot := by simp [val]
    val_tmul L M T U := tendsto_nhds_unique_of_eventuallyEq (hval ..)
      ((hval ..).add (hval ..)) (.of_forall fun i => (qs i).val_tmul ..)
    val_smul L a T := tendsto_nhds_unique_of_eventuallyEq (hval ..)
      (tendsto_const_nhds.add (hval ..)) (.of_forall fun i => (qs i).val_smul ..)
    mono_kernel hf hi eqn := le_of_tendsto_of_tendsto' (hval ..) (hval ..)
      (fun i => (qs i).mono_kernel hf hi eqn)
    binary s hs := by
      obtain ⟨w,hw⟩ := hw s
      exact ⟨w * Real.log 2, fun L hL T U =>
        le_of_tendsto_of_tendsto' (hval ..)
          (((hval L T).max (hval L U)).add
            (WithBot.continuous_coe.continuousAt.tendsto.comp (hw.mul_const _)))
          (fun i => (qs i).val_add_le hs hL T U)⟩
    }, ?_⟩
  intro X _ L T
  by_cases ht : T = 0
  · simp [ht]
  change Tendsto _ _ (𝓝 ((val L T).unbotD 0))
  rw [show val L T = ↑(c L T) from ite_eq_right ht]
  exact (h L T).choose_spec

end OAI.NumberTheory.RankCircuits.QPrice

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)

variable [MetricSpace S] [Zero S] {v : Flavor K} {t : ℕ+}

lemma Quote.limit (u : Ultrafilter ι) (qs : ι → Quote S v t) :
    ∃ q : Quote S v t, QPrice.Converges u (fun i => (qs i).price) q.price := by
  have h : ∃ p, QPrice.Converges u (fun i => (qs i).price) p := by
    refine QPrice.limit_of_pointwise fun L T => ?_
    obtain ⟨C,hC⟩ := Quote.bounded (v := v) (t := t) L T
    exact ⟨_, lim_abs u (.of_forall fun _ => hC _)⟩
  obtain ⟨p,hp⟩ := h
  exact ⟨{
    price := p
    move _ _ _ _ := le_of_tendsto_of_tendsto' (hp ..) ((hp ..).add_const _)
      (fun i => (qs i).move ..)
    burst g hg inj _ _ hU eqn := le_of_tendsto_of_tendsto' ((hp ..).add_const _) (hp ..)
      (fun i => (qs i).burst g hg inj hU eqn)
  }, hp⟩

variable [SMul ℝ S]

namespace Sky

variable {σ₀ : Arch K} {J : Type}

def packet {v : Flavor K} {t : ℕ+} (A : J → Sky S σ₀) (x : Σ j, ((A j).law v t).Ω) :
    Quote S v t :=
  ((A x.1).law v t).q x.2

lemma frost_limit (u : Ultrafilter J) (A : J → Sky S σ₀) :
    ∃ H : Frost S ℂ, QPrice.Converges u (fun j => (A j).frost.ice) H.ice := by
  have h : ∃ p, QPrice.Converges u (fun j => (A j).frost.ice) p := by
    refine QPrice.limit_of_pointwise fun L T => ?_
    obtain ⟨C,hC⟩ := Quote.bounded (v := (.cold : Flavor K)) (t := 1) L T
    refine ⟨_, lim_abs u (C := C) (.of_forall fun j => ?_)⟩
    obtain ⟨ω⟩ := ((A j).law .cold 1).μ.nonempty
    exact (A j).cold 1 ω L T ▸ hC _
  obtain ⟨p,hp⟩ := h
  exact ⟨{
    ice := p
    exact_dist x y := tendsto_nhds_unique_of_eventuallyEq (hp.dist x y) tendsto_const_nhds
      (.of_forall fun j => (A j).frost.exact_dist x y)
    hom _ _ _ hr := tendsto_nhds_unique_of_eventuallyEq (hp ..) ((hp ..).const_mul _)
      (.of_forall fun j => (A j).frost.hom _ _ hr)
  }, hp⟩

abbrev At (u : Ultrafilter J) (A : J → Sky S σ₀) (v : Flavor K) (t : ℕ+) :=
  Typical u (fun j => ((A j).law v t).μ)

lemma limit (u : Ultrafilter J) (A : J → Sky S σ₀) :
    ∃ B : Sky S σ₀,
      ∀ (v : Flavor K) (t : ℕ+) (ω), ∃ p : At u A v t,
        QPrice.Converges p.f (fun x => (packet A x).price) ((B.law v t).q ω).price := by
  obtain ⟨H,hH⟩ := frost_limit u A
  choose m hm using fun v t => Typical.disintegration u (fun j => ((A j).law v t).μ)
  choose q hq using fun v t (p : At u A v t) => Quote.limit p.f (packet A)
  let l v t : Law σ₀ H v t := {
    Ω := At u A v t
    μ := m v t
    q := q v t
    dom p _ _ L T := le_of_tendsto_of_tendsto' (hq v t p L _)
      (((hH L _).comp p.tendsto_u).add_const _) (fun x => ((A x.1).law v t).dom x.2 L T) }
  have he (v t) {X : Type} [Finite X] (L : Layout S X) (T) :
      Tendsto (fun j => ((A j).law v t).excess L T) u (𝓝 ((l v t).excess L T)) := by
    let g := fun x => (packet (v := v) (t := t) A x).price.real L (v.emb σ₀ ∘ T)
    have h := hm v t g (.of_bounded ((Quote.bounded ..).comp _))
    rw [show (fun p : At u A v t => limUnder p.f.toFilter g) = _ from
      funext fun p => (hq v t p L _).limUnder_eq] at h
    exact h.sub (hH ..)
  refine ⟨{
    frost := H
    law := l
    cold := ?_
    pf t _ _ L T hT s hs := ge_of_tendsto'
      (tendsto_finsetSum s (fun v _ => he v t L T)) (fun j => (A j).pf t L T hT s hs)
    }, fun v t p => ⟨p, hq v t p⟩⟩
  intro t p X _ L T
  exact tendsto_nhds_unique_of_eventuallyEq (hq .cold t p L T)
    ((hH L T).comp (Typical.tendsto_u p)) (.of_forall fun x => (A x.1).cold t x.2 L T)

omit [Zero S] in
lemma at_zero {u : Ultrafilter J} {A : J → Sky S σ₀} (p : At u A v t)
    (g : Quote S v t → ℝ) (nn : ∀ q, 0 ≤ g q) (b : Mean.Bounded g)
    (z : Tendsto (fun j => ((A j).law v t).μ.avg (fun ω => g (((A j).law v t).q ω)))
      u (𝓝 0)) :
    Tendsto (fun x => g (packet A x)) p.f (𝓝 0) :=
  p.tendsto_zero (.of_forall fun _ => b.comp _) (.of_forall fun _ _ => nn _) z

end Sky
end OAI.NumberTheory.BSD.RADCOM.TPM
