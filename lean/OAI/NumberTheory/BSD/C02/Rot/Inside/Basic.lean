module

import OAI.NumberTheory.RankCircuits.Place.Basic

public import OAI.NumberTheory.BSD.C02.Rot.Inside.Spec
public import OAI.NumberTheory.BSD.C02.Rot.Core.Complete
public import OAI.NumberTheory.BSD.C02.Rot.PF

/-! Mapping, limits, and common means from PF criterion. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Inside

open HeckeWeil.T Transcendence.Tensor RankCircuits
open Filter Topology
open scoped Classical ExtendedRiemannHypothesis

variable {F : NF} {X Y : Type} {d : X → X → ℝ} {d' : Y → Y → ℝ}
  {h : Book X F} {v : Spot F} {t : ℕ+} {p : Book X v.K} {Q : Spec F X}

section Map

variable {f : Y → X} {R : X → X → Prop} {S : Y → Y → Prop}

lemma Thermal.map (hp : Thermal d h t v p) (hf : ∀ a b, d (f a) (f b) = d' a b) :
    Thermal d' (h.map f) t v (p.map f) where
  perfect := hp.perfect.map (fun a b => (hf a b).le)
  dom L := hp.dom (L.map f)

lemma Pairs.map (hp : Pairs d R t v p) (ht : Thermal d h t v p)
    (hf : ∀ a b, d (f a) (f b) = d' a b)
    (hs : ∀ a b, S a b → R (f a) (f b)) :
    Pairs d' S t v (p.map f) := by
  intro _ a b hab
  rw [ht.perfect.rate_map_pair, hp _ _ (hs a b hab), hf]

lemma Criterion.map (hh : Criterion d h Q)
    (hf : ∀ a b, d (f a) (f b) = d' a b)
    {Q' : Spec F Y}
    (hq : ∀ ⦃t v p⦄, Thermal d h t v p → Q t v p → Q' t v (p.map f)) :
    Criterion d' (h.map f) Q' := by
  intro t s hs _ _ L T ht hi ε he
  obtain ⟨q,hq0,hq1⟩ := hh t s hs (L.map f) T ht hi ε he
  exact ⟨_, fun v => ⟨(hq0 v).1.map hf, hq (hq0 v).1 (hq0 v).2⟩, hq1⟩

variable [SMul ℝ X] [SMul ℝ Y]

lemma Global.map (hh : Global d h)
    (hf : ∀ a b, d (f a) (f b) = d' a b)
    (hscale : ∀ r : ℝ, 0 < r → ∀ a, f (r • a) = r • f a) :
    Global d' (h.map f) where
  perfect := hh.perfect.map (fun a b => (hf a b).le)
  pair a b := by rw [hh.perfect.rate_map_pair, hh.pair, hf]
  hom {_} _ L T {r} hr := by
    change h.val ((L.map (r • ·)).map f) T = ExtendedRiemannHypothesis.scaleBot r (h.val (L.map f) T)
    rw [← hh.hom _ _ hr]
    simp [← Layout.map_comp, Function.comp_def, hscale r hr]

lemma Possible.map (hw : Possible F d R)
    (hf : ∀ a b, d (f a) (f b) = d' a b)
    (hscale : ∀ r : ℝ, 0 < r → ∀ a, f (r • a) = r • f a)
    (hs : ∀ a b, S a b → R (f a) (f b)) :
    Possible F d' S := by
  obtain ⟨h,hg,hc⟩ := hw
  exact ⟨_, hg.map hf hscale, hc.map hf (fun _ _ _ ht hp => hp.map ht hf hs)⟩

end Map

section Limits

variable {A : Type*} {l : Filter A} [l.NeBot] {H : A → Book X F} {P : A → Book X v.K}

lemma Global.of_limit [SMul ℝ X] (hp : Tendsto H l (𝓝 h))
    (hH : ∀ᶠ a in l, Global d (H a)) :
    Global d h where
  perfect := Perfect.of_limit hp (hH.mono fun _ ha => ha.perfect)
  pair x y := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_rate hp (hH.mono fun _ ha => ha.perfect.toGeneral) _)
    tendsto_const_nhds (hH.mono fun _ ha => ha.pair x y)
  hom {_} _ L T {_} hr := tendsto_nhds_unique_of_eventuallyEq
    (Book.tendsto_val hp ..)
    (((ExtendedRiemannHypothesis.continuous_scaleBot hr).tendsto _).comp (Book.tendsto_val hp L T))
    (hH.mono fun _ ha => ha.hom L T hr)

lemma Thermal.of_limit (hh : Tendsto H l (𝓝 h)) (hp : Tendsto P l (𝓝 p))
    (ht : ∀ᶠ a in l, Thermal d (H a) t v (P a)) :
    Thermal d h t v p where
  perfect := Perfect.of_limit hp (ht.mono fun _ ha => ha.perfect)
  dom L T := le_of_tendsto_of_tendsto
    (Book.tendsto_val hp ..) ((Book.tendsto_val hh ..).add tendsto_const_nhds)
    (ht.mono fun _ ha => ha.dom L T)

lemma Pairs.of_limit {R} (hp : Tendsto P l (𝓝 p))
    (ht : ∀ᶠ a in l, Perfect d (v.rate t) (P a)) (hr : ∀ᶠ a in l, Pairs d R t v (P a)) :
    Pairs d R t v p :=
  fun x y hxy => tendsto_nhds_unique_of_eventuallyEq
    (tendsto_rate hp (ht.mono fun _ ha => ha.toGeneral) _)
    tendsto_const_nhds (hr.mono fun _ ha => ha x y hxy)

lemma tendsto_gap (hh : Tendsto H l (𝓝 h)) (hp : Tendsto P l (𝓝 p))
    (hH : ∀ᶠ a in l, Perfect d (Tariff.cold F) (H a))
    (ht : ∀ᶠ a in l, Perfect d (v.rate t) (P a))
    {I : Type} [Finite I] (L : Layout X I) (T : I → F) :
    Tendsto (fun a => gap (H a) v (P a) L T) l (𝓝 (gap h v p L T)) :=
  (tendsto_book_real hp (ht.mono fun _ ha => ha.toGeneral) _ _).sub
    (tendsto_book_real hh (hH.mono fun _ ha => ha.toGeneral) _ _)

end Limits

section Places

variable {I J : Type}

lemma Spot.not_arch_of_notMem {s : Finset (Spot F)} (hs : Enough s) (hv : v ∉ s) (t) :
    ¬ (v.rate t).arch := by
  cases v with
  | inl _ => exact id
  | inr σ => exact (hv (hs σ)).elim

lemma Spot.lam (v : Spot F) (t) : (v.rate t).lam = (t : ℝ)⁻¹ := by cases v <;> rfl

lemma Spot.emb_ne (v : Spot F) {T : I → F} (ht : T ≠ 0) : v.emb ∘ T ≠ 0 :=
  fun e => ht (funext fun x => (map_eq_zero _).mp (congrFun e x))

lemma Spot.emb_tmul (v : Spot F) (T : I → F) (U : J → F) :
    v.emb ∘ tmul T U = tmul (v.emb ∘ T) (v.emb ∘ U) :=
  funext fun _ => map_mul _ _ _

lemma Integral.tmul {T : I → F} {U : J → F} (ht : Integral T) (hu : Integral U) :
    Integral (tmul T U) :=
  fun x => (ht x.1).mul (hu x.2)

lemma Integral.le_one {T : I → F} (ht : Integral T) (hc : ¬ (v.rate t).arch) (i) :
    (v.rate t).abv (v.emb (T i)) ≤ 1 := by
  cases v with
  | inl w => exact finEmb_norm_le_one w.2 ⟨_, ht i⟩
  | inr _ => exact (hc trivial).elim

variable [Finite I] [Finite J]

omit [Finite I] in
lemma mass_nonpos {K : Type} [Field K] {C : Tariff K} (hc : ¬ C.arch)
    {T : I → K} (ht : ∀ i, C.abv (T i) ≤ 1) : C.mass T ≤ 0 := by
  rw [Tariff.mass, ← C.charge_one]
  refine C.charge_mono (C.F_nonneg _) ?_
  rw [Tariff.F, Tariff.magnitude, ite_eq_right hc]
  exact Real.iSup_le ht zero_le_one

variable (hh : Perfect d (Tariff.cold F) h)
include hh

lemma Thermal.gap_nonpos (hp : Thermal d h t v p) (hc : ¬ (v.rate t).arch)
    (L : Layout X I) {T} (ht : T ≠ 0) (hi : Integral T) :
    gap h v p L T ≤ 0 := by
  rw [gap, sub_nonpos, ← WithBot.coe_le_coe, hh.coe_real _ ht,
    hp.perfect.coe_real _ (v.emb_ne ht)]
  exact (hp.dom L T).trans (add_le_of_nonpos_right (mass_nonpos hc (hi.le_one hc)))

lemma Thermal.gap_tmul (hp : Thermal d h t v p) (L : Layout X I) (M : Layout X J)
    {T U} (ht : T ≠ 0) (hu : U ≠ 0) :
    gap h v p (L.prod M) (tmul T U) = gap h v p L T + gap h v p M U := by
  rw [gap, gap, gap, Spot.emb_tmul, hh.real_tmul _ _ ht hu,
    hp.perfect.real_tmul _ _ (v.emb_ne ht) (v.emb_ne hu)]
  ring

end Places

/-- Common means consequence of PF criterion. -/
structure Market (d : X → X → ℝ) (h : Book X F) (Q : Spec F X) (t : ℕ+) where
  Ω : Type
  mean : Mean Ω
  price (v : Spot F) : Ω → Book X v.K
  thermal (v i) : Thermal d h t v (price v i)
  extra (v i) : Q t v (price v i)
  test {s : Finset (Spot F)} (hs : Enough s) {I : Type} [Finite I]
      (L : Layout X I) {T : I → F} (ht : T ≠ 0) (hi : Integral T) :
    0 ≤ ∑ v ∈ s, mean.avg (fun i => gap h v (price v i) L T)

def infinities (F : NF) : Finset (Spot F) :=
  Finset.univ.image Sum.inr

lemma enough_infinities (F) : Enough (infinities F) :=
  fun σ => Finset.mem_image_of_mem _ (Finset.mem_univ σ)

lemma Integral.one (F : NF) (I : Type) : Integral (1 : I → F) :=
  fun _ => isIntegral_one

lemma real_unit {K : Type} [Field K] {C : Tariff K} {p : Book X K}
    (hp : General d C p) (L : Layout X Unit) :
    p.real L 1 = 0 := by
  rw [Book.real, show (1 : Unit → K) = Pi.single () 1 by ext ⟨⟩; simp,
    hp.val_single, Tariff.scalar_one]
  rfl

lemma Thermal.sum_gap_anti (hh : Perfect d (Tariff.cold F) h)
    {q : (v : Spot F) → Book X v.K} (hq : ∀ v, Thermal d h t v (q v))
    {I : Type} [Finite I] (L : Layout X I) {T} (ht : T ≠ 0) (hi : Integral T)
    {s u : Finset (Spot F)} (hs : Enough s) (hsu : s ⊆ u) :
    ∑ v ∈ u, gap h v (q v) L T ≤ ∑ v ∈ s, gap h v (q v) L T := by
  rw [← sub_nonpos, ← Finset.sum_sdiff_eq_sub hsu]
  exact Finset.sum_nonpos fun v hv => (hq v).gap_nonpos hh
    (Spot.not_arch_of_notMem hs (Finset.mem_sdiff.mp hv).2 t) L ht hi

lemma bounded_gap {Ω : Type*} {q : Ω → Book X v.K}
    (o : X) (hq : ∀ i, Thermal d h t v (q i))
    {I : Type} [Finite I] (L : Layout X I) (T) :
    Mean.Bounded (fun i => gap h v (q i) L T) :=
  (General.bounded (fun i => (hq i).perfect.toGeneral) o ..).sub (.const _)

lemma Criterion.market (hc : Criterion d h Q)
    (hh : Perfect d (Tariff.cold F) h) (o : X) (t : ℕ+) :
    Nonempty (Market d h Q t) := by
  let Pool (v : Spot F) := {p : Book X v.K // Thermal d h t v p ∧ Q t v p}
  have inst (v) : Small.{0} (Pool v) := General.small fun _ hp => hp.1.perfect.toGeneral
  let Ω := ∀ v, Shrink.{0} (Pool v)
  let ev (i : Ω) (v : Spot F) : Book X v.K := ((equivShrink (Pool v)).symm (i v)).val
  have th (i v) : Thermal d h t v (ev i v) :=
    ((equivShrink (Pool v)).symm (i v)).property.1
  let Test (f : Ω → ℝ) : Prop :=
    ∃ s : Finset (Spot F), Enough s ∧
      ∃ (I : Type) (_inst : Finite I) (L : Layout X I) (T : I → F),
        T ≠ 0 ∧ Integral T ∧ ∀ i, ∑ v ∈ s, gap h v (ev i v) L T ≤ f i
  have h0 : Test 0 := by
    refine ⟨_, enough_infinities F, Unit, inferInstance, Layout.atom o Unit,
      1, one_ne_zero, Integral.one _ _, fun i => ?_⟩
    refine Finset.sum_nonpos fun v _ => ?_
    rw [gap, show v.emb ∘ (1 : Unit → F) = 1 by funext; simp,
      real_unit (th i v).perfect.toGeneral, real_unit hh.toGeneral, sub_self]
  have ha (f g) (hf : Test f) (hg : Test g) : Test (f+g) := by
    obtain ⟨s,hs,I,_,L,T,ht,it,hf⟩ := hf
    obtain ⟨r,hr,J,_,M,U,hu,iu,hg⟩ := hg
    refine ⟨s ∪ r, fun σ => Finset.mem_union_left _ (hs σ), I × J, inferInstance,
      L.prod M, tmul T U, ExtendedRiemannHypothesis.tmul_ne_zero ht hu, it.tmul iu, fun i => ?_⟩
    simp_rw [fun v => (th i v).gap_tmul hh L M ht hu, Finset.sum_add_distrib]
    exact add_le_add
      ((Thermal.sum_gap_anti hh (th i) L ht it hs Finset.subset_union_left).trans (hf i))
      ((Thermal.sum_gap_anti hh (th i) M hu iu hr Finset.subset_union_right).trans (hg i))
  have hb (f) (hf : Test f) (b : ℝ) (hfb : ∀ i, f i ≤ b) : 0 ≤ b := by
    obtain ⟨s,hs,I,_,L,T,ht,it,hf⟩ := hf
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨q,hq,hb⟩ := hc t s hs L T ht it ε he
    let i : Ω := fun v => equivShrink _ ⟨q v,hq v⟩
    rw [← sub_le_iff_le_add, zero_sub]
    apply le_trans _ ((hf i).trans (hfb i))
    simpa only [ev, i, Equiv.symm_apply_apply] using hb
  obtain ⟨m,hm⟩ := Mean.exists_by_tests Test h0 ha hb
  refine ⟨⟨Ω, m, fun v i => ev i v, fun v i => th i v,
    fun v i => ((equivShrink (Pool v)).symm (i v)).property.2, ?_⟩⟩
  intro s hs I _ L T ht it
  rw [← Mean.sum]
  exact hm _ ⟨s,hs,I,_,L,T,ht,it,fun _ => le_rfl⟩
    (.sum fun v _ => bounded_gap o (fun i => th i v) L T)

end OAI.NumberTheory.BSD.C02.Rot.Inside
