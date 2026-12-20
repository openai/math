module
public import OAI.NumberTheory.BSD.C02.Rot.Inside.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.HeckeWeil.T.Core.Direct
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic
import OAI.NumberTheory.HeckeWeil.T.Cloud.Support

/-!
## Starting case

From HW arithmetic thermal laws at places to our PF criterion on
embeddings. We assume a law for *any* choice of one embedding at
each place. To verify PF on a tensor we can maximize thermal quotes
at each embedding, then at each place test the worst choice.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Inside

open HeckeWeil.T Transcendence.Arith Transcendence.Tensor MeasureTheory
open scoped Classical RankCircuits

variable {F : NF}

namespace Spot

open NumberField

def place : Spot F → Place F
  | .inl ⟨p,σ⟩ => .fin (PPlace.ofHom p.val σ).val
  | .inr σ => .inf (InfinitePlace.mk σ)

abbrev Fiber (w : Place F) := {v : Spot F // v.place = w}

lemma card_fiber (w : Place F) : Nat.card (Fiber w) = w.deg := by
  cases w with
  | inf w =>
    let A := {σ : F →+* ℂ // InfinitePlace.mk σ = w}
    have h : Nat.card A = w.mult := by
      rw [Nat.card_eq_fintype_card]
      unfold A
      rw [Fintype.card_subtype]
      exact w.card_filter_mk_eq
    let f (σ : A) : Fiber (.inf w) := ⟨.inr σ.val, congrArg _ σ.property⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm.trans h
    · exact fun x y h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    · rintro ⟨(⟨p,σ⟩|σ),hσ⟩
      · cases hσ
      · exact ⟨⟨σ,Place.inf.inj hσ⟩,rfl⟩
  | fin w =>
    let u : PPlace F w.resPrime.val := ⟨w,rfl⟩
    let A := {σ : RankCircuits.FinEmb F w.resPrime // PPlace.ofHom w.resPrime.val σ = u}

    have h : Nat.card A = w.deg := u.card_fiber _
    let f (σ : A) : Fiber (.fin w) :=
      ⟨.inl ⟨_,σ.val⟩, congrArg (fun x : PPlace F w.resPrime.val => Place.fin x.val) σ.property⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm.trans h
    · intro x y e
      have := Sum.inl.inj (congrArg Subtype.val e)
      exact Subtype.ext (by simpa using this)
    · rintro ⟨(⟨p,σ⟩|σ),hσ⟩
      · have hp := (PPlace.ofHom p.val σ).property
        rw [Place.fin.inj hσ] at hp
        have e : w.resPrime = p := Subtype.ext hp
        subst p
        exact ⟨⟨σ,Subtype.ext (Place.fin.inj hσ)⟩,rfl⟩
      · cases hσ

lemma arch (v : Spot F) (t) : (v.rate t).arch ↔ v.place.IsInf := by
  rcases v with ⟨p,σ⟩|σ
  · exact iff_of_false not_false (Place.not_isInf_fin _)
  · exact iff_of_true trivial rfl

lemma dense (hd : ∀ w : InfinitePlace F, DenseRange w.embedding) (σ : F →+* ℂ) :
    DenseRange σ := by
  let w := InfinitePlace.mk σ
  have e : InfinitePlace.mk w.embedding = InfinitePlace.mk σ := w.mk_embedding
  rcases InfinitePlace.mk_eq_iff.mp e with g|g
  · rw [← g]; exact hd _
  · rw [← g]
    exact Complex.conjLIE.surjective.denseRange.comp (hd w) Complex.conjLIE.continuous

lemma fiber_pos (w : Place F) : Nonempty (Fiber w) ∧ Finite (Fiber w) :=
  Nat.card_pos_iff.mp ((card_fiber w).symm ▸ w.deg_pos)

end Spot

namespace Flat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {K : Type} [Field K] {C : Tariff K} (p : Price E C)

lemma perfect : Perfect dist C p.book where
  val_eq_bot := p.val_eq_bot
  val_tmul := p.val_tmul
  val_smul := p.val_smul
  val_mv := p.rules.val_mv
  move := p.move
  split hs := by
    rw [(p.split hs).rate p.rules]
    exact p.split hs

lemma pair [DecidableEq E] (x y) : p.book.rate {x,y} = dist x y + C.c := by
  rw [(p.split (Finset.insert_nonempty x {y})).rate p.rules, Width.pair]

end

variable (H : ExactPrice E F)

lemma global_good : Global dist H.book where
  perfect := perfect H.toPrice
  hom := H.hom
  pair x y := by rw [pair, Tariff.cold_c, add_zero]

lemma temp (t : ℕ+) : 0 < (t : ℝ)⁻¹ := by positivity

/-- Input law for any coefficients dense at infinity. -/
structure Input : Prop where
  dense (w : NumberField.InfinitePlace F) : DenseRange w.embedding
  thermal (k : ∀ w : Place F, Coeff w) (t : ℕ+) :
    (∀ w, w.IsInf → DenseRange (k w).emb) → Nonempty (HeckeWeil.T.Thermal H k (temp t))

variable (t : ℕ+) {I : Type} [Finite I]

def Allowed (v : Spot F) (p : Book E v.K) :=
  Thermal dist H.book t v p ∧ Pairs dist (fun _ _ => True) t v p

lemma allowed (v : Spot F) (C : Tariff v.K) (p : Price E C)
    (upper : ∀ {X : Type} [Finite X] (L : Layout E X) T,
      p.val L (v.emb ∘ T) ≤ H.val L T + C.charge (C.F (v.emb ∘ T)))
    (e : C = v.rate t) :
    Allowed H t v p.book := by
  subst C
  refine ⟨⟨perfect p, ?_⟩, fun x y _ => pair p x y⟩
  intro X _ L T
  rw [Tariff.mass]
  exact upper L T

private lemma eq_tariff {K : Type} [Field K] {C D : Tariff K}
    (ha : C.abv = D.abv) (hr : C.arch ↔ D.arch) (hl : C.lam = D.lam) : C = D := by
  cases C; cases D
  simpa using And.intro ha (And.intro (propext hr) hl)

variable {H} (h : Input H)
variable (L : Layout E I) (T : I → F)
include h

lemma coeff {w : Place F} (v : Spot F) (e : v.place = w) :
    ∃ k : Coeff w, (w.IsInf → DenseRange k.emb) ∧
      ∀ p : Price E (k.tariff (temp t)), Compatible H k (temp t) p →
        ∃ q, Allowed H t v q ∧ q.real L (v.emb ∘ T) = p.real L (k.emb ∘ T) := by
  subst w
  rcases v with ⟨r,σ⟩|σ
  · refine ⟨⟨RankCircuits.Cp r, σ, fun x => (PPlace.abv_ofHom r.val σ x).symm,
      fun _ => inferInstance⟩, fun hw => (Place.not_isInf_fin _ hw).elim, fun p hp =>
      ⟨p.book, allowed H t (.inl ⟨r,σ⟩) _ p hp.upper ?_, rfl⟩⟩
    exact eq_tariff rfl (Spot.arch (F := F) (.inl ⟨r,σ⟩) t).symm rfl
  · refine ⟨⟨ℂ, σ, fun _ => rfl, fun g => (g rfl).elim⟩, fun _ => Spot.dense h.dense σ, fun p hp =>
      ⟨p.book, allowed H t (.inr σ) _ p hp.upper ?_, rfl⟩⟩
    exact eq_tariff rfl (Spot.arch (F := F) (.inr σ) t).symm rfl

lemma selector (ht : T ≠ 0) (f : Place F → Spot F) (hf : ∀ w, (f w).place = w) :
    ∃ q : (w : Place F) → Book E (f w).K, (∀ w, Allowed H t (f w) (q w)) ∧
      ∃ s : ℝ, 0 ≤ s ∧ ∃ g, HasSum g s ∧
        ∀ w, g w ≤ w.weight * gap H.book (f w) (q w) L T := by
  choose k kd kq using fun w => coeff t h L T (f w) (hf w)
  obtain ⟨b⟩ := h.thermal k t kd
  choose p pn pe using fun w => exists_notMem_null_integral_le
    (b.integrable w L ((k w).emb ∘ T))
    (N := (b.μ w).supportᶜ) (HeckeWeil.T.support_ae _)
  choose q qa qe using fun w => kq w (p w)
    (b.compatible w _ (not_not.mp (pn w)))
  obtain ⟨s,sp,sg⟩ := b.arithmetic L ht
  refine ⟨q,qa,s,sp,_,sg,fun w => ?_⟩
  rw [gap, qe]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pe w) _) w.weight_pos.le

open Filter Topology

lemma best (ht : T ≠ 0) (v : Spot F) :
    ∃ p, Allowed H t v p ∧ ∀ q, Allowed H t v q →
      gap H.book v q L T ≤ gap H.book v p L T := by
  let S := {p | Allowed H t v p}
  have ne : S.Nonempty := by
    let f (w : Place F) := if v.place = w then v else (Spot.fiber_pos w).1.some.val
    have hf (w) : (f w).place = w := by
      unfold f
      split
      · assumption
      · exact (Spot.fiber_pos w).1.some.property
    obtain ⟨p,hp,-⟩ := selector t h L T ht f hf
    change ∃ p, Allowed H t v p
    rw [← show f v.place = v from ite_eq_left rfl]
    exact ⟨_,hp v.place⟩
  have sub : S ⊆ {p | Perfect dist (v.rate t) p} := fun _ hp => hp.1.perfect
  have closed : IsClosed S := by
    rw [isClosed_iff_forall_filter]
    intro p l nl hl hlim
    have ev : ∀ᶠ q in l, Allowed H t v q := le_principal_iff.mp hl
    have lim : Tendsto id l (𝓝 p) := tendsto_id'.mpr hlim
    exact ⟨Thermal.of_limit tendsto_const_nhds lim (ev.mono fun _ h => h.1),
      Pairs.of_limit lim (ev.mono fun _ h => h.1.perfect) (ev.mono fun _ h => h.2)⟩
  have cont : ContinuousOn (fun p => gap H.book v p L T) S := by
    intro p hp
    have : (𝓝[S] p).NeBot := nhdsWithin_neBot_of_mem hp
    exact tendsto_gap tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (Eventually.of_forall fun _ => (global_good H).perfect)
      (mem_of_superset self_mem_nhdsWithin sub) L T

  obtain ⟨p,hp,b⟩ := ((Perfect.compact 0).of_isClosed_subset closed sub).exists_isMaxOn ne cont
  exact ⟨p,hp,fun _ h => b h⟩

omit h in
lemma worst (u : Spot F → ℝ) (s : Finset (Spot F))
    (tail : ∀ v ∉ s, u v ≤ 0) (w : Place F) :
    ∃ v : Spot F, v.place = w ∧ w.deg * u v ≤ ∑ v' ∈ s with Spot.place v' = w, u v' := by
  obtain ⟨ne,fin⟩ := Spot.fiber_pos w
  let := Fintype.ofFinite (Spot.Fiber w)
  let S := Finset.univ.map (Function.Embedding.subtype (fun v : Spot F => v.place = w))
  have mem (v) : v ∈ S ↔ v.place = w := by simp [S]
  have card : S.card = w.deg := by
    unfold S
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, Spot.card_fiber]
  obtain ⟨v,hv,m⟩ := Finset.exists_min_image S u
    (Finset.card_pos.mp (card.symm ▸ w.deg_pos))
  refine ⟨v,(mem _).mp hv,?_⟩
  rw [← card, ← nsmul_eq_mul, ← Finset.sum_const]
  apply (Finset.sum_le_sum m).trans
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun v hv => (mem _).mpr (Finset.mem_filter.mp hv).2
  · exact fun v hv hn => neg_nonneg.mpr
      (tail v fun hs => hn (Finset.mem_filter.mpr ⟨hs,(mem _).mp hv⟩))

theorem possible : Possible F (X := E) dist (fun _ _ => True) := by
  refine ⟨H.book, global_good H, ?_⟩
  intro t s hs I _ L T ht hi ε he
  choose p hp pm using best t h L T ht
  let u (v) := gap H.book v (p v) L T
  refine ⟨p,hp,(neg_nonpos.mpr he.le).trans ?_⟩
  change 0 ≤ ∑ v ∈ s, u v
  have tail (v) (hv : v ∉ s) : u v ≤ 0 :=
    (hp v).1.gap_nonpos (global_good H).perfect (Spot.not_arch_of_notMem hs hv t) L ht hi
  choose f hf hm using worst u s tail
  obtain ⟨q,hq,z,hz,g,sum,gapbound⟩ := selector t h L T ht f hf
  have pos : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast F.deg_pos
  have bound (w : Place F) :
      g w ≤ (∑ v ∈ s with Spot.place v = w, u v) / (Module.finrank ℚ F : ℝ) := by
    apply (gapbound w).trans
    apply (mul_le_mul_of_nonneg_left (pm _ _ (hq w)) w.weight_pos.le).trans
    rw [Place.weight, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm w) pos.le
  rw [← zero_mul (Module.finrank ℚ F : ℝ), ← le_div_iff₀ pos]
  refine hz.trans (le_of_tendsto sum ?_)
  filter_upwards [eventually_ge_atTop (s.image Spot.place)] with S hS
  apply (Finset.sum_le_sum (fun w _ => bound w)).trans
  rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to
    (fun _ hv => hS (Finset.mem_image_of_mem _ hv))]

end Flat
end OAI.NumberTheory.BSD.C02.Rot.Inside
