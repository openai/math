module

public import OAI.NumberTheory.BSD.C02.Rot.Core.Rate
public import OAI.NumberTheory.HeckeWeil.T.Core.Compact
public import OAI.NumberTheory.HeckeWeil.T.Core.Words

/-! Variants of `OAI.NumberTheory.HeckeWeil.T.Core` lemmas generalized to arbitrary site types. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rot
open HeckeWeil.T

/-! ## Direct -/

section Direct

open Transcendence Tensor
open ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K X : Type} {d : E → E → ℝ} [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {s : Finset E} {w : ℝ} {V : View E X} {n : ℕ}
variable {I : Type} [Fintype I] {T : I → X → K}

namespace General

variable (h : General d C p)
include h

lemma groupWord_bill (hs : s.Nonempty) (hv : V.supp ⊆ s) (hd : DisjointFamily s V T)
    (a : Counts I n) :
    p.vval (V.pow n) (groupWord T a) =
      bill (p.rate s) (fun i => p.vval V (T i)) a := by
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero, bill]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    have hpow := (V.supp_pow n).trans hv
    choose e he hm using fun g => Cell.word_iso g f V T
    rw [groupWord, h.vval_disjoint (T := fun g : Cell a => word T g.val)
      ((hd.word_pow n).restrict Subtype.val_injective),
      h.tag_iso hpow (T := fun g => word T g.val) (U := fun _ => word T f.val) e he hm,
      h.tag_constant, h.ghz_eq hs, bill_eq _ _ f]
    exact congrArg (· + _) (h.vval_pi _ _)

lemma le_disjoint (hs : s.Nonempty) (hv : V.supp ⊆ s) (hd : DisjointFamily s V T) :
    soft (p.rate s) (fun i => p.vval V (T i)) ≤ p.vval V (∑ i, T i) := by
  refine le_of_counts I (p.rate s) fun n => ?_
  rw [bills, ← h.vval_pow, sum_word, h.vval_disjoint (hd.word_pow n),
    Nat.card_eq_fintype_card]
  refine ExtendedRiemannHypothesis.soft_le_add_log_card (h.rate_nonneg hs) fun a => ?_
  rw [← h.groupWord_bill hs hv hd, groupWord,
    h.vval_disjoint (T := fun g : Cell a => word T g.val)
      ((hd.word_pow n).restrict Subtype.val_injective)]
  exact h.tag_embed hs (V.pow n) (word T) (Subtype.val : Cell a → _) Subtype.val_injective

lemma le_of_groupWord (hw : 0 ≤ w) {u : ℝ} (hc : Crude p s u) (hv : V.supp ⊆ s)
    (hb : ∀ n (a : Counts I n), p.vval (V.pow n) (groupWord T a) ≤
      bill w (fun i => p.vval V (T i)) a) :
    p.vval V (∑ i, T i) ≤ soft w (fun i => p.vval V (T i)) := by
  refine le_of_counts I u fun n => ?_
  rw [bills, ← h.vval_pow, sum_groupWord]
  exact hc.vbound ((V.supp_pow n).trans hv) _ fun a =>
    (hb n a).trans (ExtendedRiemannHypothesis.le_soft hw _ a)

lemma split (hs : s.Nonempty) (hc : Crude p s w) :
    Split p s (p.rate s) := by
  constructor
  intro X I _ _ L hv T hd
  have e := le_antisymm
    (h.le_of_groupWord (T := T) (V := L.view) (h.rate_nonneg hs) hc hv
      (fun _ a => (h.groupWord_bill (V := L.view) hs hv hd a).le))
    (h.le_disjoint (V := L.view) hs hv hd)
  simpa only [h.vval_view] using e

lemma fold (hc : Crude p s w) : Fold p s w := by
  refine ⟨hc.nonneg, ?_⟩
  intro X I _ _ L hL T
  simp_rw [← h.vval_view]
  apply h.le_of_groupWord (V := L.view) hc.nonneg hc hL
  intro n a
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    rw [bill_eq _ _ f]
    refine hc.vbound ((L.view.supp_pow n).trans hL) (fun g : Cell a => word T g.val)
      (fun g => le_of_eq ?_)
    exact (h.vval_pi _ _).trans (Cell.sum_eq g f (fun i => p.vval L.view (T i)))

lemma endogenous_fold (hs : s.Nonempty) (hc : Crude p s w) :
    Fold p s (p.rate s + s.card * C.c) :=
  h.fold (h.split_crude (h.split hs hc) hs)

end General

end Direct

/-! ## Compact -/

section Compact

open Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {E K X : Type} [Finite X]

open scoped ExtendedRiemannHypothesis

variable {d : E → E → ℝ} [Field K] {C : Tariff K}

lemma General.of_limit {A : Type*} {f : A → Book E K} {l : Filter A} [NeBot l] {p}
    (h : Tendsto f l (𝓝 p)) (hf : ∀ᶠ a in l, General d C (f a)) : General d C p where
  val_eq_bot {X} _ {L T} := by
    constructor
    · intro e; ext x
      have ht := le_of_tendsto_of_tendsto tendsto_const_nhds (Book.tendsto_val h L T)
        (hf.mono fun a hr => hr.entry L T x)
      simpa [e] using ht
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (Book.tendsto_val h ..) tendsto_const_nhds
        (hf.mono fun a hr => hr.val_zero _)
  val_tmul L M T U := tendsto_nhds_unique_of_eventuallyEq
    (Book.tendsto_val h ..) ((Book.tendsto_val h ..).add (Book.tendsto_val h ..))
    (hf.mono fun a hr => hr.val_tmul L M T U)
  val_smul L b T := tendsto_nhds_unique_of_eventuallyEq
    (Book.tendsto_val h ..) (tendsto_const_nhds.add (Book.tendsto_val h ..))
    (hf.mono fun a hr => hr.val_smul L b T)
  val_mv ha T := le_of_tendsto_of_tendsto
    (Book.tendsto_val h ..) ((Book.tendsto_val h ..).add tendsto_const_nhds)
    (hf.mono fun a hr => hr.val_mv ha T)
  move L x y T := le_of_tendsto_of_tendsto
    (Book.tendsto_val h ..) ((Book.tendsto_val h ..).add tendsto_const_nhds)
    (hf.mono fun a hr => hr.move L x y T)

lemma General.isClosed : IsClosed {p : Book E K | General d C p} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hs h =>
    General.of_limit (tendsto_id'.mpr h) (le_principal_iff.mp hs)

lemma General.compact (o : E) : IsCompact {p : Book E K | General d C p} :=
  (Book.compact_upper fun x =>
    C.mass x.T + ↑(freightD d x.L.view (fun _ => o) id)).of_isClosed_subset
      General.isClosed fun _ hp x => General.upper hp o x.L x.T

end Compact

/-! ## Mapping and limits -/

open Transcendence.Tensor
open ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {E F K : Type} [Field K] {d : E → E → ℝ} {d' : F → F → ℝ}
  {C : Tariff K} {p : Book E K} {s : Finset E}

lemma General.rate_map [DecidableEq E] (hp : General d C p) (f : F → E) (s : Finset F) :
    (p.map f).rate s = p.rate (s.image f) := by
  simp only [Book.rate, Book.ghz, ← hp.vval_map, ghzView, View.map_copies]

lemma General.rate_map_pair [DecidableEq E] [DecidableEq F] (hp : General d C p)
    (f : F → E) (x y : F) :
    (p.map f).rate {x, y} = p.rate {f x, f y} := by
  simp [hp.rate_map]

lemma Perfect.map (hp : Perfect d C p) {f : F → E}
    (hf : ∀ x y, d (f x) (f y) ≤ d' x y) :
    Perfect d' C (p.map f) where
  toGeneral := hp.toGeneral.map hf
  split {s} hs := by
    rw [hp.toGeneral.rate_map]
    refine ⟨?_⟩
    intro X I _ _ L hl T hd
    unfold Book.map
    apply (hp.split (hs.image f)).direct
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hl
    · intro a ha i j x y hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hd b hb i j x y (hr b rfl)

lemma Perfect.fold (hp : Perfect d C p) (hs : s.Nonempty) :
    Fold p s (p.rate s + s.card * C.c) :=
  hp.toGeneral.fold (hp.crude hs)

variable {A : Type*} {l : Filter A} [l.NeBot] {q : A → Book E K}

lemma tendsto_book_real (h : Tendsto q l (𝓝 p)) (hq : ∀ᶠ a in l, General d C (q a))
    {X : Type} [Finite X] (L : Layout E X) (T) :
    Tendsto (fun a => (q a).real L T) l (𝓝 (p.real L T)) := by
  have hp := General.of_limit h hq
  by_cases ht : T = 0
  · subst T
    rw [hp.real_zero]
    exact tendsto_const_nhds.congr' (hq.mono fun a ha => (ha.real_zero L).symm)
  apply WithBot.isEmbedding_coe.tendsto_nhds_iff.mpr
  rw [hp.coe_real _ ht]
  exact (Book.tendsto_val h L T).congr' (hq.mono fun a ha => (ha.coe_real L ht).symm)

lemma tendsto_rate (h : Tendsto q l (𝓝 p)) (hq : ∀ᶠ a in l, General d C (q a))
    (s : Finset E) :
    Tendsto (fun a => (q a).rate s) l (𝓝 (p.rate s)) :=
  (tendsto_book_real h hq _ _).div_const _

lemma Perfect.of_limit (h : Tendsto q l (𝓝 p)) (hq : ∀ᶠ a in l, Perfect d C (q a)) :
    Perfect d C p := by
  have hp := General.of_limit h (hq.mono fun _ ha => ha.toGeneral)
  refine ⟨hp, fun {s} hs => ?_⟩
  obtain ⟨o, ho⟩ := hs
  have hs : s.Nonempty := ⟨o, ho⟩
  let w := C.c + ∑ i ∈ s, d o i
  let u := w + s.card * C.c
  have hb : ∀ᶠ a in l, Fold (q a) s u :=
    hq.mono fun a ha => (ha.fold hs).mono (add_le_add (ha.toGeneral.rate_le o hs) le_rfl)
  have hu : 0 ≤ u := hb.exists.choose_spec.nonneg
  apply hp.split hs (w := u)
  refine Fold.crude ⟨hu, ?_⟩
  intro X I _ _ L hl T
  apply le_of_tendsto_of_tendsto (Book.tendsto_val h ..)
    (((ExtendedRiemannHypothesis.continuous_soft hu).tendsto _).comp (tendsto_pi_nhds.mpr
      (fun i => Book.tendsto_val h L (T i))))
  exact hb.mono fun a ha => ha.bound hl T

lemma Perfect.isClosed : IsClosed {p | Perfect d C p} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hs h =>
    Perfect.of_limit (tendsto_id'.mpr h) (le_principal_iff.mp hs)

lemma Perfect.compact (o : E) : IsCompact {p | Perfect d C p} :=
  (General.compact o).of_isClosed_subset Perfect.isClosed fun _ h => Perfect.toGeneral h

lemma Perfect.subseq (o : E) (U : Ultrafilter A) (hq : ∀ᶠ a in U, Perfect d C (q a)) :
    ∃ p, Perfect d C p ∧ Tendsto q U (𝓝 p) :=
  (Perfect.compact o).ultrafilter_le_nhds (U.map q) (le_principal_iff.mpr hq)

/-- General book families have small range. -/
lemma General.small {P : Book E K → Prop} (h : ∀ p, P p → General d C p) :
    Small.{0} {p // P p} := by
  let f (p : {p // P p}) (n : ℕ) (L : Layout E (Fin n)) := p.val.val L
  apply small_of_injective (f := f)
  intro p q e
  apply Subtype.ext
  apply Book.ext
  intro X _ L T
  let := Fintype.ofFinite X
  let g := (Fintype.equivFin X).symm
  have m (p : {p // P p}) :
      f p _ (L.comap g) (T ∘ g) = p.val.val L T :=
    (h _ p.property).val_iso g (fun _ _ _ => .rfl) (fun _ => rfl)
  rw [← m p, ← m q, e]

/-! ## Nonarchimedean prices

Variant of `HeckeWeil.T.Score.Joint` price conversion. -/

lemma charge_eq_logBot {x} (hx : 0 ≤ x) :
    C.charge x = ExtendedRiemannHypothesis.logBot (x ^ C.lam) := by
  rcases hx.eq_or_lt with e | h
  · simp [← e, Real.zero_rpow C.pos.ne']
  · simp [Tariff.charge, ExtendedRiemannHypothesis.logBot, h.ne', (Real.rpow_pos_of_pos h C.lam).ne',
      Real.log_rpow h, ExtendedRiemannHypothesis.scaleBot_coe]

def Perfect.price (hp : Perfect d C p) (hc : ¬C.arch) (v : AbsoluteValue K ℝ)
    (hv : ∀ x, v x = C.abv x ^ C.lam) : ExtendedRiemannHypothesis.Price p.rate v where
  val := p.val
  ultra := by
    intro x y
    rw [hv, hv, hv]
    rcases le_max_iff.mp (C.ultra hc x y) with h | h
    · exact le_max_of_le_left (Real.rpow_le_rpow (C.abv.nonneg _) h C.pos.le)
    · exact le_max_of_le_right (Real.rpow_le_rpow (C.abv.nonneg _) h C.pos.le)
  val_eq_bot := hp.val_eq_bot
  val_tmul := hp.val_tmul
  val_smul L c T := by
    rw [hp.val_smul, hv, ← charge_eq_logBot (C.abv.nonneg _)]
    rfl
  width_nonneg _ hs := hp.rate_nonneg hs
  width_singleton a := le_antisymm ((hp.rate_singleton_le a).trans_eq (C.c_nonarch hc))
    (hp.rate_nonneg (by simp))
  direct hs hL hT := (hp.split hs).direct hL hT
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let A : Matrix Y X K := Matrix.of (fun y x => f (x, y))
    have ha : IsLocal L M A := IsLocal.transpose hf
    have he : U = mv A T := by
      ext; rw [h, mv_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    rw [he]
    refine hp.mono_mv ha (C.feeOp_ultra hc fun y x => ?_) T
    rw [Tariff.scalar, charge_eq_logBot (C.abv.nonneg _), ← hv, ← ExtendedRiemannHypothesis.logBot_one]
    exact (ExtendedRiemannHypothesis.logBot_le_logBot (v.nonneg _) zero_le_one).mpr (hi (x, y))

def Perfect.coldPrice (hp : Perfect d (Tariff.cold K) p) :
    ExtendedRiemannHypothesis.Price p.rate (ExtendedRiemannHypothesis.trivAV K) :=
  hp.price (by simp [Tariff.cold]) _ (by simp [Tariff.cold])

end OAI.NumberTheory.BSD.C02.Rot
