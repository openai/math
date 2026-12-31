module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef

/-!
# Elementary path operations

Tools not requiring regularity. Working in `ST`, so "path" means a curve
with specified real parameter interval rather than the mathlib bundled path.

* `propagate` and `propagate_rel`: convenient interval induction.
* Locality, reparametrization and gluing; e.g. `Causal.join` and `Causal.ite`.
* Passing between causal curves and the causal relation; similar tools
  for timelike arc chains and chronology.
* Closed-set crossings: `LeIn.entry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable {S : ST} {D E : Set S} {x y : ℝ → S} {v : ℝ → X 4} {p q r : S}
variable {I I' : Set ℝ} {a b c : ℝ}

/-- Interval induction allowing different step sizes at each point. Across every
point the predicate can be pushed from nearby left points to the point, and
from the point to nearby right points. -/
lemma propagate {P : ℝ → Prop} (hab : a ≤ b) (ha : P a)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t,
      (s ≤ t → P s → P t) ∧ (t ≤ s → P t → P s)) :
    P b := by
  let A := {x ∈ Icc a b | P x}
  have ne : A.Nonempty := ⟨a, left_mem_Icc.mpr hab, ha⟩
  have bd : BddAbove A := ⟨b, fun _ hx => hx.1.2⟩
  have sub : A ⊆ Icc a b := fun _ hx => hx.1
  let c := sSup A
  have hc : c ∈ closure A := csSup_mem_closure ne bd
  have : (𝓝[A] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have ci : c ∈ Icc a b := closure_minimal sub isClosed_Icc hc
  have pc : P c := by
    obtain ⟨s, ⟨step, _⟩, hs⟩ :=
      (((h c ci).filter_mono (nhdsWithin_mono c sub)).and self_mem_nhdsWithin).exists
    exact step (le_csSup bd hs) hs.2
  obtain e | lt := ci.2.eq_or_lt
  · exact e ▸ pc
  have m : 𝓝[>] c ≤ 𝓝[Icc a b] c := nhdsWithin_le_of_mem
    (mem_of_superset (Icc_mem_nhdsGT lt) (Icc_subset_Icc_left ci.1))
  obtain ⟨s, ⟨⟨_, step⟩, hs⟩, gt⟩ :=
    ((((h c ci).and self_mem_nhdsWithin).filter_mono m).and self_mem_nhdsWithin).exists
  have hs' : c < s := gt
  exact (hs'.not_ge (le_csSup bd ⟨hs, step hs'.le pc⟩)).elim

lemma propagate_rel (R : ℝ → ℝ → Prop) (hab : a ≤ b)
    (tr : ∀ s t, a ≤ s → s ≤ t → t ≤ b → R a s → R s t → R a t)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t,
      (s ≤ t → R s t) ∧ (t ≤ s → R t s)) :
    R a b := by
  have ha := left_mem_Icc.mpr hab
  refine propagate hab ((mem_of_mem_nhdsWithin ha (h _ ha)).1 le_rfl) ?_
  intro t ht
  filter_upwards [h t ht, self_mem_nhdsWithin] with s st hs
  exact ⟨fun hst rs => tr s t hs.1 hst ht.2 rs (st.1 hst),
    fun hts rt => tr t s ht.1 hts hs.2 rt (st.2 hts)⟩

namespace Causal

lemma const (hp : p ∈ S.pts) : S.Causal (fun _ => p) I where
  maps _ _ := hp
  cont := continuousOn_const
  test _ _ _ _ := ⟨_, univ_mem, fun _ _ _ _ _ => le_rfl⟩

lemma mono (h : S.Causal x I) (hi : I' ⊆ I) : S.Causal x I' where
  maps := h.maps.mono_left hi
  cont := h.cont.mono hi
  test t ht f hf := by
    obtain ⟨u, hu, hm⟩ := h.test t (hi ht) f hf
    exact ⟨u, nhdsWithin_mono _ hi hu, hm⟩

lemma congr (h : S.Causal x I) (e : EqOn y x I) : S.Causal y I where
  maps t ht := (e ht).symm ▸ h.maps ht
  cont := h.cont.congr e
  test t ht f hf := by
    rw [e ht] at hf
    obtain ⟨u, hu, hm⟩ := h.test t ht f hf
    refine ⟨I ∩ u, inter_mem self_mem_nhdsWithin hu, ?_⟩
    intro a ha b hb hab
    simp only [Function.comp_apply, e ha.1, e hb.1]
    exact hm ha.2 hb.2 hab

lemma of_local (h : ∀ t ∈ I, ∃ u ∈ 𝓝[I] t, S.Causal x u) : S.Causal x I where
  maps t ht := by
    obtain ⟨u, hu, hx⟩ := h t ht
    exact hx.maps (mem_of_mem_nhdsWithin ht hu)
  cont t ht := by
    obtain ⟨u, hu, hx⟩ := h t ht
    exact (hx.cont t (mem_of_mem_nhdsWithin ht hu)).mono_of_mem_nhdsWithin hu
  test t ht f hf := by
    obtain ⟨u, hu, hx⟩ := h t ht
    obtain ⟨w, hw, hm⟩ := hx.test t (mem_of_mem_nhdsWithin ht hu) f hf
    exact ⟨w, nhdsWithin_le_of_mem hu hw, hm⟩

lemma comp (h : S.Causal x I) {g : ℝ → ℝ} (hg : ContinuousOn g I')
    (hm : MapsTo g I' I) (hmono : MonotoneOn g I') :
    S.Causal (x ∘ g) I' where
  maps := h.maps.comp hm
  cont := h.cont.comp hg hm
  test t ht f hf := by
    obtain ⟨u, hu, hx⟩ := h.test _ (hm ht) f hf
    refine ⟨I' ∩ g ⁻¹' u, inter_mem self_mem_nhdsWithin
      ((hg t ht).tendsto_nhdsWithin hm hu), ?_⟩
    exact fun _ ha _ hb hab => hx ha.2 hb.2 (hmono ha.1 hb.1 hab)

lemma join (hx : S.Causal x (I ∩ Iic c)) (hy : S.Causal x (I ∩ Ici c)) :
    S.Causal x I := by
  have un : I ∩ Iic c ∪ I ∩ Ici c = I := by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  have l t (ht : t < c) : I ∩ Iic c ∈ 𝓝[I] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))
  have r t (ht : c < t) : I ∩ Ici c ∈ 𝓝[I] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht))
  constructor
  · exact un ▸ hx.maps.union hy.maps
  · intro t ht
    rcases lt_trichotomy t c with h | rfl | h
    · exact (hx.cont t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin (l t h)
    · exact un ▸ (hx.cont t ⟨ht, le_refl t⟩).union (hy.cont t ⟨ht, le_refl t⟩)
    · exact (hy.cont t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin (r t h)
  · intro t ht f hf
    rcases lt_trichotomy t c with h | e | h
    · obtain ⟨u, hu, hm⟩ := hx.test t ⟨ht, h.le⟩ f hf
      exact ⟨u, nhdsWithin_le_of_mem (l t h) hu, hm⟩
    · subst t
      have cl : c ∈ I ∩ Iic c := ⟨ht, le_refl c⟩
      have cr : c ∈ I ∩ Ici c := ⟨ht, le_refl c⟩
      obtain ⟨u, hu, hm⟩ := hx.test c cl f hf
      obtain ⟨w, hw, hn⟩ := hy.test c cr f hf
      have cu := mem_of_mem_nhdsWithin cl hu
      have cw := mem_of_mem_nhdsWithin cr hw
      refine ⟨u ∩ (I ∩ Iic c) ∪ w ∩ (I ∩ Ici c), ?_, ?_⟩
      · have nh : 𝓝[I] c = 𝓝[I ∩ Iic c] c ⊔ 𝓝[I ∩ Ici c] c := by
          rw [← nhdsWithin_union, un]
        rw [nh, mem_sup]
        exact ⟨mem_of_superset (inter_mem hu self_mem_nhdsWithin) subset_union_left,
          mem_of_superset (inter_mem hw self_mem_nhdsWithin) subset_union_right⟩
      · rintro a (ha | ha) b (hb | hb) hab
        · exact hm ha.1 hb.1 hab
        · exact (hm ha.1 cu ha.2.2).trans (hn cw hb.1 hb.2.2)
        · exact le_of_eq (congrArg _ (hab.antisymm (le_trans hb.2.2 ha.2.2)))
        · exact hn ha.1 hb.1 hab
    · obtain ⟨u, hu, hm⟩ := hy.test t ⟨ht, h.le⟩ f hf
      exact ⟨u, nhdsWithin_le_of_mem (r t h) hu, hm⟩

lemma ite (hx : S.Causal x (I ∩ Iic c)) (hy : S.Causal y (I ∩ Ici c))
    (he : x c = y c) :
    S.Causal (fun t => if t ≤ c then x t else y t) I :=
  join (hx.congr fun _ ht => ite_eq_left ht.2)
    (hy.congr fun t ht => by
      by_cases h : t ≤ c
      · exact (ite_eq_left h).trans (by rw [h.antisymm ht.2, he])
      · exact ite_eq_right h)

lemma monotone_tempo (hx : S.Causal x I) (hi : I.OrdConnected)
    {f : S → ℝ} (hf : ∀ t ∈ I, S.TempoAt f (x t)) :
    MonotoneOn (f ∘ x) I := by
  intro a ha b hb hab
  have sub := hi.out ha hb
  refine propagate_rel (fun s t => f (x s) ≤ f (x t)) hab
    (fun _ _ _ _ _ h g => h.trans g) ?_
  intro t ht
  obtain ⟨u, hu, hm⟩ := hx.test _ (sub ht) f (hf _ (sub ht))
  have tm := mem_of_mem_nhdsWithin (sub ht) hu
  filter_upwards [nhdsWithin_mono t sub hu] with s hs
  exact ⟨hm hs tm, hm tm hs⟩

end Causal

open AffineMap in
lemma lineMap_maps (hab : a ≤ b) :
    MapsTo (lineMap a b) (Icc (0 : ℝ) 1) (Icc a b) := by
  intro t ht
  exact ⟨(lineMap_apply_zero a b).symm.trans_le ((lineMap_mono hab) ht.1),
    ((lineMap_mono hab) ht.2).trans_eq (lineMap_apply_one a b)⟩

open AffineMap in
lemma Causal.leIn (hx : S.Causal x I) (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hm : MapsTo x (Icc a b) D) :
    S.LeIn D (x a) (x b) :=
  ⟨_, hx.comp lineMap_continuous.continuousOn ((lineMap_maps hab).mono_right hi)
      ((lineMap_mono hab).monotoneOn _),
    hm.comp (lineMap_maps hab),
    congrArg x (lineMap_apply_zero a b),
    congrArg x (lineMap_apply_one a b)⟩

lemma Causal.le (hx : S.Causal x I) (hab : a ≤ b) (hi : Icc a b ⊆ I) :
    S.Le (x a) (x b) :=
  hx.leIn hab hi (hx.maps.mono_left hi)

lemma Causal.le_icc (hx : S.Causal x (Icc a b)) (hab : a ≤ b) : S.Le (x a) (x b) :=
  hx.le hab Subset.rfl

namespace LeIn

lemma path (h : S.LeIn D p q) (hab : a < b) :
    ∃ x, S.Causal x (Icc a b) ∧ MapsTo x (Icc a b) D ∧ x a = p ∧ x b = q := by
  obtain ⟨x, hx, hm, rfl, rfl⟩ := h
  let g t := (t - a) / (b - a)
  have hp := sub_pos.mpr hab
  have ha : g a = 0 := by simp only [g, sub_self, zero_div]
  have hb : g b = 1 := div_self hp.ne'
  have cont : Continuous g := (continuous_id.sub continuous_const).div_const _
  have mono : Monotone g := fun _ _ h =>
    div_le_div_of_nonneg_right (sub_le_sub_right h a) hp.le
  have maps : MapsTo g (Icc a b) (Icc 0 1) := fun _ ht =>
    ⟨ha.symm.trans_le (mono ht.1), (mono ht.2).trans_eq hb⟩
  exact ⟨_, hx.comp cont.continuousOn maps (mono.monotoneOn _), hm.comp maps,
    congrArg x ha, congrArg x hb⟩

lemma refl (hp : p ∈ S.pts) (hd : p ∈ D) : S.LeIn D p p :=
  ⟨_, Causal.const hp, fun _ _ => hd, rfl, rfl⟩

lemma trans (h : S.LeIn D p q) (g : S.LeIn D q r) : S.LeIn D p r := by
  obtain ⟨u, hu, hu'⟩ := exists_between (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨x, hx, xm, x0, xu⟩ := h.path hu
  obtain ⟨y, hy, ym, yu, y1⟩ := g.path hu'
  have lx := hx.mono (show Icc 0 1 ∩ Iic u ⊆ _ from fun _ ht => ⟨ht.1.1, ht.2⟩)
  have ly := hy.mono (show Icc 0 1 ∩ Ici u ⊆ _ from fun _ ht => ⟨ht.2, ht.1.2⟩)
  refine ⟨_, lx.ite ly (xu.trans yu.symm), ?_, (ite_eq_left hu.le).trans x0,
    (ite_eq_right hu'.not_ge).trans y1⟩
  intro t ht
  dsimp only
  split
  next h => exact xm ⟨ht.1, h⟩
  next h => exact ym ⟨le_of_not_ge h, ht.2⟩

lemma mono (h : S.LeIn D p q) (hi : D ⊆ E) : S.LeIn E p q := by
  obtain ⟨_, hx, hm, rfl, rfl⟩ := h
  exact ⟨_, hx, hm.mono_right hi, rfl, rfl⟩

lemma le (h : S.LeIn D p q) : S.Le p q := by
  obtain ⟨_, hx, _, rfl, rfl⟩ := h
  exact hx.le_icc zero_le_one

lemma left_mem (h : S.LeIn D p q) : p ∈ D := by
  obtain ⟨_, _, hm, rfl, _⟩ := h
  exact hm (left_mem_Icc.mpr zero_le_one)

lemma right_mem (h : S.LeIn D p q) : q ∈ D := by
  obtain ⟨_, _, hm, _, rfl⟩ := h
  exact hm (right_mem_Icc.mpr zero_le_one)

lemma left (h : S.LeIn D p q) : p ∈ S.pts := h.le.left_mem
lemma right (h : S.LeIn D p q) : q ∈ S.pts := h.le.right_mem

lemma tempo (h : S.LeIn D p q) {f : S → ℝ} (hf : ∀ x ∈ D, S.TempoAt f x) : f p ≤ f q := by
  obtain ⟨_, hx, hm, rfl, rfl⟩ := h
  exact hx.monotone_tempo ordConnected_Icc (fun _ ht => hf _ (hm ht))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

end LeIn

lemma Le.refl (hp : p ∈ S.pts) : S.Le p p := LeIn.refl hp hp

lemma Arc.maps (hx : S.Arc x v I) : MapsTo x I S.pts :=
  fun t ht => (hx.tangent t ht).mem.self_of_nhdsWithin ht

lemma Arc.continuous (hx : S.Arc x v I) : ContinuousOn x I :=
  fun t ht => (hx.tangent t ht).cont

lemma Arc.mono (hx : S.Arc x v I) (hi : I' ⊆ I) : S.Arc x v I' where
  tangent t ht := by
    have h := hx.tangent t (hi ht)
    exact ⟨h.mem.filter_mono (nhdsWithin_mono t hi), h.cont.mono hi,
      fun _ hc htc => (h.deriv hc htc).mono hi⟩
  cont c hc := (hx.cont c hc).mono (inter_subset_inter_left _ hi)
  time t ht := hx.time t (hi ht)

lemma ArcIn.ltIn (h : S.ArcIn D p q) : S.LtIn D p q :=
  Relation.TransGen.single h

namespace LtIn

lemma trans (h : S.LtIn D p q) (g : S.LtIn D q r) : S.LtIn D p r :=
  Relation.TransGen.trans h g

lemma mono (h : S.LtIn D p q) (hi : D ⊆ E) : S.LtIn E p q := by
  refine Relation.TransGen.mono ?_ _ _ h
  rintro _ _ ⟨_, _, hx, hm, rfl, rfl⟩
  exact ⟨_, _, hx, hm.mono_right hi, rfl, rfl⟩

lemma lt (h : S.LtIn D p q) : S.Lt p q := by
  refine Relation.TransGen.mono ?_ _ _ h
  rintro _ _ ⟨_, _, hx, _, rfl, rfl⟩
  exact ⟨_, _, hx, hx.maps, rfl, rfl⟩

lemma last_arc (h : S.LtIn D p q) : ∃ r, (r = p ∨ S.LtIn D p r) ∧ S.ArcIn D r q := by
  cases h with
  | single g => exact ⟨_, Or.inl rfl, g⟩
  | tail h g => exact ⟨_, Or.inr h, g⟩

lemma first_arc (h : S.LtIn D p q) : ∃ r, S.ArcIn D p r ∧ (r = q ∨ S.LtIn D r q) := by
  induction h using Relation.TransGen.head_induction_on with
  | single g => exact ⟨_, g, Or.inl rfl⟩
  | head g h _ => exact ⟨_, g, Or.inr h⟩

lemma left_mem (h : S.LtIn D p q) : p ∈ D := by
  obtain ⟨_, ⟨_, _, _, hm, rfl, _⟩, _⟩ := h.first_arc
  exact hm (left_mem_Icc.mpr zero_le_one)

lemma right_mem (h : S.LtIn D p q) : q ∈ D := by
  obtain ⟨_, _, _, _, _, hm, _, rfl⟩ := h.last_arc
  exact hm (right_mem_Icc.mpr zero_le_one)

lemma left (h : S.LtIn D p q) : p ∈ S.pts := h.lt.left_mem
lemma right (h : S.LtIn D p q) : q ∈ S.pts := h.lt.right_mem

end LtIn

lemma J_subset : S.J D ⊆ S.pts := by
  rintro _ ⟨_, _, h⟩
  exact h.right

lemma Chron_subset : S.Chron D ⊆ S.pts := by
  rintro _ ⟨_, _, h⟩
  exact h.right

lemma subset_J (hd : D ⊆ S.pts) : D ⊆ S.J D :=
  fun _ hp => ⟨_, hp, Le.refl (hd hp)⟩

lemma Le.mem_J (hpq : S.Le p q) (hp : p ∈ S.J D) : q ∈ S.J D := by
  obtain ⟨_, hr, h⟩ := hp
  exact ⟨_, hr, h.trans hpq⟩

lemma mem_J_singleton : q ∈ S.J {p} ↔ S.Le p q := by
  simp only [J, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]

lemma mem_Chron_singleton : q ∈ S.Chron {p} ↔ S.Lt p q := by
  simp only [Chron, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]

lemma Acausal.eq (h : S.Acausal D) (hp : p ∈ D) (hq : q ∈ D) (hpq : S.Le p q) : p = q :=
  h hp hq hpq (Le.refl hpq.right)

lemma Acausal.mono (h : S.Acausal D) (hi : E ⊆ D) : S.Acausal E :=
  fun _ _ _ hp hr => h (hi hp) (hi hr)

lemma Strong.antisymm (h : S.Strong) (hpq : S.Le p q) (hqp : S.Le q p) : p = q := by
  by_contra ne
  obtain ⟨_, hv, step⟩ := h p hpq.left _ (mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds ne))
  have hp := mem_of_mem_nhdsWithin hpq.left hv
  exact step hp hp hpq hqp rfl

section crossing

variable {α P : Type*} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
  [OrderTopology α] [DenselyOrdered α] [TopologicalSpace P]
  {u w : α} {f : α → P} {s d : Set P}

/-- Last entry to a set. -/
lemma last_entry (hf : ContinuousOn f (Icc u w)) (hs : MapsTo f (Icc u w) s)
    (hw : f w ∈ d) (hne : ¬ MapsTo f (Icc u w) d) :
    ∃ t ∈ Icc u w, f t ∈ closure (s \ d) ∧ f t ∈ closure d ∧ MapsTo f (Ioc t w) d := by
  let A := {t ∈ Icc u w | f t ∉ d}
  have ne : A.Nonempty := by
    by_contra no
    exact hne fun t ht => by_contra fun hd => no ⟨t, ht, hd⟩
  have sub : A ⊆ Icc u w := fun _ ht => ht.1
  have bd : BddAbove A := ⟨w, fun _ ht => ht.1.2⟩
  let t := sSup A
  have ct : t ∈ closure A := csSup_mem_closure ne bd
  have it := closure_minimal sub isClosed_Icc ct
  have leg : MapsTo f (Ioc t w) d := by
    intro v hv
    by_contra no
    exact hv.1.not_ge (le_csSup bd ⟨⟨it.1.trans hv.1.le, hv.2⟩, no⟩)
  refine ⟨t, it, ?_, ?_, leg⟩
  · have map : MapsTo f A (s \ d) := fun _ hv => ⟨hs hv.1, hv.2⟩
    exact closure_mono map.image_subset (((hf t it).mono sub).mem_closure_image ct)
  · rcases it.2.eq_or_lt with e | lt
    · rw [e]
      exact subset_closure hw
    have st : Ioc t w ⊆ Icc u w := fun _ hv => ⟨it.1.trans hv.1.le, hv.2⟩
    apply closure_mono leg.image_subset
    apply ((hf t it).mono st).mem_closure_image
    rw [closure_Ioc lt.ne]
    exact left_mem_Icc.mpr it.2

/-- First exit from a set. -/
lemma first_exit (hf : ContinuousOn f (Icc u w)) (hs : MapsTo f (Icc u w) s)
    (hu : f u ∈ d) (hne : ¬ MapsTo f (Icc u w) d) :
    ∃ t ∈ Icc u w, f t ∈ closure (s \ d) ∧ f t ∈ closure d ∧ MapsTo f (Ico u t) d := by
  have h := last_entry (u := OrderDual.toDual w) (w := OrderDual.toDual u) (f := f)
    (s := s) (d := d)
  rw [Icc_toDual] at h
  obtain ⟨t, ht, h₁, h₂, leg⟩ := h hf hs hu hne
  exact ⟨OrderDual.ofDual t, ht, h₁, h₂, fun _ hv => leg ⟨hv.2, hv.1⟩⟩

end crossing

/-- Last entry to a closed set. -/
lemma LeIn.entry (h : S.LeIn D p q) (he : IsClosed E) (hq : q ∈ E) :
    S.LeIn (D ∩ E) p q ∨
      ∃ r ∈ closure (S.pts \ E), S.LeIn D p r ∧ S.LeIn (D ∩ E) r q := by
  obtain ⟨x, hx, hm, rfl, rfl⟩ := h
  by_cases g : MapsTo x (Icc 0 1) E
  · exact .inl ⟨x, hx, hm.inter g, rfl, rfl⟩
  obtain ⟨t, ht, ct, et, leg⟩ := last_entry hx.cont hx.maps hq g
  have sl : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have sr : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
  refine .inr ⟨_, ct, hx.leIn ht.1 sl (hm.mono_left sl),
    hx.leIn ht.2 sr ?_⟩
  intro u hu
  refine ⟨hm (sr hu), ?_⟩
  rcases hu.1.eq_or_lt with rfl | lt
  · exact he.closure_subset et
  · exact leg ⟨lt, hu.2⟩

lemma LeIn.shrink (h : S.LeIn D p q)
    (hi : ∀ ⦃r⦄, S.LeIn D p r → S.LeIn D r q → r ∈ E) :
    S.LeIn E p q := by
  obtain ⟨x, hx, hm, rfl, rfl⟩ := h
  refine ⟨x, hx, ?_, rfl, rfl⟩
  intro t ht
  have sl : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have sr : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
  exact hi (hx.leIn ht.1 sl (hm.mono_left sl)) (hx.leIn ht.2 sr (hm.mono_left sr))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
