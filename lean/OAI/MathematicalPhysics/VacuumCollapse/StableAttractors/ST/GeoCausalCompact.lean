module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasMaps -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations

-- internal

/-!
# Compactness for the causal relation

First prove a characterization via **cuts**: intersect all closed
transitive relations on K which are locally forced by inequalities
between a finite family of temporal readings (see `Cuts.Forced`,
`Cuts.Admit`). On compact K equipped with a temporal function.

* `Cuts.checkpoint`, `Cuts.Cut.interpolate`: cut permits
  interpolation.
* `Cuts.peak`: localizing temporal tests. Hence strict increase
  of time (`Cuts.Cut.strict`) and path criterion `Cuts.causal`.
* `Cuts.Cut.leIn`: causal path from maximal chain.
* `Cuts.Admit.eventually_path`: converse in a stronger form.
* Results: `compact_leIn`, `limit_leIn`, `descent`,
  `limit_leIn_coord`, `strong_of_time`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

noncomputable section

open Set Filter Topology

-- begin internal

/-! ## Cuts -/

namespace Cuts

variable {S : ST} {K : Set S} {p q r : S} {R R' : Set (S × S)}

/-- A pair predicate forced by finite temporal tests locally at p. -/
def Forced (K : Set S) (p : S) (P : S → S → Prop) : Prop :=
  ∃ s : Finset (S → ℝ), (∀ f ∈ s, S.TempoAt f p) ∧
  ∃ D ∈ 𝓝[K] p, ∀ x ∈ D, ∀ y ∈ D, (∀ f ∈ s, f x ≤ f y) → P x y

structure Admit (K : Set S) (R : Set (S × S)) : Prop where
  sub : R ⊆ K ×ˢ K
  closed : IsClosed R
  trans : ∀ ⦃p q r⦄, (p, q) ∈ R → (q, r) ∈ R → (p, r) ∈ R
  force : ∀ p ∈ K, Forced K p fun x y => (x, y) ∈ R

def Cut (K : Set S) (p q : S) : Prop :=
  ∀ ⦃R⦄, Admit K R → (p, q) ∈ R

namespace Forced

variable {P Q : S → S → Prop}

lemma refl (h : Forced K p P) (hp : p ∈ K) : P p p := by
  obtain ⟨_, _, _, hd, hs⟩ := h
  have hp' := mem_of_mem_nhdsWithin hp hd
  exact hs _ hp' _ hp' fun _ _ => le_rfl

lemma of_mem {D : Set S} (hd : D ∈ 𝓝[K] p) (h : ∀ x ∈ D, ∀ y ∈ D, P x y) :
    Forced K p P :=
  ⟨∅, fun _ ha => (Finset.notMem_empty _ ha).elim, D, hd, fun _ hx _ hy _ => h _ hx _ hy⟩

lemma imp (h : Forced K p P) (g : ∀ x y, P x y → Q x y) : Forced K p Q := by
  obtain ⟨s, hs, D, hd, h⟩ := h
  exact ⟨s, hs, D, hd, fun _ hx _ hy e => g _ _ (h _ hx _ hy e)⟩

lemma and (h : Forced K p P) (g : Forced K p Q) :
    Forced K p fun x y => P x y ∧ Q x y := by
  classical
  obtain ⟨s, hs, D, hd, h⟩ := h
  obtain ⟨t, ht, A, ha, g⟩ := g
  refine ⟨s ∪ t, fun f hf => (Finset.mem_union.mp hf).elim (hs _) (ht _),
    D ∩ A, inter_mem hd ha, ?_⟩
  exact fun _ hx _ hy e =>
    ⟨h _ hx.1 _ hy.1 fun _ hf => e _ (Finset.mem_union_left _ hf),
     g _ hx.2 _ hy.2 fun _ hf => e _ (Finset.mem_union_right _ hf)⟩

lemma test {f : S → ℝ} (h : S.TempoAt f p) :
    Forced K p fun x y => f x ≤ f y :=
  ⟨{f}, by simpa only [Finset.mem_singleton, forall_eq] using h, univ, univ_mem,
    fun _ _ _ _ e => e _ (Finset.mem_singleton_self _)⟩

end Forced

lemma Admit.refl (h : Admit K R) (hp : p ∈ K) : (p, p) ∈ R :=
  (h.force _ hp).refl hp

lemma Admit.inter (h : Admit K R) (h' : Admit K R') : Admit K (R ∩ R') where
  sub := inter_subset_left.trans h.sub
  closed := h.closed.inter h'.closed
  trans _ _ _ a b := ⟨h.trans a.1 b.1, h'.trans a.2 b.2⟩
  force _ hx := (h.force _ hx).and (h'.force _ hx)

lemma full (hc : IsClosed K) : Admit K (K ×ˢ K) where
  sub := subset_rfl
  closed := hc.prod hc
  trans _ _ _ a b := ⟨a.1, b.2⟩
  force _ _ := Forced.of_mem self_mem_nhdsWithin fun _ hx _ hy => ⟨hx, hy⟩

lemma Cut.refl (hp : p ∈ K) : Cut K p p := fun _ h => h.refl hp

lemma Cut.trans (hpq : Cut K p q) (hqr : Cut K q r) : Cut K p r :=
  fun _ h => h.trans (hpq h) (hqr h)

lemma closed_cut : IsClosed {z : S × S | Cut K z.1 z.2} := by
  change IsClosed {z | ∀ R, Admit K R → z ∈ R}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun h => h.closed

lemma Cut.left (hpq : Cut K p q) (hc : IsCompact K) : p ∈ K := (hpq (full hc.isClosed)).1

lemma Cut.right (hpq : Cut K p q) (hc : IsCompact K) : q ∈ K := (hpq (full hc.isClosed)).2

lemma witness {A : Type*} [TopologicalSpace A] [T2Space A]
    (hc : IsCompact K) (D : Set (S × S) → Set A) (hm : Monotone D)
    (hd : ∀ R, Admit K R → IsCompact (D R))
    (hne : ∀ R, Admit K R → (D R).Nonempty) :
    ∃ x, ∀ R, Admit K R → x ∈ D R := by
  have : Nonempty {R // Admit K R} := ⟨⟨_, full hc.isClosed⟩⟩
  have dir : Directed (· ⊇ ·) (fun i : {R // Admit K R} => D i) :=
    fun i j => ⟨⟨_, i.2.inter j.2⟩, hm inter_subset_left, hm inter_subset_right⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ dir
    (fun i => hne _ i.2) (fun i => hd _ i.2) (fun i => (hd _ i.2).isClosed)
  exact ⟨x, fun _ h => mem_iInter.mp hx ⟨_, h⟩⟩

/-! ## Interpolation -/

private lemma compact_rel_comp {R T : Set (S × S)}
    (h : IsCompact R) (g : IsCompact T) : IsCompact (SetRel.comp R T : Set (S × S)) := by
  let E := (R ×ˢ T) ∩ {z | z.1.2 = z.2.1}
  have c : IsCompact E :=
    (h.prod g).inter_right (isClosed_eq continuous_fst.snd continuous_snd.fst)
  have e : (SetRel.comp R T : Set (S × S)) = (fun z => (z.1.1, z.2.2)) '' E := by
    ext ⟨p, q⟩
    constructor
    · rintro ⟨a, ha, hb⟩
      exact ⟨((p, a), (a, q)), ⟨⟨ha, hb⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨x, a⟩, ⟨b, y⟩⟩, ⟨⟨ha, hb⟩, hab⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain rfl : a = b := hab
      exact ⟨_, ha, hb⟩
  rw [e]
  exact c.image (continuous_fst.fst.prodMk continuous_snd.snd)

/-- Require a checkpoint in `A ∩ B` when going from outside B to outside A. -/
lemma checkpoint (hc : IsCompact K) (hpq : Cut K p q) {A B : Set S}
    (ha : IsClosed A) (hb : IsClosed B)
    (cov : ∀ x ∈ K, A ∈ 𝓝[K] x ∨ B ∈ 𝓝[K] x)
    (hp : p ∉ B) (hq : q ∉ A) (h : Admit K R) :
    ∃ m ∈ A ∩ B, (p, m) ∈ R ∧ (m, q) ∈ R := by
  let T := R ∩ Prod.snd ⁻¹' (A ∩ B)
  let W : Set (S × S) := SetRel.comp T R
  have cr : IsCompact R := (hc.prod hc).of_isClosed_subset h.closed h.sub
  have ct : IsCompact T := cr.inter_right ((ha.inter hb).preimage continuous_snd)
  have cw : IsClosed W := (compact_rel_comp ct cr).isClosed
  let R' := R ∩ (Prod.fst ⁻¹' B ∪ (Prod.snd ⁻¹' A ∪ W))
  have had : Admit K R' := by
    refine ⟨inter_subset_left.trans h.sub, h.closed.inter
      ((hb.preimage continuous_fst).union ((ha.preimage continuous_snd).union cw)), ?_, ?_⟩
    · rintro x y z ⟨xy, a⟩ ⟨yz, b⟩
      refine ⟨h.trans xy yz, ?_⟩
      rcases a with hx | hy | ⟨m, xm, my⟩
      · exact .inl hx
      · rcases b with hy' | hz | ⟨m, ⟨ym, hm⟩, mz⟩
        · exact .inr (.inr ⟨y, ⟨xy, hy, hy'⟩, yz⟩)
        · exact .inr (.inl hz)
        · exact .inr (.inr ⟨m, ⟨h.trans xy ym, hm⟩, mz⟩)
      · exact .inr (.inr ⟨m, xm, h.trans my yz⟩)
    · intro x hx
      apply (h.force _ hx).and
      rcases cov x hx with h | h
      · exact Forced.of_mem h fun _ _ _ hz => .inr (.inl hz)
      · exact Forced.of_mem h fun _ hy _ _ => .inl hy
  rcases (hpq had).2 with a | b | ⟨m, ⟨pm, hm⟩, mq⟩
  · exact (hp a).elim
  · exact (hq b).elim
  · exact ⟨_, hm, pm, mq⟩

variable {t : S → ℝ}

lemma Cut.interpolate (hpq : Cut K p q) (hc : IsCompact K) (ht : ContinuousOn t K)
    (hlt : t p < t q) :
    ∃ m, Cut K p m ∧ Cut K m q ∧ t p < t m ∧ t m < t q := by
  obtain ⟨a, hpa, haq⟩ := exists_between hlt
  obtain ⟨b, hab, hbq⟩ := exists_between haq
  let A := K ∩ t ⁻¹' Iic b
  let B := K ∩ t ⁻¹' Ici a
  have ca : IsClosed A := ht.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic
  have cb : IsClosed B := ht.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici
  have cov (x) (hx : x ∈ K) : A ∈ 𝓝[K] x ∨ B ∈ 𝓝[K] x := by
    rcases lt_or_ge (t x) b with h | h
    · exact .inl (inter_mem self_mem_nhdsWithin (ht x hx (Iic_mem_nhds h)))
    · exact .inr (inter_mem self_mem_nhdsWithin (ht x hx (Ici_mem_nhds (hab.trans_le h))))
  let D (R : Set (S × S)) := {m ∈ A ∩ B | (p, m) ∈ R ∧ (m, q) ∈ R}
  have hm : Monotone D := fun _ _ h _ e => ⟨e.1, h e.2.1, h e.2.2⟩
  have hd (R) (hR : Admit K R) : IsCompact (D R) :=
    hc.of_isClosed_subset ((ca.inter cb).inter
      ((hR.closed.preimage (continuous_const.prodMk continuous_id)).inter
        (hR.closed.preimage (continuous_id.prodMk continuous_const)))) fun _ e => e.1.1.1
  obtain ⟨m, e⟩ := witness hc D hm hd fun _ h =>
    checkpoint hc hpq ca cb cov (fun hp => hpa.not_ge hp.2) (fun hq => hbq.not_ge hq.2) h
  have emm := (e _ (full hc.isClosed)).1
  exact ⟨m, fun _ h => (e _ h).2.1, fun _ h => (e _ h).2.2,
    hpa.trans_le emm.2.2, lt_of_le_of_lt emm.1.2 hbq⟩

lemma shrink (hc : IsCompact K) (hp : p ∈ K) {U : Set S} (hu : U ∈ 𝓝[K] p) :
    ∃ W ∈ 𝓝[K] p, IsCompact W ∧ W ⊆ U := by
  have := isCompact_iff_compactSpace.mp hc
  rw [nhdsWithin_eq_map_subtype_coe hp] at hu ⊢
  obtain ⟨A, ⟨ha, ca⟩, sub⟩ := (compact_basis_nhds _).mem_iff.mp (mem_map.mp hu)
  exact ⟨_, image_mem_map ha, ca.image continuous_subtype_val, image_subset_iff.mpr sub⟩

/-! ## Localizing test functions -/

variable {f g : S → ℝ}

private structure TestAt (K : Set S) (f : S → ℝ) (p : S) : Prop where
  cont : ContinuousWithinAt f K p
  force : Forced K p fun x y => f x ≤ f y

private lemma TestAt.temporal (hf : S.TempoAt f p) (hs : S.Regular 1)
    (hk : K ⊆ S.pts) (hp : p ∈ K) : TestAt K f p :=
  ⟨(hf.reg.continuousWithinAt hs.good (hk hp)).mono hk, Forced.test hf⟩

private lemma TestAt.congr (hf : TestAt K f p) (hp : p ∈ K)
    (he : g =ᶠ[𝓝[K] p] f) : TestAt K g p := by
  have ho : Forced K p fun x y => g x = f x ∧ g y = f y :=
    Forced.of_mem he (fun _ hx _ hy => ⟨hx, hy⟩)
  refine ⟨hf.cont.congr_of_eventuallyEq_of_mem he hp, (ho.and hf.force).imp ?_⟩
  rintro x y ⟨⟨hx, hy⟩, h⟩
  exact hx.trans_le (h.trans_eq hy.symm)

private lemma TestAt.add_const (hf : TestAt K f p) (c : ℝ) :
    TestAt K (fun x => f x + c) p :=
  ⟨hf.cont.add continuousWithinAt_const, hf.force.imp fun _ _ h => add_le_add_left h c⟩

private lemma TestAt.max (hf : TestAt K f p) (hg : TestAt K g p) :
    TestAt K (fun x => max (f x) (g x)) p :=
  ⟨hf.cont.max hg.cont, (hf.force.and hg.force).imp fun _ _ h => max_le_max h.1 h.2⟩

private lemma TestAt.min (hf : TestAt K f p) (hg : TestAt K g p) :
    TestAt K (fun x => min (f x) (g x)) p :=
  ⟨hf.cont.min hg.cont, (hf.force.and hg.force).imp fun _ _ h => min_le_min h.1 h.2⟩

private lemma eval_test (hpq : Cut K p q) (hc : IsCompact K)
    (hf : ∀ x ∈ K, TestAt K f x) :
    f p ≤ f q := by
  have cf : ContinuousOn f K := fun x hx => (hf x hx).cont
  have h : Admit K {z : S × S | (z.1 ∈ K ∧ z.2 ∈ K) ∧ f z.1 ≤ f z.2} := by
    refine ⟨fun _ h => h.1, ?_, fun _ _ _ h h' =>
      ⟨⟨h.1.1, h'.1.2⟩, h.2.trans h'.2⟩, fun x hx => ?_⟩
    · exact (cf.prodMap cf).preimage_isClosed_of_isClosed (hc.prod hc).isClosed
        (isClosed_le continuous_fst continuous_snd)
    · exact Forced.and (Forced.of_mem self_mem_nhdsWithin fun _ ha _ hb => ⟨ha, hb⟩)
        (hf _ hx).force
  exact (hpq h).2

/-- A temporal function touching t strictly from below. -/
private lemma lower (hs : S.Regular 1) (ht : S.TempoAt t p) (hp : p ∈ S.pts) :
    ∃ f, f p = t p ∧ S.TempoAt f p ∧ ∀ᶠ q in 𝓝[S.pts] p, q ≠ p → f q < t q := by
  obtain ⟨c, hc, hp'⟩ := hs.good.one.exists_chart hp
  let g := fun z : X 4 => ∑ i, (z i - c.coord p i)^2
  have hr : S.FuncAt 1 (g ∘ c.coord) p :=
    (hc.funcAt_coord hp').post (ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow _)
  obtain ⟨d, htemp, hd⟩ :=
    (((ht.perturb hs hp hr).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  refine ⟨_, ?_, htemp, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, g, sub_self, sq, zero_mul,
      Finset.sum_const_zero, smul_zero, add_zero]
  · filter_upwards [hc.dom_mem hp'] with q hq
    intro hne
    have : c.coord q ≠ c.coord p := fun he =>
      hne ((hc.left hq).symm.trans ((congrArg c.pt he).trans (hc.left hp')))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp this
    have hpos : 0 < g (c.coord q) :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hd hpos)

/-- Localize any local temporal f to a global (on K) test, peaking above t.
The max-min splice is trivial near the edge because a shifted strict lower
support stays below t there. -/
private lemma peak (hs : S.Regular 1) (hk : K ⊆ S.pts) (hc : IsCompact K)
    (ht : ∀ p ∈ K, S.TempoAt t p) (hp : p ∈ K) (hf : S.TempoAt f p)
    {U : Set S} (hu : U ∈ 𝓝[K] p) :
    ∃ g, (∀ x ∈ K, TestAt K g x) ∧ t p < g p ∧ (∀ x ∉ U, g x = t x) ∧
      ∃ c, ∀ᶠ x in 𝓝[K] p, g x = f x + c := by
  classical
  obtain ⟨b, hb, hb', lo⟩ := lower hs (ht _ hp) (hk hp)
  have test (x) (hx : x ∈ K) := TestAt.temporal (ht x hx) hs hk hx
  let V := {x ∈ K | x ∈ U ∧ TestAt K b x ∧ TestAt K f x ∧ (x ≠ p → b x < t x)}
  have hv : V ∈ 𝓝[K] p := by
    have m := nhdsWithin_mono p hk
    filter_upwards [hu, self_mem_nhdsWithin, m lo,
      m (hb'.eventually hs (hk hp)), m (hf.eventually hs (hk hp))] with x hx hx' h h₁ h₂
    exact ⟨hx', hx, TestAt.temporal h₁ hs hk hx', TestAt.temporal h₂ hs hk hx', h⟩
  -- Margin t-b on outer edge W \ O gives d; then splice on W.
  obtain ⟨W, hw, cw, sub⟩ := shrink hc hp hv
  obtain ⟨O, ho, hp', how⟩ := mem_nhdsWithin.mp hw
  have hbd : ContinuousOn (fun x => t x - b x) (W \ O) := fun x hx =>
    let h := sub hx.1
    ((test x h.1).cont.sub h.2.2.1.cont).mono fun _ hy => (sub hy.1).1
  obtain ⟨δ, hδ, margin⟩ := (cw.diff ho).exists_forall_le' hbd (a := 0) fun x hx =>
    sub_pos.mpr ((sub hx.1).2.2.2.2 (ne_of_mem_of_not_mem hp' hx.2).symm)
  obtain ⟨d, hd, hd'⟩ := exists_between hδ
  obtain ⟨r, hr, hr'⟩ := exists_between (by rw [hb]; exact lt_add_of_pos_right _ hd : t p < b p + d)
  let c := r - f p
  let g (x : S) := if x ∈ W then max (t x) (min (b x + d) (f x + c)) else t x
  have tg (x) (hx : x ∈ K) : TestAt K g x := by
    by_cases xw : x ∈ W
    · obtain ⟨_, _, bx, fx, _⟩ := sub xw
      by_cases xo : x ∈ O
      · apply ((test x hx).max ((bx.add_const d).min (fx.add_const c))).congr hx
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds xo), self_mem_nhdsWithin]
          with y yo yk
        exact ite_eq_left (how ⟨yo, yk⟩)
      · apply (test x hx).congr hx
        have hlt : b x + d < t x := lt_sub_iff_add_lt'.mp (hd'.trans_le (margin x ⟨xw, xo⟩))
        filter_upwards [Tendsto.eventually_lt (bx.add_const d).cont (test x hx).cont hlt]
          with y hy
        dsimp only [g]
        split
        · exact max_eq_left ((min_le_left ..).trans hy.le)
        · rfl
    · apply (test x hx).congr hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (cw.isClosed.isOpen_compl.mem_nhds xw)]
        with y hy
      exact ite_eq_right hy
  have he : f p + c = r := add_sub_cancel _ _
  have near : ∀ᶠ x in 𝓝[K] p, g x = f x + c := by
    obtain ⟨_, _, bp, fp, _⟩ := mem_of_mem_nhdsWithin hp hv
    filter_upwards [hw,
      Tendsto.eventually_lt (test p hp).cont (fp.add_const c).cont (hr.trans_eq he.symm),
      Tendsto.eventually_lt (fp.add_const c).cont (bp.add_const d).cont (he.trans_lt hr')]
        with x hx h₁ h₂
    dsimp only [g]
    rw [ite_eq_left hx, min_eq_right h₂.le, max_eq_right h₁.le]
  refine ⟨g, tg, ?_, fun x h => ite_eq_right (fun hx => h (sub hx).2.1), c, near⟩
  rw [mem_of_mem_nhdsWithin hp near, he]
  exact hr

lemma Cut.strict (hpq : Cut K p q) (hs : S.Regular 1) (hk : K ⊆ S.pts)
    (hc : IsCompact K) (ht : ∀ p ∈ K, S.TempoAt t p) (hne : p ≠ q) :
    t p < t q := by
  have hp := hpq.left hc
  have hu : {q}ᶜ ∈ 𝓝[K] p := mem_nhdsWithin_of_mem_nhds
    (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨g, tg, hlt, he, _⟩ := peak hs hk hc ht hp (ht p hp) hu
  rw [← he q (fun h => h rfl)]
  exact hlt.trans_le (eval_test hpq hc tg)

/-- Path criterion: continuous K-valued and nondecreasing for the cut. -/
lemma causal (hs : S.Regular 1) (hk : K ⊆ S.pts) (hc : IsCompact K)
    (ht : ∀ p ∈ K, S.TempoAt t p) {I : Set ℝ} {x : ℝ → S}
    (hm : MapsTo x I K) (hx : ContinuousOn x I)
    (cut : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → Cut K (x a) (x b)) :
    S.Causal x I := by
  refine ⟨hm.mono_right hk, hx, fun u hu f hf => ?_⟩
  obtain ⟨g, tg, _, _, c, near⟩ := peak hs hk hc ht (hm hu) hf univ_mem
  refine ⟨_, inter_mem self_mem_nhdsWithin ((hx u hu).tendsto_nhdsWithin hm near), ?_⟩
  rintro a ⟨ha, ea⟩ b ⟨hb, eb⟩ hab
  exact le_of_add_le_add_right
    (ea.symm.trans_le ((eval_test (cut _ ha _ hb hab) hc tg).trans_eq eb))

/-! ## Chain extraction -/

private lemma chain (hpq : Cut K p q) (hc : IsCompact K) :
    ∃ C, p ∈ C ∧ q ∈ C ∧ C ⊆ K ∧ IsCompact C ∧
      ∀ x, x ∈ C ↔ ∀ y ∈ C, Cut K x y ∨ Cut K y x := by
  have h : IsChain (Cut K) {p, q} := by
    apply IsChain.insert
    · exact IsChain.singleton
    · rintro _ rfl _; exact .inl hpq
  obtain ⟨C, max, sub⟩ := h.exists_maxChain
  have hp := sub (mem_insert p _)
  have hK : C ⊆ K := by
    intro x hx
    rcases eq_or_ne x p with rfl | hne
    · exact hpq.left hc
    rcases max.1 hx hp hne with e | e
    · exact e.left hc
    · exact e.right hc
  have key x : x ∈ C ↔ ∀ y ∈ C, Cut K x y ∨ Cut K y x := by
    constructor
    · intro hx y hy
      rcases eq_or_ne x y with rfl | hne
      · exact .inl (Cut.refl (hK hx))
      · exact max.1 hx hy hne
    · intro h
      rw [max.2 (max.1.insert (fun _ hy _ => h _ hy)) (subset_insert x C)]
      exact mem_insert _ _
  refine ⟨C, hp, sub (.inr rfl), hK, hc.of_isClosed_subset ?_ hK, key⟩
  rw [show C = {x | ∀ y ∈ C, Cut K x y ∨ Cut K y x} from Set.ext key]
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    (closed_cut.preimage (continuous_id.prodMk continuous_const)).union
      (closed_cut.preimage (continuous_const.prodMk continuous_id))

lemma Cut.leIn (hpq : Cut K p q) (hs : S.Regular 1) (hk : K ⊆ S.pts)
    (hc : IsCompact K) (ht : ∀ p ∈ K, S.TempoAt t p) :
    S.LeIn K p q := by
  classical
  obtain ⟨C, hp, hq, hK, cC, max⟩ := chain hpq hc
  have ctK : ContinuousOn t K := fun x hx => (TestAt.temporal (ht x hx) hs hk hx).cont
  have ct : ContinuousOn t C := ctK.mono hK
  have mono {x y} (hx : x ∈ C) (hy : y ∈ C) (hle : t x ≤ t y) : Cut K x y := by
    rcases (max _).mp hx _ hy with h | h
    · exact h
    rcases eq_or_ne y x with rfl | hne
    · exact h
    · exact ((h.strict hs hk hc ht hne).not_ge hle).elim
  have inj : InjOn t C := by
    intro x hx y hy e
    by_contra hne
    exact ((mono hx hy e.le).strict hs hk hc ht hne).ne e
  let I := Icc (t p) (t q)
  -- A gap around s would admit insertion of another point.
  have full : ∀ s ∈ I, ∃ x : C, t x = s := by
    intro s hs'
    have cI := cC.image_of_continuousOn ct
    obtain ⟨_, ⟨⟨x, hx, rfl⟩, hx'⟩, xMax⟩ :=
      (cI.inter_right isClosed_Iic).exists_isGreatest
        ⟨_, ⟨_, hp, rfl⟩, hs'.1⟩
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, hy'⟩, yMin⟩ :=
      (cI.inter_right isClosed_Ici).exists_isLeast ⟨_, ⟨_, hq, rfl⟩, hs'.2⟩
    rcases (mem_Iic.mp hx').eq_or_lt with e | h
    · exact ⟨⟨x, hx⟩, e⟩
    have hlt := h.trans_le (mem_Ici.mp hy')
    obtain ⟨m, xm, my, mh, mh'⟩ := (mono hx hy hlt.le).interpolate hc ctK hlt
    have mc : m ∈ C := by
      refine (max m).mpr fun z hz => ?_
      rcases le_total (t z) s with e | e
      · exact .inr ((mono hz hx (xMax ⟨⟨_, hz, rfl⟩, e⟩)).trans xm)
      · exact .inl (my.trans (mono hy hz (yMin ⟨⟨_, hz, rfl⟩, e⟩)))
    rcases le_total (t m) s with e | e
    · exact (mh.not_ge (xMax ⟨⟨_, mc, rfl⟩, e⟩)).elim
    · exact (mh'.not_ge (yMin ⟨⟨_, mc, rfl⟩, e⟩)).elim
  -- Invert time on I to obtain a causal path.
  have : Nonempty C := ⟨⟨_, hp⟩⟩
  choose! x hx using full
  have cx : ContinuousOn x I := by
    have := isCompact_iff_compactSpace.mp cC
    have emb := ct.domRestrict.isClosedEmbedding (fun a b e => Subtype.ext (inj a.2 b.2 e))
    exact emb.isInducing.continuousOn_iff.mpr
      (continuousOn_id.congr (fun _ hu => hx _ hu))
  have path : S.Causal (Subtype.val ∘ x) I := by
    refine causal hs hk hc ht (fun a _ => hK (x a).2)
      (continuous_subtype_val.comp_continuousOn cx) ?_
    exact fun a ha b hb e => mono (x a).2 (x b).2 ((hx _ ha).trans_le (e.trans_eq (hx _ hb).symm))
  have le : t p ≤ t q :=
    eval_test hpq hc fun _ hx => TestAt.temporal (ht _ hx) hs hk hx
  have e : S.LeIn K (x (t p)) (x (t q)) :=
    path.leIn le subset_rfl (fun u _ => hK (x u).2)
  rw [inj (x _).2 hp (hx _ ⟨le_rfl, le⟩), inj (x _).2 hq (hx _ ⟨le, le_rfl⟩)] at e
  exact e

/-! ## From paths to cut -/

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ → S}

lemma Admit.eventually_path (hr : Admit K R) (hc : IsCompact K)
    (hx : ∀ᶠ i in l, MapsTo (x i) (Icc 0 1) K ∧ ContinuousOn (x i) (Icc 0 1))
    (test : ∀ p ∈ K, ∀ f, S.TempoAt f p → ∃ D ∈ 𝓝[K] p, ∀ᶠ i in l,
      ∀ a ∈ Icc (0 : ℝ) 1, x i a ∈ D →
        ∃ u ∈ 𝓝[Icc 0 1] a, MonotoneOn (f ∘ x i) u) :
    ∀ᶠ i in l, (x i 0, x i 1) ∈ R := by
  let I := Icc (0 : ℝ) 1
  let step i a := ∀ᶠ b in 𝓝[I] a,
    (b ≤ a → (x i b, x i a) ∈ R) ∧ (a ≤ b → (x i a, x i b) ∈ R)
  suffices h : ∀ᶠ i in l, ∀ a ∈ I, x i a ∈ K → step i a by
    filter_upwards [hx, h] with i hi hs
    exact propagate_rel (fun a b => (x i a, x i b) ∈ R) zero_le_one
      (fun _ _ _ _ _ h => hr.trans h) fun a ha => hs a ha (hi.1 ha)
  -- Local case suffices by compactness induction; combine finitely
  -- many test hypotheses to force short steps.
  refine hc.induction_on (p := fun D => ∀ᶠ i in l, ∀ a ∈ I, x i a ∈ D → step i a) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ h => h.elim
  · exact fun _ _ sub h => h.mono fun _ hi _ ha he => hi _ ha (sub he)
  · exact fun _ _ h g => (h.and g).mono fun _ hi _ ha he =>
      Or.elim he (hi.1 _ ha) (hi.2 _ ha)
  intro p hp
  obtain ⟨s, fs, D, hd, force⟩ := hr.force p hp
  choose! U hu e using fun f h => test p hp f (fs f h)
  have hf := (eventually_all_finset s).mpr hu
  refine ⟨_, hf.and (eventually_eventually_nhdsWithin.mpr hd), ?_⟩
  filter_upwards [hx, (eventually_all_finset s).mpr e] with i hi he
  rintro a ha ⟨haU, had⟩
  have ha' := mem_of_mem_nhdsWithin (hi.1 ha) had
  have mf : ∀ᶠ b in 𝓝[I] a, ∀ f ∈ s,
      (b ≤ a → f (x i b) ≤ f (x i a)) ∧ (a ≤ b → f (x i a) ≤ f (x i b)) := by
    refine (eventually_all_finset s).mpr fun f hf => ?_
    obtain ⟨u, hu, m⟩ := he f hf a ha (haU f hf)
    have au := mem_of_mem_nhdsWithin ha hu
    exact mem_of_superset hu fun b hb => ⟨m hb au, m au hb⟩
  filter_upwards [mf, (hi.2 a ha).tendsto_nhdsWithin hi.1 had] with b mh hb
  exact ⟨fun h => force _ hb _ ha' (fun f hf => (mh f hf).1 h),
    fun h => force _ ha' _ hb (fun f hf => (mh f hf).2 h)⟩

lemma cut_of_leIn (hpq : S.LeIn K p q) (hs : S.Regular 1)
    (hk : K ⊆ S.pts) (hc : IsCompact K) :
    Cut K p q := by
  obtain ⟨x, hx, hm, rfl, rfl⟩ := hpq
  intro R h
  suffices e : ∀ᶠ _ in pure (), (x 0, x 1) ∈ R from eventually_pure.mp e
  exact h.eventually_path (x := fun _ => x) hc (Eventually.of_forall fun _ => ⟨hm, hx.cont⟩)
    fun z hz f hf =>
      ⟨_, (hf.eventually hs (hk hz)).filter_mono (nhdsWithin_mono _ hk),
       Eventually.of_forall fun _ a ha he => hx.test a ha _ he⟩

end Cuts

open Cuts

-- end internal

public section

variable {S : ST} {K : Set S} {t : S → ℝ} {p q : S}

/-! ## Temporal compactness -/

lemma compact_leIn (hs : S.Regular 1) (hk : K ⊆ S.pts) (hc : IsCompact K)
    (ht : ∀ p ∈ K, S.TempoAt t p) :
    IsCompact {z : S × S | S.LeIn K z.1 z.2} := /-impl-/ by
  have e (x y) : S.LeIn K x y ↔ Cut K x y :=
    ⟨fun h => cut_of_leIn h hs hk hc, fun h => h.leIn hs hk hc ht⟩
  simp only [e]
  exact (hc.prod hc).of_isClosed_subset closed_cut fun _ h => h (full hc.isClosed)

/-- Limits of paths respecting temporal tests (each test eventually respected
in some patch). -/
lemma limit_leIn (hs : S.Regular 1) (hk : K ⊆ S.pts) (hc : IsCompact K)
    (ht : ∀ p ∈ K, S.TempoAt t p)
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ → S}
    (hx : ∀ᶠ i in l, MapsTo (x i) (Icc 0 1) K ∧ ContinuousOn (x i) (Icc 0 1))
    (test : ∀ p ∈ K, ∀ f, S.TempoAt f p → ∃ D ∈ 𝓝[K] p, ∀ᶠ i in l,
      ∀ a ∈ Icc (0 : ℝ) 1, x i a ∈ D →
        ∃ u ∈ 𝓝[Icc 0 1] a, MonotoneOn (f ∘ x i) u)
    (hp : Tendsto (fun i => x i 0) l (𝓝 p))
    (hq : Tendsto (fun i => x i 1) l (𝓝 q)) :
    S.LeIn K p q := /-impl-/
  Cut.leIn (fun _ hr => hr.closed.mem_of_tendsto (hp.prodMk_nhds hq)
    (hr.eventually_path hc hx test)) hs hk hc ht

/-- Descent principle for wave propagation: local backwards progress (in the
sense of finite temporal tests) away from a closed exit F implies existence
of a causal predecessor in F. -/
lemma descent (hs : S.Regular 1) {B F : Set S}
    (hB : B ⊆ S.pts) (cB : IsCompact B) (ht : ∀ p ∈ B, S.TempoAt t p)
    (cF : IsClosed (B ∩ F))
    (step : ∀ p ∈ B \ F, ∀ s : Finset (S → ℝ), (∀ f ∈ s, S.TempoAt f p) →
      ∃ᶠ q in 𝓝[B] p, ∀ f ∈ s, f q < f p)
    {p : S} (hp : p ∈ B) :
    ∃ q ∈ F, S.LeIn B q p := /-impl-/ by
  classical
  have ct : ContinuousOn t B := fun x hx =>
    ((ht _ hx).reg.continuousWithinAt hs.good (hB hx)).mono hB
  -- Find an F-predecessor for each admissible R separately, by
  -- minimizing t on the R-past of p. Then use directedness.
  obtain ⟨q, hq⟩ := witness cB (fun R => {q ∈ B ∩ F | (q, p) ∈ R})
    (fun _ _ sub _ h => ⟨h.1, sub h.2⟩)
    (fun _ hr => cB.of_isClosed_subset
      (cF.inter (hr.closed.preimage (continuous_id.prodMk continuous_const)))
      fun _ h => h.1.1)
    (by
      intro R hr
      have c : IsCompact {q ∈ B | (q, p) ∈ R} :=
        cB.inter_right (hr.closed.preimage (continuous_id.prodMk continuous_const))
      obtain ⟨q, ⟨hq, qp⟩, hmin⟩ :=
        c.exists_isMinOn ⟨p, hp, hr.refl hp⟩ (ct.mono inter_subset_left)
      refine ⟨q, ⟨hq, ?_⟩, qp⟩
      by_contra h
      obtain ⟨s, fs, D, hd, force⟩ := hr.force _ hq
      have freq := step _ ⟨hq, h⟩ (insert t s)
        ((Finset.forall_mem_insert ..).mpr ⟨ht _ hq, fs⟩)
      obtain ⟨x, hx, xd⟩ := (freq.and_eventually hd).exists
      have lt := hx _ (Finset.mem_insert_self t s)
      have xp := hr.trans (force _ xd _ (mem_of_mem_nhdsWithin hq hd)
        (fun f hf => (hx f (Finset.mem_insert_of_mem hf)).le)) qp
      exact lt.not_ge (hmin ⟨(hr.sub xp).1, xp⟩))
  exact ⟨q, (hq _ (full cB.isClosed)).1.2, Cut.leIn (fun _ hr => (hq _ hr).2) hs hB cB ht⟩

-- begin internal

private lemma pos_open {g : Mat 4} {L : X 4 →L[ℝ] ℝ}
    (pos : ∀ v, StableAttractors.Future g dtCov v → v ≠ 0 → 0 < L v) :
    ∀ᶠ i in 𝓝 g ×ˢ 𝓝 L, ∀ v, StableAttractors.Future i.1 dtCov v → v ≠ 0 → 0 < i.2 v := by
  by_contra! bad
  obtain ⟨l, h, v, b⟩ := ultra_witness bad
  obtain ⟨k, kp, w, n, t⟩ := unit_limit l v (b.mono (fun _ i => i.2.1))
  have fw := future_of_tendsto (tendsto_fst.mono_left h) tendsto_const_nhds t
    ((b.and kp).mono (fun _ i => i.1.1.smul i.2.le))
  apply (pos _ fw n).not_ge
  have c : Continuous (fun i : (X 4 →L[ℝ] ℝ) × X 4 => i.1 i.2) :=
    continuous_fst.clm_apply continuous_snd
  apply le_of_tendsto ((c.tendsto _).comp ((tendsto_snd.mono_left h).prodMk_nhds t))
  filter_upwards [b, kp] with i j u
  dsimp only [Function.comp_apply]
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos u.le j.2.2

-- end internal

/-- In coordinates, the metric may vary along with the curve
(assuming suitable convergence on the compact set). -/
lemma limit_leIn_coord {s K : Set (X 4)} {G : X 4 → Mat 4}
    (hs : (coord s G).Regular 1) (hk : K ⊆ s) (hc : IsCompact K)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {d E : ι → Set (X 4)} {g : ι → X 4 → Mat 4}
    {x y : ι → X 4} {p q : X 4}
    (h : ∀ᶠ i in l, (coord (d i) (g i)).Regular 1 ∧ E i ⊆ K ∧
      (coord (d i) (g i)).LeIn (E i) (x i) (y i))
    (conv : ∀ p ∈ K, ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ 𝓝 p, ∀ᶠ i in l, ∀ z ∈ U, z ∈ d i → z ∈ E i → dist (g i z) (G p) < ε)
    (hp : Tendsto x l (𝓝 p)) (hq : Tendsto y l (𝓝 q)) :
    (coord s G).LeIn K p q := /-impl-/ by
  let I := Icc (0 : ℝ) 1
  let S i := coord (d i) (g i)
  obtain ⟨U, u, k⟩ := eventually_iff_exists_mem.mp h
  choose! z c m a b using show ∀ i ∈ U, (S i).LeIn (E i) (x i) (y i) from
    fun _ t => (k _ t).2.2
  have ev := eventually_mem_set.mpr u
  apply limit_leIn hs hk hc (fun _ i => tempoAt_time hs (hk i)) (x := z) ?_ ?_
    (hp.congr' (ev.mono fun _ i => (a _ i).symm))
    (hq.congr' (ev.mono fun _ i => (b _ i).symm))
  · exact ev.mono fun _ i => ⟨(m _ i).mono_right (k _ i).2.1, (c _ i).cont⟩
  intro p r f t
  -- Use an ambient extension of the temporal test: positivity persists
  -- by metric convergence, and the two agree along paths locally.
  have ps := hk r
  obtain ⟨F, e, hF⟩ := ((Atlas.funcAt_euclid ps).mp t.reg).extension ps
  have pos := (tempoAt_coord hs ps hF).mp (t.congr hs ps e.symm)
  obtain ⟨V, v, W, w, s⟩ := mem_prod_iff.mp (pos_open pos)
  obtain ⟨ε, hε, rV⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨B, b, q⟩ := conv p r ε hε
  have df := (hF.fderiv_right (m := 0) (by simp)).continuousAt
  have patch : ∀ᶠ y in 𝓝[K] p, y ∈ B ∧ CAt 1 F y ∧ fderiv ℝ F y ∈ W ∧
      F =ᶠ[𝓝[K] y] f := by
    filter_upwards [nhdsWithin_le_nhds b, nhdsWithin_le_nhds (hF.eventually (by simp)),
      nhdsWithin_le_nhds (df w), eventually_eventually_nhdsWithin.mpr
        (e.filter_mono (nhdsWithin_mono _ hk))]
      with y i j k l using ⟨i, j, k, l⟩
  refine ⟨_, patch, ?_⟩
  filter_upwards [u, q] with i j near h a gate
  obtain ⟨ib, R, P, E⟩ := gate
  have p := (c i j).maps a
  have t : (S i).TempoAt F (z i h) := (tempoAt_coord (k _ j).1 p R).mpr
    (@s (_, _) ⟨rV (near _ ib p (m _ j a)), P⟩)
  obtain ⟨u, v, M⟩ := (c i j).test h a F t
  have e : (F ∘ z i) =ᶠ[𝓝[I] h] (f ∘ z i) :=
    (((c _ j).cont _ a).tendsto_nhdsWithin ((m _ j).mono_right (k _ j).2.1)).eventually E
  exact ⟨_, inter_mem v e, fun _ a _ b r => a.2.ge.trans ((M a.1 b.1 r).trans b.2.le)⟩

/-! ## Strong causality -/

/-- Apply compactness in a small patch to control excursions:
between points near p, re-entry through the patch boundary of K
would cost a definite amount of time (via `avoid`). -/
lemma strong_of_time (hs : S.Regular 1) (hl : S.LC)
    (hc : ContinuousOn t S.pts)
    (strict : ∀ ⦃p q⦄, S.Le p q → p ≠ q → t p < t q) :
    S.Strong := /-impl-/ by
  intro p hp U hu
  obtain ⟨f, hf⟩ := hs.exists_tempo hp
  obtain ⟨K, nh, sub, ck⟩ := (hl _ hp).exists_compact hp
    (inter_mem hu (hf.eventually hs hp))
  have cl := compact_leIn hs (fun _ h => (sub h).1) ck
    (show ∀ x ∈ K, S.TempoAt f x from fun _ h => (sub h).2.2)
  let F := closure (S.pts \ K)
  let R := {z : S × S | S.LeIn K z.1 z.2} ∩ Prod.fst ⁻¹' F
  let P (z : S × S) := (t z.1, z.2)
  have ci : IsCompact (P '' R) :=
    (cl.inter_right (isClosed_closure.preimage continuous_fst)).image_of_continuousOn
      ((hc.comp continuous_fst.continuousOn (fun _ h => h.1.left)).prodMk
        continuous_snd.continuousOn)
  have avoid : (t p, p) ∉ P '' R := by
    rintro ⟨⟨x, y⟩, ⟨xy, xf⟩, e⟩
    obtain ⟨e', rfl⟩ := Prod.mk.inj e
    have ne : x ≠ y := by
      rintro rfl
      obtain ⟨O, ho, hx, o⟩ := mem_nhdsWithin.mp nh
      obtain ⟨_, h₀, h₁, h₂⟩ := mem_closure_iff.mp xf O ho hx
      exact h₂ (o ⟨h₀, h₁⟩)
    exact (strict xy.le ne).ne e'
  obtain ⟨_, hi, V, hv, W⟩ :=
    mem_nhds_prod_iff.mp (ci.isClosed.isOpen_compl.mem_nhds avoid)
  obtain ⟨l, r, tp, ir⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  refine ⟨K ∩ V ∩ t ⁻¹' Ioo l r, inter_mem
    (inter_mem nh (mem_nhdsWithin_of_mem_nhds hv)) (hc p hp (Ioo_mem_nhds tp.1 tp.2)), ?_⟩
  intro a b c ha hc' ab bc
  rcases bc.entry ck.isClosed hc'.1.1 with bc | ⟨m, mf, bm, mc⟩
  · exact (sub bc.left_mem.2).2.1
  · have mono {p q} (pq : S.Le p q) : t p ≤ t q :=
      (eq_or_ne p q).elim (fun e => (congrArg t e).le) (fun ne => (strict pq ne).le)
    have tm : t m ∈ Ioo l r :=
      ⟨ha.2.1.trans_le (mono (ab.trans bm)), (mono mc.le).trans_lt hc'.2.2⟩
    exact (W (show (t m, c) ∈ _ from ⟨ir tm, hc'.1.2⟩)
      ⟨(m, c), ⟨mc.mono inter_subset_right, mf⟩, rfl⟩).elim

lemma strong_of_tempo (hs : S.Regular 1) (hl : S.LC) (ht : ∀ p ∈ S.pts, S.TempoAt t p) :
    S.Strong := /-impl-/
  strong_of_time hs hl
    (fun _ hp => (ht _ hp).reg.continuousWithinAt hs.good hp)
    (fun _ _ pq => pq.strict hs ht)

namespace Strong

-- begin internal

private lemma tendsto_of_end {x : ℝ → S} {I : Set ℝ} {l : Filter ℝ}
    (h : S.Strong) (hx : S.Causal x I) (hi : I.OrdConnected)
    (hl : I ∈ l)
    (he : (∀ s ∈ I, ∀ᶠ t in l, s ≤ t) ∨ (∀ s ∈ I, ∀ᶠ t in l, t ≤ s))
    (hp : p ∈ S.pts) (hc : MapClusterPt p l x) :
    Tendsto x l (𝓝 p) := by
  intro U hu
  obtain ⟨V, vn, cv⟩ := h _ hp _ (mem_nhdsWithin_of_mem_nhds hu)
  obtain ⟨O, ho, op, os⟩ := mem_nhdsWithin.mp vn
  have freq : ∃ᶠ t in l, x t ∈ V ∧ t ∈ I :=
    ((mapClusterPt_iff_frequently.mp hc O (ho.mem_nhds op)).and_eventually hl).mono
      fun _ hh => ⟨os ⟨hh.1, hx.maps hh.2⟩, hh.2⟩
  obtain ⟨s, xs, hs⟩ := freq.exists
  change ∀ᶠ t in l, x t ∈ U
  rcases he with he | he
  · filter_upwards [hl, he s hs] with t ht hst
    obtain ⟨u, ⟨xu, hu⟩, htu⟩ := (freq.and_eventually (he t ht)).exists
    exact cv xs xu (hx.le hst (hi.out hs ht)) (hx.le htu (hi.out ht hu))
  · filter_upwards [hl, he s hs] with t ht hts
    obtain ⟨u, ⟨xu, hu⟩, hut⟩ := (freq.and_eventually (he t ht)).exists
    exact cv xu xs (hx.le hut (hi.out hu ht)) (hx.le hts (hi.out ht hs))

-- end internal

variable {x : ℝ → S} {I : Set ℝ} {l : Filter ℝ}

lemma tendsto_top (h : S.Strong) (hx : S.Causal x I) (hi : I.OrdConnected)
    (hl : I ∈ l) (he : ∀ s ∈ I, ∀ᶠ t in l, s ≤ t)
    (hp : p ∈ S.pts) (hc : MapClusterPt p l x) :
    Tendsto x l (𝓝 p) := /-impl-/
  tendsto_of_end h hx hi hl (.inl he) hp hc

lemma ends_top (h : S.Strong) (hx : S.Causal x I) (hi : I.OrdConnected)
    (hl : I ∈ l) (he : ∀ s ∈ I, ∀ᶠ t in l, s ≤ t)
    (hk : K ⊆ S.pts) (hc : IsCompact K) (freq : ∃ᶠ s in l, x s ∈ K) :
    S.Ends x l := /-impl-/ by
  obtain ⟨_, hp, cl⟩ := hc.exists_mapClusterPt_of_frequently freq
  exact ⟨_, hk hp, h.tendsto_top hx hi hl he (hk hp) cl⟩

lemma tendsto_bot (h : S.Strong) (hx : S.Causal x I) (hi : I.OrdConnected)
    (hl : I ∈ l) (he : ∀ s ∈ I, ∀ᶠ t in l, t ≤ s)
    (hp : p ∈ S.pts) (hc : MapClusterPt p l x) :
    Tendsto x l (𝓝 p) := /-impl-/
  tendsto_of_end h hx hi hl (.inr he) hp hc

lemma ends_bot (h : S.Strong) (hx : S.Causal x I) (hi : I.OrdConnected)
    (hl : I ∈ l) (he : ∀ s ∈ I, ∀ᶠ t in l, t ≤ s)
    (hk : K ⊆ S.pts) (hc : IsCompact K) (freq : ∃ᶠ s in l, x s ∈ K) :
    S.Ends x l := /-impl-/ by
  obtain ⟨_, hp, cl⟩ := hc.exists_mapClusterPt_of_frequently freq
  exact ⟨_, hk hp, h.tendsto_bot hx hi hl he (hk hp) cl⟩

end Strong

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
