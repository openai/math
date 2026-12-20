module
public import OAI.NumberTheory.BSD.AG.Space.Open
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Collections of samples detecting vanishing or meeting locally closed sets

`DetectZero` facilitates detecting equalities, `DetectClosed` facilitates
detecting open conditions. Both are local on the space. This file includes
the affine joint injection criterion.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.AG
open Filter Topology

variable {X Y : Space}

/-- Samples detecting vanishing of regular functions on **any open**. -/
def DetectZero (s : Set (Point X)) : Prop :=
  ∀ U : Set (Point X), IsOpen U → ∀ f : Val X, (∀ p ∈ U, RegAt p f) →
    (∀ p ∈ U ∩ s, f p.x = 0) → ∀ p ∈ U, f p.x = 0

/-- Samples meeting every nonempty locally closed set. -/
def DetectClosed (s : Set (Point X)) : Prop :=
  ∀ U : Set (Point X), IsOpen U → ∀ Z, IsClosed Z →
    (U ∩ Z).Nonempty → ((U ∩ Z) ∩ s).Nonempty

variable {s t : Set (Point X)}

theorem DetectZero.mono (h : DetectZero s) (e : s ⊆ t) : DetectZero t :=
  fun U hU f hf hft => h U hU f hf fun p ⟨hp,hps⟩ => hft p ⟨hp,e hps⟩

theorem DetectClosed.mono (h : DetectClosed s) (e : s ⊆ t) : DetectClosed t := by
  intro U hU Z hZ hn
  obtain ⟨p,hp,hps⟩ := h U hU Z hZ hn
  exact ⟨p,hp,e hps⟩

theorem DetectZero.dense (h : DetectZero s) : Dense s := by
  intro p
  refine mem_closure_iff.mpr fun U hU hp => ?_
  by_contra hn
  exact one_ne_zero (h U hU 1 (fun _ _ => RegAt.one)
    (fun q hq => (hn ⟨q,hq⟩).elim) p hp)

theorem DetectClosed.dense (h : DetectClosed s) : Dense s := by
  intro p
  refine mem_closure_iff.mpr fun U hU hp => ?_
  obtain ⟨q,⟨hq,-⟩,hqs⟩ := h U hU _ isClosed_univ ⟨p,hp,trivial⟩
  exact ⟨q,hq,hqs⟩

theorem DetectClosed.subset (h : DetectClosed s) {U V : Set (Point X)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ∩ s ⊆ V) : U ⊆ V := by
  intro p hp
  by_contra hn
  obtain ⟨q,⟨hq,hq'⟩,hqs⟩ := h U hU _ hV.isClosed_compl ⟨p,hp,hn⟩
  exact hq' (e ⟨hq,hqs⟩)

theorem DetectZero.eventually (h : DetectZero s) {p : Point X} {f : Val X}
    (hf : RegAt p f) (h0 : ∀ᶠ q in 𝓝 p, q ∈ s → f q.x = 0) :
    ∀ᶠ q in 𝓝 p, f q.x = 0 := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp (hf.eventually.and h0)
  exact mem_of_superset (ho.mem_nhds hp) (h U ho f (fun _ hq => (hU hq).1)
    (fun _ ⟨hq,hqs⟩ => (hU hq).2 hqs))

theorem DetectZero.eq (h : DetectZero s) {p : Point X} {f g : Val X}
    (hf : RegAt p f) (hg : RegAt p g) (he : ∀ᶠ q in 𝓝 p, q ∈ s → f q.x = g q.x) :
    f p.x = g p.x :=
  add_neg_eq_zero.mp (h.eventually (hf.add hg.neg)
    (he.mono fun _ hq hqs => add_neg_eq_zero.mpr (hq hqs))).self_of_nhds

/-- Suffices to have a cover, not necessarily open. -/
theorem DetectZero.cover (h : ∀ p : Point X, ∃ (Y : Space) (g : Hom Y X),
    p ∈ Set.range g.point ∧ DetectZero (g.point ⁻¹' s)) : DetectZero s := by
  intro U hU f hf h0 p hp
  obtain ⟨Y,g,⟨q,rfl⟩,hq⟩ := h p
  exact hq _ (hU.preimage g.continuous_point) (g.val f)
    (fun _ hr => (hf _ hr).pull) (fun _ hr => h0 _ hr) q hp

theorem DetectClosed.cover (h : ∀ p : Point X, ∃ (Y : Space) (g : Hom Y X),
    p ∈ Set.range g.point ∧ DetectClosed (g.point ⁻¹' s)) : DetectClosed s := by
  rintro U hU Z hZ ⟨p,hp⟩
  obtain ⟨Y,g,⟨q,rfl⟩,hq⟩ := h p
  obtain ⟨r,hr⟩ := hq _ (hU.preimage g.continuous_point) _
    (hZ.preimage g.continuous_point) ⟨q,hp⟩
  exact ⟨_,hr⟩

section Spec
variable {A : Type} [CommRing A]

theorem DetectZero.spec_zero {s : Set (Point (Spec A))} (h : DetectZero s) {a : A}
    (h0 : ∀ p ∈ s, p.x a = 0) : a = 0 := by
  apply eq_of_lr
  intro R i
  rw [map_zero]
  exact h _ isOpen_univ (Spec.scalar A a).val (fun _ _ => (Spec.scalar A a).reg.regAt _)
    (fun p hp => h0 p hp.2) ⟨R,i⟩ trivial

/-- Joint injectivity on samples factoring through fields gives detection. -/
theorem DetectZero.spec {s : Set (Point (Spec A))}
    (hfield : ∀ p ∈ s, ∀ a, p.x a ≠ 0 → IsUnit (p.x a))
    (hjoint : ∀ a, (∀ p ∈ s, p.x a = 0) → a = 0) : DetectZero s := by
  intro U hU f hf h0 p hp
  obtain ⟨a,hpa,ha⟩ := principal_at hU p hp
  let g := Spec.map (away a)

  have hg : Reg (g.val f) := reg_iff_regAt.mpr fun q =>
    (hf _ (ha (g.point q) ((unit_away a).map q.x))).pull
  obtain ⟨b,hb⟩ := hg (spec_plot_id _)
  obtain ⟨⟨c,m⟩,he⟩ := IsLocalization.surj (Submonoid.powers a) b
  change b * away a m.val = away a c at he
  have hc (q : Point (Spec A)) (hqa : IsUnit (q.x a)) :
      f q.x = 0 ↔ q.x c = 0 := by
    obtain ⟨i,hi⟩ := factor_away hqa
    have : f q.x = i b := by rw [← hi]; exact hb _ i
    rw [this, ← hi, RingHom.comp_apply, ← he, map_mul]
    exact (((IsLocalization.map_units (Localization.Away a) m).map i).mul_left_eq_zero).symm
  have he0 : a * c = 0 := by
    apply hjoint
    intro q hq
    rw [map_mul]
    by_cases h : q.x a = 0
    · rw [h, zero_mul]
    have hu := hfield _ hq a h
    rw [(hc q hu).mp (h0 q ⟨ha q hu, hq⟩), mul_zero]
  apply (hc p hpa).mpr
  exact hpa.mul_right_eq_zero.mp (by rw [← map_mul, he0, map_zero])

theorem DetectZero.spec_range {ι : Sort*} {K : Type} [Field K] (f : ι → A →+* K)
    (hjoint : ∀ a, (∀ i, f i a = 0) → a = 0) :
    DetectZero (X := Spec A) (Set.range fun i => ⟨.of K, f i⟩) := by
  apply DetectZero.spec
  · rintro _ ⟨i,rfl⟩ a
    change f i a ≠ 0 → IsUnit (f i a)
    exact isUnit_iff_ne_zero.mpr
  · exact fun a ha => hjoint a fun i => ha _ ⟨i,rfl⟩

end Spec
end OAI.NumberTheory.BSD.AG
