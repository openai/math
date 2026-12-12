import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
A reparametrization of a collar with fixed ends extends by the identity away from the collar.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter _root_.Topology
open Gluing Cutting
open scoped _root_.Manifold ContDiff

variable {n m k : ℕ}

namespace ExtendByIdentity

section
variable {α β : Type*} {i : α → β} {f : α → α}

open scoped Classical in
def extend (i : α → β) (f : α → α) (x : β) : β :=
  if h : x ∈ range i then i (f h.choose) else x

lemma inside (hi : Injective i) (f : α → α) (x : α) :
    extend i f (i x) = i (f x) := by
  have hx := mem_range_self (f := i) x
  rw [extend, dite_eq_left hx, hi hx.choose_spec]

lemma outside (x : β) (hx : x ∉ range i) :
    extend i f x = x := by
  rw [extend, dite_eq_right hx]

lemma side (hi : Injective i) (x : β) :
    extend i f x ∈ range i ↔ x ∈ range i := by
  by_cases hx : x ∈ range i
  · obtain ⟨y, rfl⟩ := hx
    rw [inside hi]
    exact iff_of_true (mem_range_self _) (mem_range_self _)
  rw [outside x hx]

lemma inj (hi : Injective i) (hf : Injective f) : Injective (extend i f) := by
  intro x y e
  have m : x ∈ range i ↔ y ∈ range i := by
    rw [← side (f := f) hi x, e, side hi]
  by_cases hx : x ∈ range i
  · obtain ⟨v, rfl⟩ := m.mp hx
    obtain ⟨u, rfl⟩ := hx
    rw [inside hi, inside hi] at e
    exact congrArg _ (hf (hi e))
  rwa [outside x hx, outside y (mt m.mpr hx)] at e

lemma surjective (hi : Injective i) (hf : Surjective f) : Surjective (extend i f) := by
  intro y
  by_cases hy : y ∈ range i
  · obtain ⟨v, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := hf v
    exact ⟨_, inside hi _ _⟩
  exact ⟨_, outside y hy⟩

lemma off (hi : Injective i) {s : Set α} (h : ∀ x ∉ s, f x = x)
    {y} (hy : y ∉ i '' s) : extend i f y = y := by
  by_cases y' : y ∈ range i
  · obtain ⟨x, rfl⟩ := y'
    rw [inside hi, h x (fun hx => hy (mem_image_of_mem _ hx))]
  exact outside _ y'

end

variable {X : OpenManifold n} {Y : OpenManifold m} {P : OpenManifold k}
variable {i : X.X → Y.X} (l : X.atlas.LocalDiffeo Y.atlas i) (hi : Injective i)
include l hi

lemma regular {f : X.X → X.X} {s : Set X.X} (hc : IsClosed (i '' s))
    (r : X.atlas.LocalDiffeo X.atlas f) (h : ∀ x ∉ s, f x = x) :
    Y.atlas.LocalDiffeo Y.atlas (extend i f) := by
  intro y
  by_cases hy : y ∈ i '' s
  · obtain ⟨x, _, rfl⟩ := hy
    apply SmoothStructure.LocalDiffeoAt.cancel_right (l x)
    rw [show extend i f ∘ i = i ∘ f from funext (inside hi f)]
    exact r.comp l _
  apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (Y.atlas.id_local _)
  filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz
  exact (off hi h hz).symm

lemma family (f : P.X → X.X → X.X) {s : Set X.X} (hc : IsClosed (i '' s))
    (r : (P.atlas.prod X.atlas).SmoothMap X.atlas (uncurry f))
    (h : ∀ p x, x ∉ s → f p x = x) :
    (P.atlas.prod Y.atlas).SmoothMap Y.atlas (uncurry (fun p => extend i (f p))) := by
  rintro ⟨p, y⟩
  by_cases hy : y ∈ i '' s
  · obtain ⟨x, _, rfl⟩ := hy
    apply SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right (P.atlas.id_local.prod l (p, x))
      (C := Y.atlas)
    rw [show uncurry (fun p => extend i (f p)) ∘ Prod.map id i = i ∘ uncurry f from
      funext fun _ => inside hi _ _]
    exact l.contMDiff.comp r _
  apply contMDiffAt_snd.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (hc.isOpen_compl.mem_nhds hy)] with z hz
  exact off hi (h _) hz

end ExtendByIdentity

structure SupportedReparametrization extends IncreasingDiffeo where
  support : ∃ s : Set Band, IsCompact s ∧
    ∀ x : ℝ, x ∉ Subtype.val '' s → fn x = x

instance : CoeFun SupportedReparametrization fun _ => ℝ → ℝ := ⟨fun p => p.fn⟩

namespace SupportedReparametrization

variable (p q : SupportedReparametrization)

lemma eq_id_off_band {x : ℝ} (hx : x ∉ Band) : p x = x := by
  obtain ⟨s, _, h⟩ := p.support
  exact h _ (by rintro ⟨y, _, rfl⟩; exact hx y.prop)

lemma fixes_neg_one : p (-1) = -1 := p.eq_id_off_band (by simp [Band])

lemma fixes_one : p 1 = 1 := p.eq_id_off_band (by simp [Band])

abbrev onBand : bandAtlas.Diffeo bandAtlas := p.band p.fixes_neg_one p.fixes_one

lemma pair_support : ∃ s : Set Band, IsCompact s ∧
    ∀ x : ℝ, x ∉ Subtype.val '' s → p x = x ∧ q x = x := by
  obtain ⟨s, hs, u⟩ := p.support
  obtain ⟨t, ht, v⟩ := q.support
  refine ⟨_, hs.union ht, fun x hx => ⟨u _ ?_, v _ ?_⟩⟩
  · exact fun h => hx (image_mono subset_union_left h)
  exact fun h => hx (image_mono subset_union_right h)

def refl : SupportedReparametrization := ⟨.refl,∅, isCompact_empty, fun _ _ => rfl⟩

def symm : SupportedReparametrization :=
  ⟨p.toIncreasingDiffeo.symm, by
    obtain ⟨s, hs, h⟩ := p.support
    exact ⟨s, hs, fun x hx => (congrArg _ (h x hx).symm).trans (p.left x)⟩⟩

def trans : SupportedReparametrization :=
  ⟨p.toIncreasingDiffeo.trans q.toIncreasingDiffeo, by
    obtain ⟨s, hs, h⟩ := p.pair_support q
    refine ⟨s, hs, fun x hx => ?_⟩
    obtain ⟨u, v⟩ := h x hx
    exact show q (p x) = x by rw [u,v]⟩

lemma blend_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : ℝ} (he : p x = q x) :
    (p.toIncreasingDiffeo.blend q.toIncreasingDiffeo t ht) x = p x := by
  change (1-t) * p x + t * q x = p x
  rw [← he]
  ring

def blend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : SupportedReparametrization :=
  ⟨p.toIncreasingDiffeo.blend q.toIncreasingDiffeo t ht, by
    obtain ⟨s, hs, h⟩ := p.pair_support q
    refine ⟨s, hs, fun x hx => ?_⟩
    obtain ⟨u, v⟩ := h x hx
    exact (p.blend_eq q ht (u.trans v.symm)).trans u⟩

lemma extReal {p q : SupportedReparametrization} (he : ∀ x, p x = q x) : p = q := by
  rcases p with ⟨⟨p, _, _, _⟩, _⟩
  rcases q with ⟨⟨q, _, _, _⟩, _⟩
  obtain rfl : p = q := funext he
  rfl

section
variable {α β : Type} (i : α × Band → β)

def act := ExtendByIdentity.extend i (Prod.map id p.onBand)

lemma in_act (hi : Injective i) (x : α) (t : Band) :
    p.act i (i (x, t)) = i (x, p.onBand t) :=
  ExtendByIdentity.inside hi _ _

lemma off_act {y} (hy : y ∉ range i) : p.act i y = y :=
  ExtendByIdentity.outside y hy

lemma act_refl (hi : Injective i) : refl.act i = id := by
  funext y
  by_cases h : y ∈ range i
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    rw [in_act _ _ hi]
    rfl
  exact refl.off_act _ h

lemma act_trans (hi : Injective i) :
    (p.trans q).act i = q.act i ∘ p.act i := by
  funext y
  by_cases h : y ∈ range i
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    rw [in_act _ _ hi, comp_apply, in_act _ _ hi, in_act _ _ hi]
    rfl
  rw [comp_apply, p.off_act _ h, off_act _ _ h, q.off_act _ h]

lemma left_act (hi : Injective i) : LeftInverse (p.symm.act i) (p.act i) := by
  have h : p.trans p.symm = refl := extReal p.left
  have e : p.symm.act i ∘ p.act i = id := by
    rw [← act_trans _ _ _ hi, h, act_refl _ hi]
  exact congrFun e

lemma bij_act (hi : Injective i) : Bijective (p.act i) :=
  ⟨ExtendByIdentity.inj hi (injective_id.prodMap p.onBand.injective),
    ExtendByIdentity.surjective hi (surjective_id.prodMap p.onBand.surjective)⟩

end

section

variable {A : OpenManifold n} {B : OpenManifold (n+1)} {i : A.X × Band → B.X}

structure ProperBand (A : OpenManifold n) (B : OpenManifold (n+1)) (i : A.X × Band → B.X) :
    Prop where
  regular : (A.prod openBand).atlas.LocalDiffeo B.atlas i
  inj : Injective i
  proper (s : Set Band) (h : IsCompact s) : IsClosed (i '' (univ ×ˢ s))

lemma properBand [CompactSpace A.X] [T2Space B.X]
    (l : (A.prod openBand).atlas.LocalDiffeo B.atlas i)
    (hi : Injective i) : ProperBand A B i :=
  ⟨l, hi, fun _ hs =>
    ((isCompact_univ.prod hs).image l.contMDiff.continuous).isClosed⟩

lemma product_off {s : Set Band} (h : ∀ x : ℝ, x ∉ Subtype.val '' s → p x = x)
    (z : A.X × Band) (hz : z ∉ (univ ×ˢ s)) :
    Prod.map id p.onBand z = z := by
  refine Prod.ext rfl (Subtype.ext (h z.2.val ?_))
  rintro ⟨t, ht, e⟩
  have : t = z.2 := Subtype.ext e
  exact hz ⟨mem_univ _, this ▸ ht⟩

lemma regular (h : ProperBand A B i) : B.atlas.LocalDiffeo B.atlas (p.act i) := by
  obtain ⟨s, hs, u⟩ := p.support
  exact ExtendByIdentity.regular (X := A.prod openBand) (Y := B) h.regular h.inj (h.proper _ hs)
    (A.atlas.id_local.prod p.onBand.isLocalDiffeomorph) (p.product_off u)

def diffeo (h : ProperBand A B i) : B.atlas.Diffeo B.atlas :=
  (p.regular h).diffeomorphOfBijective (p.bij_act _ h.inj)

lemma smooth_blend (h : ProperBand A B i) {P : OpenManifold k} (t : P.X → ℝ)
    (ht : ∀ x, t x ∈ Icc (0 : ℝ) 1) (rt : P.atlas.SmoothMap realLine t) :
    (P.atlas.prod B.atlas).SmoothMap B.atlas
      (uncurry fun x => (p.blend q (t x) (ht x)).act i) := by
  obtain ⟨s, hs, u⟩ := p.pair_support q
  refine ExtendByIdentity.family (X := A.prod openBand) (Y := B) (P := P)
    h.regular h.inj _ (h.proper _ hs) ?_ ?_
  · intro z
    refine ContMDiffAt.prodMk ?_ ?_
    · exact contMDiffAt_snd.fst
    apply SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-1) 1 _) Subtype.val_injective
    let interval (x : P.X × A.X × Band) := x.2.2.val
    have a : (P.atlas.prod (A.prod openBand).atlas).SmoothMap realLine interval :=
      (localDiffeo_val (-1) 1).contMDiff.comp contMDiff_snd.snd
    have b : (P.atlas.prod (A.prod openBand).atlas).SmoothMap realLine (t ∘ Prod.fst) :=
      rt.comp contMDiff_fst
    have c : ContDiff ℝ ∞
        (fun x : ℝ × ℝ => (1-x.1) * p x.2 + x.1 * q x.2) :=
      ((contDiff_const.sub contDiff_fst).mul (p.smooth.comp contDiff_snd)).add
        (contDiff_fst.mul (q.smooth.comp contDiff_snd))
    exact (c.contMDiff.comp (b.prodMk_space a)) z
  intro y
  apply product_off
  intro x hx
  obtain ⟨u, v⟩ := u x hx
  exact (p.blend_eq q (ht y) (u.trans v.symm)).trans u

lemma positive (h : ProperBand A B i) (w : Orientation.Field B) :
    Orientation.PreservesOrientation w w (p.act i) := by
  let P : OpenManifold 1 := ⟨_, realLine⟩
  have ht : ∀ x : P.X, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let a (x : ℝ) := refl.blend p _ (ht x)
  have r := smooth_blend refl p h (P := P) _ ht Real.smoothTransition.contDiff.contMDiff
  have h0 : a 0 = refl := by
    apply extReal; intro x
    change (1 - Real.smoothTransition 0) * x + Real.smoothTransition 0 * p x = x
    simp
  have h1 : a 1 = p := by
    apply extReal; intro x
    change (1 - Real.smoothTransition 1) * x + Real.smoothTransition 1 * p x = p x
    simp
  rw [← h1]
  exact Orientation.PreservesOrientation.along (P := P) (fun x => (a x).act i) isPreconnected_univ
    (fun _ _ _ => r _) (fun _ _ => regular _ h) (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (by rw [h0, act_refl _ h.inj]; exact .identity _)

end

lemma exists_agree (g : IncreasingDiffeo) {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    (hab : a ≤ b) (ga : -1 < g a) (gb : g b < 1) :
    ∃ p : SupportedReparametrization, ∀ x ∈ Icc a b, p x = g x := by
  obtain ⟨l, ll, hl⟩ := exists_between (lt_min ha ga)
  obtain ⟨r, hr, rr⟩ := exists_between (max_lt hb gb)
  obtain ⟨la, lg⟩ := lt_min_iff.mp hl
  obtain ⟨br, gr⟩ := max_lt_iff.mp hr
  obtain ⟨f, hf, mid⟩ := IncreasingDiffeo.splice' .refl g la lg
  obtain ⟨k, low, high⟩ := IncreasingDiffeo.splice' f .refl br (by rw [mid b hab]; exact gr)
  have s : Icc l r ⊆ Band :=
    fun _ h => ⟨ll.trans_le h.1, h.2.trans_lt rr⟩
  have cp : IsCompact (Subtype.val ⁻¹' Icc l r : Set Band) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact isCompact_Icc
    rw [Subtype.range_val]
    exact s
  refine ⟨⟨k, _, cp, ?_⟩, fun x hx => (low x hx.2).trans (mid x hx.1)⟩
  intro x hx
  by_cases h : x ≤ l
  · exact (low x (h.trans (la.le.trans hab))).trans (hf x h)
  apply high
  by_contra! lt
  have hx' : x ∈ Icc l r := ⟨(not_le.mp h).le, lt.le⟩
  exact hx ⟨⟨_, s hx'⟩, hx', rfl⟩

end SupportedReparametrization

end

end OAI.Geometry.Manifold.Collars
