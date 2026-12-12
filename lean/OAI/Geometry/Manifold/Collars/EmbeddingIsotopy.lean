import OAI.Geometry.Manifold.Collars.CollarTrim

/-!
Smooth families of self-embeddings starting at the identity give isotopies into narrower bands
and into the interior of a trimmed collar.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

/-! ## Families of self-embeddings -/

section
open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open scoped _root_.Manifold ContDiff

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}

structure EmbeddingIsotopy (A : OpenManifold m) where
  f : ℝ → A.X → A.X
  zero : ∀ x, f 0 x = x
  smooth : (Orientation.realLine.atlas.prod A.atlas).SmoothMap A.atlas (uncurry f)
  loc (t) : A.atlas.LocalDiffeo A.atlas (f t)
  inj (t) : Injective (f t)

namespace EmbeddingIsotopy

def refl (A : OpenManifold m) : EmbeddingIsotopy A where
  f _ := id
  zero _ := rfl
  smooth := contMDiff_snd
  loc _ := A.atlas.id_local
  inj _ := injective_id

variable (p : EmbeddingIsotopy A)

def trans (q : EmbeddingIsotopy A) : EmbeddingIsotopy A where
  f t := q.f t ∘ p.f t
  zero x := by rw [comp_apply,p.zero,q.zero]
  smooth := q.smooth.comp (contMDiff_fst.prodMk p.smooth)
  loc t := SmoothStructure.LocalDiffeo.comp (p.loc t) (q.loc t)
  inj t := (q.inj t).comp (p.inj t)

def prod (q : EmbeddingIsotopy B) : EmbeddingIsotopy (A.prod B) where
  f t := Prod.map (p.f t) (q.f t)
  zero _ := Prod.ext (p.zero _) (q.zero _)
  smooth := (p.smooth.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
    (q.smooth.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))
  loc t := SmoothStructure.LocalDiffeo.prod (p.loc t) (q.loc t)
  inj t := (p.inj t).prodMap (q.inj t)

lemma pos (u : Orientation.Field A) (t) : Orientation.PreservesOrientation u u (p.f t) :=
  Orientation.PreservesOrientation.along (P := Orientation.realLine) p.f isPreconnected_univ
    (fun _ _ _ => p.smooth _) (fun s _ => p.loc s)
    (mem_univ 0) (mem_univ t) ((show p.f 0 = id from funext p.zero).symm ▸
        Orientation.PreservesOrientation.identity _)

variable {M N : OrientedManifold m}

def place (p : EmbeddingIsotopy M.toOpenManifold) (t : ℝ) : OrientedEmbedding M M :=
  ⟨p.f t, p.pos _ t, p.inj t⟩

/-- Conditions for compression, on sets. -/
structure CompressesTo (s : Set A.X) : Prop where
  maps : ∀ t, MapsTo (p.f t) s s
  into : ∀ x, p.f 1 x ∈ s

lemma compresses (j : OrientedEmbedding M N) (p : EmbeddingIsotopy N.toOpenManifold)
    (d : p.CompressesTo (range j.f)) : j.Compresses :=
  ⟨p.place, funext p.zero, p.smooth, d.maps, by rintro _ ⟨x, rfl⟩; exact d.into x⟩

lemma CompressesTo.prod {p : EmbeddingIsotopy A} {q : EmbeddingIsotopy B}
    {s u} (d : p.CompressesTo s) (e : q.CompressesTo u) :
    (p.prod q).CompressesTo (s ×ˢ u) :=
  ⟨fun t _ h => ⟨d.maps t h.1, e.maps t h.2⟩, fun _ => ⟨d.into _, e.into _⟩⟩

lemma pull (i : B.X → A.X) (l : B.atlas.LocalDiffeo A.atlas i) (j : Injective i)
    (h : ∀ t, MapsTo (p.f t) (range i) (range i)) :
    ∃ q : EmbeddingIsotopy B, ∀ t x, i (q.f t x) = p.f t (i x) := by
  choose f e using fun t x => h t (mem_range_self x)
  refine ⟨⟨f, fun x => j ((e 0 x).trans (p.zero _)), ?_, ?_, ?_⟩, e⟩
  · intro x
    apply SmoothStructure.contMDiffAt_cancel_left (l _) j
    rw [show i ∘ uncurry f = uncurry p.f ∘ Prod.map id i from funext fun _ => e ..]
    exact p.smooth.comp (SmoothStructure.LocalDiffeo.prod Orientation.realLine.atlas.id_local
        l).contMDiff _
  · intro t x
    apply SmoothStructure.cancel_left (l _) j
    rw [show i ∘ f t = p.f t ∘ i from funext (e t)]
    exact SmoothStructure.LocalDiffeo.comp l (p.loc t) _
  · intro t x y g
    exact j (p.inj t (by rw [← e, ← e, g]))

/-- Extend by identity, given a closed carrier. -/
lemma push (i : A.X → B.X) (l : A.atlas.LocalDiffeo B.atlas i) (j : Injective i)
    (K : Set B.X) (c : IsClosed K) (k : K ⊆ range i)
    (h : ∀ x, i x ∉ K → ∀ t, p.f t x = x) :
    ∃ q : EmbeddingIsotopy B,
      (∀ t x, q.f t (i x) = i (p.f t x)) ∧
      (∀ x, x ∉ K → ∀ t, q.f t x = x) := by
  let f := fun t => extend i (i ∘ p.f t) id
  have yon (t x) : f t (i x) = i (p.f t x) := j.extend_apply ..
  have off (x) (n : x ∉ K) (t) : f t x = x := by
    by_cases b : x ∈ range i
    · obtain ⟨x, rfl⟩ := b
      rw [yon, h x n]
    exact extend_apply' _ _ _ b
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩, yon, off⟩
  · intro x
    by_cases n : x ∈ K
    · obtain ⟨y, rfl⟩ := k n
      rw [yon, p.zero]
    exact off x n _
  · rintro ⟨t, x⟩
    by_cases n : x ∈ K
    · obtain ⟨y, rfl⟩ := k n
      apply SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right
        ((SmoothStructure.LocalDiffeo.prod Orientation.realLine.atlas.id_local l) (t, y))
      rw [show uncurry f ∘ Prod.map id i = i ∘ uncurry p.f from funext fun _ => yon ..]
      exact (l.contMDiff.comp p.smooth) _
    apply contMDiffAt_snd.congr_of_eventuallyEq
    exact ((continuousAt_snd (p := (t, x))).eventually (c.isOpen_compl.eventually_mem n)).mono fun _
      e => off _ e _

  · intro t x
    by_cases n : x ∈ K
    · obtain ⟨y, rfl⟩ := k n
      apply SmoothStructure.LocalDiffeoAt.cancel_right (l y)
      rw [show f t ∘ i = i ∘ p.f t from funext (yon t)]
      exact SmoothStructure.LocalDiffeo.comp (p.loc t) l _
    apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (B.atlas.id_local _)
    exact (c.isOpen_compl.eventually_mem n).mono fun _ e => (off _ e _).symm
  · intro t x y g
    have r (z) : f t z ∈ range i ↔ z ∈ range i := by
      by_cases n : z ∈ range i
      · obtain ⟨w, rfl⟩ := n
        rw [yon]
        exact iff_of_true (mem_range_self _) (mem_range_self _)
      rw [off z (mt (@k z) n)]
    have a : x ∈ range i ↔ y ∈ range i := by rw [← r x,g,r]
    by_cases n : x ∈ range i
    · obtain ⟨z, rfl⟩ := a.mp n
      obtain ⟨w, rfl⟩ := n
      rw [yon, yon] at g
      exact congrArg i (p.inj t (j g))
    rwa [off x (mt (@k x) n), off y (mt (@k y) (mt a.mpr n))] at g

open Real

lemma ease_unit (t) : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

def blend (p : IncreasingDiffeo) : EmbeddingIsotopy Orientation.realLine where
  f t x := (1-smoothTransition t)*x + smoothTransition t*p x
  zero x := by simp
  smooth := by
    have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
        (1-smoothTransition z.1)*z.2 + smoothTransition z.1*p z.2) :=
      ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).mul
          (p.smooth.comp contDiff_snd))
    exact h.contMDiff.comp ((contMDiff_prod_module_iff (id (α := ℝ×ℝ))).mpr
      ⟨contMDiff_fst, contMDiff_snd⟩)
  loc t := (IncreasingDiffeo.refl.blend p _ (ease_unit t)).positive.regular
  inj t := (IncreasingDiffeo.refl.blend p _ (ease_unit t)).inj

lemma blend_one (p : IncreasingDiffeo) (x) : (blend p).f 1 x = p x := by
  change (1 - smoothTransition 1)*x + smoothTransition 1*p x = _
  simp

lemma blend_mem (p : IncreasingDiffeo) (t) {x} {s : Set ℝ} (h : Convex ℝ s)
    (hx : x ∈ s) (hp : p x ∈ s) : (blend p).f t x ∈ s :=
  h hx hp (sub_nonneg.mpr (ease_unit t).2) (ease_unit t).1 (by ring)

lemma lift_pos {d e : Half} (h : d < e) :
    ∃ p : EmbeddingIsotopy openUnitInterval,
      (∀ t (x : OpenUnit), e.val ≤ x.val → p.f t x = x) ∧
      (∀ t (x : OpenUnit), d.val < x.val → d.val < (p.f t x).val) ∧
      ∀ x, d.val < (p.f 1 x).val := by
  obtain ⟨q, a, b⟩ := (IncreasingDiffeo.translate d.val).splice' .refl
    (lt_of_le_of_lt d.prop.1 h)
    (show (0 : ℝ)+_ < e.val by rw [zero_add]; exact h)
  have qa : q 0 = d.val := (a _ le_rfl).trans (zero_add _)
  have up (x : OpenUnit) : d.val < q x.val :=
    qa.symm.trans_lt (q.strict x.prop.1)
  have ok : ∀ t, MapsTo ((blend q).f t)
      (range (Subtype.val : OpenUnit → ℝ)) (range (Subtype.val : OpenUnit → ℝ)) := by
    rw [Subtype.range_coe]
    intro t x hx
    exact blend_mem q t (convex_Ioo ..) hx
      ⟨lt_of_le_of_lt d.prop.1 (up ⟨x, hx⟩),
        (q.strict hx.2).trans_eq (b _ e.prop.2.le)⟩
  obtain ⟨p, g⟩ := (blend q).pull (B := openUnitInterval) Subtype.val
    Orientation.positive_pos_val.regular Subtype.val_injective ok

  refine ⟨p, fun t x hx => Subtype.ext ((g t x).trans ?_), fun t x hx => ?_,
    fun x => ?_⟩
  · exact blend_mem q t (convex_singleton x.val) rfl (b _ hx)
  · rw [g]
    exact blend_mem q t (convex_Ioi d.val) hx (up x)
  rw [g, blend_one]
  exact up x

lemma compresses_band {d : ℝ} (h : 0 < d) (k : d ≤ 1) :
    ∃ p : EmbeddingIsotopy openBand, p.CompressesTo {x | |x.val| < d} := by
  obtain ⟨q, a, b⟩ := IncreasingDiffeo.through (show (-1 : ℝ) < 1 by norm_num)
    (show -d < d by linarith)
  have up (x : Band) : q x.val ∈ Ioo (-d) d :=
    (q.maps_Ioo a b _).mpr x.prop
  have ok : ∀ t, MapsTo ((blend q).f t)
      (range (Subtype.val : Band → ℝ)) (range (Subtype.val : Band → ℝ)) := by
    rw [Subtype.range_coe]
    intro t x hx
    exact blend_mem q t (convex_Ioo ..) hx
      (Ioo_subset_Ioo (neg_le_neg k) k (up ⟨x, hx⟩))
  obtain ⟨p, g⟩ := (blend q).pull (B := openBand) Subtype.val
    Orientation.positive_band_val.regular Subtype.val_injective ok
  refine ⟨p,fun t x hx => show |(p.f t x).val| < d from abs_lt.mpr ?_,fun x => show |(p.f 1 x).val| < d from abs_lt.mpr ?_⟩
  · rw [g]
    exact blend_mem q t (convex_Ioo ..) (abs_lt.mp hx) (up x)
  rw [g, blend_one]
  exact up x

end EmbeddingIsotopy
end

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

namespace CollarPush

variable {n : ℕ} (M : CollaredPiece n)

def strip (d : Half) : Set M.inside.X :=
  M.interiorInclusion ⁻¹' (M.body.collar.map '' {p | p.2.val ≤ d.val})

lemma strip_closed (d) : IsClosed (strip M d) :=
  (M.cell.proper d).preimage M.body.inner.open_emb.continuous

lemma strip_rise (d y t) :
    M.body.innerCollar (y, t) ∈ strip M d ↔ t.val ≤ d.val := by
  unfold strip CollaredPiece.interiorInclusion
  rw [mem_preimage, M.body.map_innerCollar]
  change M.body.collar.map (y, toHalf t) ∈ _ ↔ _
  rw [M.body.collar.emb.injective.mem_set_image]
  rfl

lemma strip_subset (d) : strip M d ⊆ range M.body.innerCollar := by
  rintro x ⟨⟨y, t⟩, h, e⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    exact M.body.inner_not_boundary x ⟨y, e⟩
  obtain ⟨u, rfl⟩ := Band.exists_toHalf t0
  exact ⟨(y, u), M.body.inner.open_emb.injective ((M.body.map_innerCollar _).trans e)⟩

lemma strip_mono : Monotone (strip M) :=
  fun _ _ h _ ⟨p, k, e⟩ => ⟨p, le_trans k h, e⟩

lemma interiorCollar_injective : Injective M.body.innerCollar := by
  intro x y h
  have e := congrArg M.body.inner.f h
  rw [M.body.map_innerCollar, M.body.map_innerCollar] at e
  have g := Prod.mk.inj (M.body.collar.emb.injective e)
  exact Prod.ext g.1 (Subtype.ext (congrArg (fun t : Half => t.val) g.2))

lemma exists_push {d e : Half} (h : d < e) :
    ∃ p : EmbeddingIsotopy M.inside.toOpenManifold,
      (∀ t x, x ∉ strip M e → p.f t x = x) ∧
      p.CompressesTo (strip M d)ᶜ ∧
      ∀ t y u, ∃ v, p.f t (M.body.innerCollar (y, u)) = M.body.innerCollar (y, v) := by
  obtain ⟨l, tops, small, nex⟩ := EmbeddingIsotopy.lift_pos h
  obtain ⟨p, onB, offB⟩ := ((EmbeddingIsotopy.refl M.bd).prod l).push (B := M.inside.toOpenManifold)
    M.body.innerCollar M.body.innerCollar_local (interiorCollar_injective M)
    (strip M e) (strip_closed ..) (strip_subset ..) (by
      rintro ⟨y, t⟩ g s
      exact Prod.ext rfl (tops s t (le_of_not_ge (mt (strip_rise ..).mpr g))))
  refine ⟨p, fun t x g => offB x g t, ⟨?_, ?_⟩, fun t y u => ⟨l.f t u, onB ..⟩⟩
  · intro t x g
    by_cases b : x ∈ strip M e
    · obtain ⟨⟨y, u⟩, rfl⟩ := strip_subset M e b
      rw [onB]
      exact mt (strip_rise M d y (l.f t u)).mp (not_le.mpr
        (small t u (lt_of_not_ge (mt (strip_rise ..).mpr g))))
    rwa [offB x b]
  intro x
  by_cases b : x ∈ strip M e
  · obtain ⟨⟨y, u⟩, rfl⟩ := strip_subset M e b
    rw [onB]
    exact mt (strip_rise M d y (l.f 1 u)).mp (not_le.mpr (nex u))
  rw [offB x b]
  exact fun g => b (strip_mono M h.le g)

end CollarPush

namespace CollarTrim

open CollarPush
variable {n : ℕ} {A : OpenManifold n} {M : CollaredPiece n} (c : CollarTrim A M)

lemma interiorDomain : (strip M c.depth)ᶜ ⊆ c.inside :=
  fun _ g y t h k => (g ⟨(y, t), k, h.symm⟩).elim

lemma in_rise (y t) :
    M.body.innerCollar (y, t) ∈ c.inside ↔ (t.val ≤ c.depth.val → y ∈ range c.boundaryMap) := by
  change M.body.inner.f _ ∈ c.retained ↔ _
  rw [M.body.map_innerCollar]
  exact c.retained_iff ..

lemma isotopy : ∃ p : EmbeddingIsotopy M.inside.toOpenManifold, p.CompressesTo c.inside := by
  obtain ⟨e, h, l⟩ := exists_between c.depth.prop.2
  obtain ⟨p, -, d, g⟩ := exists_push M (d := c.depth) (e := ⟨e, c.depth.prop.1.trans h.le, l⟩) h
  refine ⟨p, ?_, fun x => c.interiorDomain (d.into x)⟩
  intro t x a
  by_cases b : x ∈ strip M c.depth
  · obtain ⟨⟨y, u⟩, rfl⟩ := strip_subset M _ b
    obtain ⟨v, r⟩ := g t y u
    rw [r]
    exact (c.in_rise ..).mpr fun _ => (c.in_rise ..).mp a ((strip_rise ..).mp b)
  exact c.interiorDomain (d.maps t b)

lemma compresses : c.incl.inside.Compresses :=
  let ⟨p, d⟩ := c.isotopy
  EmbeddingIsotopy.compresses _ p (by rw [show range c.incl.inside.f = c.inside from Set.ext fun _ =>
    ⟨by rintro ⟨x,rfl⟩; exact x.prop,fun h => ⟨⟨_,h⟩,rfl⟩⟩]; exact d)

end CollarTrim

end

end OAI.Geometry.Manifold.Collars
