module
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Stitch
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Roast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt HChannel

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
    {I J B C D P : Obj.{0}}

theorem Split.tail_tr {x y u v : V.Pt} (h : Split u v x) (k : Split u v y) (a) :
    (x+u).tail (y+u) a = x.tail y a := by
  have t := tail_translation x y u a
  rw [h.d_tr k] at t; cash

open Tree in
private theorem plug (d k : ℕ) :
    (uniform d).append (uniform k) = uniform (d+k) := by
  induction d with
  | zero => rw [zero_add]; rfl
  | succ d ih =>
    rw [Nat.succ_add]
    exact congrArg (Tree.cons half) ih

private theorem clock_tree : tree = ★[d := tickDepth](Tree.uniform d) := by
  unfold tree trees tickDepth
  standardize; exact plug ..

@[internal] private def bulbs (f : I ⟶ᵢ ℝˢ) : ℕˢ ⟶ᵢ Vec I :=
  opack fun j => bulb (screen f j)

private theorem bulbs_val (f : I ⟶ᵢ ℝˢ) (j) :
    bulbs f j = bulb (screen f j) := by standardize; rfl

private theorem bulbs_box (f : I ⟶ᵢ ℝˢ) (j : ℕˢ) (_ : j < 2^tickDepth) :
    InBox (bulbs f j) := by rw [bulbs_val]; exact bulb_inBox _

@[internal] private def hue (f : I ⟶ᵢ ℝˢ) := roast tickDepth (bulbs f)

private theorem hue_box (f : I ⟶ᵢ ℝˢ) : InBox (hue f) := roast_box _ (bulbs_box f)

private theorem hue_temp (f : I ⟶ᵢ ℝˢ) (i : I) :
    temp (f i) = gain * hue f i := by
  rw [temp_eq]
  have h := clock_tree
  standardize with h
  rw [h]

variable [fi : HFinite I]

theorem Wick.dsq {g : Gourd E V} {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (w : Wick g X Y) {a b : Vec I} (ha : InBox a) (hb : InBox b) :
    ((w.run a).d (w.run b)).val ^ 2 =ₐ[topS.v]
      W * hsum fun i => (a i - b i) ^ 2 * hH (coord X i) := by
  let cost (s t : Vec I) := W * hsum fun i => s i * t i * hH (coord X i)
  suffices ((w.run a).d (w.run b)).val ^ 2 =ₐ[topS.v]
      cost a a + cost b b - 2*cost a b by
    convert this using 1
    standardize with fi
    simp only [FMeasure.eval_count, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold cost
  have h := d_sq (w.run a) (w.run b)
  rw [← pair_self, ← pair_self, w.pair ha ha, w.pair hb hb, w.pair ha hb] at h
  rtrop [w.sum_mod ha ha,w.sum_mod hb hb,w.sum_mod ha hb]

namespace Console

variable {z : Packet E ⟶ᵢ I ⟶ᵢ B} {y : Packet E ⟶ᵢ C}

variable {c : Console E V} (w : Wick c.toGourd (pureRay z) (halo y)) {k : Keys E}
variable [Oven V]

private theorem brew (t : Tunes k y) (f : I ⟶ᵢ ℝˢ) :
    c.tint k z f = c.rise k + w.run (hue f) := by
  unfold hue tint rise word
  rw [← w.roast tick_ok _ (by legal)
    (fun j hj _ a => Quarry.Warm.split (c.warm_leaf (t.1.ok _ hj) (t.2 _ hj)) w a) _ (bulbs_box f)]
  congr 1; funext j
  rw [bulbs_val,w.bulb,Quarry.beam]
  congr 2
  standardize; rfl

private theorem brew_split (t : Tunes k y) (f : I ⟶ᵢ ℝˢ) :
    Split (w.run (hue f)) (w.run (minus (hue f))) (c.rise k) :=
  Quarry.Warm.split (c.warm_word t.1 t.2) w (hue_box f)

variable [fb : HFinite B] [nb : Nonempty B]

theorem Foil.tint_close {l : Keys E} {f : I ⟶ᵢ ℝˢ}
    (h : c.Foil z f l) (a : WideArrow y) (ind : hIndep z y) (t : Tunes k y) :
    ((c.rise (jointKeys k l)).d (c.tint k z f)).val ≺ U^519 := by
  obtain ⟨j,hj,r⟩ := worse_d tick_ok (f:=fun j => c.leaf (jointKeys k l j))
    (g:=fun j => c.leaf (k j) + c.beam (face z (screen f j))) (by legal) (by legal)
  change (c.rise _).d (c.tint _ _ _) ≤ _ at r
  rw [jointKeys_val] at r
  rtrop [h.cover a ind (t.1.ok j hj) (t.2 j hj) hj,d_nonneg (c.rise (jointKeys k l)) (c.tint k z f)]

variable (c)

omit [Oven V] in
private theorem upure (h : Ferric z) : hUniform (pureRay z) := by
  have u := h.uniform
  standardize with fi fb nb u
  exact Uniform.fst.comp (Uniform.fst.comp u)

omit [Oven V] in
private theorem ferric_wick (h : Ferric z) (a : WideArrow y) (ind : hIndep z y) :
    Nonempty (Wick c.toGourd (pureRay z) (halo y)) :=
  c.gold.wick (by trop [h.count]) h.idx (independent_halo ind)
    (upure h).mutual (pure_wide h.wide) (halo_wide a) h.alpha

theorem tint_peel (h : Ferric z) (a : WideArrow y) (ind : hIndep z y) (f : I ⟶ᵢ ℝˢ) :
    ∃ u v, ∀ k, Tunes k y →
      c.tint k z f = c.rise k + u ∧ Split u v (c.rise k) := by
  obtain ⟨w⟩ := ferric_wick c h a ind
  exact ⟨_,_,fun _ t => ⟨brew w t f, brew_split w t f⟩⟩

theorem tint_brim (h : Ferric z) (a : WideArrow y) (ind : hIndep z y)
    (t : Tunes k y) (f g : I ⟶ᵢ ℝˢ) :
    Brim (c.tint k z f) (c.tint k z g) (screenCost B f g) := by
  obtain ⟨w⟩ := ferric_wick c h a ind
  have l := brew_split w t f; have r := brew_split w t g
  have p := hue_box f; have q := hue_box g; have s := w.self_split p q
  rw [brew w t, brew w t]
  constructor
  · rw [l.d_offset r s]
    convert w.dsq p q using 1
    have e (i : I) := ((upure h).coord i).H_eq
    have e₁ := hue_temp f; have e₂ := hue_temp g
    have e₃ := gain_sq
    standardize with fi e e₁ e₂ e₃
    simp only [FMeasure.eval_count, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [e,e₁,e₂,← e₃]; ring
  · intro k; rw [l.d_offset r s,l.tail_offset r s,w.tail p q]

theorem tint_const (h : Ferric z) (a : WideArrow y) (ind : hIndep z y)
    (t : Tunes k y) {f : I ⟶ᵢ ℝˢ} {X : Packet E ⟶ᵢ D}
    (e : ∀ j < 2^tickDepth, hSame X (face z (screen f j))) :
    c.tint k z f = c.rise k + c.beam X := by
  have e₀ := c.beam_same (e 0 (by standardize; positivity))
  obtain ⟨_,_,w⟩ := c.beam_span (ind.of (factors_face z (screen f 0)) (.refl _))
    (h.wide_face _) a
  rw [e₀,tint,rise,word,← bake_translate tick_ok (by legal)
    (fun j hj => (w _ (c.warm_leaf (t.1.ok j hj) (t.2 j hj))).1)]
  exact bake_congr (by legal) (by legal) fun j hj => by rw [← c.beam_same (e j hj),e₀]
