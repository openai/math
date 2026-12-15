module
public import OAI.NumberTheory.Beal.Cone.Wire
public import OAI.NumberTheory.Beal.Cone.Hold
import OAI.NumberTheory.Beal.Cone.Slide

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
variable {a : Plane}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}

private abbrev mixed (b : Body L X) (c : Body L Y) (f : X → Y) (p : Plane) :
    Body L (X × Y) :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p (fun x => x.2 - f x.1)

/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
private theorem anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p z : Plane} (e : a + z = p) :
    (mixed b (c.shift z) f p).ord = (b + tap L p f).ord + c.ord := by
  have h := hc.shift z
  rw [shift_tap,e] at h
  have k := (h.comap Prod.snd).left (b.comap Prod.fst)
  rw [comap_tap,Function.id_comp] at k
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod (hb.add_right _) (h.sep (sep_tap _)), ord_shift]
  intro x y he; simp [he]

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
private theorem two_anchors (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p : Plane} {r : ℝ} (hr : 1 < r) (hc' : Holds c (tap L (p - r • (p-a)) id)) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  let t := r⁻¹
  let z := r • (p-a)
  have hr0 : 0 < r := one_pos.trans hr
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hr
  have hs : Slide t (mixed b c f p) (mixed b (c.shift z) f p)
      (mixed b (c.shift (p-a)) f p) := by
    have k := (Slide.refl c (t := t)).shift 0 z
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at k
    exact ((Slide.refl _).add (k.comap Prod.snd)).add (.refl _)
  have h := slide_ord hs ⟨(inv_pos.mpr hr0).le,ht.le⟩
  rw [anchor hb hc f (by abel), anchor hb hc' f (sub_add_cancel p z)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linear_combination h

/-- Supply a nearby second anchor at arbitrarily low cost. -/
private theorem one_anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    (p : Plane) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep (sep_tap _)
  let q (r : ℝ) := p - r • (p-a)
  have ht : Tendsto q (𝓝[>] 1) (𝓝 a) := by
    have h : Continuous q := by unfold q; fun_prop
    simpa [q] using h.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  have ht' := ((tendsto_const_nhds (x := a)).dist ht).mul_const (Real.log (Nat.card Y))
    |>.const_add (mixed b c f p).ord
  rw [dist_self,zero_mul,add_zero] at ht'
  refine ge_of_tendsto ht' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L (q r) (id : Y → Y)
  refine (add_le_add le_rfl (ord_mono kc (c.le_add d))).trans ?_
  refine (two_anchors hb (hc.right d) f hr (holds_tap.left _)).trans ?_
  have hs : (mixed b c f p).Sep := (hb.prod kc).add_right _
  have e (v : Body L Y) :
      mixed b c f p + v.comap Prod.snd = mixed b (c+v) f p := by
    unfold mixed
    rw [comap_add, add_right_comm (_ + _), add_assoc (b.comap Prod.fst)]
  have k := frame_tap id a (q r) Prod.snd _ hs
  rwa [e,e,hc.eq] at k

/-- Extra tap cost on first body is bounded by the cost of shearing a
second body and tapping the second coordinate. -/
theorem mixing (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y) (p : Plane) :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : X × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e : X × Y ≃ X × Y :=
    { toFun := fun x => (x.1, f x.1 + x.2)
      invFun := fun x => (x.1, x.2 - f x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have h := one_anchor hb hc f p
  rw [← ord_equiv (mixed ..) e] at h
  simpa [mixed,e,Function.comp_def] using h

private theorem ord_tap_group {f : X → Y} {S : Finset Plane} (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (p : Plane) :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width (insert p S) - Flat.width S) * Real.log (Nat.card Y) := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb (holds_taps.at_mem ha) f p
  have k := h.comap (Prod.fst : X × Y → X)
  rw [comap_taps] at k
  have hi := Finset.insert_nonempty p S
  have e : taps L S (@Prod.snd X Y) + tap L p Prod.snd =
      (taps L (insert p S) id).comap Prod.snd := by
    rw [comap_taps,Function.id_comp,taps_insert,add_comm]
  rw [ord_taps L Y ⟨a,ha⟩, comap_taps, Function.id_comp,
    k.swap (g' := Prod.snd) ?_,add_assoc,e,
    ord_prod hb (sep_taps hi),ord_taps L Y hi] at h'
  · linear_combination h'
  · intro x y he
    simp [show f x.1 = f y.1 from he]
end

variable {f : X → Y} {S : Finset Plane}

/-- Width increment bound. With a nonempty set S of sites already tapping f,
adding copies on T costs at most the width increase times log alphabet size. -/
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card Y) := by
  have : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  let := Fintype.ofFinite Y
  have : NeZero (Fintype.card Y) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin Y).addCommGroup
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T _ ih =>
    rw [taps_insert,add_comm (tap ..),← add_assoc,Finset.union_insert]
    have k := ord_tap_group (hb.add_right (taps L T f)) (hs.mono (Finset.subset_union_left
      (s₂ := T))) ((h.right _).union (holds_taps.left _)) p
    linear_combination k + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card (Set.range f)) := by
  have e (T) : taps L T f = taps L T (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [e] at h ⊢
  exact ord_taps_le hb hs h T

end OAI.NumberTheory.Beal.Cone.Proof
