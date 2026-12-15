module
public import OAI.NumberTheory.Beal.Cone.Rear
public import OAI.NumberTheory.Beal.Cone.Mix

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type}

theorem Holds.trans {b c d : Body L X} (h : Holds b c) (k : Holds c d) : Holds b d :=
  h.mono ((le_add_of_nonneg_left c.nonneg).trans k)

/-- Add several increments successively. The hypothesis allows an extra summand
during each increase (e.g., already includes earlier increments). -/
theorem price_add_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c) + d i) :
    price (b + ∑ i, v i) ≤ price b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (v i),← add_assoc,
      add_comm (d i),← add_assoc]
    exact (h i _).trans (add_le_add ih le_rfl)

theorem price_free_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c)) :
    price (b + ∑ i, v i) ≤ price b := by
  simpa using price_add_sum price b (v := v) (d := fun _ => 0)
    (fun i c => by simpa using h i c)

theorem taps_le_sum [Finite X] {ι : Type} [Fintype ι] {Z : ι → Type} {f : X → Y}
    (g : ∀ i, X → Z i) (h : ∀ x y, (∀ i, g i x = g i y) → f x = f y) (S : Finset Plane) :
    taps L S f ≤ ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  exact view_mono L (fun _ _ _ k ha => h _ _ (fun i => k i ha))

abbrev coord (R : Rows X) (i : R.ι) (x : X) := R.equiv x i

variable [Finite X]

theorem back_sum (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) = ∑ i, taps L (tail (R.tag i) r) (coord R i) := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl (fun _ _ => map_taps ..)

theorem holds_back (L : PriceModel) (R : Rows X) (r : ℝ) (i : R.ι) :
    Holds (view L (R.backs r)) (taps L (tail (R.tag i) r) (coord R i)) := by
  rw [back_sum]
  exact Holds.in_sum (v := fun i => taps L (tail (R.tag i) r) (coord R i)) (i := i)
    holds_taps (Finset.mem_univ i)

variable [Nonempty X]

/-- Exact price of full taps with backs. -/
theorem ord_backed_taps (L : PriceModel) (R : Rows X) (S : Finset Plane) (r : ℝ) :
    ((taps L S id).backed R r).ord =
      ∑ i, Flat.width (S ∪ tail (R.tag i) r) * Real.log (Nat.card (R.α i)) := by
  let T i := S ∪ tail (R.tag i) r
  let c i := taps L (T i) (id : R.α i → _)
  have ht i : (T i).Nonempty := (tail_ne ..).mono Finset.subset_union_right
  have he : (taps L S id).backed R r =
      (∑ i, (c i).comap (fun x : ∀ i, R.α i => x i)).comap R.equiv := by
    rw [backed,taps_split (coord R) (f := id) (fun x y =>
      R.equiv.injective.eq_iff.symm.trans funext_iff),
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← taps_union,comap_comap]
    simp only [c,comap_taps]; rfl
  rw [he,ord_equiv,ord_pi (b := c) (fun i => sep_taps (ht i))]
  exact Finset.sum_congr rfl (fun i _ => ord_taps _ _ (ht i))

theorem ord_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r) :
    ((tap L 0 id).backed R r).ord = r * R.base := by
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]

section
variable {b : Body L X} [Finite Y] {R : Rows Y} {r : ℝ}

/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem free_rear {f : X → Y} (hr : 0 ≤ r) (hb : b.Sep)
    (h : Holds b ((view L (R.backs r)).comap f))
    {I : Sector} {g : Y → Z} (hg : R.env.Typed I g) :
    (b + taps L (tail I r) (g ∘ f)).ord ≤ b.ord := by
  let v (i : {i // R.tag i ≤ I}) := coord R i ∘ f
  refine (ord_mono (hb.add_right _) (add_le_add le_rfl
    (taps_le_sum v (fun _ _ k => hg (fun i hi => k ⟨i,hi⟩)) _))).trans ?_
  refine price_free_sum ord b (fun i c => ?_)
  have k := (h.trans ((holds_back L R r i).comap f)).right c
  rw [comap_taps] at k
  simpa [width_tail_union hr i.2,v] using
    ord_taps_image (hb.add_right c) (tail_ne ..) k (tail I r)
end

variable [Finite Y] [Nonempty Y] {R : Rows X} {R' : Rows Y}
variable {e : X ≃ Y} {r : ℝ}

omit [Nonempty Y] in
private theorem le_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    (b.backed R' r).ord ≤ ((b.comap e).backed R r).ord := by
  let c := (b.comap e).backed R r
  let d := (view L (R'.backs r)).comap e
  have hle : (b.backed R' r).comap e ≤ c + d := by
    rw [backed,comap_add]; exact add_le_add (le_add ..) le_rfl
  rw [← ord_equiv (b.backed R' r) e]
  refine (ord_mono ((sep_backed ..).comap e.injective) hle).trans ?_
  simp only [d,back_sum,comap_sum,comap_taps]
  refine price_free_sum ord c (fun i s => ?_)
  have hc : c.Sep := sep_backed ..
  have h : Holds (c+s) ((view L (R.backs r)).comap id) := by
    rw [comap_id]
    exact (holds_view.left _).right s
  have hg : R.env.Typed (R'.tag i) (coord R' i ∘ e) :=
    fun _ _ k => he.local k i le_rfl
  simpa only [Function.comp_id] using free_rear hr (hc.add_right s) h hg

theorem ord_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    ((b.comap e).backed R r).ord = (b.backed R' r).ord := by
  refine le_antisymm ?_ (le_iso he b hr)
  simpa using le_iso he.symm (b.comap e) hr

/-- The stage at scale r. -/
@[expose] def stage (b : Body L X) (R : Rows X) (r : ℝ) :=
  (b.backed R r).ord - r * R.base

theorem stage_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    stage (b.comap e) R r = stage b R' r := by
  have ee : (tap L 0 id).comap e = tap L 0 id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => e.injective.eq_iff)
  rw [stage,stage, ord_iso he b hr, ← ord_std L R hr, ← ee,
    ord_iso he _ hr, ord_std _ _ hr]

end OAI.NumberTheory.Beal.Cone.Proof
