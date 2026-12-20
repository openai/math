module
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Exchange
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.Order
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.BSD.C04.Wall.Lexact
import Mathlib.Analysis.Convex.Continuous
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Convexity from pencils

An exact pencil for an equal positive thickness on two alternate walls gives
midpoint convexity of object length along the cost line. With an upper bound
on downsets we obtain monotonicity and convexity on each such line and hence
joint continuity, since cost directions span.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Set Filter Topology
namespace OAI.NumberTheory.BSD.C05

/-- Midpoint convexity. -/
@[expose] def Mid (g : ℝ → ℝ) : Prop :=
  ∀ x y z, x + z = y + y → g y + g y ≤ g x + g z

namespace Mid

variable {g : ℝ → ℝ}

theorem of_step (h : ∀ x d, 0 < d → g (x+d) + g (x+d) ≤ g x + g (x+d+d)) : Mid g := by
  intro x y z e
  rcases lt_trichotomy x y with l | rfl | l
  · have H := h x (y-x) (by cash)
    rw [show x + (y-x) = y by cash, show y + (y-x) = z by cash] at H
    exact H
  · obtain rfl : z = x := by cash
    exact le_rfl
  · have H := h z (y-z) (by cash)
    rw [show z + (y-z) = y by cash, show y + (y-z) = x by cash, add_comm (g z)] at H
    exact H

/-- If each element is dominated by the average of another element and c,
then all elements ≤ c (in a bounded set). -/
private theorem maximum {α : Type*} {f : α → ℝ} {s : Set α} {c : ℝ}
    (hb : BddAbove (f '' s))
    (h : ∀ x ∈ s, ∃ y ∈ s, f x + f x ≤ c + f y)
    {x} (hx : x ∈ s) : f x ≤ c := by
  let m := sSup (f '' s)
  have hm : m ≤ (c + m) / 2 := by
    refine csSup_le ⟨_, mem_image_of_mem f hx⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb', h'⟩ := h a ha
    have : f b ≤ m := le_csSup hb (mem_image_of_mem f hb')
    cash
  have : f x ≤ m := le_csSup hb (mem_image_of_mem f hx)
  cash

theorem le_at (h : Mid g) {x y} (hxy : x ≤ y) (hb : BddAbove (g '' Iic y)) : g x ≤ g y :=
  maximum hb (fun z (hz : z ≤ y) =>
    ⟨z+z-y, mem_Iic.mpr (by cash), h _ _ _ (by cash)⟩) hxy

theorem monotone (h : Mid g) (hb : ∀ y, BddAbove (g '' Iic y)) : Monotone g :=
  fun _ _ le => h.le_at le (hb _)

theorem constant (h : Mid g) (hb : BddAbove (range g)) (x y) : g x = g y := by
  have hall (v c) : g v ≤ g c :=
    maximum (s := univ) (f := g) (c := g c) (x := v) (by simpa using hb)
      (fun z _ => ⟨z+z-c, trivial, h _ _ _ (by cash)⟩) trivial
  exact le_antisymm (hall x y) (hall y x)

theorem convex (h : Mid g) (hm : Monotone g) : ConvexOn ℝ univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain rfl : b = 1-a := by cash
  -- Apply maximum to the deviation from the chord.
  let p (t : ℝ) := t*x + (1-t)*y
  let f (t : ℝ) := g (p t) - (t*g x + (1-t)*g y)
  have h0 : f 0 = 0 := by simp [f,p]
  have h1 : f 1 = 0 := by simp [f,p]
  have hmid : Mid f := by
    intro s t u e
    have H := h (p s) (p t) (p u) (by unfold p; cash)
    unfold f
    cash
  change g (p a) ≤ _
  rw [smul_eq_mul, smul_eq_mul, ← sub_nonpos]
  change f a ≤ 0
  apply maximum (s := Icc (0 : ℝ) 1) _ _ (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, by cash⟩)
  · use g (max x y) - min (g x) (g y)
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    exact sub_le_sub (hm (by unfold p; cash)) (by cash)
  · rintro t ⟨ht, ht'⟩
    rcases le_total (t+t) 1 with hle | hge
    · exact ⟨t+t, ⟨by cash, hle⟩, h0 ▸ hmid 0 t (t+t) (by cash)⟩
    · exact ⟨t+t-1, ⟨by cash, by cash⟩, h1 ▸ hmid 1 t (t+t-1) (by cash)⟩

end Mid

/-! ### Continuity lemma -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An increment tending to zero in one direction can be added to an
increment under which f already tends to the value at each basepoint. -/
private theorem tends_add (f : E → ℝ) (v : E)
    (hm : ∀ x, Monotone (fun t : ℝ => f (x + t • v)))
    (hc : ∀ x, Continuous (fun t : ℝ => f (x + t • v)))
    {α : Type*} {l : Filter α} {u : α → E} {r : α → ℝ}
    (hu : ∀ x, Tendsto (fun i => f (x + u i)) l (𝓝 (f x)))
    (hr : Tendsto r l (𝓝 0)) (x) :
    Tendsto (fun i => f (x + (r i • v + u i))) l (𝓝 (f x)) := by
  have ht : Tendsto (fun t : ℝ => f (x + t • v)) (𝓝 0) (𝓝 (f x)) := by
    simpa using (hc x).tendsto 0
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht0, hat⟩ : ∃ t < (0 : ℝ), a < f (x + t • v) :=
      (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin)
        ((ht.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds ha))).exists
    filter_upwards [hr.eventually (eventually_gt_nhds ht0),
      (hu (x + t • v)).eventually (eventually_gt_nhds hat)] with i hi hx
    rw [add_right_comm] at hx
    rw [← add_assoc, add_right_comm]
    exact hx.trans_le (hm _ hi.le)
  · obtain ⟨t, ht0, htb⟩ : ∃ t > (0 : ℝ), f (x + t • v) < b :=
      (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
        ((ht.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hb))).exists
    filter_upwards [hr.eventually (eventually_lt_nhds ht0),
      (hu (x + t • v)).eventually (eventually_lt_nhds htb)] with i hi hx
    rw [add_right_comm] at hx
    rw [← add_assoc, add_right_comm]
    exact lt_of_le_of_lt (hm _ hi.le) hx

variable [FiniteDimensional ℝ E]

/-- Joint continuity from continuity and monotonicity on lines in spanning directions. -/
theorem continuous_of_lines (f : E → ℝ) (S : Set E) (h : Submodule.span ℝ S = ⊤)
    (hm : ∀ v ∈ S, ∀ x, Monotone (fun t : ℝ => f (x + t • v)))
    (hc : ∀ v ∈ S, ∀ x, Continuous (fun t : ℝ => f (x + t • v))) :
    Continuous f := by
  classical
  obtain ⟨κ, b, hb⟩ : ∃ (κ : Type _) (b : Module.Basis κ ℝ E), range b ⊆ S :=
    ⟨_, _, Module.Basis.ofSpan_subset h.ge⟩
  let := FiniteDimensional.fintypeBasisIndex b
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht (s : Finset κ) (z : E) :
      Tendsto (fun y => f (z + ∑ i ∈ s, b.coord i (y-x) • b i)) (𝓝 x) (𝓝 (f z)) := by
    induction s using Finset.induction_on generalizing z with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hS := hb (mem_range_self i)
      apply tends_add _ _ (hm _ hS) (hc _ hS) ih
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_self, map_zero] using
        ((b.coord i).continuous_of_finiteDimensional.comp
          (continuous_id.sub (continuous_const (y := x)))).tendsto x
  simpa only [ContinuousAt, Module.Basis.coord_apply, b.sum_repr, add_sub_cancel] using ht Finset.univ x

end Continuity

variable {ι : Bool → Type}

/-- Midpoint convex on each wall line. -/
@[expose] def DMid (F : DWidth ι → ℝ) : Prop :=
  ∀ (U : DWidth ι) (w : DWall ι), Mid (fun t : ℝ => F (U + t • w.cost))

/-- Convex and monotone on each wall line. -/
structure DConvex (F : DWidth ι → ℝ) : Prop where
  cost (U : DWidth ι) (w : DWall ι) : ConvexOn ℝ univ (fun t : ℝ => F (U + t • w.cost))
  mono_cost (U : DWidth ι) (w : DWall ι) : Monotone (fun t : ℝ => F (U + t • w.cost))

variable {F : DWidth ι → ℝ}

theorem DConvex.limit {α : Type*} {l : Filter α} [l.NeBot] {G : α → DWidth ι → ℝ}
    (h : ∀ᶠ i in l, DConvex (G i))
    (ht : ∀ W, Tendsto (fun i => G i W) l (𝓝 (F W))) : DConvex F where
  cost U w := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb e
    exact le_of_tendsto_of_tendsto (ht _) (((ht _).const_smul a).add ((ht _).const_smul b))
      (h.mono fun _ hi => hi.cost U w |>.2 hx hy ha hb e)
  mono_cost U w _ _ hxy :=
    le_of_tendsto_of_tendsto (ht _) (ht _) (h.mono fun _ hi => hi.mono_cost U w hxy)

theorem DConvex.mid (h : DConvex F) : DMid F := by
  intro U w x y z e
  have H := (h.cost U w).2 (mem_univ x) (mem_univ z)
    (show (0:ℝ) ≤ 1/2 by cash) (show (0:ℝ) ≤ 1/2 by cash) (by cash)
  rw [show (1/2:ℝ) • x + (1/2:ℝ) • z = y by simp only [smul_eq_mul]; cash] at H
  simp only [smul_eq_mul] at H
  cash

variable [∀ b, Finite (ι b)]

theorem DConvex.continuous (h : DConvex F) : Continuous F := by
  apply continuous_of_lines _ _ (DWidth.span_cost _)
  · rintro _ ⟨w, rfl⟩ x
    exact h.mono_cost x w
  · rintro _ ⟨w, rfl⟩ x
    exact continuousOn_univ.mp ((h.cost x w).continuousOn isOpen_univ)

theorem DMid.dconvex (h : DMid F) (hb : ∀ W, BddAbove (F '' Iic W)) : DConvex F := by
  have hm (U) (w : DWall ι) : Monotone (fun t : ℝ => F (U + t • w.cost)) := by
    apply (h U w).monotone
    intro y
    refine (hb (U + y • w.cost)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨U + t • w.cost, mem_Iic.mpr (add_le_add le_rfl ?_), rfl⟩
    rw [← sub_nonneg, ← sub_smul]
    exact fun b => smul_nonneg (sub_nonneg.mpr (show t ≤ y from ht)) (w.cost_nonneg b)
  exact ⟨fun U w => (h U w).convex (hm U w), hm⟩

theorem DMid.constant (h : DMid F) (hb : BddAbove (range F)) (U V) : F U = F V := by
  refine DWidth.constant F (fun W w t _ => ?_) U V
  simpa using (h W w).constant (hb.mono (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩)) t 0

/-! ### Pencils -/

variable {M : MarkAlg} {C : Stage}

/-- A pencil supplies each midpoint inequality. -/
theorem DMid.of_pencils {X : DWidth ι → C.Obj} (op : FLbl M ι → GOp X X)
    (hd : ∀ a, (op a).deg = a.deg)
    (hp : ∀ {a b}, a.Pencil b → (op a).Lex (op b)) :
    DMid (fun W => (X W).vol) := by
  intro U w
  refine Mid.of_step fun x d h => ?_
  obtain ⟨w', hw⟩ := w.exists_alt
  apply (hp (.wall hw h h)).vol_le
  · rw [hd, FLbl.deg_wall _ h.le, add_smul, add_assoc]
  · rw [hd, FLbl.deg_wall _ h.le, ← hw.cost, add_smul, add_assoc]
  · rw [hd, FLbl.deg_wall _ h.le, ← hw.cost, add_assoc, ← add_smul]

theorem Rep.Pencils.mid {ok} {d : Diagram M ι ok C} (hd : d.Pencils) (f) :
    DMid (fun W => (d.cell f W).vol) :=
  .of_pencils (d.op f) (fun _ => rfl) (hd f)

end OAI.NumberTheory.BSD.C05
