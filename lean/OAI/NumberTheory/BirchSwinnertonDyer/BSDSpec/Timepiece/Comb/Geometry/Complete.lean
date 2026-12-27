module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic

/-!
# Depth completeness in a zone

For series supported on a zone whose nonnegative-total portion has a uniform
lower bound in each coordinate, we can glue coherent approximations to
arbitrarily high total exponent.

The condition on the zone holds in particular in the two important cases
of one variable and of a strip in two variables.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry

open scoped Classical
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM BSD.P3.Radial Filter

variable {I : Type} [Fintype I] {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
  (D : Geometry I X)

private lemma witness {u : Series I X} {p : (I → ℝ) → Prop} {m : Cell I}
    (h : ∀ᶠ x in D.supp u, p x) (hne : u m ≠ 0) :
    ∃ x ∈ cell D.c m, p x := by
  by_contra! k
  have h' : ∀ᶠ x in D.supp u, x ∉ cell D.c m :=
    h.mono (fun x hx hm => k x hm hx)
  rw [D.outside, D.cut_cell, LM.act_delta] at h'
  apply hne
  simpa using congrArg (Series.eval m) h'

theorem complete_depth (s : Zone I) (low : ∃ a, ∀ x ∈ s, 0 ≤ total x → a ≤ x)
    (u : ℝ → Series I X) (supp : ∀ t, ∀ᶠ x in D.supp (u t), x ∈ s)
    (coherent : ∀ a b, a ≤ b → D.Depth (u b - u a) a) :
    ∃ v, (∀ᶠ x in D.supp v, x ∈ s) ∧ ∀ t, D.Depth (v - u t) t := by
  -- A common lower bound for all approximations at nonnegative t.
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := (u 0).exists_above
  have above (t) (ht : 0 ≤ t) : (u t).Above (address D.c a ⊓ b) := by
    have diff : (u t - u 0).Above (address D.c a) := by
      have hs : ∀ᶠ x in D.supp (u t - u 0), x ∈ s := by
        rw [D.zone, map_sub, (D.zone.mp (supp t)), (D.zone.mp (supp 0))]
      intro m hne
      obtain ⟨x, hx, xs, xt⟩ := witness D (hs.and (coherent 0 t ht)) hne
      rw [← (mem_cell_iff_address D.pos).mp hx]
      exact address_mono D.pos (ha x xs xt)
    simpa only [sub_add_cancel] using
      (diff.mono inf_le_left).add (hb.mono inf_le_right)

  -- Read a stabilized coefficient in each cell.
  have late (m) : ∃ t : ℝ, 0 ≤ t ∧ ∀ z ≥ t, u z m = u t m := by
    let d := ∑ i, ((m i : ℝ) + 1) * D.c i
    refine ⟨max 0 (d + 1), le_max_left _ _, ?_⟩
    intro z hz
    rw [← sub_eq_zero, ← Series.sub_apply]
    by_contra hne
    obtain ⟨x, hx, ht⟩ := witness D (coherent _ z hz) hne
    have h : total x ≤ d := by
      rw [total_apply]
      exact Finset.sum_le_sum fun i _ => (mem_cell.mp hx i).2.le
    linarith [le_max_right 0 (d + 1)]
  choose y hy stabilize using late
  let v : Series I X :=
    { coeff m := u (y m) m
      orthant := ⟨_, fun m => above (y m) (hy m) m⟩ }

  -- Support and depth pass cellwise to v.
  refine ⟨v, D.zone.mpr ?_, fun t => D.depth_iff.mpr ?_⟩
  · ext m
    have eq := congrArg (Series.eval m) (D.zone.mp (supp (y m)))
    simpa only [Series.eval_apply, D.act_cut, v] using eq
  · ext m
    have eq := congrArg (Series.eval m)
      (D.depth_iff.mp (coherent t (max t (y m)) (le_max_left ..)))
    simpa only [Series.eval_apply, D.act_cut, Series.sub_apply, v,
      stabilize m _ (le_max_right t _)] using eq

theorem complete_pair (D : Geometry Bool X) (leaf : Bool) (lo hi : ℝ)
    (u : ℝ → Series Bool X)
    (supp : ∀ t, ∀ᶠ x in D.supp (u t), x ∈ slab (ax leaf) lo hi)
    (coherent : ∀ a b, a ≤ b → D.Depth (u b - u a) a) :
    ∃ v, (∀ᶠ x in D.supp v, x ∈ slab (ax leaf) lo hi) ∧ ∀ t, D.Depth (v - u t) t := by
  refine D.complete_depth _ ?_ u supp coherent
  refine ⟨fun i => if i = leaf then lo else -hi, fun x hx ht i => ?_⟩
  obtain ⟨hl, hu⟩ : x leaf ∈ Set.Ico lo hi := mem_slab.mp hx
  simp [total_apply] at ht
  dsimp only
  split
  · subst i; exact hl
  · cases i <;> cases leaf <;> first | contradiction | linarith

theorem complete_unary (D : Geometry Unit X) (u : ℝ → Series Unit X)
    (coherent : ∀ a b, a ≤ b → D.Depth (u b - u a) a) :
    ∃ v, ∀ t, D.Depth (v - u t) t := by
  have low : ∃ a, ∀ x ∈ (⊤ : Zone Unit), 0 ≤ total x → a ≤ x :=
    ⟨0, fun _ _ h _ => by simpa [total_apply] using h⟩
  obtain ⟨v, -, hv⟩ := D.complete_depth _ low u
    (fun _ => .of_forall fun _ => trivial) coherent
  exact ⟨v, hv⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry
