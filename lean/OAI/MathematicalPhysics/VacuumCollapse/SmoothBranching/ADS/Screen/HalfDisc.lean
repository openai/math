module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Half-disc tests

To test a price on a disc it suffices to test a half-disc: along
an arc, use the Gauss point for the arc and its reflection
simultaneously.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HalfDisc

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] {p q : ℝ}

theorem mirror {f : K → A} (hf : Arc f)
    (h : ∀ t ∈ delta, t ≠ 0 → Price p (f t) ∨ Price p (f (-t))) :
    ∀ t ∈ delta, Price p (f t) := by
  let g : Bool → K → A := fun
    | false, t => f t
    | true, t => f (-t)
  have hg (b) : Arc (g b) := by
    cases b
    · exact hf
    · exact hf.hol (.neg .id) fun _ hu => High.neg hu
  intro t ht
  obtain ⟨q, hq, ht⟩ := ht
  obtain ⟨u, hu, test⟩ := arc_exists_test hg hq
  rcases h u (hu.price.high hq) hu.ne_zero with hp | hp
  · exact test false p hp t ht
  · rw [← neg_neg t]
    exact test true p hp (-t) ht.neg

section Disc

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]

theorem disc_price {f : E → A} {x} (hf : Hol f (disc q x))
    (h : ∀ v, High q v → Price p (f (x + v)) ∨ Price p (f (x - v))) :
    ∀ y ∈ disc q x, Price p (f y) := by
  intro y hy
  obtain ⟨r, hr, hp⟩ := mem_disc.mp hy
  let v := (mon (r - q))⁻¹ • (y - x)
  have hv : Price q v := by
    have e : -(r - q) + r = q := by ring
    simpa only [e] using (ExactPrice.mon (r - q)).inv.price.smul hp
  have hm (t) (ht : t ∈ delta) : High q (t • v) := by
    simpa using High.smul_price ht hv
  have ha : Arc (fun t : K => f (x + t • v)) :=
    hf (.add (.const _) (.smul .id (.const v))) fun t ht =>
      mem_disc.mpr (by simpa using hm t ht)
  have hb := mirror ha (p := p) (fun t ht _ => by
    simpa only [neg_smul, ← sub_eq_add_neg] using h _ (hm t ht))
  have hu := hb _ ((Price.mon (r - q)).high (sub_pos.mpr hr))
  simpa only [v, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel] using hu

end Disc

theorem disc_right {f : K → A} {x} (hf : Hol f (disc q x))
    (h : ∀ y ∈ disc q x, x ≤ y → Price p (f y)) :
    ∀ y ∈ disc q x, Price p (f y) := by
  apply disc_price hf
  intro v hv
  rcases le_total 0 v with e | e
  · exact .inl (h _ (mem_disc.mpr (by simpa using hv)) (le_add_of_nonneg_right e))
  · exact .inr (h _ (mem_disc.mpr (by simpa [sub_eq_add_neg] using hv.neg)) (by linarith))

section Exterior

open AxK

variable [AxK.Theory]

omit [ArcTheory] in
theorem exterior_or (x v : KV 4) : srad x ≤ srad (x + v) ∨ srad x ≤ srad (x - v) := by
  have h : srad (x + v) ^ 2 + srad (x - v) ^ 2 = 2 * srad x ^ 2 + 2 * srad v ^ 2 := by
    simp only [srad_sq, Pi.add_apply, Pi.sub_apply]
    ring
  by_contra! e
  have h1 := pow_lt_pow_left₀ e.1 (srad_nonneg _) (by decide : 2 ≠ 0)
  have h2 := pow_lt_pow_left₀ e.2 (srad_nonneg _) (by decide : 2 ≠ 0)
  linarith [sq_nonneg (srad v)]

/-- Continue a price from the part outside a sphere. -/
theorem exterior {f : KV 4 → A} {r x} (hx : r ≤ srad x) (hf : Hol f (disc q x))
    (h : ∀ y ∈ disc q x, r ≤ srad y → Price p (f y)) :
    ∀ y ∈ disc q x, Price p (f y) := by
  apply disc_price hf
  intro v hv
  rcases exterior_or x v with e | e
  · exact .inl (h _ (mem_disc.mpr (by simpa using hv)) (hx.trans e))
  · exact .inr (h _ (mem_disc.mpr (by simpa [sub_eq_add_neg] using hv.neg)) (hx.trans e))

end Exterior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HalfDisc
