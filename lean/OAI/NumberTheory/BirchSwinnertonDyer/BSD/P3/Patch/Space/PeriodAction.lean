module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.WindowAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Laurent

/-! Extending window actions to the Laurent ring. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {a b : Cut T} {ps qs : List (Cut T)} {m n : ℕ}

namespace WAct

variable {P : Period} (w : WAct X a P.A)

/-- The localizing element acts invertibly on the Laurent window. -/
def CanInvert : Prop := IsUnit ((w.act P.z).away a)

/-- Action of the Laurent ring. -/
def extend (h : w.CanInvert) : P.L →+* Map (X.laurent a) (X.laurent a) :=
  P.lift (((X.compAt a).awayEnd a).comp w.act) h

@[simp] theorem extend_incl (h : w.CanInvert) (x : P.A) :
    w.extend h (P.incl x) = (w.act x).away a :=
  P.lift_incl (((X.compAt a).awayEnd a).comp w.act) h x

theorem duration_canInvert (hz : w.Duration P.z a) : w.CanInvert := by
  obtain ⟨g, hb, _, he⟩ := hz
  unfold CanInvert
  change IsUnit (((X.compAt a).awayEnd a) (w.act P.z))
  rw [he, map_mul, awayEnd_apply, Map.away_shift]
  exact ((Map.isUnit_iff _).mpr ((X.compAt a).isAway a).unit).mul
    (((Map.isUnit_iff _).mpr hb).map _)

theorem degree_extend (h : w.CanInvert) (x : P.L) : (w.extend h x).Degree 0 := by
  obtain ⟨n, y, hy⟩ := P.clear x
  rw [← map_pow] at hy
  have hd (r : P.A) : (w.extend h (P.incl r)).Degree 0 := by
    rw [extend_incl]
    exact (w.degree r).away a
  have hu : IsUnit (P.incl (P.z ^ n)) := by rw [map_pow]; exact P.unit.pow n
  apply (hd (P.z ^ n)).cancel_injective_zero ((Map.isUnit_iff _).mp (hu.map _)).1
  change (w.extend h (P.incl _) * w.extend h x).Degree _
  rw [← map_mul, hy]
  exact hd y

theorem intertwine_extend {v : WAct Y b P.A}
    (h : w.CanInvert) (h' : v.CanInvert)
    (f : Map (X.laurent a) (Y.laurent b))
    (he : ∀ r z, f ((w.act r).away a z) = (v.act r).away b (f z))
    (x : P.L) (z) :
    f (w.extend h x z) = v.extend h' x (f z) := by
  obtain ⟨n, y, hy⟩ := P.clear x
  rw [← map_pow] at hy
  have hu : IsUnit (P.incl (P.z ^ n)) := by rw [map_pow]; exact P.unit.pow n
  have hei (r z) : f (w.extend h (P.incl r) z) = v.extend h' (P.incl r) (f z) := by
    rw [extend_incl, extend_incl]; exact he ..
  apply ((Map.isUnit_iff _).mp (hu.map (v.extend h'))).1
  rw [← hei, ← Map.mul_apply, ← Map.mul_apply, ← map_mul, ← map_mul, hy, hei]

theorem Respects.extend {w : WAct X a P.A} {v : WAct Y a P.A} {f : Map X Y}
    (he : w.Respects v f) (h : w.CanInvert) (h' : v.CanInvert) (x : P.L) (z) :
    f.laurent a (w.extend h x z) = v.extend h' x (f.laurent a z) := by
  apply w.intertwine_extend h h'
  intro r z
  unfold Map.laurent
  rw [← Map.comp_apply, ← Map.away_comp,
    show (f.compAt a).comp (w.act r) = (v.act r).comp (f.compAt a) from Map.ext (he r),
    Map.away_comp, Map.comp_apply]

end WAct

namespace Map

theorem HasDuration.degree {f : Map X X} (h : f.HasDuration b) : f.Degree 0 := by
  obtain ⟨g, _, hd, rfl⟩ := h
  simpa using (X.degree_shift b).mul hd

theorem HasDuration.kernel {f : Map X X} (h : f.HasDuration b) (x) :
    f x = 0 ↔ X.shift b x = 0 := by
  obtain ⟨g, hb, _, rfl⟩ := h
  rw [mul_apply, ← g.map_shift]
  exact ⟨fun hx => hb.1 (hx.trans (map_zero g).symm), fun hx => by rw [hx, map_zero]⟩

theorem HasDuration.image {f : Map X X} (h : f.HasDuration b) :
    Set.range f = Set.range (X.shift b) := by
  obtain ⟨g, hb, _, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨g y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := hb.2 y
    exact ⟨y, rfl⟩

theorem hasDuration_of_image {f : Map X X} (hd : f.Degree 0)
    (hi : Injective (X.shift b)) (hf : Injective f)
    (he : Set.range f = Set.range (X.shift b)) : f.HasDuration b := by
  let g : Map X X := (X.shift b).lift hi f fun x => by
    change f x ∈ Set.range (X.shift b)
    rw [← he]
    exact ⟨x, rfl⟩
  have hg x : X.shift b (g x) = f x := apply_lift ..
  refine ⟨g, ⟨fun x y h => hf (by rw [← hg, ← hg, h]), ?_⟩,
    (X.degree_shift b).lift hi (by simpa using hd) _, ext fun x => (hg x).symm⟩
  intro y
  have : X.shift b y ∈ Set.range f := by rw [he]; exact ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hi ((hg x).trans hx)⟩

theorem HasDuration.op {f : Map X X} (h : f.HasDuration b)
    {u : Map X Y} (hu : u.Stable) : (hu.op f).HasDuration b := by
  obtain ⟨g, hb, hd, rfl⟩ := h
  refine ⟨hu.op g, (isUnit_iff _).mp (((isUnit_iff _).mpr hb).map _),
    hu.degree_op hd, ?_⟩
  rw [map_mul, Stable.op_shift]

theorem HasDuration.mul {f g : Map X X} (hf : f.HasDuration a) (hg : g.HasDuration b) :
    (f * g).HasDuration (a + b) := by
  obtain ⟨u, hu, du, rfl⟩ := hf
  obtain ⟨v, hv, dv, rfl⟩ := hg
  refine ⟨u * v, hu.comp hv, ?_, ?_⟩
  · rw [Nonneg.coe_add, neg_add]
    exact du.mul dv
  · ext x
    rw [mul_apply, mul_apply, mul_apply, u.map_shift, mul_apply, shift_add_apply, mul_apply]

theorem hasDuration_test {f : Map X X} (hd : f.Degree 0)
    (hc : X.Complete a) (hi : Injective (X.shift a))
    (hib : Injective (X.shift b))
    {c : Cut T} (hle : a + b ≤ c)
    {π : Map X Y} (h : IsSlot [c] π)
    (hk : ∀ y, h.stable.op f y = 0 → Y.shift b y = 0)
    (he : Set.range (h.stable.op f) = Set.range (Y.shift b)) :
    f.HasDuration b := by
  have factor (x) (hx : π x = 0) : ∃ y, X.shift b (X.shift a y) = x := by
    obtain ⟨z, rfl⟩ := (h.ker_singleton _).mp hx
    exact ⟨X.shift (Cut.diff hle) z, by
      rw [shift_comm, ← shift_add_apply, ← shift_add_apply, Cut.add_diff]⟩
  have hlift x : ∃ y, X.shift b y = f x := by
    have : π (f x) ∈ Set.range (Y.shift b) := by
      rw [← he, ← h.stable.op_apply]; exact Set.mem_range_self _
    obtain ⟨y, hy⟩ := this
    obtain ⟨z, rfl⟩ := h.surjective y
    obtain ⟨w, hw⟩ := factor (f x - X.shift b z) (by rw [map_sub, π.map_shift, hy, sub_self])
    exact ⟨X.shift a w + z, by rw [map_add, hw, sub_add_cancel]⟩
  let g := (X.shift b).lift hib f hlift
  have hg x : X.shift b (g x) = f x := apply_lift ..
  refine ⟨g, ⟨?_, ?_⟩, (X.degree_shift b).lift hib (by simpa using hd) _,
    ext fun x => (hg x).symm⟩
  · have hk' (n : ℕ) (x) (hx : g x = 0) : ∃ y, X.shift (n • a) y = x := by
      induction n generalizing x with
      | zero => exact ⟨x, by simp⟩
      | succ n ih =>
        have hπ : π (X.shift b x) = 0 := by
          rw [π.map_shift]
          apply hk
          rw [Stable.op_apply, ← hg, hx, map_zero, map_zero]
        obtain ⟨y, hy⟩ := factor _ hπ
        obtain rfl := (hib hy).symm
        have hgy : g y = 0 := hi (by rw [← g.map_shift, hx, map_zero])
        obtain ⟨z, hz⟩ := ih y hgy
        exact ⟨z, by rw [succ_nsmul', shift_add_apply, hz]⟩
    intro x y hxy
    apply hc.separated.ext
    intro n
    rw [← sub_eq_zero, ← map_sub, π_singleton_eq_zero]
    exact hk' n _ (by rw [map_sub, hxy, sub_self])
  · have hs : Surjective (g.compAt a) := by
      apply (g.surjective_compAt_iff a).mpr
      intro x
      obtain ⟨x, rfl⟩ := X.surjective_π [a] x
      have : π (X.shift b x) ∈ Set.range (h.stable.op f) := by
        rw [he, π.map_shift]
        exact Set.mem_range_self _
      obtain ⟨y, hy⟩ := this
      obtain ⟨z, rfl⟩ := h.surjective y
      rw [Stable.op_apply, ← hg] at hy
      refine ⟨X.π [a] z, ?_⟩
      rw [slot_π, ← sub_eq_zero, ← map_sub, π_singleton_eq_zero]
      obtain ⟨u, hu⟩ := factor (X.shift b (g z - x)) (by rw [map_sub, map_sub, hy, sub_self])
      exact ⟨u, hib hu⟩
    intro y
    obtain ⟨u, hu⟩ := hs (X.toComp a y)
    obtain ⟨x, rfl⟩ := hc.2 u
    exact ⟨x, hc.1 (by rwa [← compAt_toComp])⟩

end Map

namespace WAct

variable {R : Type*} [Semiring R] {w : WAct X a R} {r : R}

theorem Duration.restrict (h : w.Duration r b) {f : Map X Y} (hf : IsSlot ps f) :
    (w.restrict hf).Duration r b :=
  Map.HasDuration.op h (hf.stable_compAt a)

theorem Duration.atSlot (h : w.Duration r b) {f : Map X Y} (hf : IsSlot ps f)
    (hc : Y.Complete a) : (w.atSlot hf hc r).HasDuration b :=
  Map.HasDuration.op h (hf.stable_desc hc)

theorem Duration.atN (h : w.Duration r b) (n : ℕ) : (w.atN n r).HasDuration b :=
  Map.HasDuration.op h (X.isSlot_ev a n).stable

/-- To check exact duration (bounded cut `b`) on the completion of a space
regular for `a`, it suffices to check kernel and image against the target shift
at just one sufficiently long finite level. -/
theorem duration_test (hi : Injective (X.shift a)) (hle : a + b ≤ n • a)
    (hk : ∀ y, w.atN n r y = 0 → (X.slot [n • a]).shift b y = 0)
    (he : Set.range (w.atN n r) = Set.range ((X.slot [n • a]).shift b)) :
    w.Duration r b := by
  have hi' := injective_shift_compAt hi
  have hib := injective_shift_mono (show b ≤ n • a from
    (le_add_of_nonneg_left zero_le).trans hle) (injective_shift_nsmul hi' n)
  exact Map.hasDuration_test (w.degree r) (X.complete_compAt a) hi' hib hle
    (X.isSlot_ev a n) hk he

end WAct
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
