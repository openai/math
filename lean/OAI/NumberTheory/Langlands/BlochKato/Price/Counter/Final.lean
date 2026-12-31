module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Upper

/-!
# Coupon duality, modulo the scalar and lower APIs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable {C : Room k (p : Set I)} {W : Wallet C.toPre} {t : Test k I}

lemma Loyal.width {D : Room k (p : Set I)} (h : Loyal C W D) :
    D.width p = C.width p := by
  obtain ⟨f, h⟩ := h
  have e := h (C.toPre.pair p C.u C.u) (by
    rw [C.toPre.bill_pair (p := p) rfl, Pre.bill_u]
    exact W.plus W.one W.one)
  unfold Room.width
  rw [← e, D.h_bill_eq (f.bill_map_pair (p := p) (Set.Subset.refl _) C.u C.u), f.u]

lemma Loyal.hom {D : Room k (p : Set I)} (h : Loyal C (Wallet.all _) D) :
    Nonempty (C.Hom D) := by
  obtain ⟨f, h⟩ := h
  exact ⟨⟨f, fun x => h x trivial⟩⟩

lemma attain (L : LowerAPI) (hp : p.Nonempty) (ht : t.On p) (pos : t.P ≠ 0)
    (upper : ∀ D, Loyal C W D → D.profile t ≤ cap (spend C W t)) :
    ∃ D, Loyal C W D ∧ D.Hit t ∧ D.profile t = cap (spend C W t) := by
  have cp := (rates C W hp ht pos).pos
  obtain ⟨D, z, h, hp', hq⟩ := L hp C W t ht cp.le (open_counter C W hp ht).guar
  have lb := D.eval_le_profile ht z
  have ub := upper D h
  have e := calc
    cap (spend C W t) ≤ D.profile t * D.h (D.toPre.eval t.Q z) := hp'.trans lb
    _ ≤ D.profile t := mul_le_of_le_one_right (D.profile_nn t) hq
  have eq := ub.antisymm e
  rw [eq] at lb
  have eq' := hq.antisymm ((mul_le_mul_iff_right₀ cp).mp (by
    rw [mul_one]
    exact hp'.trans lb))
  rw [eq', mul_one] at lb
  exact ⟨D, h, ⟨z, eq', (lb.antisymm hp').trans eq.symm⟩, eq⟩

theorem relative_duality (L : LowerAPI) (hp : p.Nonempty) (ht : t.On p) (pos : t.P ≠ 0)
    (C : Room k (p : Set I)) : Relative p C t := by
  let W := Wallet.all C.toPre
  have upper {s} (D : Room k s) (i : (p : Set I) ⊆ s) (a : C.Honors D) :=
    (open_counter C W hp ht).le (spend_floor W ht i a)
  obtain ⟨D, l, hit, eq⟩ := attain (C := C) (W := W) L hp ht pos fun D l =>
    upper D (Set.Subset.refl _) (hom_honors l.hom.some)
  exact {
    toRates := relative_spend C t ▸ rates C W hp ht pos
    upper := by rw [relative_spend]; exact upper
    compat := fun _ => hom_honors
    honors := fun _ => honors
    attain := by rw [relative_spend]; exact ⟨D, l.hom, hit, eq⟩ }

theorem absolute_duality (L : LowerAPI) (S : ScalarAPI)
    (hp : p.Nonempty) (ht : t.On p) (pos : t.P ≠ 0)
    (w : ℝ) (hw : 0 ≤ w) (hw' : p.card = 1 → w = 0) :
    Absolute p w t := by
  obtain ⟨C, W, rfl, e, h⟩ := S.absolute (k := k) hp w hw hw'
  have upper {s} (D : Room k s) (i : (p : Set I) ⊆ s) (a : D.width p = C.width p) :
      D.profile t ≤ cap (spend C W t) := by
    let f := D.restrictHom i
    have a' := (f.width (p := p) (Set.Subset.refl _)).symm.trans a
    apply (open_counter C W hp ht).le
    rw [floor_iff]
    intro n hn r hr
    exact (floor_iff _).mp
      (spend_floor (Wallet.all _) ht i (hom_honors f))
      n hn r (h _ a' t n hr)
  obtain ⟨D, l, hit, eq⟩ := attain (C := C) (W := W) L hp ht pos fun D l =>
    upper D (Set.Subset.refl _) l.width
  exact {
    toRates := by rw [e]; exact rates C W hp ht pos
    upper := by rw [e]; exact upper
    attain := by rw [e]; exact ⟨D, l.width, hit, eq⟩ }

theorem coupon_duality (L : LowerAPI) (S : ScalarAPI) : CouponDuality := by
  intro _ _ _ _ _ hp _ ht pos
  exact ⟨relative_duality L hp ht pos, absolute_duality L S hp ht pos⟩

/-- Replace a degenerate test so we can always invoke duality. -/
lemma lift_test (ht : t.On p) :
    ∃ u : Test k I, u.On p ∧ u.P ≠ 0 ∧
      ∀ D : Room k (p : Set I), D.Hit u →
        (t.Q ≠ 0 → D.Hit t) ∧
        (∀ {s} (R : Room k s), R.profile u ≤ D.profile u → R.profile t ≤ D.profile t) := by
  by_cases pos : t.P ≠ 0
  · exact ⟨t, ht, pos, fun _ h => ⟨fun _ => h, fun _ h => h⟩⟩
  replace pos : t.P = 0 := not_ne_iff.mp pos
  obtain ⟨A, onA, nz, hA⟩ : ∃ A : Pencil k I, A.On p ∧ A ≠ 0 ∧ (t.Q ≠ 0 → A = t.Q) := by
    by_cases nz : t.Q ≠ 0
    · exact ⟨_, ht.2, nz, fun _ => rfl⟩
    · exact ⟨.one, ht.2.power 0, Pencil.one_ne, fun h => (nz h).elim⟩
  refine ⟨⟨A, A, le_rfl⟩, ⟨onA, onA⟩, nz, ?_⟩
  rintro D ⟨z, h, -⟩
  constructor
  · intro nq
    refine ⟨z, hA nq ▸ h, ?_⟩
    rw [D.profile_zero_P pos, pos]
    simp [Pre.eval]
  · intro s R _
    rw [R.profile_zero_P pos, D.profile_zero_P pos]

theorem duality_api (d : CouponDuality) (S : ScalarAPI) : DualityAPI where
  honors _ := honors
  relative hp C _ ht := by
    obtain ⟨u, hu, nu, f⟩ := lift_test ht
    have z := (d _ hp u hu nu).1 C
    obtain ⟨D, e, h, a⟩ := z.attain
    exact ⟨D, e, (f D h).1, fun R i j => (f D h).2 R ((z.upper R i j).trans_eq a.symm)⟩
  absolute hp _ hw hw' _ ht := by
    obtain ⟨u, hu, nu, f⟩ := lift_test ht
    have z := (d _ hp u hu nu).2 _ hw hw'
    obtain ⟨D, e, h, a⟩ := z.attain
    exact ⟨D, e, (f D h).1, fun R i j => (f D h).2 R ((z.upper R i j).trans_eq a.symm)⟩
  zero _ _ _ a b w v _ ht := zero_same a b w v ht
  room k _ _ _ s := by
    obtain ⟨C, h, h', -⟩ := S.zero k s
    exact ⟨C, h, h'⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
