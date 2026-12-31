module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpProbe

/-!
# Warp flatness survives probing

Use peek for the negative test ("is the reduction zero?")
and both windows and veil for positive tests (lift, divide).
No bound on the growth of probe fees with precision.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

open Function Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {X Y : Warp R D} {e : ℝ →+o D} {b : ℕ → ℝ} {K L : Set D} {d t : D} {m n : ℕ}

/-- Two-level estimates for T: it embeds into a flat tower at these levels.
It has a flat quotient window and the kernel is covered from a common flat
tower embedded in T. -/
private structure Estimate (p : ℕ) (T : Tower R) (h : m ≤ n) where
  Hi : Tower R
  Lo : Tower R
  Win : Tower R
  hi : Hi.Flat p
  lo : Lo.Flat p
  win : Win.Flat p
  peek₁ : T.X m →ₗ[R] Hi.X m
  peek₂ : T.X n →ₗ[R] Hi.X n
  veil₁ : Lo.X m →ₗ[R] T.X m
  veil₂ : Lo.X n →ₗ[R] T.X n
  π : Tower.Hom T Win
  p₁ : Injective peek₁
  p₂ : Injective peek₂
  pe (x) : Hi.down h (peek₂ x) = peek₁ (T.down h x)
  v₁ : Injective veil₁
  ve (x) : T.down h (veil₂ x) = veil₁ (Lo.down h x)
  surj : Surjective (π.f n)
  ker₁ (x) : π.f m x = 0 → ∃ y, veil₁ y = x
  ker₂ (x) : π.f n x = 0 → ∃ y, veil₂ y = x

private theorem estimates_flat {p : ℕ} {T : Tower R}
    (H : ∀ {m n} (h : m ≤ n), Estimate p T h) : T.Flat p := by
  have dz {m n} (h : m ≤ n) (x) : T.down h (p ^ m • x) = 0 := by
    apply (H h).p₁
    rw [map_zero, ← (H h).pe, map_nsmul, (H h).hi.down_eq_zero_iff]
    exact ⟨_, rfl⟩
  apply Tower.flat_of_steps
  · intro m n h x
    let s := H h
    obtain ⟨y, e⟩ := s.win.epi h (s.π.f m x)
    obtain ⟨y, rfl⟩ := s.surj y
    obtain ⟨z, hz⟩ := s.ker₁ (x - T.down h y) (by rw [map_sub, ← s.π.down_f, e, sub_self])
    obtain ⟨z, rfl⟩ := s.lo.epi h z
    exact ⟨s.veil₂ z + y, by rw [map_add, s.ve, hz, sub_add_cancel]⟩
  · intro n x
    let s := H (Nat.le_succ n)
    rw [← s.p₂.eq_iff, map_nsmul, map_zero, s.hi.step.mul_eq_zero_iff, s.pe,
      ← map_zero s.peek₁, s.p₁.eq_iff]
  · intro n x
    let h : 1 ≤ n + 1 := Nat.succ_pos _
    let s := H h
    rw [← pow_one p]
    constructor
    · intro e
      obtain ⟨y, hy⟩ := (s.win.down_eq_zero_iff h (s.π.f _ x)).mp
        (by rw [s.π.down_f, e, map_zero])
      obtain ⟨y, rfl⟩ := s.surj y
      obtain ⟨z, hz⟩ := s.ker₂ (x - p ^ 1 • y) (by rw [map_sub, map_nsmul, hy, sub_self])
      obtain ⟨z, rfl⟩ := (s.lo.down_eq_zero_iff h z).mp
        (s.v₁ (by rw [map_zero, ← s.ve, hz, map_sub, e, dz, sub_self]))
      exact ⟨s.veil₂ z + y, by rw [smul_add, ← map_nsmul, hz, sub_add_cancel]⟩
    · rintro ⟨_, rfl⟩; exact dz _ _

namespace Probe.OK

variable {p : ℕ} {w : X.Probe Y e b} (s : w.OK) (hf : X.Flat p)
include s hf

theorem flat_window {a : ℝ} (ha : 0 ≤ a) (d : D) :
    (Y.slot (insert (e a) ∅) d).Flat p := by
  let J := insert (e a) (∅:Set D)
  let f : Tower.Hom (Y.slot J d).all (X.slot J d).all := {
    f := fun n ↦ ((w n).decode ∅ a ha d).f
    down_f := fun h x ↦ s.dec.cut h ha d x
  }
  exact Tower.flat_of_bijective' f (fun n ↦ (s.good n).decode_bij ..)
    (flat_slot_insert (fun n ↦ (X.F n).monic_empty (map_nonneg e ha))
      (fun _ ↦ Tower.flat_of_bijective (X.rf ∅ _).all
        (fun n ↦ (X.F n).rf_empty_bij _) (hf _)) d)

omit s hf in
private theorem peek_empty {F G : Fabric R D} {a : ℝ} {p : Fabric.Probe F G e a}
    (s : p.OK) (h : d + e a ≤ t) : Injective ((p.peekAt ∅).map h).f := by
  intro x y i
  have v : d ≤ t + e a := (s.earn h).trans (le_add_of_nonneg_right s.nn)
  apply (G.monic_empty (sub_nonneg.mpr v)).inj_of v (by rw [add_sub_cancel])
  rw [← s.vp_apply h le_rfl, ← s.vp_apply h le_rfl, i]

theorem flat : Y.Flat p := by
  intro d
  apply Tower.flat_of_bijective' (Y.rf ∅ d).all (fun n ↦ (Y.F n).rf_empty_bij _)
  have f (t) : (X.slot ∅ t).Flat p :=
    Tower.flat_of_bijective (X.rf ∅ t).all (fun n ↦ (X.F n).rf_empty_bij _) (hf t)
  apply estimates_flat
  intro m n h
  let a := max (b m) (b n)
  have l := le_max_left (b m) (b n)
  have r := le_max_right (b m) (b n)
  have ha : 0 ≤ a := (s.good m).nonneg.trans l
  have h₁ {k} (i : b k ≤ a) : d + e (b k) ≤ d + e a := add_le_add_right (e.monotone' i) _
  have h₂ {k} (i : b k ≤ a) : d - e a + e (b k) ≤ d :=
    (add_le_add_right (e.monotone' i) _).trans (sub_add_cancel ..).le
  have nn := map_nonneg e (add_nonneg ha ha)
  have ker {k} (i : b k ≤ a) (x)
      (hx : ((Y.F k).cut ∅ (e (a + a)) d).f x = 0) :
      ∃ y, (((w k).veilAt ∅).map (h₂ i)).f y = x := by
    obtain ⟨z, rfl⟩ := ((Y.F k).exact_cut ∅ nn d x).mp hx
    have u : d - e (a + a) + e (b k) ≤ d - e a := by
      rw [map_add, ← sub_sub]
      exact (add_le_add_right (e.monotone' i) _).trans (sub_add_cancel ..).le
    exact ⟨_, (s.good k).vp_apply u (h₂ i) z⟩
  exact {
    Hi := (X.slot ∅ (d + e a)).all
    Lo := (X.slot ∅ (d - e a)).all
    Win := (Y.slot (insert (e (a + a)) ∅) d).all
    hi := f _
    lo := f _
    win := s.flat_window hf (add_nonneg ha ha) d
    peek₁ := (((w m).peekAt ∅).map (h₁ l)).f
    peek₂ := (((w n).peekAt ∅).map (h₁ r)).f
    veil₁ := (((w m).veilAt ∅).map (h₂ l)).f
    veil₂ := (((w n).veilAt ∅).map (h₂ r)).f
    π := (Y.cut ∅ _ d).all
    p₁ := peek_empty (s.good m) _
    p₂ := peek_empty (s.good n) _
    pe := s.peekAt ∅ h (h₁ r) (h₁ l)
    v₁ := peek_empty (s.good m).symm (h₂ l)
    ve := s.veilAt ∅ h (h₂ r) (h₂ l)
    surj := (Y.F n).cut_surj ∅ _ d
    ker₁ := ker l
    ker₂ := ker r
  }

end Probe.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
