module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow

/-!
# Transfer for windows

The key idea: tensor all window objects by a tiny probe. This preserves
all lengths up to the mass of the probe (and preserves the lattice).
Thus inclusions of the form "window object tensored with probe is
almost contained in specialization of X" (error lower order in probe mass)
are stable.

The cap hypothesis, proved separately using pricing, now gives a rank bound
for every window object in the relation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow

open ArithmeticIntersections.Packet Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}

/-- Horizontal lattice used in window. -/
inductive Safe (p : Pack) (A : Cut S) (W : S.Window)
    (D : ℝ → Cut W.dst) : Cut W.dst → Prop where
  | depth {h} (h₁ : 0 ≤ h) (h₂ : h ≤ W.scale) : Safe p A W D (D h)
  | cut {U} (hU : U ≤ A) (ha : Apart U p.wire) : Safe p A W D (W.cut U)
  | inf {Y Y'} : Safe p A W D Y → Safe p A W D Y' → Safe p A W D (Y ⊓ Y')
  | sup {Y Y'} : Safe p A W D Y → Safe p A W D Y' → Safe p A W D (Y ⊔ Y')

/-- Probe on a vertical packet. -/
def probe (T : Stage G ℝ S) (p : Pack) (t : Strip G) : Cut S :=
  T.slots.atPack p (.single 0 t.profile)

structure Engine (T : Stage G ℝ S) (p : Pack) (A : Cut S) (W : S.Window)
    (B : ℝ → Cut S) (D : ℝ → Cut W.dst) (l : Filter (Strip G)) : Prop where
  apart : Apart A p.wire
  neBot : l.NeBot
  thin : l ≤ thin 1

  pos : ∀ᶠ t in l, 0 < (probe T p t).rk
  depth_le {h} : 0 ≤ h → h ≤ W.scale → D h ≤ W.cut A
  depth_eq : D W.scale = W.cut A
  flat {h} : 0 ≤ h → h ≤ W.scale → (T.gauge 0).Flat (A ⊗ᵤ B h)
  exact {X X' : Cut S} : (T.gauge 0).Flat X → (T.gauge 0).Flat X' →
    (T.gauge 0).Flat (X ⊔ X') ∧ (T.gauge 0).Flat (X ⊓ X') ∧
      W.cut (X ⊓ X') = W.cut X ⊓ W.cut X'
  mix {Y} (hy : Safe p A W D Y) (t : Strip G) :
    (Y ⊗ᵤ W.cut (probe T p t)).rk = Y.rk * (probe T p t).rk
  mixed_sup {Y Y'} (hy : Safe p A W D Y) (hy' : Safe p A W D Y') (t : Strip G) :
    (Y ⊔ Y') ⊗ᵤ W.cut (probe T p t) =
      Y ⊗ᵤ W.cut (probe T p t) ⊔ Y' ⊗ᵤ W.cut (probe T p t)
  rect {U : Cut S} (ha : Apart U p.wire) (t : Strip G) :
    W.cut U ⊗ᵤ W.cut (probe T p t) ≤ W.cut (U ⊗ᵤ probe T p t)
  aperture {h} : 0 ≤ h → h ≤ W.scale →
    ∀ᶠ t in l, D h ⊗ᵤ W.cut (probe T p t) ≤ W.cut (A ⊗ᵤ B h)

  cap {X : Cut S} (hx : (T.gauge 0).Flat X) (hle : X ≤ A ⊗ᵤ B W.scale) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, (W.cut (A ⊗ᵤ probe T p t) ⊓ W.cut X).rk ≤ (X.rk + ε) * (probe T p t).rk

namespace Engine

variable {T : Stage G ℝ S} {p : Pack} {A : Cut S} {W : S.Window}
    {B : ℝ → Cut S} {D : ℝ → Cut W.dst}
variable {l : Filter (Strip G)} (e : Engine T p A W B D l) {X : Cut S} {Y : Cut W.dst}
include e

theorem le_of_safe (hy : Safe p A W D Y) : Y ≤ W.cut A := by
  induction hy with
  | depth h h' => exact e.depth_le h h'
  | cut h _ => exact W.cut_mono h
  | inf _ _ ih _ => exact inf_le_of_left_le ih
  | sup _ _ i j => exact sup_le i j

omit e in
theorem safe (h : Shadow T p A W B D X Y) : Safe p A W D Y := by
  induction h with
  | depth h h' => exact .depth h h'
  | approx _ h a _ => exact .cut h a
  | inf _ _ i j => exact .inf i j
  | sup _ _ i j => exact .sup i j
  | mono _ _ _ i => exact i

theorem flat_of (h : Shadow T p A W B D X Y) : (T.gauge 0).Flat X := by
  induction h with
  | depth h h' => exact e.flat h h'
  | approx h => exact h
  | inf _ _ i j => exact (e.exact i j).2.1
  | sup _ _ i j => exact (e.exact i j).1
  | mono _ _ h => exact h

private theorem approx_bound {U U' : Cut S} (h : U ≤ A) (ha : Apart U p.wire)
    (h' : U' ≤ U) (ha' : Apart U' p.wire) (t : Strip G)
    (hle : U' ⊗ᵤ probe T p t ≤ X) :
    gap (W.cut U ⊗ᵤ W.cut (probe T p t)) (W.cut X) ≤
      (W.scale * (U.rk - U'.rk)) * (probe T p t).rk := by
  refine (gap_anti_right ((e.rect ha' t).trans (W.cut_mono hle)) _).trans ?_
  rw [Cut.gap_eq_gap, Cut.gap, inf_of_le_right (Cut.tensor_mono (W.cut_mono h') le_rfl),
    e.mix (.cut h ha), e.mix (.cut (h'.trans h) ha'), W.rk_cut, W.rk_cut, mul_sub, sub_mul]

theorem loss (h : Shadow T p A W B D X Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, gap (Y ⊗ᵤ W.cut (probe T p t)) (W.cut X) ≤ ε * (probe T p t).rk := by
  induction h generalizing ε with
  | depth h h' =>
    filter_upwards [e.aperture h h'] with t ht
    exact (gap_nonpos.mpr ht).trans (mul_nonneg hε.le (Cut.rk_nonneg _))
  | @approx X U _ h ha hg =>
    obtain ⟨δ,hδ,hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ W.scale * δ ≤ ε := by
      rcases W.nonneg.eq_or_lt with hz | hp
      · exact ⟨1, one_pos, by rw [← hz, zero_mul]; exact hε.le⟩
      · exact ⟨_, div_pos hε hp, (mul_div_cancel₀ _ hp.ne').le⟩

    obtain ⟨U',h',hr,ha',hev⟩ := hg δ hδ
    filter_upwards [hev.filter_mono e.thin] with t ht
    exact (e.approx_bound h ha h' ha' t ht).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hr) W.nonneg).trans hsmall)
      (Cut.rk_nonneg _))
  | inf h h' i j =>
    filter_upwards [i (half_pos hε), j (half_pos hε)] with t ht ht'
    rw [(e.exact (e.flat_of h) (e.flat_of h')).2.2]
    refine (gap_mono_left (le_inf (Cut.tensor_mono inf_le_left le_rfl)
      (Cut.tensor_mono inf_le_right le_rfl)) _).trans ?_
    refine (le_add_of_nonneg_left (gap_nonneg _ _)).trans
      ((gap_sup_add_gap_inf ..).trans ((add_le_add ht ht').trans ?_))
    rw [← add_mul, add_halves]
  | sup h h' i j =>
    filter_upwards [i (half_pos hε), j (half_pos hε)] with t ht ht'
    rw [e.mixed_sup (safe h) (safe h')]
    refine (gap_anti_right (sup_le (W.cut_mono le_sup_left) (W.cut_mono le_sup_right)) _).trans ?_
    refine (le_add_of_nonneg_right (gap_nonneg _ _)).trans
      ((gap_sup_add_gap_inf ..).trans ((add_le_add ht ht').trans ?_))
    rw [← add_mul, add_halves]
  | mono _ h _ i =>
    filter_upwards [i hε] with t ht
    exact (gap_anti_right (W.cut_mono h) _).trans ht

theorem bound_cap (h : Shadow T p A W B D X Y) (hle : X ≤ A ⊗ᵤ B W.scale) :
    Y.rk ≤ X.rk := by
  have := e.neBot
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t,hpos,hcap,hloss⟩ := (e.pos.and ((e.cap (e.flat_of h) hle (half_pos hε)).and
    (e.loss h (half_pos hε)))).exists
  rw [Cut.gap_eq_gap, Cut.gap, e.mix (safe h), sub_le_iff_le_add'] at hloss
  have happ := (Cut.tensor_mono (e.le_of_safe (safe h)) le_rfl).trans (e.rect e.apart t)
  apply le_of_mul_le_mul_right _ hpos
  refine hloss.trans ((add_le_add ((Cut.rk_mono (inf_le_inf_right _ happ)).trans hcap)
    le_rfl).trans ?_)
  rw [← add_mul, add_assoc, add_halves]

theorem bounds : Bounds T p A W B D where
  le h := e.le_of_safe (safe h)
  rank h := by
    have h' := e.bound_cap (h.inf (.depth W.nonneg le_rfl)) inf_le_right
    rw [e.depth_eq, inf_of_le_left (e.le_of_safe (safe h))] at h'
    exact h'.trans (Cut.rk_mono inf_le_left)

end Engine
end OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow
