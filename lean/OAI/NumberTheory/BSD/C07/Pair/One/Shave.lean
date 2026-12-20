module

public import OAI.NumberTheory.BSD.C07.Pair.One.Input
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C04.Panel.Stable

/-!
# Shortening and appending
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR

variable {G : Type*} {L : Type*} [RankLat L] {L' : Type*} [RankLat L']

namespace Shaves

variable {Y : Panel L G} {Y' : Panel L' G} {g : G} {d : ℝ} {f : L → L'}
  (s : Shaves Y Y' g d f)
include s

theorem mono : Monotone f := by
  intro x y h
  rw [← sup_eq_right, ← s.map_sup, sup_eq_right.mpr h]

theorem map_top : f ⊤ = ⊤ := by
  rw [← Y.pkt_width g, s.pkt, s.width, add_sub_cancel_right, Y'.pkt_width]

theorem map_bot : f ⊥ = ⊥ := by
  rw [← len_eq_zero, s.len_map, gap_of_le bot_le]

theorem gap_map (x y : L) : gap (f x) (f y) = gap x (y ⊔ Y.pkt g d) := by
  rw [gap_eq_sup, ← s.map_sup, s.len_map, s.len_map, gap_eq_sup, gap_eq_sup,
    sub_sub_sub_cancel_right, gap_eq_sup, sup_assoc]

theorem gap_le (x y : L) : gap (f x) (f y) ≤ gap x y := by
  rw [s.gap_map]; exact gap_anti_right _ le_sup_left

theorem dist_le (x y : L) : dist (f x) (f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq]
  exact add_le_add (s.gap_le ..) (s.gap_le ..)

theorem continuous : Continuous f :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    simpa using s.dist_le x y)

theorem map_iSup {ι : Sort*} (x : ι → L) : f (⨆ i, x i) = ⨆ i, f (x i) :=
  map_iSup_of_continuous s.continuous s.map_bot s.map_sup x

theorem le_iff (x y : L) : f x ≤ f y ↔ x ≤ y ⊔ Y.pkt g d := by
  rw [← gap_eq_zero, s.gap_map, gap_eq_zero]

theorem map_inf_sat (x y : L) : f (x ⊓ (y ⊔ Y.pkt g d)) = f x ⊓ f y := by
  refine eq_of_len (le_inf (s.mono inf_le_left) ((s.le_iff ..).mpr inf_le_right)) ?_
  rw [← sub_le_sub_iff_left (len (f x)), ← gap_eq, s.gap_map, gap_eq]
  have h := s.gap_le x (x ⊓ (y ⊔ Y.pkt g d))
  rwa [gap_of_ge (s.mono inf_le_left), gap_of_ge inf_le_left] at h

theorem len_le (x : L) : len (f x) ≤ len x := by
  rw [s.len_map, gap_eq]
  exact sub_le_self _ (len_nonneg _)

theorem len_eq_iff (x : L) : len (f x) = len x ↔ Disjoint x (Y.pkt g d) := by
  rw [s.len_map, gap_eq, sub_eq_self, len_eq_zero, disjoint_iff]

end Shaves

namespace Coupling.Appends

variable {p : Coupling L G} {p' : Coupling L' G} {w : ℝ} {f : L → L'}
  (t : p.Appends p' w f)
include t

theorem mono : Monotone f := by
  intro x y h
  rw [← sup_eq_right, ← t.map_sup, sup_eq_right.mpr h]

theorem map_top [Nonempty G] : f ⊤ = ⊤ := by
  rw [← p.v.pkt_width (Classical.ofNonempty : G), t.vpkt, t.vwidth, Panel.pkt_width]

theorem total_appends [Nonempty G] : total L' = w * total L := by
  rw [← len_top, ← t.map_top, t.len_map]; rfl

theorem map_bot : f ⊥ = ⊥ := by
  rw [← len_eq_zero, t.len_map, len_bot, mul_zero]

theorem gap_map (x y : L) : gap (f x) (f y) = w * gap x y := by
  rw [gap_eq, ← t.map_inf, t.len_map, t.len_map, ← mul_sub, gap_eq]

theorem dist_map (x y : L) : dist (f x) (f y) = w * dist x y :=
  dist_of_len_scale t.map_inf t.len_map x y

theorem continuous : Continuous f := continuous_of_len_scale t.map_inf t.len_map

theorem map_iSup {ι : Sort*} (x : ι → L) : f (⨆ i, x i) = ⨆ i, f (x i) :=
  map_iSup_of_continuous t.continuous t.map_bot t.map_sup x

theorem map_finset_sup {ι : Type*} (s : Finset ι) (x : ι → L) :
    f (s.sup x) = s.sup fun i => f (x i) := by
  simp_rw [Finset.sup_eq_iSup, t.map_iSup]

theorem rect (i : G) (b c : ℝ) : f (p.rect i b c) = p'.rect i b c := by
  rw [Coupling.rect, t.map_inf, t.vpkt, t.hpkt]; rfl

end Coupling.Appends

namespace Shaves

variable [Infinite G] {Y : Panel L G} {Y' : Panel L' G} {g : G} {d : ℝ} {f : L → L'}
  (s : Shaves Y Y' g d f)
include s

theorem len_stable {x : L} (hx : Y.Stable x) :
    len (f x) = len x * (1 - min 1 (max d 0 / Y.width)) := by
  rw [s.len_map, gap_eq, hx.len_inf_pkt, mul_sub, mul_one]

theorem len_stable_div {x : L} (hd : 0 ≤ d) (hx : Y.Stable x) :
    len (f x) / Y'.width = len x / Y.width := by
  have h : d ≤ Y.width := by rw [s.width]; exact le_add_of_nonneg_left Y'.pos.le
  rw [s.len_stable hx, max_eq_left hd, min_eq_right ((div_le_one Y.pos).mpr h), s.width]
  have := Y'.pos
  field_simp
  ring

theorem total_div (hd : 0 ≤ d) :
    total L' / Y'.width = total L / Y.width :=
  (s.map_top ▸ s.len_stable_div hd Y.stable_top : len (⊤ : L') / Y'.width = _)

theorem stable_inf {x y : L} (hx : Y.Stable x) (hy : Y.Stable y) :
    f (x ⊓ y) = f x ⊓ f y := by
  apply eq_of_len_eq (le_inf (s.mono inf_le_left) (s.mono inf_le_right))
  rw [← add_left_inj (len (f x ⊔ f y)), len_val, ← s.map_sup, s.len_stable (hx.inf hy),
    s.len_stable (hx.sup hy), ← add_mul, len_val, s.len_stable hx, s.len_stable hy, add_mul]

theorem stable_inf_pkt {x : L} (hx : Y.Stable x) (i : G) (b : ℝ) :
    f (x ⊓ Y.pkt i b) = f x ⊓ f (Y.pkt i b) := by
  apply le_antisymm (le_inf (s.mono inf_le_left) (s.mono inf_le_right))
  rw [← s.map_inf_sat, s.le_iff]
  classical
  by_cases h : i = g
  · subst i
    rcases le_total b d with h | h
    · rw [sup_eq_right.mpr (Y.mono g h)]
      exact le_sup_of_le_right inf_le_right
    · rw [sup_eq_left.mpr (Y.mono g h)]
      exact le_sup_left
  · have e := hx.inf_span {i,g} (fun j => if j = i then b else d)
    simp [Ne.symm h] at e
    rw [e]
    exact sup_le_sup le_rfl inf_le_right

end Shaves

namespace Coupling

variable [Infinite G] {p : Coupling L G} {p' : Coupling L' G} {g : G} {d : ℝ} {f : L → L'}

theorem Shortens.map_rect (s : p.Shortens p' g d f) (h : p.v.Comm p.h)
    {x : L} (hx : p.h.Stable x) (i : G) (b c : ℝ) :
    f (x ⊓ p.rect i b c) = f x ⊓ (p'.v.pkt i b ⊓ f (p.h.pkt i c)) := by
  rw [rect, ← inf_assoc, s.stable_inf_pkt (hx.inf (h.symm i b)),
    s.stable_inf hx (h.symm i b), s.vpkt, inf_assoc]

namespace ShortensAge

variable {a : Age L} {a' : Age L'} (s : p.ShortensAge a p' a' g d f)
  {cap l e : ℝ}
include s

theorem boxlet_rect (h : p.Fits a) (u b c : ℝ) :
    f (a.boxlet u ⊓ p.rect g b c) = a'.boxlet u ⊓ p'.rect g b (c - d) := by
  rw [s.map_rect h.vh (h.stable u).2, s.age, s.pkt]; rfl

theorem boxlet_rect_of_ne (h : p.Fits a) {i : G} (hi : i ≠ g) (u b c : ℝ) :
    f (a.boxlet u ⊓ p.rect i b c) = a'.boxlet u ⊓ p'.rect i b c := by
  rw [s.map_rect h.vh (h.stable u).2, s.age, s.pkt_of_ne i hi]; rfl

theorem map_tri (h : p.Fits a) (hd : 0 ≤ d) :
    f (p.tri a cap l e g) = p'.tri a' cap l (e - d) g := by
  apply le_antisymm
  · unfold tri
    simp only [s.map_iSup, iSup_le_iff]
    intro u hu hcap b hb c hc he
    rw [s.boxlet_rect h]
    rcases le_total c d with hcd | hdc
    · rw [rect, p'.h.pkt_of_nonpos _ (sub_nonpos.mpr hcd), inf_bot_eq, inf_bot_eq]
      exact bot_le
    · exact p'.rect_le_tri a' g hu hcap hb (sub_nonneg.mpr hdc)
        (by rw [← add_sub_assoc]; exact sub_le_sub_right he d)
  · refine tri_le fun u hu hcap b hb c hc he => ?_
    have r := s.mono (p.rect_le_tri (l := l) (e := e) a g hu hcap hb (add_nonneg hc hd)
      (by rw [← add_assoc]; exact le_sub_iff_add_le.mp he))
    rwa [s.boxlet_rect h, add_sub_cancel_right] at r

theorem map_tri_of_ne (h : p.Fits a) {i : G} (hi : i ≠ g) :
    f (p.tri a cap l e i) = p'.tri a' cap l e i := by
  simp only [tri, s.map_iSup, s.boxlet_rect_of_ne h hi]

theorem map_diag_le (h : p.Fits a) (hd : 0 ≤ d) :
    f (p.diag a cap l e) ≤ p'.diag a' cap l e := by
  rw [diag, s.map_iSup]
  refine iSup_le fun i => ?_
  rcases eq_or_ne i g with rfl | hi
  · rw [s.map_tri h hd]
    exact (tri_mono _ le_rfl (sub_le_self e hd)).trans (tri_le_diag _)
  · rw [s.map_tri_of_ne h hi]
    exact tri_le_diag _

end ShortensAge

end Coupling

namespace Coupling

/-- Leave out a label. -/
def omitting (p : Coupling L G) (a : Age L) (cap l e : ℝ) (g : G) :=
  ⨆ i, ⨆ (_ : i ≠ g), p.tri a cap l e i

variable {p : Coupling L G} {p' : Coupling L' G} {g : G} {d : ℝ} {f : L → L'}
  {a : Age L} {a' : Age L'} {cap l e : ℝ}

theorem tri_le_omitting {i : G} (hi : i ≠ g) :
    p.tri a cap l e i ≤ p.omitting a cap l e g :=
  le_iSup₂_of_le i hi le_rfl

theorem omitting_le_diag (g : G) :
    p.omitting a cap l e g ≤ p.diag a cap l e :=
  iSup₂_le fun i _ => tri_le_diag i

theorem omitting_mono_cap (g : G) {cap' : ℝ} (h : cap ≤ cap') :
    p.omitting a cap l e g ≤ p.omitting a cap' l e g :=
  iSup₂_le fun i hi => (tri_mono i h le_rfl).trans (tri_le_omitting hi)

theorem ShortensAge.omitting_le_map [Infinite G] (s : p.ShortensAge a p' a' g d f)
    (h : p.Fits a) :
    p'.omitting a' cap l e g ≤ f (p.diag a cap l e) := by
  refine iSup₂_le fun i hi => ?_
  rw [← s.map_tri_of_ne h hi]
  exact s.mono (tri_le_diag _)

open Filter

theorem eventually_omitting (p : Coupling L G) (a : Age L) (cap l e : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in cofinite, len (p.diag a cap l e) - ε ≤ len (p.omitting a cap l e g) := by
  have h := (tendsto_finset_sup_iSup (p.tri a cap l e)).len
  obtain ⟨s, hs⟩ := (h.eventually (le_mem_nhds (sub_lt_self _ hε))).exists
  have : ∀ᶠ g in cofinite, g ∉ s := by
    rw [eventually_cofinite]
    simp
  refine this.mono fun g hg => le_trans hs (len_mono (Finset.sup_le fun i hi => ?_))
  exact tri_le_omitting (by rintro rfl; contradiction)

end Coupling

end OAI.NumberTheory.BSD.C07
