module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-!
# Extension and uniqueness of lane crossings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane

open scoped Ac
open Filter

variable {R : Arith} {T : ℝ → R.C} {ρ : Nat.Primes → (u w : ℝ) → Mor (T w) (T u)} {X Y Z : Lane T}
  {ν ν' : R.Place} {α β α' β' : ℝ} {q : Nat.Primes}
local notation "F" => (ν.reduce α β)
local notation "G" => (ν'.reduce α' β')

theorem Sends.crosses (h : Sends X Y ν α β) : Crosses X Y ν α β (cross X Y ν α β) := by
  rw [cross, dite_eq_left h]
  exact h.choose_spec

theorem Crosses.unique {c d : Family X Y ν α β} (hc : Crosses X Y ν α β c) (hd : Crosses X Y ν α β d)
    (hx : X.Good ν ρ q) (hy : Y.Good ν ρ q) (le : α ≤ β) : c = d := by
  funext u
  obtain ⟨w, h, hw, hw'⟩ :=
    ((hy.broad le).and ((eventually_ge_atTop u).and (eventually_ge_atTop 0))).exists
  have e : c w = d w := h.cancel.mp ((hc.ev hw').trans (hd.ev hw').symm)
  apply (hx.iso hw le).epic.cancel.mp
  rw [← hc.rad q hw, ← hd.rad q hw, e]

theorem Crosses.eq_cross {c : Family X Y ν α β} (hc : Crosses X Y ν α β c)
    (hx : X.Good ν ρ q) (hy : Y.Good ν ρ q) (le : α ≤ β) : c = cross X Y ν α β :=
  hc.unique (Sends.crosses ⟨c,hc⟩) hx hy le

theorem Crosses.monic {c : Family X Y ν α β} (hc : Crosses X Y ν α β c)
    (hx : X.Good ν ρ q) (hy : Y.Good ν ρ q) (le : α ≤ β) (u : ℝ) : (c u).Monic := by
  obtain ⟨w, h, hw, hw'⟩ :=
    ((hx.broad le).and ((eventually_ge_atTop u).and (eventually_ge_atTop 0))).exists
  rw [← hc.ev hw'] at h
  have h' := h.of_seq.seq (hy.iso hw le).monic
  rw [hc.rad q hw] at h'
  have h'' := (hx.iso hw le).iso.inv_monic.seq h'
  have hi := (hx.iso hw le).iso.inv_hom
  rw [Mor.IsIso.iso_hom] at hi
  rw [← Mor.seq_assoc, hi, Mor.aid_seq] at h''
  exact h''

theorem Crosses.id : Crosses X X ν α β (fun _ => aid _) where
  ev _ := Mor.aid_seq _
  rad _ _ _ _ := (Mor.aid_seq _).trans (Mor.seq_aid _).symm

theorem Crosses.comp {c : Family X Y ν α β} {d : Family Y Z ν α β}
    (hc : Crosses X Y ν α β c) (hd : Crosses Y Z ν α β d) :
    Crosses X Z ν α β (fun w => c w ≫ₐ d w) where
  ev hw := by rw [Mor.seq_assoc, hd.ev hw, hc.ev hw]
  rad p _ _ hw := by rw [Mor.seq_assoc, hd.rad p hw, ← Mor.seq_assoc, hc.rad p hw, Mor.seq_assoc]

theorem Sends.refl : Sends X X ν α β := ⟨_, .id⟩

theorem Sends.trans (h : Sends X Y ν α β) (g : Sends Y Z ν α β) : Sends X Z ν α β :=
  ⟨_, h.crosses.comp g.crosses⟩

/-- Naturality in windows, with a functor allowed (e.g., translation for windows of
equal length). -/
theorem Crosses.functor {c : Family X Y ν α β} {d : Family X Y ν' α' β'}
    (hc : Crosses X Y ν α β c) (hd : Crosses X Y ν' α' β' d)
    (hx : X.Good ν ρ q) (hy : Y.Good ν' ρ q) (le : α ≤ β) (le' : α' ≤ β')
    (H : AF R.C R.C)
    (τ : ∀ A, Mor (H (F A)) (G A))
    (hn : ∀ {A B} (f : Mor A B), H.map ((F).map f) ≫ₐ τ B = τ A ≫ₐ (G).map f)
    (u : ℝ) : H.map (c u) ≫ₐ τ _ = τ _ ≫ₐ d u := by
  obtain ⟨w, h, hw, hw'⟩ :=
    ((hy.broad le').and ((eventually_ge_atTop u).and (eventually_ge_atTop 0))).exists
  have he : H.map (c w) ≫ₐ τ _ = τ _ ≫ₐ d w := by
    apply h.cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, ← hn, ← Mor.seq_assoc, ← H.map_seq, hc.ev hw',
      hd.ev hw', hn]
  apply (H.map_isIso (hx.iso hw le)).cancel_left.mp
  rw [← Mor.seq_assoc, ← H.map_seq, ← hc.rad q hw, H.map_seq, Mor.seq_assoc, hn,
    ← Mor.seq_assoc, he, Mor.seq_assoc, hd.rad q hw, ← Mor.seq_assoc, ← hn, Mor.seq_assoc]

/-- Naturality in windows. -/
theorem Crosses.natural {c : Family X Y ν α β} {d : Family X Y ν' α' β'}
    (hc : Crosses X Y ν α β c) (hd : Crosses X Y ν' α' β' d)
    (hx : X.Good ν ρ q) (hy : Y.Good ν' ρ q) (le : α ≤ β) (le' : α' ≤ β')
    (τ : ∀ A, Mor (F A) (G A))
    (hn : ∀ {A B} (f : Mor A B), (F).map f ≫ₐ τ B = τ A ≫ₐ (G).map f)
    (u : ℝ) : c u ≫ₐ τ _ = τ _ ≫ₐ d u :=
  hc.functor hd hx hy le le' (AF.id _) τ hn u

theorem Crosses.range_le {c : Family X Y ν α β} (hc : Crosses X Y ν α β c) {w} (hw : 0 ≤ w) :
    ((F).map (X.ev w)).range ≤ ((F).map (Y.ev w)).range := by
  rw [← hc.ev hw]
  exact Mor.range_seq_le ..

/-- A crossing exists as soon as there is incidence at all sufficiently large widths. -/
theorem sends_of_eventually
    (hx : X.Good ν ρ q) (hy : Y.Good ν ρ q) (le : α ≤ β)
    (h : ∀ᶠ w in atTop, ((F).map (X.ev w)).range ≤ ((F).map (Y.ev w)).range) :
    Sends X Y ν α β := by
  -- On a tail, we can just restrict the identity on the tape.
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 0).and ((hy.broad le).and h))
  have haux (w : ℝ) : ∃ c : Mor (F (X.X w)) (F (Y.X w)),
      a ≤ w → c ≫ₐ (F).map (Y.ev w) = (F).map (X.ev w) := by
    by_cases hw : a ≤ w
    · obtain ⟨c, hc⟩ := (ha w hw).2.1.exists_lift _ (ha w hw).2.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => (hw h').elim⟩
  choose c hc using haux
  have hr p {v w} (hv : a ≤ v) (hw : v ≤ w) :
      c w ≫ₐ (F).map (Y.rad p v w) = (F).map (X.rad p v w) ≫ₐ c v := by
    have hv0 := (ha v hv).1
    apply (ha v hv).2.1.cancel.mp
    rw [Mor.seq_assoc, ← (F).map_seq, ← hy.ev p hv0 hw, (F).map_seq, ← Mor.seq_assoc,
      hc w (hv.trans hw)]
    rw [Mor.seq_assoc, hc v hv, ← (F).map_seq, ← (F).map_seq, ← hx.ev p hv0 hw]
  -- Transport down to all widths along q.
  have lift (u : ℝ) : ∃ d : Mor (F (X.X u)) (F (Y.X u)),
      ∀ w, a ≤ w → u ≤ w → c w ≫ₐ (F).map (Y.rad q u w) = (F).map (X.rad q u w) ≫ₐ d := by
    let v := max a u
    have hv : u ≤ v := le_max_right ..
    obtain ⟨g,hg,_⟩ := hx.iso hv le
    let d := g ≫ₐ c v ≫ₐ (F).map (Y.rad q u v)
    have hd : (F).map (X.rad q u v) ≫ₐ d = c v ≫ₐ (F).map (Y.rad q u v) := by
      dsimp only [d]
      rw [← Mor.seq_assoc, hg, Mor.aid_seq]
    refine ⟨d, fun w hw huw => ?_⟩
    have hvw : v ≤ w := max_le hw huw
    rw [← hy.rad_trans q hv hvw, (F).map_seq, ← Mor.seq_assoc, hr q (le_max_left ..) hvw,
      Mor.seq_assoc, ← hd, ← Mor.seq_assoc, ← (F).map_seq, hx.rad_trans q hv hvw]
  choose d hd using lift
  -- These maps give the crossing: check diagrams after going up sufficiently far via q.
  refine ⟨d, ?_, ?_⟩
  · intro u hu
    let w := max a u
    have hw : u ≤ w := le_max_right ..
    apply (hx.iso hw le).cancel_left.mp
    rw [← Mor.seq_assoc, ← hd u w (le_max_left ..) hw, Mor.seq_assoc, ← (F).map_seq,
      ← hy.ev q hu hw, (F).map_seq, ← Mor.seq_assoc, hc w (le_max_left ..),
      ← (F).map_seq, ← (F).map_seq, ← hx.ev q hu hw]
  · intro p u v huv
    let b := max a u
    have hub : u ≤ b := le_max_right ..
    have hb : a ≤ b := le_max_left ..
    let w := v - u + b
    have e : v-u = w-b := (add_sub_cancel_right ..).symm
    have hbw : b ≤ w := by linarith
    have hvw : v ≤ w := by linarith
    apply (hx.iso hvw le).cancel_left.mp
    rw [← Mor.seq_assoc, ← hd v w (hb.trans hbw) hvw, Mor.seq_assoc, ← (F).map_seq,
      hy.rad_comm p q huv hub e, (F).map_seq, ← Mor.seq_assoc, hr p hb hbw, Mor.seq_assoc,
      hd u b hb hub, ← Mor.seq_assoc, ← (F).map_seq, ← hx.rad_comm p q huv hub e,
      (F).map_seq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane
