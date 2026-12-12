module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Calculus

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}
variable {I : Type} [FrameIx I] [Finite I]

instance : IsModularLattice (b.Orb I) := ValuedOrder.modular

open Filter

variable {J K : Band} {X Y : b.Orb I}

theorem eventually_size (X Y : b.Orb I) :
    ∀ᶠ K in atTop, size (band K X) - size (band K Y) = tally X - tally Y := by
  filter_upwards [eventually_gap X Y, eventually_gap Y X] with K p q
  exact (gap_sub (band K X) (band K Y)).symm.trans (by rw [p,q,gap_sub])

theorem eventually_le (X Y : b.Orb I) :
    ∀ᶠ K in atTop, band K X ≤ band K Y ↔ X ≤ Y := by
  filter_upwards [eventually_gap X Y] with K p
  rw [← gap_zero,p,gap_zero]

theorem le_of_frequently (p : ∃ᶠ K in atTop, band K X ≤ band K Y) : X ≤ Y := by
  obtain ⟨K,h,g⟩ := (p.and_eventually (eventually_le X Y)).exists
  exact g.mp h

theorem eq_of_frequently (p : ∃ᶠ K in atTop, band K X = band K Y) : X = Y :=
  le_antisymm (le_of_frequently (p.mono fun _ => Eq.le)) (le_of_frequently (p.mono fun _ => Eq.ge))

theorem gap_band_mono (X Y : b.Orb I) (h : J ≤ K) :
    gap (band J X) (band J Y) ≤ gap (band K X) (band K Y) := by
  rw [← restrict_band h, ← restrict_band h Y]
  exact (joint_restrict J).gap_le ..

theorem gap_band (J : Band) (X Y : b.Orb I) :
    gap (band J X) (band J Y) ≤ gap X Y := by
  obtain ⟨K,h,g⟩ := ((eventually_ge_atTop J).and (eventually_gap X Y)).exists
  exact (gap_band_mono X Y h).trans_eq g

@[gcongr] theorem band_mono (K : Band) : Monotone (band (b := b) (I := I) K) :=
  Joint.mono_of_nonexp (gap_band K)

theorem joint_band (J : Band) : Joint (band (b := b) (I := I) J) where
  gap_le := gap_band J
  gap_eq {A B X Y} e hx hy := by
    obtain ⟨K,h,w,g⟩ := ((eventually_ge_atTop J).and ((eventually_size B A).and
      (eventually_gap X Y))).exists
    rw [← restrict_band h, ← restrict_band h Y, ← g]
    refine (joint_restrict J).gap_eq ?_ ⟨band_mono K hx.1,band_mono K hx.2⟩
      ⟨band_mono K hy.1,band_mono K hy.2⟩
    rw [restrict_band h,restrict_band h,e]
    exact w.symm

theorem le_iff : X ≤ Y ↔ ∀ K, band K X ≤ band K Y :=
  ⟨fun h K => band_mono K h, fun p => le_of_frequently (.of_forall p)⟩

theorem band_ext (p : ∀ K, band K X = band K Y) : X = Y :=
  eq_of_frequently (.of_forall p)

variable {x : Roll a t (ixOf I)}

theorem Sound.uniq (h : b.Sound x X) (p : b.Sound x Y) : X = Y :=
  band_ext fun K => (h.band K).uniq (p.band K)

open Classical in
def orb (b : PadCalculus k a t) (I : Type) [FrameIx I] [Finite I]
    (x : Roll a t (ixOf I)) : b.Orb I :=
  if h : x.Viable then (b.sound_for I h).choose else Classical.ofNonempty

theorem sound_orb (b : PadCalculus k a t) (I : Type) [FrameIx I] [Finite I]
    {x : Roll a t (ixOf I)} (h : x.Viable) : b.Sound x (b.orb I x) := by
  rw [orb,dite_eq_left h]
  exact (b.sound_for I h).choose_spec

theorem Sound.orb_eq (h : b.Sound x X) : b.orb I x = X :=
  (b.sound_orb I h.viable).uniq h

@[simp] theorem ht_trim (X : b.Orb I) : trim (tally X) = tally X := by
  obtain ⟨x,h⟩ := sound_exists X
  simp [h.ht]

@[simp] theorem gap_trim (X Y : b.Orb I) : trim (gap X Y) = gap X Y := by
  simp [gap]

open Set

structure Resolved (K : Band) (X Y : b.Orb I) : Prop where
  le : X ≤ Y
  eq : size (band K Y) - size (band K X) = tally Y - tally X

theorem resolved_refl (K : Band) (X : b.Orb I) : Resolved K X X :=
  ⟨le_rfl, by simp⟩

theorem eventually_resolved (h : X ≤ Y) : ∀ᶠ K in atTop, Resolved K X Y :=
  (eventually_size Y X).mono fun _ e => ⟨h,e⟩

namespace Resolved

variable {A B : b.Orb I}

theorem mono (h : Resolved J A B) (g : J ≤ K) : Resolved K A B := by
  have t := (joint_restrict J).ht_sub_le (band_mono K h.le)
  simp only [restrict_band g] at t
  exact ⟨h.le, le_antisymm ((joint_band K).ht_sub_le h.le) (h.eq.symm.trans_le t)⟩

theorem gap_eq (h : Resolved K A B) (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    gap (band K X) (band K Y) = gap X Y :=
  (joint_band K).gap_eq h.eq hx hy

theorem size_sub (h : Resolved K A B) (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    size (band K X) - size (band K Y) = tally X - tally Y :=
  (joint_band K).ht_sub h.eq hx hy

theorem band_sup (h : Resolved K A B) (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    band K (X ⊔ Y) = band K X ⊔ band K Y :=
  (joint_band K).sup h.eq hx hy

theorem band_inf (h : Resolved K A B) (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    band K (X ⊓ Y) = band K X ⊓ band K Y :=
  (joint_band K).inf h.eq hx hy

theorem band_le (h : Resolved K A B) (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    band K X ≤ band K Y ↔ X ≤ Y :=
  (joint_band K).le_iff h.eq hx hy

theorem injOn (h : Resolved K A B) : InjOn (band K) (Icc A B) :=
  (joint_band K).injOn h.eq

theorem eq_of_near (h : Resolved K A B) (bd : K.Bounded (sLog k))
    (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B)
    {x y} (p : b.Sound x X) (q : b.Sound y Y) (g : x.Near (sLog k) y) : X = Y :=
  h.injOn hx hy (p.band_eq q g bd)

theorem sub (h : Resolved K A B) (p : A ≤ X) (q : X ≤ Y) (r : Y ≤ B) :
    Resolved K X Y :=
  ⟨q,h.size_sub ⟨p.trans q,r⟩ ⟨p,q.trans r⟩⟩

theorem trans (h : Resolved K A X) (g : Resolved K X B) : Resolved K A B :=
  ⟨h.le.trans g.le, by linarith only [h.eq,g.eq]⟩

end Resolved

theorem eventually_band_inf (X Y : b.Orb I) :
    ∀ᶠ K in atTop, band K (X ⊓ Y) = band K X ⊓ band K Y := by
  filter_upwards [eventually_resolved (show X ⊓ Y ≤ X ⊔ Y from inf_le_left.trans le_sup_left)]
  exact fun _ h => h.band_inf ⟨inf_le_left,le_sup_left⟩ ⟨inf_le_right,le_sup_right⟩

theorem eventually_band_sup (X Y : b.Orb I) :
    ∀ᶠ K in atTop, band K (X ⊔ Y) = band K X ⊔ band K Y := by
  filter_upwards [eventually_resolved (show X ⊓ Y ≤ X ⊔ Y from inf_le_left.trans le_sup_left)]
  exact fun _ h => h.band_sup ⟨inf_le_left,le_sup_left⟩ ⟨inf_le_right,le_sup_right⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
