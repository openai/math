module

public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Core
public import OAI.NumberTheory.EllipticRank.Down.Swell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Cardinal NSA Filter Pas
variable {S : NSA.Obj.{0}}

@[internal] def packetDeck (S : NSA.Obj.{0}) : NSA.Obj := ★(Σ m, Badge S m)
@[internal] def tag (p : packetDeck S) : ℕˢ := ★(p.1)
@[internal] def badge (p : packetDeck S) : Rotor S (tag p) := ★(p.2)

@[internal] def bag {m} (r : Rotor S m) : packetDeck S := ★(⟨m,r⟩)

lemma swDeck {P : ℝˢ → ∀ m, Rotor S m → Prop}
    (h : ∀ᶠ u in Swell, ∀ d : packetDeck S, P u _ (badge d)) :
    ∀ᶠ u in Swell, ∀ m r, P u m r := by
  filter_upwards [h] with u h m r
  obtain ⟨d,e,j⟩ : ∃ d : packetDeck S, tag d = m ∧ bag (badge d) = bag r := by
    standardize
    exact ⟨⟨_,_⟩,rfl,rfl⟩
  subst m
  have inj : ∀ m (x y : Rotor S m), bag x = bag y → x = y := by
    standardize
    intro m x y h; cases h; rfl
  exact (inj _ _ _ j) ▸ h d

instance [f : HFinite S] : Common (Paint S) := ⟨by
  standardize with f
  rw [mk_arrow, lift_id,lift_id,mk_real]
  apply le_trans _ continuum_power_aleph0.le
  exact power_le_power_left (by simp [continuum_ne_zero]) mk_le_aleph0⟩

instance [f : HFinite S] : Common (Orders S) := ⟨by
  standardize with f
  have : Finite Route := Finite.of_injective
    (fun r => (r.first,r.rev)) (by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl)
  exact mk_le_aleph0.trans aleph0_le_continuum⟩

instance [f : HFinite S] : Common (packetDeck S) := ⟨by
  standardize with f
  have p (m) : Finite (Port S (Twin m)) := Finite.of_injective
    (fun r => (r.get,r.put)) (by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl)
  have r (m) : Countable (Rail S m) :=
    (show Function.Injective (fun x : Rail S m => (x.strip,x.gap)) from
      by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl).countable
  have e : Function.Injective (fun x : (Σ m, Badge S m) =>
      ((⟨x.1,(x.2.rail,x.2.k)⟩ : Σ m, Rail S m × (S → ℤ)),
        x.2.θ,x.2.a,x.2.w)) := by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h; cases h; rfl
  apply (mk_le_of_injective e).trans
  simp only [mk_prod,mk_real,lift_id]
  exact (mul_le_mul' mk_le_aleph0 le_rfl).trans (by simp)⟩
