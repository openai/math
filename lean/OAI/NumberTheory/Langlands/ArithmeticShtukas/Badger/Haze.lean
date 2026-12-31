module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Lantern
public import OAI.NumberTheory.Langlands.Evening
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRYRibbon
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee

/-!
At each lantern center the exact twilight diadem has clipped polynomial trait.
The same trait, at any given large finite precision M on all but one coordinate,
therefore fits throughout a lantern neighborhood (of course keeping that one
coordinate exact).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


open Polynomial

variable (l) (u : ℕ) (z : Bundle g p)

abbrev crystal : Diadem (g.arcRise l) :=
  ⟨(l.twilight u).stamp ⟨g.slot l, z⟩, u⟩

variable (m : ℕ+) (i : g.setup.clock.Panel)

open Classical in
abbrev fog : Diadem (g.arcRise l) :=
  { crystal l u z with
    stamp := {
      (crystal l u z).stamp with
      N := fun _ j ↦ if j = i then none else some m
    }
  }

lemma fog_trait : (fog l u z m i).A.T = (crystal l u z).A.T := rfl

lemma fog_keeps : (fog l u z m i).stamp.N () i = none := ite_eq_left rfl

lemma fog_other (j : _) (h : j ≠ i) : (fog l u z m i).stamp.N () j = some m :=
  ite_eq_right h

lemma fog_bound (j n) (h : (fog l u z m i).A.N j = some n) : m ≤ n := by
  change (fog l u z m i).stamp.N ()
    ((g.arcRise l).panel (g.arcRise l).base j).2 = some n at h
  generalize ((g.arcRise l).panel (g.arcRise l).base j).2 = y at h
  by_cases e : y = i
  · rw [e, fog_keeps] at h
    contradiction
  rw [fog_other _ _ _ _ _ _ e] at h
  exact (Option.some.inj h).le

lemma fog_anchor : ∃ j, (fog l u z m i).A.N j = none := by
  let e := (g.arcRise l).panel (g.arcRise l).base
  refine ⟨e.symm ((), i), ?_⟩
  change (fog l u z m i).stamp.N () (e (e.symm ((), i))).2 = _
  rw [e.apply_symm_apply]
  exact fog_keeps ..

lemma fog_open : (fog l u z m i).Opens :=
  Signet.opens_of_ordinary _ (g.arcRise_ordinary l)

variable {z}

lemma Dawn.lock (h : Dawn z) (j N) :
    lockAt l.field (z j) (l.twilight u).t ((crystal l u z).stamp.q () j) N := by
  have hj : (l.twilight u).Taggable (z j) := by
    obtain ⟨k, hk, e⟩ := h j
    rw [e]
    exact l.twilight_hue u k hk
  refine ⟨0, ?_⟩
  rw [mul_zero, add_zero]
  exact hj.tagged.2

lemma Dawn.squared (h : Dawn z) (j) : X ^ 2 ∣ (crystal l u z).stamp.q () j := by
  change _ ∣ (l.twilight u).polynomial (z j)
  obtain ⟨k, hk, e⟩ := h j
  rw [e]
  cases k with
  | none =>
    rw [(l.twilight_none u).polynomial_eq]
    exact dvd_zero _
  | some n =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hk n rfl)
    rw [(l.twilight_hue_poly u n).polynomial_eq]
    apply pow_dvd_pow
    exact Nat.le_mul_of_pos_right _ (pow_pos p.prop.pos _)

lemma Dawn.fog_square (h : Dawn z) (j) :
    X ^ 2 ∣ (fog l u z m i).A.T.q j :=
  h.squared l u ((g.arcRise l).panel _ j).2

/-- reduce lantern test to the local construction with given large precision -/
theorem Lantern.of_fog {T : Bundle g p → Prop}
    (h : ∀ z, Dawn z → ∃ m, ∀ i z', Standard z' →
      (fog l u z m i).Fits (fun _ ↦ z') → T z') : Lantern T := by
  intro z hz
  obtain ⟨m, hm⟩ := h z hz
  let w := - Real.log ‖(l.twilight u).t ^ (m : ℕ)‖
  refine ⟨max 1 w, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  rintro z' st near ⟨i, ei⟩
  apply hm i z' st
  rintro ⟨⟩ j
  change lockAt l.field (z' j) _ _ _
  by_cases e : j = i
  · rw [e, ei]
    exact hz.lock l u i _
  rw [fog_other _ _ _ _ _ _ e]
  exact (hz.lock l u j (some m)).nearby (l.twilight u).nonzero (st j)
    (near.mono (le_max_right 1 w) j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
