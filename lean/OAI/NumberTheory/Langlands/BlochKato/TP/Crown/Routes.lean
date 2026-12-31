module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Euchre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.HitLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.LegalGood
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Safe

/-!
# Crown: stamp expeditions

At sufficiently large sets of places we will be able to run trials;
here we give some arithmetic facts, including Tate wind and Armor hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Armor ENV.Shader CMP Filter

variable {p : ℕ} [Fact p.Prime] {S : Finset VPlace}

set_option backward.isDefEq.respectTransparency.types false in
/-- Fresh stamp spot for this prime. -/
lemma pin_mem (h : Safe p S) : (pSpot p).toPlace ∈ S :=
  h.prime _ (by simp [pSpot])

abbrev here (h : Safe p S) : ↥S := ⟨_, pin_mem h⟩

omit [Fact p.Prime] in
lemma scene (h : Safe p S) : Scene S (Real.log 2) where
  pos := Real.log_pos (by norm_num)
  arch := h.arch
  avoids q hq := Real.log_le_log (by norm_num) (by exact_mod_cast q.p.prop.two_le)

private lemma sound_of
    {K : Type} [Group K] [TopologicalSpace K]
    {I : Type} [Fintype I] [DecidableEq I]
    {r : Rotor K p I} (hr : r.Sound)
    (ur : ∀ q, (Wind.place q).toPlace ∉ S → r.Unram (Wind.place q)) :
    Sound r.P S := by
  refine ⟨hr.P_one, hr.P_mul, hr.P_continuous, fun v hv ↦ ?_⟩
  obtain ⟨_, rfl⟩ := FinPlace.ratEquiv.symm.surjective v
  exact ur _ hv

lemma square_sound (h : Safe p S) (n : ℤ) : Sound (square ℚ p n) S := by
  refine ⟨map_one _, map_mul _, continuous_square .., fun v hv σ hσ ↦ ?_⟩
  obtain ⟨q, rfl⟩ := FinPlace.ratEquiv.symm.surjective v
  have ne : q ≠ ⟨p, Fact.out⟩ := by rintro rfl; exact hv (pin_mem h)
  have e := (Wind.cyclo_facts ne).2 σ hσ
  change square ℚ p n ((Wind.place q).loc.galMap σ) = _
  ext ⟨⟩ ⟨⟩
  simp [square_apply, e]

lemma chassis_square (p : ℕ) [Fact p.Prime] : chassis p = square ℚ p 1 := by
  refine MonoidHom.ext fun σ ↦ ?_
  ext ⟨⟩ ⟨⟩
  simp [chassis_apply, square_apply]

lemma toy_sound (h : Safe p S) : Sound (chassis p) S :=
  chassis_square p ▸ square_sound h 1

lemma toy_ink (s : Safe p S) {t : Toy p} (ht : t.Legal.{0}) :
    t.ink.Good S (pSpot p) :=
  BKF.Kit.Wing.ink_good ht.wing (toy_sound s).cont (map_one _) (map_mul _)
    ht.restriction (toy_sound s).unram

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}

structure Routes (c : Cargo K p Δ ι d) (S : Finset VPlace) : Prop where
  legal : c.Legal.{0}
  safe : Safe p S
  covers : ∀ q ∈ c.bad, (Wind.place q).toPlace ∈ S
  taxed : Pixel.Taxed c.q S

namespace Routes

open ArithmeticGeometry.Langlands

lemma often (tax : Pixel.TaxAPI K) (legal : c.Legal.{0}) :
    ∀ᶠ S in atTop, Routes c S ∧ Safe 2 S := by
  classical
  obtain ⟨S₀, h⟩ := tax.exists_taxed c.q
  filter_upwards [eventually_safe p, eventually_safe 2, eventually_ge_atTop S₀,
    eventually_ge_atTop (c.bad.image fun q ↦ (Wind.place q).toPlace)]
    with S safe safe₂ low contains
  exact ⟨⟨legal, safe, fun _ b ↦ contains (Finset.mem_image_of_mem _ b), h.mono low⟩, safe₂⟩

variable (tr : Routes c S)

abbrev ρ := tr.legal.sound.globalRep

abbrev tate (c : Cargo K p Δ ι d) := Rotor.tate K p (Unit × Unit) c.n

include tr

lemma not_bad {q} (h : (Wind.place q).toPlace ∉ S) : q ∉ c.bad :=
  mt (tr.covers q) h

lemma sound : Sound tr.ρ S :=
  sound_of tr.legal.sound (fun _ h ↦ tr.legal.unram _ (tr.not_bad h))

lemma ink : c.ink.Good S (pSpot p) :=
  BKF.Kit.Wing.ink_good tr.legal.wing tr.sound.cont tr.sound.one tr.sound.mul
    tr.legal.restriction tr.sound.unram

lemma effective_sound : Sound c.effective.P S := by
  refine sound_of (tr.legal.sound.twist c.n) (fun q h g hg ↦ ?_)
  have ne : q ≠ ⟨p, Fact.out⟩ := by rintro rfl; exact h (pin_mem tr.safe)
  simp [Rotor.twist, (Wind.cyclo_facts ne).2 g hg, tr.legal.unram _ (tr.not_bad h) g hg]

lemma tate_blow : (Wind.tate c.n).Blow (tate c) c.q c.bad :=
  Wind.blow_tate _ _ tr.legal.pBad

lemma tate_sound : Sound (tate c).P S :=
  sound_of (Rotor.sound_tate ..) (fun _ h ↦ tr.tate_blow.unram _ (tr.not_bad h))

lemma high : c.kit.n ≤ c.n :=
  tr.legal.wing.under.n_le.trans (by have := tr.legal.deep; omega)

lemma pos : 0 < c.n :=
  tr.legal.pos.trans_le tr.high

omit tr [GalCompact K] [Stabilizers K] [Fintype d]

lemma tate_square (c : Cargo K p Δ ι d) g :
    (tate c).P g ((), ()) ((), ()) = square ℚ p c.n g () () := by
  simp [tate, Rotor.tate, Rotor.twist, Rotor.trivial, square_apply]

lemma factor (c : Cargo K p Δ ι d) g i j :
    c.R.P g i j = (tate c).P g⁻¹ ((), ()) ((), ()) * c.effective.P g i j := by
  rw [tate_square, square_apply, map_inv, zpow_natCast, inv_pow]
  let r := cyclo ℚ p g ^ c.n
  change _ = (↑(r⁻¹) : ℤ_[p]) * (↑r * c.R.P g i j)
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end Routes

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
