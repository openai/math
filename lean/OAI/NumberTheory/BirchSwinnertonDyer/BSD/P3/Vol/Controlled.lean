module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.DenomTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} {I J : Type*}

namespace Ban

variable (X : Ban ℝ P) (L : X.obj.Part)

/-- Cost of killing lattice vectors of radius ≤ r. -/
def dcost (r : ℝ) : ℝ≥0∞ := h (L ⊓ X.ball r) ⊥

/-- Cost of approximating to radius r by lattice vectors. -/
def ccost (r : ℝ) : ℝ≥0∞ := h ⊤ (L + X.ball r)

private theorem hmono {Y : P.RAb} {A B A' B' : Y.Part} (ha : A ≤ A') (hb : B' ≤ B) :
    h A B ≤ h A' B' := by
  refine iSup_le fun U ↦ iSup_le fun x ↦ iSup_le fun hx ↦
    le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le (ha hx) ?_))
  exact cost_mono (fun _ h ↦ hb h)

@[gcongr] theorem dcost_mono {r s : ℝ} (hrs : r ≤ s) :
    X.dcost L r ≤ X.dcost L s :=
  hmono (inf_le_inf le_rfl (X.gauge.ball_mono hrs)) le_rfl

@[gcongr] theorem ccost_anti {r s : ℝ} (hrs : r ≤ s) :
    X.ccost L s ≤ X.ccost L r :=
  hmono le_rfl (add_le_add le_rfl (X.gauge.ball_mono hrs))

end Ban

namespace Lat

abbrev dcost (X : Lat P) : ℝ → ℝ≥0∞ := X.arch.dcost X.L
abbrev ccost (X : Lat P) : ℝ → ℝ≥0∞ := X.arch.ccost X.L

/-- Property of a controlled family. -/
def Controlled (u : I → ℝ) (X : I → Lat P) : Prop :=
  ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
    ∀ i, |u i| ≤ t →
      (X i).dcost (Real.exp (-(Q t))) ≤ err t ∧
      (X i).ccost (Real.exp (Q t)) ≤ err t

/-- Controlled as a singleton family. -/
def IsControlled (X : Lat P) : Prop := Controlled (fun _ : Unit ↦ 0) (fun _ ↦ X)

@[gcongr] theorem dcost_mono (X : Lat P) {r s : ℝ} (hrs : r ≤ s) :
    X.dcost r ≤ X.dcost s := Ban.dcost_mono _ _ hrs

@[gcongr] theorem ccost_anti (X : Lat P) {r s : ℝ} (hrs : r ≤ s) :
    X.ccost s ≤ X.ccost r := Ban.ccost_anti _ _ hrs

variable {u v : I → ℝ} {X Y : I → Lat P}

namespace Controlled

theorem congr (hx : Controlled u X) (h : ∀ i, X i = Y i) : Controlled u Y := funext h ▸ hx

theorem reindex (hx : Controlled u X) (r : J → I) :
    Controlled (fun j ↦ u (r j)) (fun j ↦ X (r j)) :=
  let ⟨Q, h⟩ := hx
  ⟨Q, fun t ht j ↦ h t ht (r j)⟩

theorem of_surjective {r : J → I} (hr : Function.Surjective r)
    (hx : Controlled (fun j ↦ u (r j)) (fun j ↦ X (r j))) : Controlled u X := by
  obtain ⟨Q, h⟩ := hx
  refine ⟨Q, fun t ht i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hr i
  exact h t ht j

theorem mono (hx : Controlled u X) (hu : Poly v u) : Controlled v X := by
  obtain ⟨Q, h⟩ := hx
  obtain ⟨R, hr⟩ := hu
  refine ⟨Q.comp (Growth.id + R), fun t ht i hi ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (R.nonneg _)
  obtain ⟨hd, hc⟩ := h _ (ht.trans ht') i
    ((hr i).trans ((R.mono hi).trans (le_add_of_nonneg_left ht0)))
  simp only [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right ht0]
  exact ⟨hd.trans (err_anti ht'), hc.trans (err_anti ht')⟩

theorem single (hx : Controlled u X) (i : I) : (X i).IsControlled :=
  (hx.reindex (fun _ ↦ i)).mono (.const _ _)

private theorem relax {X : Lat P} {a b t : ℝ} (hab : a ≤ b)
    (h : X.dcost (Real.exp (-a)) ≤ err t ∧ X.ccost (Real.exp a) ≤ err t) :
    X.dcost (Real.exp (-b)) ≤ err t ∧ X.ccost (Real.exp b) ≤ err t := by
  constructor
  · exact le_trans (by gcongr) h.1
  · exact le_trans (by gcongr) h.2

theorem cases (p : I → Prop)
    (h₁ : Controlled (fun i : Subtype p ↦ u i) (fun i ↦ X i))
    (h₂ : Controlled (fun i : {i // ¬p i} ↦ u i) (fun i ↦ X i)) :
    Controlled u X := by
  obtain ⟨Q, hq⟩ := h₁
  obtain ⟨R, hr⟩ := h₂
  refine ⟨Q + R, fun t ht i hi ↦ ?_⟩
  rw [Growth.add_apply]
  by_cases h : p i
  · exact relax (le_add_of_nonneg_right (R.nonneg _)) (hq t ht ⟨i, h⟩ hi)
  · exact relax (le_add_of_nonneg_left (Q.nonneg _)) (hr t ht ⟨i, h⟩ hi)

theorem mk
    (hd : ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
      ∀ i, |u i| ≤ t → (X i).dcost (Real.exp (-(Q t))) ≤ err t)
    (hc : ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
      ∀ i, |u i| ≤ t → (X i).ccost (Real.exp (Q t)) ≤ err t) :
    Controlled u X := by
  obtain ⟨Q, hd⟩ := hd
  obtain ⟨R, hc⟩ := hc
  refine ⟨Q + R, fun t ht i hi ↦ ?_⟩
  rw [Growth.add_apply]
  refine ⟨le_trans ?_ (hd t ht i hi), le_trans ?_ (hc t ht i hi)⟩ <;>
    gcongr <;> simp [Q.nonneg, R.nonneg]

/-- Test the lattice bounds on reindexed families at polynomially
bounded expenditures (cf. `ScaledWeight.test`). -/
theorem test (hx : Controlled u X) {v : J → ℝ} (r : J → I)
    (hu : Poly v (fun j ↦ u (r j))) (t : J → ℝ) (ht : Poly v t) :
    ∃ p : J → ℝ, Poly v p ∧ (∀ j, 0 ≤ p j) ∧ ∀ j,
      (X (r j)).dcost (Real.exp (-(p j))) ≤ err (t j) ∧
      (X (r j)).ccost (Real.exp (p j)) ≤ err (t j) := by
  obtain ⟨Q, h⟩ := hx
  refine ⟨_, ((hu.abs.max ht).max (.const _ 1)).growth Q, fun j ↦ Q.nonneg _, fun j ↦ ?_⟩
  obtain ⟨hd, hc⟩ := h (max (max |u (r j)| (t j)) 1) (le_max_right ..) (r j)
    ((le_max_left ..).trans (le_max_left ..))
  have ht' := err_anti (show t j ≤ max (max |u (r j)| (t j)) 1 from
    (le_max_right ..).trans (le_max_left ..))
  exact ⟨hd.trans ht', hc.trans ht'⟩

/-- To get control, suffice countable tests with parameter t ≥ 1
dominating the input parameter. -/
theorem of_test
    (H : ∀ (t : ℕ → ℝ), (∀ j, 1 ≤ t j) →
      ∀ (r : ℕ → I), (∀ j, |u (r j)| ≤ t j) →
      ∃ p : ℕ → ℝ, Poly t p ∧ ∀ j,
        (X (r j)).dcost (Real.exp (-(p j))) ≤ err (t j) ∧
        (X (r j)).ccost (Real.exp (p j)) ≤ err (t j)) :
    Controlled u X := by
  by_contra h
  unfold Controlled at h
  simp only [not_exists, not_forall] at h
  choose t ht i hi h using fun n : ℕ ↦ h ((2 + Growth.id) ^ n)
  obtain ⟨p, ⟨Q, hq⟩, hp⟩ := H t ht i hi
  obtain ⟨n, hn⟩ := Q.power
  apply h n (relax _ (hp n))
  have ht0 : 0 ≤ t n := zero_le_one.trans (ht n)
  refine (le_abs_self _).trans ((hq n).trans ?_)
  simpa [ht0, abs_of_nonneg] using hn _ ht0

theorem of_seq (hx : ∀ r : ℕ → I, Controlled (fun n ↦ u (r n)) (fun n ↦ X (r n))) :
    Controlled u X := by
  apply of_test
  intro t ht r hr
  obtain ⟨p, hp, -, h⟩ := (hx r).test id ((Poly.refl t).of_le' hr) t (.refl t)
  exact ⟨p, hp, h⟩

end Controlled

theorem IsControlled.const {X : Lat P} (hx : X.IsControlled) (u : I → ℝ) :
    Controlled u (fun _ ↦ X) :=
  (Controlled.reindex hx (fun _ ↦ ())).mono (.const _ _)

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
