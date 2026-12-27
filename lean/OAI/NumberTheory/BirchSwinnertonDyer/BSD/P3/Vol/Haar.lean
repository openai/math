module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
public import Mathlib.Topology.Instances.EReal.Lemmas


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {X Y Z : P.RAb} {U : P.C}

def gainOff (B : Gauge X) (v : X.Part → EReal) (x : X U) (D : Set ℝ) : EReal :=
  ⨅ s, ⨅ _ : 0 < s, ⨅ _ : s ∉ D, ((B.ball s).cost x : EReal) + v (B.ball s)

/-- Fingerprint of a Haar log volume. We include:
* finiteness on balls;
* a consequence of padding for two balls;
* the gain formula with the infimum off any countable set.

These suffice for uniqueness. We will see they imply all properties in
the Haar volume theorem, on a saturated site with `B.IsLC`. -/
structure IsHaar (B : Gauge X) (v : X.Part → EReal) : Prop where
  ball : ∀ t > 0, v (B.ball t) ≠ ⊥ ∧ v (B.ball t) ≠ ⊤
  compare : ∀ t > 0, ∀ s > 0,
    (h (B.ball t) (B.ball s) : EReal) + v (B.ball s) ∈
      Set.Icc (v (B.ball t)) (v (B.ball (t+s)))
  gain (A : X.Part) (D : Set ℝ) : D.Countable →
    v A = ⨆ U, ⨆ x : X U, ⨆ _ : A x, gainOff B v x D

open Classical in
/-- Haar log volume at a fixed origin on each LC group.

Specifically we normalize the radius-one ball in an arbitrarily chosen
LC gauge to volume zero, so in particular the zero group's log volume
is zero.
-/
def vol : X.Part → EReal :=
  if hX : LC X then
    Classical.epsilon (fun v => IsHaar hX.gauge v ∧ v (hX.gauge.ball 1) = 0)
  else fun _ => 0

/-- Haar log volume with origin shifted by `a`. -/
def volAt (a : ℝ) (A : X.Part) : EReal := vol A + a

def gain (B : Gauge X) (x : X U) : EReal := gainOff B vol x ∅

def FiniteVol (A : X.Part) : Prop := vol A ≠ ⊥ ∧ vol A ≠ ⊤

/-- Real part of log volume. -/
def volR (A : X.Part) : ℝ := (vol A).toReal

/-- Shift characterization along an iso of LC groups. -/
def IsLogDet (f : X ⟶ Y) (d : ℝ) : Prop :=
  ∀ A : X.Part, vol (A.image f) = vol A + d

/-- Logarithmic determinant of an iso in LC. The target volume is
the transported source volume plus `logDet f`. -/
def logDet (f : X ⟶ Y) : ℝ := Classical.epsilon (IsLogDet f)

/-- Defect characterized by the Fubini inequalities. -/
structure IsDefect (f : X ⟶ Y) (g : Y ⟶ Z) (d : ℝ) : Prop where
  fiber (S : Y.Part) : vol S ≤ vol (S.image g) + vol (S.preimage f) + d
  sum (S : Y.Part) (T : X.Part) : vol (S.image g) + vol T + d ≤ vol (S + T.image f)

/-- Fubini defect in a short exact sequence of LC groups. The middle
volume is the combined outer volumes plus `defect f g`. -/
def defect (f : X ⟶ Y) (g : Y ⟶ Z) : ℝ := Classical.epsilon (IsDefect f g)

/-- Counting normalization, on discrete groups. -/
def counting (X : P.RAb) : ℝ := -volR (⊥ : X.Part)

/-- Probability normalization, on compact groups. -/
def probability (X : P.RAb) : ℝ := -volR (⊤ : X.Part)

/-- Unit ball normalization, on finite Banach objects. -/
def Ban.ballOrigin (X : Ban 𝕜 P) : ℝ := -volR (X.ball 1)

theorem FiniteVol.coe_volR {A : X.Part} (hA : FiniteVol A) :
    (volR A : EReal) = vol A := EReal.coe_toReal hA.2 hA.1

@[simp] theorem volAt_zero (A : X.Part) : volAt 0 A = vol A := by simp [volAt]
theorem volAt_add (a b : ℝ) (A : X.Part) : volAt (a+b) A = volAt a A + b := by
  simp [volAt, add_assoc]

theorem FiniteVol.volAt_eq {A : X.Part} (hA : FiniteVol A) (a : ℝ) :
    volAt a A = ↑(volR A + a) := by rw [volAt, EReal.coe_add, hA.coe_volR]

theorem gain_def (B : Gauge X) (x : X U) :
    gain B x = ⨅ s, ⨅ _ : 0 < s, ((B.ball s).cost x : EReal) + vol (B.ball s) := by
  simp [gain, gainOff]

def addReal (a : ℝ) : EReal ≃o EReal where
  toFun x := x + a
  invFun x := x + ↑(-a)
  left_inv _ := by dsimp only; rw [add_assoc, ← EReal.coe_add]; simp
  right_inv _ := by dsimp only; rw [add_assoc, ← EReal.coe_add]; simp
  map_rel_iff' := fun {_ _} => (EReal.addLECancellable_coe a).add_le_add_iff_right

theorem iInf_add_real {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i) + a = ⨅ i, f i + a :=
  (addReal a).map_iInf f

theorem iSup_add_real {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨆ i, f i) + a = ⨆ i, f i + a :=
  (addReal a).map_iSup f

theorem volAt_ne_bot {a : ℝ} {A : X.Part} : volAt a A ≠ ⊥ ↔ vol A ≠ ⊥ := by
  simp [volAt, EReal.add_eq_bot_iff]

theorem volAt_ne_top {a : ℝ} {A : X.Part} : volAt a A ≠ ⊤ ↔ vol A ≠ ⊤ :=
  EReal.add_ne_top_iff_ne_top_left (by simp) (by simp)

theorem gainOff_shift (B : Gauge X) (v : X.Part → EReal) (a : ℝ) (x : X U) (D : Set ℝ) :
    gainOff B (fun s => v s + a) x D = gainOff B v x D + a := by
  simp only [gainOff, iInf_add_real, add_assoc]

theorem IsHaar.monotone {B : Gauge X} {v : X.Part → EReal} (hv : IsHaar B v) :
    Monotone v := by
  intro A A' h
  rw [hv.gain A ∅ Set.countable_empty, hv.gain A' ∅ Set.countable_empty]
  refine iSup_mono fun _ => iSup_mono fun _ => iSup_le fun ha => ?_
  exact le_iSup_of_le (h ha) le_rfl

theorem IsHaar.shift {B : Gauge X} {v : X.Part → EReal} (hv : IsHaar B v) (a : ℝ) :
    IsHaar B (fun s => v s + a) where
  ball t ht := by
    obtain ⟨h₁, h₂⟩ := hv.ball t ht
    exact ⟨by simp [EReal.add_eq_bot_iff, h₁], EReal.add_ne_top h₂ (by simp)⟩
  compare t ht s hs := by
    obtain ⟨h₁, h₂⟩ := hv.compare t ht s hs
    simpa only [← add_assoc] using
      Set.mem_Icc.mpr (And.intro (add_le_add_left h₁ (a : EReal)) (add_le_add_left h₂ (a : EReal)))
  gain A D hD := by simp only [hv.gain A D hD, iSup_add_real, gainOff_shift]

namespace IsHaar

variable {B : Gauge X} {v w : X.Part → EReal}

/-- Once the difference on balls is constant off countably
many radii, the gain formula immediately finishes. -/
theorem eq_shift (hv : IsHaar B v) (hw : IsHaar B w) (a : ℝ)
    (D : Set ℝ) (hD : D.Countable)
    (h : ∀ t > 0, t ∉ D → w (B.ball t) = v (B.ball t) + a) (A : X.Part) :
    w A = v A + a := by
  rw [hw.gain A D hD, (hv.shift a).gain A D hD]
  refine iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
  refine iInf_congr fun t => iInf_congr fun ht => iInf_congr fun ht' => ?_
  rw [h t ht ht']

theorem countable (hv : IsHaar B v) :
    {t | ¬ ContinuousAt (v ∘ B.ball) t}.Countable :=
  (hv.monotone.comp B.ball_mono).countable_not_continuousAt

/-- Compare against a common ball at a shrinking radius. -/
theorem cross_le (hv : IsHaar B v) (hw : IsHaar B w) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u)
    (hwt : ContinuousAt (w ∘ B.ball) t) (hvu : ContinuousAt (v ∘ B.ball) u) :
    v (B.ball t) + w (B.ball u) ≤ w (B.ball t) + v (B.ball u) := by
  have e (r : ℝ) : Tendsto (r + ·) (𝓝[>] 0) (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have lim : Tendsto (fun s => w (B.ball (t+s)) + v (B.ball (u+s)))
      (𝓝[>] 0) (𝓝 (w (B.ball t) + v (B.ball u))) :=
    (EReal.continuousAt_add (.inl (hw.ball _ ht).2) (.inl (hw.ball _ ht).1)).tendsto.comp
      ((hwt.tendsto.comp (e t)).prodMk_nhds (hvu.tendsto.comp (e u)))
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (add_le_add (hv.compare _ ht _ hs).1 (hw.compare _ hu _ hs).1).trans ?_
  exact le_trans (le_of_eq (by ac_rfl)) (add_le_add (hw.compare _ ht _ hs).2 (hv.compare _ hu _ hs).2)

theorem unique (hv : IsHaar B v) (hw : IsHaar B w) :
    ∃ a : ℝ, ∀ A, w A = v A + a := by
  let D := {t | ¬ ContinuousAt (v ∘ B.ball) t} ∪ {t | ¬ ContinuousAt (w ∘ B.ball) t}
  have hd : D.Countable := hv.countable.union hw.countable
  by_cases h : ∃ u > 0, u ∉ D
  swap
  · exact ⟨0, hv.eq_shift hw 0 D hd fun t ht ht' => (h ⟨t, ht, ht'⟩).elim⟩
  obtain ⟨u, hu, hu'⟩ := h
  let x := (v (B.ball u)).toReal
  let y := (w (B.ball u)).toReal
  refine ⟨y-x, hv.eq_shift hw _ D hd fun t ht ht' => ?_⟩
  simp only [D, Set.mem_union, _root_.Set.mem_ofPred_eq, not_or, not_not] at ht' hu'
  have c := le_antisymm (hw.cross_le hv ht hu ht'.1 hu'.2)
    (hv.cross_le hw ht hu ht'.2 hu'.1)
  have hx : (x : EReal) = v (B.ball u) := EReal.coe_toReal (hv.ball _ hu).2 (hv.ball _ hu).1
  have hy : (y : EReal) = w (B.ball u) := EReal.coe_toReal (hw.ball _ hu).2 (hw.ball _ hu).1
  rw [← hx, ← hy] at c
  apply (addReal x).injective
  change w (B.ball t) + x = v (B.ball t) + (↑(y-x) : EReal) + x
  rw [c, add_assoc, ← EReal.coe_add, sub_add_cancel]

end IsHaar

/-- To verify the definition by choice it suffices to give some normalization. -/
theorem vol_spec_of_exists (hX : LC X) (hv : ∃ v, IsHaar hX.gauge v) :
    IsHaar hX.gauge vol ∧ vol (hX.gauge.ball 1) = 0 := by
  classical
  rw [vol, _root_.dite_eq_left hX]
  refine Classical.epsilon_spec (p := fun v => IsHaar hX.gauge v ∧ v (hX.gauge.ball 1) = 0) ?_
  obtain ⟨v, hv⟩ := hv
  let x := (v (hX.gauge.ball 1)).toReal
  refine ⟨_, hv.shift (-x), ?_⟩
  obtain ⟨h₁, h₂⟩ := hv.ball _ zero_lt_one
  have hx : (x : EReal) = v (hX.gauge.ball 1) := EReal.coe_toReal h₂ h₁
  change v _ + _ = _
  rw [← hx, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
