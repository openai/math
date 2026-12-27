module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Unfold

/-!
# Time translation of finite boxes

Relative to ordinary poles. Sign convention for angle α:
input to rotated duration evaluated via +α in the unrotated duration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open P2 Absolute SharedCat MeasureTheory Filter

variable {p : Nat.Primes} (α β : ℝ)

def dial (α : ℝ) : TimeAxis := ⟨α,1⟩

@[simp] theorem dial_t : (dial α).t = α := rfl
@[simp] theorem dial_g : (dial α).g = 1 := rfl
@[simp] theorem dial_zero : dial 0 = 1 := rfl
theorem dial_add : dial (α+β) = dial α * dial β := by ext <;> simp
theorem dial_neg : dial (-α) = (dial α)⁻¹ := by ext <;> simp
theorem dial_mul_comm (y : TimeAxis) : dial α * y = y * dial α := by ext <;> simp [add_comm]

@[simp] theorem place_dial_smul (q : Phase p) : (dial α • q).place = q.place := by
  rw [Phase.place_smul, dial_g, one_smul]

theorem dial_pres (p : Nat.Primes) (α : ℝ) :
    MeasurePreserving (fun q : Phase p => dial α • q) :=
  Phase.measurePreserving_smul p _

variable (d : Duration p)

def wetRot : Duration p →+o Duration p where
  toAddMonoidHom := Lp.compMeasurePreserving _ (dial_pres p α)
  monotone' := by
    intro f g h
    rw [Duration.le_iff]
    change ∀ᵐ q, (Lp.compMeasurePreserving _ (dial_pres p α) f) q ≤
      (Lp.compMeasurePreserving _ (dial_pres p α) g) q
    filter_upwards [Lp.coeFn_compMeasurePreserving f (dial_pres p α),
      Lp.coeFn_compMeasurePreserving g (dial_pres p α),
      (dial_pres p α).quasiMeasurePreserving.ae (Duration.le_iff.mp h)] with q hf hg h
    rw [hf, hg]
    exact h

theorem wetRot_ae : wetRot α d =ᵐ[volume] (fun q => d (dial α • q)) :=
  Lp.coeFn_compMeasurePreserving d _

@[simp] theorem wetRot_zero : wetRot 0 d = d :=
  Lp.ext (by simpa using wetRot_ae 0 d)

theorem wetRot_add : wetRot (α+β) d = wetRot β (wetRot α d) := by
  apply Lp.ext
  filter_upwards [wetRot_ae (α+β) d, wetRot_ae β (wetRot α d),
    (dial_pres p β).quasiMeasurePreserving.ae (wetRot_ae α d)] with q h hβ hα
  rw [h, hβ, hα, dial_add, mul_smul]

theorem wetRot_smul (c : ℝ) : wetRot α (c • d) = c • wetRot α d :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (dial_pres p α)).map_smul c d

@[simp] theorem mass_wetRot : mass (wetRot α d) = mass d := by
  rw [Duration.mass_eq, Duration.mass_eq, integral_congr_ae (wetRot_ae α d),
    ← integral_map (dial_pres p α).measurable.aemeasurable d.measurable.aestronglyMeasurable,
    (dial_pres p α).map_eq]

@[simp] theorem wetRot_duration (A : Pole) :
    wetRot α (RefinedPole.duration p A) = RefinedPole.duration p A := by
  apply Lp.ext
  filter_upwards [wetRot_ae α (RefinedPole.duration p A),
    (dial_pres p α).quasiMeasurePreserving.ae (RefinedPole.duration_ae p A),
    RefinedPole.duration_ae p A] with q h h₁ h₂
  rw [h, h₁, h₂, place_dial_smul]

namespace Wet

variable {R : Realization} (W : Wet R p)

def rot : Wet R p :=
  ⟨wetRot α W.val, map_nonneg _ W.nonneg, (mass_wetRot ..).trans W.mass_val⟩

@[simp] theorem rot_val : (W.rot α).val = wetRot α W.val := rfl
@[simp] theorem rot_zero : W.rot 0 = W := Wet.ext (wetRot_zero _)
theorem rot_add : W.rot (α+β) = (W.rot α).rot β := Wet.ext (wetRot_add ..)

end Wet

variable (P : RefinedPole p)

def poleRot : RefinedPole p →+o RefinedPole p where
  toFun P := { P with here := wetRot α P.here }
  map_zero' := RefinedPole.ext rfl (map_zero (wetRot _))
  map_add' _ _ := RefinedPole.ext rfl (map_add _ _ _)
  monotone' := fun _ _ h => ⟨h.1, map_rel (wetRot _) h.2⟩

@[simp] theorem poleRot_away : (poleRot α P).away = P.away := rfl
@[simp] theorem poleRot_here : (poleRot α P).here = wetRot α P.here := rfl

@[simp] theorem poleRot_zero : poleRot 0 P = P := RefinedPole.ext rfl (wetRot_zero _)

theorem poleRot_add : poleRot (α+β) P = poleRot β (poleRot α P) :=
  RefinedPole.ext rfl (wetRot_add ..)

theorem poleRot_smul (c : ℝ) : poleRot α (c • P) = c • poleRot α P :=
  RefinedPole.ext rfl (wetRot_smul ..)

@[simp] theorem mass_poleRot : mass (poleRot α P) = mass P := by
  simp [RefinedPole.mass_eq]

@[simp] theorem poleRot_ordinary (A : Pole) :
    poleRot α (ordinary (RefinedPole p) A) = ordinary (RefinedPole p) A :=
  RefinedPole.ext rfl (by simp)

@[simp] theorem poleRot_ofDuration :
    poleRot α (RefinedPole.ofDuration d) = RefinedPole.ofDuration (wetRot α d) := rfl

namespace Rim

variable (r : Rim p)

def rot : Rim p :=
  ⟨poleRot α r.pole, r.live, wetRot α r.depth,
    map_nonneg _ r.nonneg, fun h => by simpa using r.good h⟩

@[simp] theorem pole_rot : (r.rot α).pole = poleRot α r.pole := rfl
@[simp] theorem live_rot : (r.rot α).live ↔ r.live := .rfl
@[simp] theorem depth_rot : (r.rot α).depth = wetRot α r.depth := rfl
@[simp] theorem lower_rot : (r.rot α).lower = poleRot α r.lower := by simp [lower]
@[simp] theorem wd_rot : (r.rot α).wd = r.wd := by simp [wd]; rfl
@[simp] theorem base_rot (R : Realization) : (base R p).rot α = base R p :=
  Rim.ext (poleRot_ordinary ..) rfl (map_zero (wetRot _))

theorem rot_mono : Monotone (rot (p := p) α) :=
  fun _ _ h => ⟨map_rel (poleRot _) h.pole, h.live, fun hs => by
    simpa using map_rel (poleRot α) (h.lower hs)⟩

@[simp] theorem rot_zero : r.rot 0 = r :=
  Rim.ext (poleRot_zero _) rfl (wetRot_zero _)

theorem rot_add : r.rot (α+β) = (r.rot α).rot β :=
  Rim.ext (poleRot_add ..) rfl (wetRot_add ..)

end Rim

variable {I : Type}

namespace State

variable (s : State p I)

def rot : State p I := ⟨fun i => (s.rim i).rot α, s.seam, s.good⟩

@[simp] theorem rim_rot (i) : (s.rot α).rim i = (s.rim i).rot α := rfl
@[simp] theorem seam_rot : (s.rot α).seam = s.seam := rfl
@[simp] theorem live_rot (i) : (s.rot α).Live i ↔ s.Live i := .rfl
@[simp] theorem allLive_rot : (s.rot α).AllLive ↔ s.AllLive := .rfl

@[simp] theorem base_rot (R : Realization) : (base R p I).rot α = base R p I :=
  State.ext (funext fun _ => Rim.base_rot ..) rfl

theorem rot_mono : Monotone (rot (p := p) (I := I) α) :=
  fun _ _ h => ⟨fun i => Rim.rot_mono _ (h.rim i), h.seam⟩

@[simp] theorem rot_zero : s.rot 0 = s :=
  State.ext (funext fun _ => Rim.rot_zero _) rfl

theorem rot_add : s.rot (α+β) = (s.rot α).rot β :=
  State.ext (funext fun _ => Rim.rot_add ..) rfl

end State

variable (D : T I p)

def twistRot : T I p →+o T I p where
  toFun D := ⟨fun i => poleRot α (D.pole i), D.seam⟩
  map_zero' := Twist.ext (funext fun _ => map_zero (poleRot α)) rfl
  map_add' _ _ := Twist.ext (funext fun _ => map_add (poleRot α) _ _) rfl
  monotone' _ _ h := ⟨fun i => map_rel (poleRot α) (h.1 i), h.2⟩

theorem State.tw_rot (s : State p I) : (s.rot α).tw = twistRot α s.tw := rfl

@[simp] theorem twistRot_pole (i) : (twistRot α D).pole i = poleRot α (D.pole i) := rfl
@[simp] theorem twistRot_seam : (twistRot α D).seam = D.seam := rfl

@[simp] theorem twistRot_zero : twistRot 0 D = D :=
  Twist.ext (funext fun _ => poleRot_zero _) rfl

theorem twistRot_add : twistRot (α+β) D = twistRot β (twistRot α D) :=
  Twist.ext (funext fun _ => poleRot_add ..) rfl

@[simp] theorem twistRot_width : (twistRot α D).width = D.width := by
  funext i
  simp [Twist.width]

@[simp] theorem twistRot_wide : (twistRot α D).Wide ↔ D.Wide := by
  simp [Twist.wide_iff_fits]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
