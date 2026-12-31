module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets

/-!
# Switch operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam.Apart

variable {p q : Seam G} {r : ℝ}

theorem symm (h : p.Apart r q) : q.Apart r p := by
  intro _ _ hw hz
  rw [abs_sub_comm]
  exact h hz hw

theorem zero : (0 : Seam G).Apart r p := fun _ _ h => (h rfl).elim

theorem flip (h : p.Apart r q) : p.flip.Apart r q.flip := by
  intro z w hz hw
  rw [Seam.flip_apply, mul_ne_zero_iff] at hz hw
  have h' := h hz.2 hw.2
  change r ≤ |-z.1.toAdd - -w.1.toAdd| at h'
  rwa [neg_sub_neg, abs_sub_comm] at h'

theorem translate (h : p.Apart r q) (t : ℝ) : (p.translate t).Apart r (q.translate t) := by
  intro z w hz hw
  rw [Seam.translate_apply, mul_ne_zero_iff] at hz hw
  simpa using h hz.2 hw.2

end Seam.Apart

namespace Packets

variable {P : Packets G} {p p' : Seam G} {q : Bool → Bool → Seam G}

theorem Switch.arm_nonneg (h : P.Switch p q) (i) : 0 ≤ arm q i :=
  add_nonneg (h.nonneg i true) (h.nonneg i false)

theorem Switch.arm_mem (h : P.Switch p q) (i) : arm q i ∈ P.null := by
  unfold arm
  rw [show q i true + q i false = (q i true - p) + (q i false + p) by abel]
  exact P.null.add_mem (h.plus i) (h.minus i)

theorem Switch.both_nonneg (h : P.Switch p q) : 0 ≤ both q :=
  add_nonneg (h.arm_nonneg false) (h.arm_nonneg true)

theorem Switch.both_mem (h : P.Switch p q) : both q ∈ P.null :=
  P.null.add_mem (h.arm_mem false) (h.arm_mem true)

theorem switch_zero (P : Packets G) : P.Switch 0 0 where
  nonneg _ _ := le_rfl
  plus _ := by simp
  minus _ := by simp
  apart := by simpa [arm] using (Seam.Apart.zero (p := (0 : Seam G)) (r := 1))

theorem Switch.change (h : P.Switch p q) (hp : p' - p ∈ P.null) : P.Switch p' q where
  nonneg := h.nonneg
  plus i := by simpa using P.null.sub_mem (h.plus i) hp
  minus i := by
    rw [show q i false + p' = q i false + p + (p' - p) by abel]
    exact P.null.add_mem (h.minus i) hp
  apart := h.apart

theorem Switch.flip (h : P.Switch p q) : P.Switch p.flip (fun i s => (q i s).flip) where
  nonneg i s := Seam.flip_nonneg.mpr (h.nonneg i s)
  plus i := by simpa using P.flip (h.plus i)
  minus i := by simpa using P.flip (h.minus i)
  apart := by simpa [arm] using h.apart.flip

theorem Switch.translate (h : P.Switch p q) (t : ℝ) :
    P.Switch (p.translate t) (fun i s => (q i s).translate t) where
  nonneg i s := by simpa using Seam.translate_mono t (h.nonneg i s)
  plus i := by simpa using P.translate (h.plus i) t
  minus i := by simpa using P.translate (h.minus i) t
  apart := by simpa [arm] using h.apart.translate t

private theorem arm_not (q : Bool → Bool → Seam G) :
    arm (fun i s => q i (!s)) = arm q := funext fun _ => add_comm _ _

theorem Switch.neg (h : P.Switch p q) : P.Switch (-p) (fun i s => q i (!s)) where
  nonneg i s := h.nonneg i _
  plus i := by rw [sub_neg_eq_add]; exact h.minus i
  minus i := h.plus i
  apart := by rw [arm_not]; exact h.apart

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {a b u v : ℝ}

theorem Switch.allows (h : P.Switch p q) : P.Allows p (both q).mass (both q).flip.mass :=
  ⟨q, h, le_rfl, le_rfl⟩

theorem Allows.change (h : P.Allows p a b) (hp : p' - p ∈ P.null) : P.Allows p' a b := by
  obtain ⟨q, hq, hab⟩ := h
  exact ⟨q, hq.change hp, hab⟩

theorem Allows.mono (h : P.Allows p a b) (hu : a ≤ u) (hv : b ≤ v) : P.Allows p u v := by
  obtain ⟨q, hq, ha, hb⟩ := h
  exact ⟨q, hq, ha.trans hu, hb.trans hv⟩

theorem allows_zero (P : Packets G) : P.Allows 0 0 0 := by
  simpa [both, arm] using P.switch_zero.allows

theorem allows_of_null (hp : p ∈ P.null) : P.Allows p 0 0 :=
  P.allows_zero.change (by simpa)

theorem Allows.neg (h : P.Allows p a b) : P.Allows (-p) a b := by
  obtain ⟨q, hq, hab⟩ := h
  exact ⟨_, hq.neg, by unfold both; rw [arm_not]; exact hab⟩

theorem Allows.flip (h : P.Allows p a b) : P.Allows p.flip b a := by
  obtain ⟨q, hq, ha, hb⟩ := h
  refine ⟨_, hq.flip, ?_⟩
  have he : both (fun i s => (q i s).flip) = (both q).flip := by simp [both, arm]
  rw [he, Seam.flip_flip]
  exact ⟨hb, ha⟩

theorem Allows.nonneg (h : P.Allows p a b) : 0 ≤ a := by
  obtain ⟨q, hq, ha, _⟩ := h
  exact (Seam.mass_nonneg hq.both_nonneg).trans ha

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
