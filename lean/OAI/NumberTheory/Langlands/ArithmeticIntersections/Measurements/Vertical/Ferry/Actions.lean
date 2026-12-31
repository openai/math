module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Cost

/-!
# Transporting comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {S : Sale o c.s p N L}
variable {z x : Probe c.D.data L} {d : ℝ}
variable [Process] [Helpers]

lemma Compares.rename (h : Compares c S z x d) (e : Equiv.Perm Var) :
    Compares c (S.rename e) z x d := by
  intro M _ g H hg hs hp U hu
  have hg' := hg.rename e.symm
  have hs' := hs.rename e.symm
  rw [Sale.kit_rename, Kit.pull_rename, Kit.rename_symm] at hs'
  have hp' : Paginated c.frame (H.rename e.symm).osc (H.rename e.symm).stock := by
    obtain ⟨P,hg'',rfl,-⟩ := hp.page hg
    rw [← Page.kit_rename]
    exact (hg''.rename _).paginated _
  dsimp only
  rw [← bill_rename hg ((Sale.extra_pin hg hs).legal.pair hu.legal) e.symm,
    Stamp.rename_pair, Stamp.rename_pull,
    show (S.rename e).pin = S.pin.rename e from rfl, ← Stamp.rename_trans]
  simpa only [Equiv.self_trans_symm, Stamp.rename_refl] using
    h g hg' hs' hp' (hu.rename hg.toValid e.symm)

lemma Compares.vert (h : Compares c S z x d) (t : ℝ) :
    Compares c (S.vert t) (c.D.vert t z) (c.D.vert t x) d := by
  intro M _ g H hg hs hp U hu
  have hg' := hg.shift (-t)
  have hs' := hs.shift (-t)
  rw [Sale.kit_vert, Kit.pull_shift, ← Kit.shift_add, add_neg_cancel, Kit.shift_zero] at hs'
  have hp' : Paginated c.frame (H.shift (-t)).osc (H.shift (-t)).stock := by
    obtain ⟨P,hg'',rfl,-⟩ := hp.page hg
    rw [← Page.kit_vert]
    exact (hg''.vert _).paginated _
  apply (c.D.vert_le_vert (-t)).mp
  have he : (S.vert t).pin.pull g = (S.pin.pull g).vertical t := rfl
  rw [Scene.vert_mul, Scene.vert_shift, Scene.vert_mul,
    ← bill_vertical hg ((Sale.extra_pin hg hs).legal.pair hu.legal),
    Stamp.vertical_pair, he, ← Stamp.vertical_add]
  simpa only [Scene.vert_pull, Scene.vert_vert, add_neg_cancel, Scene.vert_zero,
    Stamp.vertical_zero] using h g hg' hs' hp' (hu.vert (-t))

variable (c S)

omit [Helpers] in
lemma landed_pull (g : M → L) :
    landed c (S.pull g) = (landed c S).pull g := by
  rw [landed, landed, Sale.kit_pull, Probe.pull_shift,
    ← bill_pull (S.kit_good _) (S.legal _)]
  rfl

lemma landed_rename (e : Equiv.Perm Var) :
    landed c (S.rename e) = landed c S := by
  rw [landed, landed, Sale.kit_rename,
    ← bill_rename (S.kit_good _) (S.legal _) e]
  rfl

lemma landed_vert (t : ℝ) :
    landed c (S.vert t) = c.D.vert t (landed c S) := by
  rw [landed, landed, Sale.kit_vert, Scene.vert_shift,
    ← bill_vertical (S.kit_good _) (S.legal _)]
  rfl

namespace Carries

variable {c S} {y : State c.D.data L}

omit [Helpers] in
lemma pull (h : Carries c S y d) (g : M → L) :
    Carries c (S.pull g) (y.pull g) d where
  upper := by
    rw [landed_pull, State.val_pull, ← Probe.pull_shift]
    exact Probe.pull_mono g h.upper
  lower := by
    rw [landed_pull, State.val_pull, ← Probe.pull_shift]
    exact Probe.pull_mono g h.lower
  absorbs := by
    simpa only [Absorbs, Probe.pull_one, State.val_pull] using Compares.pull h.absorbs g

lemma rename (h : Carries c S y d) (e : Equiv.Perm Var) :
    Carries c (S.rename e) y d where
  upper := by rw [landed_rename]; exact h.upper
  lower := by rw [landed_rename]; exact h.lower
  absorbs := Compares.rename h.absorbs e

lemma vert (h : Carries c S y d) (t : ℝ) :
    Carries c (S.vert t) (c.D.vertState t y) d where
  upper := by
    rw [landed_vert, Scene.vertState_val, ← Scene.vert_shift]
    exact c.D.vert_mono t h.upper
  lower := by
    rw [landed_vert, Scene.vertState_val, ← Scene.vert_shift]
    exact c.D.vert_mono t h.lower
  absorbs := by
    simpa only [Absorbs, Scene.vert_one, Scene.vertState_val] using Compares.vert h.absorbs t

end Carries

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
