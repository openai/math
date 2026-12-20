module
public import OAI.NumberTheory.BSD.C02.Boreal.ClimateTools
public import OAI.NumberTheory.HeckeWeil.G.Trim

/-!
# Temperatures on the trimmed stage
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Climate

open HeckeWeil G Ent

variable {s : Ent.Scale} {P : Type} {ν : P → ℝ} {S : Stage ν}
variable (c : Climate s S (Set.Ici 0))

def trimLine : Temps c.r S.trim.X :=
  fun A t => ⟨c.line A (max 0 t), S.clean_trim (c.free A (Set.mem_Ici.mpr (le_max_left ..)))⟩

lemma val_trimLine (A) {t : ℝ} (ht : 0 ≤ t) :
    (c.trimLine A t).val = c.line A t :=
  congrArg (c.line A) (max_eq_right ht)

/-- The climate on the trimmed stage. Temperatures restrict to the trim
by height-zero. -/
abbrev trim : Climate s S.trim (Set.Ici 0) where
  r := c.r
  line := c.trimLine
  isTemps :=
    c.isTemps.pull (.sub S.X S.trimSet) Set.self_mem_Ici (le_refl _) (fun A _ => c.val_trimLine A)
  loc_isTemps v := (c.loc_isTemps v).pull (.refl _) Set.self_mem_Ici (le_refl _)
    (fun A _ ht => congrArg (S.R v) (c.val_trimLine A ht))
  free A t ht := by
    change S.h (c.trimLine A t).val = 0
    rw [val_trimLine _ _ ht, c.free _ ht]

lemma val_trim_line (A) {t : ℝ} (ht : 0 ≤ t) :
    (c.trim.line A t).val = c.line A t :=
  c.val_trimLine _ ht

lemma trim_localLine (v A) {t : ℝ} (ht : 0 ≤ t) :
    c.trim.localLine v A t = c.localLine v A t :=
  congrArg (S.R v) (c.val_trimLine A ht)

end OAI.NumberTheory.BSD.C02.Climate
