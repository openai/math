module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Extension

/-!
# Relative cost
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {P Q : Probe.{0}}

/-- Cost of q given p. -/
def rel (X : P.Pre) (p q : ∀ U, X U → Prop) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : X U, ⨆ (_ : p U x), cost (fun f => q _ (X.res f x))

lemma Glow.rel_eq (G : Glow P) :
    rel G.toPre (fun _ _ => True) (fun U x => x = G.base U) = G.entropy := by
  simp [rel, Glow.entropy, Glow.heat]

namespace Way
variable {F : P.C ⥤ Q.C} (b : Way F)
include b

lemma rel_eq (X : Q.Pre) (p q : ∀ T, X T → Prop)
    (hp : ∀ T S (a : S ⟶ T) x, p T x → p S (X.res a x))
    (hq : ∀ T S (a : S ⟶ T) x, q T x → q S (X.res a x)) :
    rel X p q =
      rel (down F X) (fun U => p (F.obj U)) (fun U => q (F.obj U)) := by
  let c T x := cost (U := T) (fun a => q _ (X.res a x))
  have same U (x : X (F.obj U)) : c _ x =
      cost (U := U) (fun f => q _ (X.res (F.map f) x)) :=
    b.cost_eq _ (fun _ h _ k => by simpa using hq _ _ k _ h)
  change (⨆ T, ⨆ x, ⨆ (_ : p T x), c T x) =
    ⨆ U, ⨆ x, ⨆ (_ : p (F.obj U) x), cost (U := U) (fun f => q _ (X.res (F.map f) x))
  simp_rw [← same]
  apply le_antisymm
  · refine iSup_le fun T => iSup_le fun x => iSup_le fun h =>
      b.test_dense (T := T) fun U a => ?_
    have h1 : c T x ≤ Q.loss a + c _ (X.res a x) := by
      simpa [c] using cost_le_restrict (fun f => q _ (X.res f x)) a
    exact h1.trans (add_le_add le_rfl
      (le_iSup_of_le U (le_iSup_of_le (X.res a x) (le_iSup_of_le (hp _ _ a x h) le_rfl))))
  · exact iSup_le fun U => le_iSup_of_le (F.obj U) le_rfl

lemma base (G : Glow Q) (U) : (b.restrict G).base U = G.base (F.obj U) := by
  rw [← (b.restrict G).res_base (hush U U)]
  exact G.res_silent (b.silent_map (silent_hush ..)) _

lemma entropy (G : Glow Q) : G.entropy = (b.restrict G).entropy := by
  rw [← G.rel_eq, ← (b.restrict G).rel_eq]
  simp_rw [b.base]
  exact b.rel_eq G.toPre _ _ (by intros; trivial)
    (by rintro _ _ a _ rfl; exact G.res_base a)

end Way

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
