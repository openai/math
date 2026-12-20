module
public import OAI.NumberTheory.EllipticRank.Low.Screens

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h} [Sized h t] [s.Ready t]

instance : Max (Film h a) := ⟨fun U V => (U.prod V).image (Knobs.add _)⟩

@[simp] theorem Film.frame_sup (U V : Film h a) (j) :
    (U ⊔ V).frame j = U.frame j ⊔ V.frame j := by
  change ((U.prod V).image (Knobs.add _)).frame j = _
  rw [Film.frame_image,Film.frame_prod]
  change U.frame j ⊔ V.frame j ⊔ _ = _
  exact sup_eq_left.mpr ((U.lo j).trans le_sup_left)

namespace Screens
variable {U V : Film h a} {u v : (s.low t).Zone a}

theorem sup (e : Screens U u) (d : Screens V v) : Screens (U ⊔ V) (u ⊔ v) :=
  (e.prod d).image _

theorem le (e : Screens U u) (d : Screens V v) (k : ∀ j, U.frame j ≤ V.frame j) : u ≤ v := by
  rw [← inf_eq_left]
  have h : U ⊓ V = U :=
    Film.byFrame (fun j => by rw [Film.frame_inf,inf_eq_left.mpr (k j)])
  exact ((e.inf d).unique (by rw [h]; exact e))

theorem between (e : Screens U u) (d : Screens V v) (k : ∀ j, U.frame j ≤ V.frame j)
    {w} (h₁ : u ≤ w) (h₂ : w ≤ v) :
    ∃ W, Screens W w ∧ ∀ j, U.frame j ≤ W.frame j ∧ W.frame j ≤ V.frame j :=
  let ⟨Z,g⟩ := exists_rep w
  ⟨U ⊔ (Z ⊓ V),by simpa only [inf_eq_left.mpr h₂,sup_eq_right.mpr h₁] using e.sup (g.inf d),
    fun j => by rw [Film.frame_sup,Film.frame_inf]; exact ⟨le_sup_left,sup_le (k j) inf_le_right⟩⟩
end Screens
