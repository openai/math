module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Lens
public import OAI.NumberTheory.Langlands.ATQuot

/-!
# The complex of a two-legged diagram
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Fan

open CategoryTheory.Langlands

open Page Lens

variable {C D : Ac}

abbrev Q : Ac.Quiver :=
  ⟨Page, Bool, side, fun _ => both⟩

abbrev pair (C : Ac) : AF (Q.cat C) C :=
  (Q.eval left).bipTwo (Q.eval right)

set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible]
def diff (C : Ac) : AT (pair C) (Q.eval both) where
  app X := bip.desc (Q.arrow false X) (-(Q.arrow true X))
  natural f := by
    change bip.map _ _ ≫ₐ _ = _
    apply bip.ext_out <;> simp
    · exact Q.natural false f
    · erw [Mor.seq_neg,Mor.neg_seq]
      exact congrArg Neg.neg (Q.natural true f)

@[instance_reducible]
def tot (C : Ac) : AF (Q.cat C) (Arrow C) :=
  Arrow.lift (diff C)

theorem exact (C : Ac) [Abel C] : (tot C).Exact :=
  fun _ _ _ _ _ h =>
    let l := Q.short_iff.mp h left
    let r := Q.short_iff.mp h right
    Arrow.short_iff.mpr ⟨⟨bip.monic_map l.monic r.monic, bip.exact_map l.exact r.exact,
      bip.epic_map l.epic r.epic⟩, Q.short_iff.mp h both⟩

@[instance_reducible]
def scope (X : Q.cat C) : Lens (tot C X) where
  obj r := Q.eval r X
  leg
  | left => bip.fst
  | right => bip.snd
  | both => aid _

theorem detects (X : Q.cat C) : (scope X).Detects :=
  fun _ _ h => Arrow.ext (bip.ext_in (h left) (h right))
    ((Mor.seq_aid _).symm.trans ((h both).trans (Mor.seq_aid _)))


theorem via {X Y : Q.cat C} (f : Mor X Y) :
    (scope X).Via (scope Y) ((tot C).map f) (fun r => (Q.eval r).map f)
  | left => bip.map_fst ..
  | right => bip.map_snd ..
  | both => by simp [scope];rfl
end Fan
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
