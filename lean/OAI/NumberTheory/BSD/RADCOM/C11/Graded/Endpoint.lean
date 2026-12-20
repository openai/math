module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs

/-!
# Endpoints of an ultraproduct link

Short notation for compatibility up to eventual equality.
-/

@[expose] public section
open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι} [Small.{1} ι] [UPTheory]
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP U C).Map D} {l m n k : F.UPLink}
variable {x y : ∀ i, (C i).Ob} {X Y : D.Ob}

structure Endpoints (l : F.UPLink) (x : ∀ i, (C i).Ob) (X : D.Ob) : Prop where
  src : ∀ᶠ i in (U : Filter ι), l.src i = x i
  tgt : l.tgt = X

theorem endpoints (l : F.UPLink) : l.Endpoints l.src l.tgt :=
  ⟨.of_forall fun _ => rfl, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
