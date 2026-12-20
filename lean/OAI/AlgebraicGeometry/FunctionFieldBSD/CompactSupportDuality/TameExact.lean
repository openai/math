module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Tame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketAdd

public section

open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {p n : ℕ} [Fact p.Prime] {A : AGp (Sp (G p))}


lemma Tame.exact_et (h : Tame A n) {X : Scheme} (s : X ⟶ Sp (G p)) :
    AbSh.ShortExact ((A.et s).torsionι n) (n • AbSh.Hom.id _) :=
  AbSh.Hom.shortExact_kernelι _ (h.surjective s)

lemma Tame.exact (h : Tame A n) :
    Pocket.ShortExact (A.pocket.torsionι n) (n • Pocket.Hom.id _) :=
  ⟨h.exact_et _, fun _ => h.exact_et _⟩

lemma Tame.exact_geo (h : Tame A n) :
    Pocket.ShortExact (A.pocketG.torsionι n) (n • Pocket.Hom.id _) :=
  ⟨h.exact_et _, fun _ => h.exact_et _⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
