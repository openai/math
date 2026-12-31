module

public import OAI.NumberTheory.Langlands.AG.Dormant.Clad

/-! # Stability and constructions with the amplitude restriction -/

public section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

structure Tailor (X : Room k) : Prop where
  van {M : EQC X.gd} (h : Van M) : Clad X M
  line (h : Set.univ ⊆ X.cap) (L : ELine X.gd) : Clad X L.sheaf
  slice {s : EStamp X.gd} {d} (h : s.supp ⊆ X.cap)
      (hd : X.Haze d) (hs : s.supp ⊆ d)
      {M L} (e : Slice M L s) : Clad X M
  iso {M N} (e : M ≅ N) : Clad X M → Clad X N
  extension {L M N : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N}
      (e : Short f g) (l : Clad X L) (n : Clad X N) : Clad X M
  kernel {L M N : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N}
      (e : Short f g) (m : Clad X M) (n : Clad X N) : Clad X L
  kernel_coat {L M N : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N}
      (e : Short f g) (m : Coat X M) (n : Clad X N) : Coat X L
  mkKer {M N : EQC X.gd} {g : M ⟶ N} (h : Onto g) :
    ∃ L, ∃ f : L ⟶ M, Short f g
  liftKer {L M N P : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N}
    (e : Short f g) {u : P ⟶ M} (h : u ≫ g = 0) :
    ∃ r, r ≫ f = u
  last_of_flat {L M N : EQC X.gd} (f : L ⟶ M) (g : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X.space A), Flat (ofPoint x) →
      Function.Exact (f.hom.app x) (g.hom.app x) ∧ Function.Surjective (g.hom.app x)) :
    Last f g
  eq_of_flat {M N : EQC X.gd} (f g : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X.space A), Flat (ofPoint x) →
      ∀ v, f.hom.app x v = g.hom.app x v) : f = g

class CladAPI (k : Type) [Field k] : Prop where
  tailor (X : Room k) : Tailor X
  pull {X Y : Room k} (u : Arrow X Y) {M} (m : Clad Y M) :
    Clad X (u.pull.obj M)
  pull_short {X Y : Room k} (u : Arrow X Y) {L M N : EQC Y.gd} {f : L ⟶ M} {g : M ⟶ N}
      (e : Short f g) (n : Clad Y N) : Short (u.pull.map f) (u.pull.map g)

alias Room.tailor := CladAPI.tailor
alias Clad.pull := CladAPI.pull
alias Short.pull := CladAPI.pull_short

end OAI.NumberTheory.Langlands.AG.Dormant
