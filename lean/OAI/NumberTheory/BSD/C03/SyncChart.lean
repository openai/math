module
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.Link

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC
open ShaFiniteness Stage Obj HeckeWeil.AR

structure SyncChart (A : AC) (S : Stage) where
  F : AddFun A.C S
  obj : A.Bundle → S.Obj
  link (B : A.Bundle) : F.Link B.obj (obj B)
  spec (B : A.Bundle) : B.Cut → (obj B).Cut
  wt {x : S.Obj} : x.Cut → ℝ
  scale : ℝ

namespace SyncChart
variable {A : AC} {S : Stage} (Q : SyncChart A S)

/-- Specialize with a custom target. -/
def spec' (B : A.Bundle) {x : S.Obj} (l : Q.F.Link B.obj x) (U : B.Cut) : x.Cut :=
  ((Q.link B).change l).hom.map (Q.spec B U)

class Good : Prop where
  respect {B D : A.Bundle} (f : B ⟶ᵦ D) {U : B.Cut} {V : D.Cut}
      (h : f.fiber.map U ≤ V) :
    ((Q.link B).map (Q.link D) f.obj).map (Q.spec B U) ≤ Q.spec D V
  wt_rank {x y : S.Obj} (f : x ⟶ₒ y) (U : x.Cut) :
    Q.wt (f.map U) + Q.wt (U ⊓ f.ker) = Q.wt U
  wt_mod {x : S.Obj} (U V : x.Cut) :
    Q.wt (U ⊔ V) + Q.wt (U ⊓ V) = Q.wt U + Q.wt V
  wt_strictMono (B : A.Bundle) {x : S.Obj} (l : Q.F.Link B.obj x) :
    StrictMono (Q.wt (x := x))
  wt_total (B : A.Bundle) :
    Q.wt (⊤ : (Q.obj B).Cut) = Q.scale * B.rank
  wt_spec (B : A.Bundle) (U : B.Cut) :
    Q.wt (Q.spec B U) = Q.scale * len U

export Good (respect wt_rank wt_mod wt_strictMono wt_total wt_spec)

variable (B D : A.Bundle) {x y : S.Obj} (l : Q.F.Link B.obj x) (m : Q.F.Link D.obj y)

/-- The graph specializes to the graph. -/
def Sync (f : B.fiber ⟶ₒ D.fiber) (g : x ⟶ₒ y) : Prop :=
  Q.spec' (B ×ᵦ D) (l.prod m) f.graph = g.graph

variable {Q B D l m}

theorem Sync.eq {f g} (h : Q.Sync B D l m f g) :
    Q.spec' (B ×ᵦ D) (l.prod m) f.graph = g.graph := h

theorem Sync.unique {f g g'} (h : Q.Sync B D l m f g) (h' : Q.Sync B D l m f g') :
    g = g' := by
  ext a
  have : (a,g' a) ∈ g.graph := (h'.eq.symm.trans h.eq) ▸ g'.graph_mem a
  exact Hom.mem_graph.mp this

theorem Sync.congr_eq {f f' g g'} (h : Q.Sync B D l m f g) (h' : Q.Sync B D l m f' g')
    (e : f = f') : g = g' :=
  h.unique (e.symm ▸ h')

open Classical in
/-- Specialize an arrow, zero on failure. -/
def rhom (Q : SyncChart A S) (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) :
    Q.obj B ⟶ₒ Q.obj D :=
  if h : ∃ g, Q.Sync B D (Q.link B) (Q.link D) f g then h.choose else 0

theorem sync_rhom {f} (h : ∃ g, Q.Sync B D (Q.link B) (Q.link D) f g) :
    Q.Sync B D (Q.link B) (Q.link D) f (Q.rhom B D f) := by
  rw [rhom, dite_eq_left h]
  exact h.choose_spec

theorem Sync.rhom_eq {f g} (h : Q.Sync B D (Q.link B) (Q.link D) f g) :
    Q.rhom B D f = g :=
  (sync_rhom ⟨_, h⟩).unique h

end SyncChart
end OAI.NumberTheory.BSD.AC
