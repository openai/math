module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Test
public import OAI.NumberTheory.BSD.AG.Rel.Chart
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Gauged auxiliary families

A Gauge consists of a Lex family with specified isomorphisms at the tautological
lines for torsion parameters. From this we can read tuples of sections values
at torsion points, forming codes in finitely many copies of the base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj Function Filter

structure Gauge {C : Stage} (W : C.Obj) (ι : Type) [Fintype ι] where
  F : LexMod (powChart ι) C
  gauge (t : ι → Tors) : F.sec (taut t) ≅ₒ W

namespace Gauge

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι] (G : Gauge W ι)

structure Good (k : C.Scalars Kalg) : Prop where
  exact : G.F.Exact
  linear : G.F.IsLinear k

/-- Compatibility of a base endomorphism with a natural one. -/
def Action (e : W.End) (f : G.F.Hom G.F) : Prop :=
  ∀ t, (G.gauge t).hom ∘ₒ f.app _ = e ∘ₒ (G.gauge t).hom

def Acts (e : W.End) : Prop := ∃ f, G.Action e f

def lineCastIso {L N : Line (pow ι).sp} (h : L = N) : G.F.sec L ≅ₒ G.F.sec N :=
  ⟨G.F.hom (lineCast L N), by subst N; rw [lineCast_refl, LexMod.hom_id]; exact bijective_id⟩

def gaugeBase : G.F.base ≅ₒ W :=
  (G.lineCastIso taut_zero.symm).trans (G.gauge 0)

lemma gaugeBase_hom :
    G.gaugeBase.hom = (G.gauge 0).hom ∘ₒ G.F.hom (lineCast _ _) := rfl

variable (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp)

def read (r : Tors) : G.F.on (testVB t w H) ⟶ₒ W :=
  (G.gauge (walk t w r)).hom ∘ₒ G.F.hom (readVB t w H r)

/-- Finite evaluation on the test bundle. -/
def ev (A : Finset Tors) : G.F.on (testVB t w H) ⟶ₒ C.copies A W :=
  Obj.Hom.pi (fun r : A => G.read t w H r)

theorem ev_apply (A : Finset Tors) (x) (r : A) :
    G.ev t w H A x r = G.read t w H r x := rfl

/-- Section tuples cut. -/
def code (A : Finset Tors) : (C.copies A W).Cut :=
  (G.ev t w H A).range

/-- Section tuples on all torsion arguments. -/
def pool : AddSubgroup (Tors → W) where
  carrier := {y | ∃ x, ∀ r, G.read t w H r x = y r}
  zero_mem' := ⟨0, fun _ => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, fun r => by rw [map_add, hx, hy]; rfl⟩
  neg_mem' := by
    rintro _ ⟨x,hx⟩
    exact ⟨-x, fun r => by rw [map_neg, hx]; rfl⟩

variable {G t w H}

theorem mem_pool {y : Tors → W} :
    y ∈ G.pool t w H ↔ ∃ x, ∀ r, G.read t w H r x = y r := Iff.rfl

theorem mem_code {A : Finset Tors} {y : C.copies A W} :
    y ∈ G.code t w H A ↔ ∃ x, ∀ r : A, G.read t w H r x = y r := by
  rw [code, Obj.Hom.mem_range]
  exact exists_congr fun _ => ⟨congrFun, funext⟩

theorem mem_code_pool {A : Finset Tors} {y : C.copies A W} :
    y ∈ G.code t w H A ↔ ∃ z ∈ G.pool t w H, ∀ r : A, z r = y r := by
  rw [mem_code]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_, mem_pool.mpr ⟨x,fun _ => rfl⟩, hx⟩
  · rintro ⟨z,hz,hy⟩
    obtain ⟨x,hx⟩ := mem_pool.mp hz
    exact ⟨x,fun r => (hx r).trans (hy r)⟩

theorem restrict_mem_code {z : Tors → W} (hz : z ∈ G.pool t w H)
    (A : Finset Tors) : (fun r : A => z r) ∈ G.code t w H A :=
  mem_code_pool.mpr ⟨z,hz,fun _ => rfl⟩

variable (G t w H)

def MDS (d : ℤ) : Prop :=
  ∀ A : Finset Tors, (A.card : ℤ) = d → Bijective (G.ev t w H A)

def HighMDS : Prop :=
  ∀ᶠ d : ℤ in atTop, ∀ t H, Deg H d → G.MDS t w H d

end Gauge
end OAI.NumberTheory.BSD.C11
