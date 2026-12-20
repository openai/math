module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {ι : Type*}

/-- The domain: a collection of families closed under finite products. -/
structure Admission (C : ι → Stage) where
  adm : (∀ i, (C i).Obj) → Prop
  adm_prod {X Y} : adm X → adm Y → adm fun i => X i ×ₒ Y i
  adm_zero {X : ∀ i, (C i).Obj} : (∀ i, Subsingleton (X i)) → adm X
  adm_iso {X Y} : adm X → (∀ i, X i ≅ₒ Y i) → adm Y

/-- Additive transport from families. -/
structure Transport (C : ι → Stage) (D : Stage) extends Admission C where
  obj {X} : adm X → D.Obj
  map {X Y} (h : adm X) (k : adm Y) : (∀ i, X i ⟶ₒ Y i) → (obj h ⟶ₒ obj k)
  map_id {X} (h : adm X) : map h h (fun i => (X i).id) = (obj h).id
  map_add {X Y} (h : adm X) (k : adm Y) (f g : ∀ i, X i ⟶ₒ Y i) :
    map h k (f + g) = map h k f + map h k g
  map_comp {X Y Z} (h : adm X) (k : adm Y) (d : adm Z)
    (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    map h d (fun i => (g i).comp (f i)) = (map k d g).comp (map h k f)

namespace Transport

variable {C : ι → Stage} {D : Stage} (P : Transport C D)

/-- Exact transport on a subquotient-closed domain. -/
class Exact : Prop where
  adm_sub {X} : P.adm X → ∀ (U : ∀ i, (X i).Cut), P.adm fun i => (U i).sub
  adm_quot {X} : P.adm X → ∀ (U : ∀ i, (X i).Cut), P.adm fun i => (U i).quot
  map_exact {X Y Z} (h : P.adm X) (k : P.adm Y) (d : P.adm Z)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i) :
    (∀ i, (f i).range = (g i).ker) → (P.map h k f).range = (P.map k d g).ker

export Exact (adm_sub adm_quot map_exact)

/-- One choice of identification. -/
@[ext]
structure Link (X : ∀ i, (C i).Obj) (x : D.Obj) where
  adm : P.adm X
  iso : P.obj adm ≅ₒ x

/-- Existential targets packaged as supported pairs. -/
structure External where
  fin : ∀ i, (C i).Obj
  lim : D.Obj
  link : P.Link fin lim

def root {X} (h : P.adm X) : P.Link X (P.obj h) := ⟨h, .refl _⟩

theorem has {X} (h : P.adm X) : ∃ x, Nonempty (P.Link X x) :=
  ⟨_, ⟨P.root h⟩⟩

/-- Transfer of a cut along the standard link. -/
def cut [P.Exact] {X} (h : P.adm X) (U : ∀ i, (X i).Cut) : (P.obj h).Cut :=
  (P.map (P.adm_sub h U) h (fun i => (U i).incl)).range

namespace Link

variable {P} {X Y : ∀ i, (C i).Obj} {x y : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y)

def map (f : ∀ i, X i ⟶ₒ Y i) : x ⟶ₒ y :=
  m.iso.hom.comp ((P.map l.adm m.adm f).comp l.iso.symm.hom)

def cut [P.Exact] (U : ∀ i, (X i).Cut) : x.Cut :=
  l.iso.hom.map (P.cut l.adm U)

def relHom (f : ∀ i, X i ⟶ₒ Y i) (f' : x ⟶ₒ y) : Prop := l.map m f = f'
def relIso (e : ∀ i, X i ≅ₒ Y i) (e' : x ≅ₒ y) : Prop :=
  l.relHom m (fun i => (e i).hom) e'.hom
def relCut [P.Exact] (U : ∀ i, (X i).Cut) (u : x.Cut) : Prop := l.cut U = u

end Link

open Filter
open scoped Topology

/-- Limit length condition. -/
structure Limit (u : Ultrafilter ι) (s : ι → ℝ := 1) : Prop where
  scale_pos (i : ι) : 0 < s i
  tendsto_vol {X x} (l : P.Link X x) : Tendsto (fun i => s i * (X i).vol) u (𝓝 x.vol)

/-- Rank ultraproduct interface. -/
structure Ultra [P.Exact] (u : Ultrafilter ι) (s : ι → ℝ := 1) : Prop extends P.Limit u s where
  strict : D.Strict
  adm {X : ∀ i, (C i).Obj} :
    (∃ r : ℝ, ∀ᶠ i in (u : Filter ι), s i * (X i).vol ≤ r) → P.adm X
  lift (x : D.Obj) : ∃ X, Nonempty (P.Link X x)
  cut_surj {X x} (l : P.Link X x) : Function.Surjective l.cut

end Transport
end OAI.NumberTheory.ShaFiniteness.Stage
