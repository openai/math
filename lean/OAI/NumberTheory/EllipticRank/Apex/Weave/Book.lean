module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Chord
public import OAI.NumberTheory.RankCircuits.Config.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

variable {P K α : Type} [NormedField P] [Field K]

namespace Sheet

section
variable {B : Type} (w : B → Word S P α)

def series : List B → Word S P α
| [] => .leaf 0
| i::l => .add (w i) (series l)

def total (s : Finset B) := series w s.toList

lemma total_all (H : (α → P) → Prop) (zero : H 0) (s : Finset B) :
    (total w s).All H ↔ ∀ i ∈ s, (w i).All H := by
  have all (l : List B) : (series w l).All H ↔ ∀ i ∈ l, (w i).All H := by
    induction l <;> simp [series,Word.All, *]
  simp [total,all]

lemma read_total {A : Type*} [AddCommMonoid A] (r : Word S P α → A)
    (zero : r (.leaf 0) = 0)
    (add : ∀ x y, r (.add x y) = r x + r y)
    (s : Finset B) :
    r (total w s) = ∑ i ∈ s, r (w i) := by
  have e (l : List B) : r (series w l) = (l.map (r ∘ w)).sum := by
    induction l <;> simp [series, *]
  simp [total,e]
end

variable (L J) (f : I → α → P)

/-- Dummy word containing all the leaves (and 0). -/
def readout := total (S := S) (fun i => .leaf (f i)) Finset.univ

def edges (j : F.Entry) (i k : I) := J.edge j (L.tag i) (L.tag k)

/-- Input at window U. -/
def old (i : I) : Word S P α := .cut C (L.U i) (L.win i).cell (.leaf (f i))

/-- Quadratic readout (before output projection) on old inputs. -/
def song (j : F.Entry) : Word S P α :=
  total (fun p : I × I => .mul (old L f p.1) (old L f p.2))
    (pairs (edges J L j))

def full (i : I) : ATest S P α :=
  ⟨C,L.U i,L.win i,0,.leaf (f i),L.d,0⟩

def ask (j : F.Entry) : ATest S P α :=
  ⟨C,J.Z j,J.out j,0,song J L f j,J.h j.1,0⟩

/-- Test the old inputs to threshold d. -/
def Full := Finset.univ.val.map (full L f)

/-- Test quadratic readouts at output windows to thresholds h. -/
def Ask := Finset.univ.val.map (ask J L f)

lemma readout_all (H : (α → P) → Prop) (zero : H 0) :
    (readout (S := S) f).All H ↔ ∀ i, H (f i) := by
  rw [readout,total_all _ H zero]
  simp [Word.All]

variable {f} {x : Config S K α}

variable (held : ∀ i, x.Holds (S.core 0) (f i))
include held

lemma ask_held (j) : (ask J L f j).Held x :=
  (total_all _ _ (by intro _ _ _; rfl) _).mpr fun _ _ => ⟨held _,held _⟩

variable {ts : Multiset (ATest S P α)}

omit [NormedField P] in
lemma full_valid (g : Valid x ts) : Valid x (ts + Full L f) := by
  refine ⟨g.config,fun t h => ?_⟩
  rcases Multiset.mem_add.mp h with m|m
  · exact g.held t m
  obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp m
  exact held i

lemma ask_valid (g : Valid x ts) : Valid x (ts + Ask J L f) := by
  refine ⟨g.config,fun t h => ?_⟩
  rcases Multiset.mem_add.mp h with m|m
  · exact g.held t m
  obtain ⟨j,-,rfl⟩ := Multiset.mem_map.mp m
  exact ask_held J L held j

end Sheet
end OAI.NumberTheory.EllipticRank.Apex
