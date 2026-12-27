module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SweepCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Arrow
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Contracts for resolving ribbon diagrams by kernel lines

* `Ribbon.Resolution`: positive sweep cube has kernel resolution in Wide.
* `Ribbon.Bridge`: Mayer–Vietoris comparison on a fork; kernel iso whose
  inverse only costs the guard.
* `Ribbon.KerLine`: one kernel line (includes activation).

Generators are *families*, joint estimates (`I` arbitrary small; no compatibility
between choices for different families is needed). Fixed bound for total
available axes; otherwise geometry varies. See `Ribbon.Basecamp`.

Kernel lines are `Wide.ESES` at the maximum of the three thresholds,
i.e. already give SES on jointly high sections.
All operations, including splittings of those sequences on sections,
are supported within the given axes block. Every resolution vertex includes
a frame and its joint estimates.
Wide maps on primal vertices are `Ribbon.res`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log Wide

namespace Wide.ESES

variable {V : Type} {R : Type*} [Ring R]
    {X Y Z : Wide V (Raw R)} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Support for section splittings, in high enough degree. -/
def Over (e : ESES f g) (S : Subring R) : Prop :=
  ∀ ⦃a : Pole V⦄ (ha : e.ceil ≤ deg a), (e.split ha).Over S

lemma Over.mono {e : ESES f g} {S T : Subring R} (h : e.Over S) (le : S ≤ T) : e.Over T :=
  fun _ ha => (h ha).mono le

lemma Over.tame {e : ESES f g} {S : Subring R} (h : e.Over S)
    {I : Type} {u : I → ℝ} {height : V → ℝ} :
    ESES.Tame (Raw.supportSys S) height u (fun _ => e) :=
  fun _ _ _ _ => ⟨.const .., fun _ ha => Splitting.Tame.of_over (fun _ => h (ha _))⟩

end Wide.ESES

namespace Ribbon

variable {I : Type}

/-- Bounded number of axes. -/
abbrev Basecamp (s : I → Set ℝ) := Log.BoundedCard s

/-- Ribbon families in-scope for resolutions (assuming `Basecamp s`). -/
structure Camp (C : Context) (u : I → ℝ) (s : I → Set ℝ) (X : I → Ribbon)
    : Prop extends Ctrl C u X where
  within (i) : (X i).axes C ⊆ s i

namespace Basecamp

/-- Framed family. -/
structure Caster (C : Context) (I : Type) where
  wide (i : I) : Wide (Place ℚ) (Raw C.R.A)
  frame (i : I) : (wide i).Frame

@[instance_reducible]
def caster (C : Context) (X : I → Ribbon) : Caster C I :=
  ⟨fun i => (X i).wide C, fun i => (X i).frame C⟩

variable {C : Context}

structure Fine (u : I → ℝ) (s : I → Set ℝ) (K : Caster C I) : Prop where
  tame : Wide.Frame.Tame C.tame Place.sizeR u K.frame
  over (i : I) : (K.frame i).Over (C.inBlock (s i))

structure Travels (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    {X Y : I → Wide (Place ℚ) (Raw C.R.A)}
    (f : ∀ i, X i ⟶ Y i) (fee : I → Fee (Place ℚ) := fun _ => 1) : Prop where
  tame : Wide.MapTame C.tame Place.sizeR u f
  over (i : I) : (f i).Over (C.inBlock (s i))
  fits (i : I) : (f i).Fits (fee i)

/-- Joint exactness; splitting on all jointly high sections. -/
structure Bond (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    {X Y Z : I → Wide (Place ℚ) (Raw C.R.A)}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) where
  ses (i) : ESES (f i) (g i)
  ceil (i) : (ses i).ceil = max (X i).ceil (max (Y i).ceil (Z i).ceil)
  tame : ESES.Tame C.tame Place.sizeR u ses
  over (i) : (ses i).Over (C.inBlock (s i))

end Basecamp
open Basecamp

section Cube
variable {ι : Type} {J : Finset ι}

/-- Admissible positive sweep cube for resolution. -/
structure Summit (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    (X : I → Corners J → Ribbon) (f : I → ι → ℝ) : Prop where
  bounded : Basecamp s
  camp (t : Corners J) : Camp C u s (fun i => X i t)
  positive (i) : Positive (X i) (f i)
  gap : ActivationGap u X

theorem Summit.of_squeeze {C : Context} {u : I → ℝ} {s : I → Set ℝ}
    {X : I → Corners J → Ribbon} {f : I → ι → ℝ}
    (h : Basecamp s) (camp : ∀ t, Camp C u s (fun i => X i t))
    (sq : ∀ i, Squeeze (X i) (f i)) :
    Summit C u s X f :=
  ⟨h,camp,fun i => (sq i).positive,ActivationGap.of_squeeze sq⟩

namespace Basecamp

variable {C : Context}

/-- Flush out the primal vertices. -/
@[instance_reducible]
def vertices (X : I → Corners J → Ribbon)
    (rest : Triad J → Caster C I) (t : Triad J) : Caster C I :=
  if t.k.card = 0 then caster C (fun i => X i t.base) else rest t

theorem vertices_primal (X : I → Corners J → Ribbon)
    (rest : Triad J → Caster C I) (t : Corners J) :
    vertices X rest (Triad.primal t) = caster C (fun i => X i t) := rfl

end Basecamp

variable [DecidableEq ι]

/-- A joint kernel resolution. -/
structure Resolution (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    (X : I → Corners J → Ribbon) (f : I → ι → ℝ) where
  rest : Triad J → Caster C I
  fine (a) : Fine u s (vertices X rest a)
  ceil (a i) : ((vertices X rest a).wide i).ceil = (triData (X i) (f i) C a).ceil
  floor (a i) : ((vertices X rest a).wide i).floor = (triData (X i) (f i) C a).floor
  map {a b : Triad J} (h : a ≤ b) (i : I) :
    (vertices X rest a).wide i ⟶ (vertices X rest b).wide i
  travels {a b} (h : a ≤ b) : Travels C u s (map h)
  id (a i) : map (le_refl a) i = 𝟙 _
  comp {a b c} (h : a ≤ b) (h' : b ≤ c) (i : I) :
    map h i ≫ map h' i = map (h.trans h') i
  primal {a b : Corners J} (h : a ≤ b) (i : I) :
    map (Triad.primal_mono h) i = res C (X i a) (X i b)
  bond {j a b c} (l : Triad.Line j a b c) : Bond C u s (map l.fst) (map l.snd)

namespace Resolution

variable {C : Context} {u : I → ℝ} {s : I → Set ℝ}
    {X : I → Corners J → Ribbon} {f : I → ι → ℝ}
    (r : Resolution C u s X f)

abbrev caster (a) := vertices X r.rest a

abbrev wide (a i) := (r.caster a).wide i

abbrev frame (a i) := (r.caster a).frame i

lemma wide_primal (t i) : r.wide (Triad.primal t) i = (X i t).wide C := rfl

lemma frame_primal (t i) : r.frame (Triad.primal t) i = (X i t).frame C := rfl

@[instance_reducible]
def grid (i : I) : Triad J ⥤ Wide (Place ℚ) (Raw C.R.A) where
  obj t := r.wide t i
  map g := r.map (leOfHom g) i
  map_id _ := r.id ..
  map_comp _ _ := (r.comp ..).symm

end Resolution
end Cube

section Kernel

/-- The kernel shape of one step. -/
abbrev segDart (X Y : Ribbon) (x : ℝ) : Dart :=
  ⟨X,Y,{x}⟩

/-- Admissible positive edge, shrinking or activation. -/
structure Cutover (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    (X Y : I → Ribbon) (x : I → ℝ) : Prop where
  bounded : Basecamp s
  src : Camp C u s X
  tgt : Camp C u s Y
  valid (i) : (segDart (X i) (Y i) (x i)).Valid C
  gaps : Gaps u X Y

lemma Trim.same_leaves {X Y : Ribbon} {x : ℝ}
    (h : X.Trim Y {x}) (hx : x ∈ X.leaves) : Y.leaves ⊆ X.leaves := by
  intro i hi
  rcases (h.mem i).mp hi with hi | hi
  · exact hi
  rw [Set.mem_singleton_iff.mp hi]
  exact hx

theorem Cutover.of_trim {C : Context} {u : I → ℝ} {s : I → Set ℝ}
    {X Y : I → Ribbon} {x : I → ℝ}
    (h : Basecamp s) (hX : Camp C u s X) (hY : Camp C u s Y)
    (trim : ∀ i, (X i).Trim (Y i) {x i}) (active : ∀ i, x i ∈ (X i).leaves) :
    Cutover C u s X Y x := by
  have sub i := (trim i).same_leaves (active i)
  refine ⟨h,hX,hY,fun i => ⟨hX.valid i,hY.valid i,trim i,?_⟩,Gaps.of_subset sub⟩
  intro j hj
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hj
  exact (n (sub i m)).elim

/-- The line at a single positive edge. -/
structure KerLine (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    (X Y : I → Ribbon) (x : I → ℝ) where
  K : Caster C I
  fine : Fine u s K
  ceil (i) : (K.wide i).ceil = ((segDart (X i) (Y i) (x i)).data C).ceil
  floor (i) : (K.wide i).floor = ((segDart (X i) (Y i) (x i)).data C).floor
  kt (i) : K.wide i ⟶ (X i).wide C
  travels : Travels C u s kt
  bond : Bond C u s kt (fun i => res C (X i) (Y i))

end Kernel

section Bridge

/-- An admissible fork. -/
structure Valley (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    (X L R M : I → Ribbon) (x : I → ℝ) (g : I → Pole (Place ℚ)) : Prop where
  bounded : Basecamp s
  top : Camp C u s X
  left : Camp C u s L
  right : Camp C u s R
  low : Camp C u s M
  fenced (i) : Fenced (X i) (L i) (R i) (M i) (x i) (g i)
  guard : Wide.PoleCtrl u g

/-- Compare rows on a fork. -/
structure Bridge (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    (X L R M : I → Ribbon) (x : I → ℝ) (g : I → Pole (Place ℚ)) where
  src : KerLine C u s X R x
  tgt : KerLine C u s L M x
  iso (i) : src.K.wide i ≅ tgt.K.wide i
  square (i) : src.kt i ≫ res C (X i) (L i) = (iso i).hom ≫ tgt.kt i
  travels : Travels C u s (fun i => (iso i).hom)
  inverse : Travels C u s (fun i => (iso i).inv) (fun i => Fee.shift (g i))

end Bridge

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
