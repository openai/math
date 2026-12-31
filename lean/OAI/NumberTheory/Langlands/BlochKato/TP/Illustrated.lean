module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Affix
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bight
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BasePt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# An illustrated album

The precise link between the cohomological interface and the fabric
slots. In addition to the uncolored cuts, we specify all clopen cuts,
compatibility on coefficients and nominal sections, and how vanishing
on a clopen set of labels translates to vanishing of local expansions.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP
variable {R : Type} [Ring R]

namespace Studio.Spools
variable {D : Type} [PartialOrder D] [Zero D] (S : Spools R D)

def nominal : CMP.Nominal R where
  val M := .of _ ((S.F M).W 0)
  map f := S.Wmap f 0

theorem Vertical.exact_nominal (hv : ∀ M, ((S.F M).w 0).cx.Van 1)
    (v : S.Vertical) : S.nominal.Exact where
  id M x := LinearMap.congr_fun (S.Wmap_id M 0) x
  add f g x := LinearMap.congr_fun (S.Wmap_add f g 0) x
  comp g f x := LinearMap.congr_fun (S.Wmap_comp g f 0) x
  exact f g := v.W_exact hv f g

end Studio.Spools

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Studio.Stage
abbrev nominal (S : Stage K) := S.spools.nominal
end Studio.Stage

namespace CMP

open Studio
open scoped DC

namespace Affix

variable {S : Spools R (Paint K)} {B : Album S.nominal} (A : Affix S.F B)

structure Billed : Prop extends A.Credible where
  fits_map {M N : Coef} (f : M →+ N) X {d} (p : Pegs K X.face d) :
    (A.port M X).Fits (A.port N X) (A.map f X) (S.slot f _ d)
  opens (M X) (w : (S.F M).W 0) :
    A.stamp M X (B.nom M X w) =
      ((A.port M X).emb 0).f (((S.F M).rf _ 0).f ((S.F M).Wcycles 0 w).val)
  bound {M : Coef} {a : Dye M} : a.Action → ∀ {X Y} (l : X ≤ Y),
    (A.port M Y).raft.Bound (A.port M X).raft (A.shift a l)

namespace Billed

variable {A} (g : A.Billed) {M N : Coef} {X Y : Test} {k k' : Set (Paint K)}
include g

theorem place_map (e : A.cut X = k) (f : M →+ N) {d} (p : Pegs K X.face d) :
    (A.place M X e).Fits (A.place N X e) (A.map f X) (S.slot f k d) := by
  subst k; exact g.fits_map f X p

theorem place_nom (e : A.cut X = k) (w : (S.F M).W 0) :
    A.stamp M X (B.nom M X w) =
      ((A.place M X e).emb 0).f (((S.F M).rf _ 0).f ((S.F M).Wcycles 0 w).val) := by
  subst k; exact g.opens M X w


theorem fare_map (e : A.cut X = k) (f : M →+ N) :
    (A.place M X e).Fare (A.place N X e) (A.map f X) 0 where
  axes := by rfl
  fee := .zero
  travels p := by
    rw [add_zero]
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (g.place_map e f p x).symm⟩

theorem bound_map (e : A.cut X = k) (f : M →+ N) :
    (A.place M X e).raft.Bound (A.place N X e).raft (A.map f X) :=
  (g.fare_map e f).bound (g.place_joined N X e) (g.place_joined N X e)

theorem bound_shift (e : A.cut Y = k) (w : A.cut X = k') {a : Dye M}
    (h : a.Action) (l : X ≤ Y) :
    (A.place M Y e).raft.Bound (A.place M X w).raft (A.shift a l) := by
  subst k k'; exact g.bound h l

end Billed

section
variable {F : Coef → Fabric R (Paint K)} {W : Nominal R} {B : Album W}
  {A : Affix F B} {X Y : Test} {k k' : Set (Paint K)}

theorem Credible.bound_plain (g : A.Credible) (M) (e : A.cut Y = k)
    (w : A.cut X = k') (l : X ≤ Y) :
    (A.place M Y e).raft.Bound (A.place M X w).raft (A.plain M l) := by
  apply (g.place_fare M e w l).bound (g.place_joined M X w)
  subst k'; exact g.joined M X _ _

end

end Affix

end CMP
end

namespace CMP
open Studio
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

section
variable (K)

def Test.edge (X : Test) (i : ℕ) : Seam K :=
  ((X.win i).run K).tint (X.tint i)

def Test.cut (X : Test) : Set (Paint K) :=
  (fun i => seam i X.root (X.edge K i)) '' X.leaves

omit [MeasurableSpace K] [BorelSpace K] in
@[simp] theorem Fan.test_edge (X : Fan) i : X.test.edge K i = (X.win i).run K := by
  ext z
  rw [Test.edge, Seam.tint_apply, ite_eq_left]
  · rfl
  · trivial

theorem Fan.test_cut (X : Fan) : X.test.cut K = X.cut K := by simp [Test.cut,cut]; rfl

lemma Test.edge_cut {X : Test} {i} (h : X.leaves = {i}) :
    X.cut K = {seam X.root i (turn (X.edge K i))} := by simp [cut,h,seam_turn]

end

namespace Affix

variable {S : Spools R (Paint K)} {B : Album S.nominal} (A : Affix S.F B)

/-- All compatibility requirements in addition to the ordinary
album axioms for the cohomological argument. -/
structure Illustrated : Prop extends A.Billed where
  reflect {M X Y} (q : X ≤ Y) (same : X.toFan = Y.toFan) (v g) (h : g ∈ X.labels) (y) :
    (B.plain M q).loc v y ∈ B.shade M X v g → y ∈ B.shade M Y v g
  cut X : A.cut X = X.cut K
  dark (M X v) {U p} : Checkers v U p → ∀ y,
    y ∈ (A.port M X).dark (B.fil M X) (A.stamp M X) v U ↔
      ∀ g : Labels, g X.root • basePt v ∈ U → y ∈ B.shade M X v g

end Affix
end CMP
end OAI.NumberTheory.Langlands.BlochKato.TP
