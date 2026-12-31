module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Docks

/-!
# Affixing an album to a fabric collection

Slots on uncolored tests are explicit via `Fan.cut`. Meromorphic
carriers `Z` do *not* depend on syntactic expressions for the cut set.
Use `place` to get e.g. the empty or singleton slot definitionally.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

variable (K) in
def Fan.cut (X : Fan) : Set (Paint K) :=
  (fun i => seam i X.root ((X.win i).run K)) '' X.leaves

@[simp] lemma Fan.vertex_cut (r) : (vertex r).cut K = ∅ := by
  simp [cut,vertex,leaves]

lemma Fan.edge_cut {X : Fan} {i} (h : X.leaves = {i}) :
    X.cut K = {seam X.root i (turn ((X.win i).run K))} := by
  simp [cut,h,seam_turn]

variable {W : Nominal R}

structure Affix (F : Coef → Fabric R (Paint K)) (B : Album W) where
  cut : Test → Set (Paint K)
  uncolored (X : Fan) : cut X.test = X.cut K
  Z : Coef → Test → DC R
  stamp : ∀ M X, (B.curve M X).A →ₗ[R] Z M X
  port : ∀ M X, Port (F M) (cut X) (Z M X) X.face X.root
  plain : ∀ M {X Y}, X ≤ Y → Z M Y ⟶d Z M X
  map : ∀ {M N : Coef}, (M →+ N) → (X : Test) → Z M X ⟶d Z N X
  shift : ∀ {M : Coef}, Dye M → ∀ {X Y}, X ≤ Y → Z M Y ⟶d Z M X

namespace Affix

variable {F : Coef → Fabric R (Paint K)} {B : Album W} (A : Affix F B)

def place (M : Coef) (X : Test) {k} (e : A.cut X = k) :
    Port (F M) k (A.Z M X) X.face X.root :=
  e ▸ A.port M X

@[simp] lemma vertex_cut (r) : A.cut (Fan.vertex r).test = ∅ := by simp [A.uncolored]

/-- Slot and raft hypotheses for downstream stages.
The precise agreement on coefficient maps and nominal sections will also
be axiomatized, together with Spools. -/
structure Credible : Prop where
  on (M X) : (A.port M X).raft.On (B.fil M X) (A.stamp M X)
  tight (M X) : (A.port M X).Tight
  joined (M X) (i) (hi : i ∈ X.face) : ((A.port M X).reroot hi).Joined
  plain_sync (M) {X Y} (l : X ≤ Y) :
    Raft.Sync (B.fil M Y) (B.fil M X) (A.stamp M Y) (A.stamp M X)
      (A.plain M l) (B.plain M l)
  map_sync {M N : Coef} (f : M →+ N) X :
    Raft.Sync (B.fil M X) (B.fil N X) (A.stamp M X) (A.stamp N X)
      (A.map f X) (B.map f X)
  shift_sync {M : Coef} {a : Dye M} : a.Action → ∀ {X Y} (l : X ≤ Y),
    Raft.Sync (B.fil M Y) (B.fil M X) (A.stamp M Y) (A.stamp M X)
      (A.shift a l) (B.switch a l)

  converts (M) {X Y} : X ≤ Y → ∀ d, (F M).To (A.cut Y) d (A.cut X) d
  fits (M) {X Y} (l : X ≤ Y) {d} (p : Pegs K Y.face d) :
    (A.port M Y).Fits (A.port M X) (A.plain M l) (converts M l d).map

  /-- Detection locally on clopen colors. -/
  spot {M X} (z : A.Z M X) :
    (∀ g ∈ X.labels,
      ∃ (X' : Test) (q : X' ≤ X), X'.toFan = X.toFan ∧ g ∈ X'.labels ∧
        (A.plain M q).f z = 0) → z = 0

  /-- Shift on a deeper restriction of constant color-action is scalar action. -/
  swatch {M : Coef} {a : Dye M} : a.Action →
    ∀ {X Y X'} (l : X ≤ Y) (q : X' ≤ X) (f : M →+ M),
    (∀ g ∈ X'.labels, a (g X.root * (g Y.root)⁻¹) = f) →
      (A.plain M q).comp (A.shift a l) =
        (A.map f X').comp (A.plain M (q.trans l))

namespace Credible

variable {A} (g : A.Credible)
include g

lemma place_on (M X) {k} (e : A.cut X = k) :
    (A.place M X e).raft.On (B.fil M X) (A.stamp M X) := by
  subst k; exact g.on ..

lemma place_joined (M X) {k} (e : A.cut X = k) :
    (A.place M X e).Joined := by
  subst k; exact g.joined M X _ X.rooted

lemma place_to (M) {X Y k k'} (e : A.cut Y = k) (w : A.cut X = k') (l : X ≤ Y) (d) :
    (F M).To k d k' d := by
  subst k k'; exact g.converts M l d

lemma place_fits (M) {X Y k k'} (e : A.cut Y = k) (w : A.cut X = k') (l : X ≤ Y)
    {d} (p : Pegs K Y.face d) :
    (A.place M Y e).Fits (A.place M X w) (A.plain M l) (g.place_to M e w l d).map := by
  subst k k'; exact g.fits M l p

lemma place_fare (M) {X Y k k'} (e : A.cut Y = k) (w : A.cut X = k') (l : X ≤ Y) :
    (A.place M Y e).Fare (A.place M X w) (A.plain M l) 0 where
  axes := l.1.1
  fee := .zero
  travels p := by
    rw [add_zero]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(g.place_fits M e w l p x).symm⟩

end Credible
end Affix
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
