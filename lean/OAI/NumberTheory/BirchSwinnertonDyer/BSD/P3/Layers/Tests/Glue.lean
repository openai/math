module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.KProj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Regime

/-!
# Gluing cochains

Fix semifree P and a finite ideal I of cells. Take cochains from P to X.
Restrict attention to I, relative to its sub-ideal of terms of rank < k:

* `Z I k`: cocycles there (vanishing below k).
* `D I k`: boundaries (of cochains vanishing below k).

As usual outside I values are ignored. Then Z/D is finite (resp. finite type)
provided X has finite (resp. finite type) cohomology over R (resp. compact
Hausdorff noetherian R). This is just the term (here, rank) filtration argument.
At k=0 the Z/D are exactly the Hom groups (in the graded homotopy category)
from the finite tests on those ideals. We will use k>0 as well, to handle
gluing without a countability hypothesis.

This file gives the finiteness of H(P,X) for finite tests P directly
(take I to be the whole of P).

The second half (`shift`, `stiffen`, `glue`) shows any system of cochains
on the pieces agreeing modulo boundaries can be realized by a global cochain
(up to boundaries); also a global cochain that is a boundary on each piece
is itself a boundary (`no_phantom`). We repeatedly use the compactness of
the above Z/D groups to solve difference problems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

section

variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G] {D : Submodule R G}

lemma revSub {x y : G} (h : x-y ∈ D) : y-x ∈ D := by
  rw [← neg_sub]; exact neg_mem h

lemma link {x y z : G} (h : x-y ∈ D) (k : y-z ∈ D) : x-z ∈ D := by
  rw [← sub_add_sub_cancel x y z]; exact add_mem h k

end

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

/-- Cohomology fits the chosen regime at every site. -/
def Modest (r : Regime R) (X : Chain J R) : Prop :=
  ∀ a i, Fits r ((X.obj a).homology i)

namespace Cells
variable {P X : Chain J R} (B : Cells P) {n : ℤ} {k l : ℕ}
  (free : B.Semifree) {r : Regime R} (fin : Modest r X)
  {I I' : B.Piece} {x y : C P X n}

/-- Vanishing below k on I. -/
abbrev below (I : B.Piece) (k : ℕ) : Submodule R (C P X n) :=
  B.N (I.slots ∩ B.low k)

/-- Relative cocycles. -/
def Z (I : B.Piece) (k : ℕ) : Submodule R (C P X n) :=
  B.below I k ⊓ (B.N I.slots).comap (C.d (n+1))

lemma mem_Z :
    x ∈ B.Z I k ↔ x ∈ B.below I k ∧ C.d (n+1) x ∈ B.N I.slots := Iff.rfl

/-- Relative boundaries. -/
def D (I : B.Piece) (k : ℕ) : Submodule R (C P X n) where
  carrier := {x | ∃ g : C P X (n-1), g ∈ B.below I k ∧ x - C.d n g ∈ B.N I.slots}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨g, hg, he⟩ ⟨t,ht,he'⟩
    refine ⟨g+t, add_mem hg ht, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem he he'
  smul_mem' := by
    rintro r x ⟨g,hg,he⟩
    refine ⟨r • g, Submodule.smul_mem _ _ hg, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ he

lemma N_D (h : x ∈ B.N I.slots) : x ∈ B.D I k :=
  ⟨0, zero_mem _, by rwa [map_zero, sub_zero]⟩

lemma d_D {g : C P X (n-1)} (h : g ∈ B.below I k) : C.d n g ∈ B.D I k :=
  ⟨g,h, by simp⟩

lemma below_anti (h : I ≤ I') (hk : k ≤ l) (hx : x ∈ B.below I' l) : x ∈ B.below I k :=
  B.N_anti (Set.inter_subset_inter h fun _ hs => lt_of_lt_of_le hs hk) hx

lemma D_anti (h : I ≤ I') (hk : k ≤ l) (hx : x ∈ B.D I' l) : x ∈ B.D I k := by
  obtain ⟨g,hg,he⟩ := hx
  exact ⟨g,B.below_anti h hk hg,B.N_anti h he⟩

lemma Z_anti (h : I ≤ I') (hk : k ≤ l) (hx : x ∈ B.Z I' l) : x ∈ B.Z I k :=
  B.mem_Z.mpr ⟨B.below_anti h hk hx.1, B.N_anti h hx.2⟩

lemma below_zero : x ∈ B.below I 0 := fun _ hs => (Nat.not_lt_zero _ hs.2).elim

lemma mem_D_zero :
    x ∈ B.D I 0 ↔ ∃ g : C P X (n-1), x - C.d n g ∈ B.N I.slots :=
  ⟨fun ⟨g,_,he⟩ => ⟨g,he⟩, fun ⟨g,he⟩ => ⟨g,B.below_zero,he⟩⟩

include free

lemma D_Z (h : x ∈ B.D I k) : x ∈ B.Z I k := by
  obtain ⟨g,hg,he⟩ := h
  refine B.mem_Z.mpr ⟨?_, ?_⟩
  · rw [← sub_add_cancel x (C.d n g)]
    exact add_mem (B.N_anti Set.inter_subset_left he)
      (B.d_N (B.ideal_inter I.ideal (B.ideal_low free k)) _ hg)
  · simpa only [map_sub,C.dd,sub_zero] using B.d_N I.ideal (n+1) he

/-! Read off at rank k. -/

variable {s : B.Slots}

lemma lower_below (hs : s ∈ I.slots) (hk : B.rank s = k) (h : x ∈ B.below I k) :
    x ∈ B.N (B.lower s) :=
  B.N_anti (Set.subset_inter (I.ideal s hs) (B.lower_low free hk.le)) h

lemma ev_cycle (hs : s ∈ I.slots) (hk : B.rank s = k) (h : x ∈ B.Z I k) :
    δ X _ (s.i+n+1) (B.ev s x) = 0 := by
  obtain ⟨h₁,h₂⟩ := B.mem_Z.mp h
  rw [add_assoc, ← B.ev_d rfl s (B.lower_below free hs hk h₁)]
  exact h₂ s hs

lemma ev_bdry (hs : s ∈ I.slots) (hk : B.rank s = k) (h : x ∈ B.D I k) :
    ∃ w, δ X (s.i+(n-1)) _ w = B.ev s x := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨B.ev s g, ?_⟩
  rw [B.sub_N.mp he s hs, B.ev_d (sub_add_cancel ..) s (B.lower_below free hs hk hg)]

lemma erase (hx : x ∈ B.below I k)
    (h : ∀ s ∈ I.slots, B.rank s = k →
      ∃ w, δ X (s.i+(n-1)) _ w = B.ev s x) :
    ∃ z ∈ B.D I k, x-z ∈ B.below I (k+1) := by
  choose! w hw using h
  let g := B.assign (fun s => if B.rank s = k then w s else 0)
  have hg : g ∈ B.below I k := by
    intro s hs
    rw [ev_assign, _root_.ite_eq_right (ne_of_lt (show B.rank s < k from hs.2))]
  have hd := B.d_D hg
  refine ⟨_, hd, B.sub_N.mpr ?_⟩
  rintro s ⟨hs,hk⟩
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with ht|ht
  · have h₁ := (B.mem_Z.mp (B.D_Z free hd)).1
    rw [h₁ s ⟨hs,ht⟩, hx s ⟨hs,ht⟩]
  · rw [B.ev_d (sub_add_cancel ..) s (B.lower_below free hs ht hg)]
    simp only [g, ev_assign, _root_.ite_eq_left ht, hw s hs ht]

include fin in
/-- Relative finiteness by peeling ranks. -/
lemma relative (I : B.Piece) (k : ℕ) :
    FitsMod r (B.Z (X := X) (n := n) I k) (B.D I k) := by
  obtain ⟨l,hl⟩ := B.bound I.fin
  let m := max k l
  have top : FitsMod r (B.Z (X := X) (n := n) I m) (B.D I m) :=
    FitsMod.of_le fun _ h => B.N_D fun s hs =>
      (B.mem_Z.mp h).1 s ⟨hs, show B.rank s < max k l from lt_of_lt_of_le (hl hs) (le_max_right ..)⟩
  refine Nat.decreasingInduction'
    (P := fun j => FitsMod r (B.Z (X := X) (n := n) I j) (B.D I j))
    ?_ (le_max_left ..) top
  intro j _ _ ih
  let S := {s ∈ I.slots | B.rank s = j}
  have : Finite S := (I.fin.sep _).to_subtype
  let read (s : S) := ((X.obj s.val.a).clsMap (s.val.i+n)).comp <|
    ((B.ev s.val).comp (B.Z (X := X) (n := n) I j).subtype).codRestrict _
      (fun x => B.ev_cycle free s.2.1 s.2.2 x.property)
  have test (s : S) (x) :
      read s x = 0 ↔ ∃ w, δ X (s.val.i+(n-1)) _ w = B.ev s.val x.val :=
    (X.obj _).cls_eq_zero_iff' _ _ (by omega) _
      (B.ev_cycle free s.2.1 s.2.2 x.property)
  refine ih.step (fun _ => B.Z_anti le_rfl (Nat.le_succ j))
    (fun _ => B.D_anti le_rfl (Nat.le_succ j)) (Fits.pi fun _ => fin _ _)
    (LinearMap.pi read)
    (fun _ h => funext fun s => (test s _).mpr (B.ev_bdry free s.2.1 s.2.2 h)) ?_
  intro x h0
  obtain ⟨w,hw,h⟩ := B.erase free (B.mem_Z.mp x.property).1
    (fun s hs hj => (test ⟨s,hs,hj⟩ x).mp (congrFun h0 ⟨s,hs,hj⟩))
  refine ⟨x.val - w, B.mem_Z.mpr ⟨h, ?_⟩, by rwa [sub_sub_cancel]⟩
  exact (B.mem_Z.mp (sub_mem x.property (B.D_Z free hw))).2

omit free in
include fin in
lemma fits_maps [Finite B.Slots] (n : ℤ) :
    Fits r ((maps P X).homology n) := by
  let I : B.Piece := ⟨Set.univ, fun _ _ => Set.subset_univ _, Set.finite_univ⟩
  let Z := B.Z (X := X) (n := n) I 0
  have hz (x : Z) : C.d (n+1) x.val = 0 :=
    B.ext fun s => ((B.mem_Z.mp x.property).2 s (Set.mem_univ _)).trans (map_zero _).symm
  refine (B.relative B.semifree fin I 0).quotient
    (((maps P X).clsMap n).comp (Z.subtype.codRestrict _ hz)) ?_ ?_
  · intro x h
    obtain ⟨g,hg⟩ := B.mem_D_zero.mp h
    exact ((maps P X).cls_eq_zero_iff n _ (hz x)).mpr
      ⟨g, Eq.symm (B.ext fun s => B.sub_N.mp hg s (Set.mem_univ _))⟩
  · intro y
    obtain ⟨x,hx,rfl⟩ := (maps P X).exists_cls n y
    change C.d (n+1) x = 0 at hx
    exact ⟨⟨x,B.mem_Z.mpr ⟨B.below_zero, by rw [hx]; exact zero_mem _⟩⟩, rfl⟩

omit free in
lemma finite_maps [Finite B.Slots] (h : FinCoh X) (n : ℤ) :
    Finite ((maps P X).homology n) :=
  B.fits_maps (r := .finite) h n

end Cells

namespace Cells
variable {P X : Chain J R} (B : Cells P) {n : ℤ} {k l : ℕ}
  (free : B.Semifree) {r : Regime R} (fin : Modest r X)
  {I I' : B.Piece} {x y : C P X n}

/-- Agreement up to relative boundaries on all pieces. -/
def Compatible (k : ℕ) (f : B.Piece → C P X n) : Prop :=
  ∀ I J, I ≤ J → f J - f I ∈ B.D I k

variable {f : B.Piece → C P X n}

include free fin in
/-- The compactness step: adjust by relative cocycles to agree up to
relative boundaries. -/
lemma shift (S : B.Piece → Submodule R (C P X n)) (hs : Antitone S)
    (hz : ∀ I, S I ≤ B.Z I k) (h : ∀ I J, I ≤ J → f J - f I ∈ S I) :
    ∃ g, B.Compatible k g ∧ ∀ I, g I - f I ∈ S I :=
  refine_family _ _ hs (fun _ _ h _ => B.D_anti h le_rfl)
    (fun I => (B.relative free fin I k).sub (hz I)) f h

lemma overlap (h : B.Compatible k f) (I I' : B.Piece) :
    ∃ A : B.Piece, A.slots = I.slots ∩ I'.slots ∧ f I - f I' ∈ B.D A k := by
  let A : B.Piece := ⟨_, B.ideal_inter I.ideal I'.ideal, I.fin.inter_of_left _⟩
  exact ⟨A, rfl, link (h A I Set.inter_subset_left) (revSub (h A I' Set.inter_subset_right))⟩

include free

/-- Make an actual cochain agreeing below k; the same choice is also
achievable one rank higher after altering representatives by boundaries. -/
lemma paste (h : B.Compatible k f) :
    ∃ x, (∀ I, x - f I ∈ B.below I k) ∧
      ∀ I, ∃ t ∈ B.D I k, x - f I - t ∈ B.below I (k+1) := by
  choose p hp using B.mem_piece free
  let x := B.assign (fun s => B.ev s (f (p s)))
  have hx (I) : x - f I ∈ B.below I k := by
    rw [below, B.sub_N]
    rintro s ⟨hs,hk⟩
    rw [ev_assign]
    obtain ⟨A,hA,hD⟩ := B.overlap h (p s) I
    exact B.sub_N.mp (B.mem_Z.mp (B.D_Z free hD)).1 s
      ⟨by rw [hA]; exact ⟨hp s,hs⟩, hk⟩
  refine ⟨x,hx,fun I => B.erase free (hx I) ?_⟩
  intro s hs hk
  rw [map_sub,ev_assign, ← map_sub]
  obtain ⟨A,hA,hD⟩ := B.overlap h (p s) I
  exact B.ev_bdry free (by rw [hA]; exact ⟨hp s,hs⟩) hk hD

include fin

lemma stiffen (h : B.Compatible k f) :
    ∃ g, B.Compatible (k+1) g ∧ ∀ I, g I - f I ∈ B.D I k := by
  obtain ⟨x,_,hx⟩ := B.paste free h
  choose t ht he using hx
  let u := fun I => f I + t I
  have uf (I) : u I - f I ∈ B.D I k := by simpa [u] using ht I
  have ux (I) : x - u I ∈ B.below I (k+1) := by
    dsimp [u]
    rw [← sub_sub]; exact he I
  -- After matching at rank k we have agreement up to relative
  -- **cocycles** for k+1. Apply the compactness step again.
  -- In this step we only move by old relative boundaries.
  let S (I) : Submodule R (C P X n) := B.Z I (k+1) ⊓ B.D I k
  have comp (I J) (hIJ : I ≤ J) : u J - u I ∈ S I := by
    have hd := link (B.D_anti hIJ le_rfl (uf J)) (link (h I J hIJ) (revSub (uf I)))
    exact ⟨B.mem_Z.mpr
      ⟨link (B.below_anti hIJ le_rfl (revSub (ux J))) (ux I),
       (B.mem_Z.mp (B.D_Z free hd)).2⟩, hd⟩
  obtain ⟨g,hg,hu⟩ := B.shift free fin S
    (fun _ _ hij => inf_le_inf (fun _ => B.Z_anti hij le_rfl) (fun _ => B.D_anti hij le_rfl))
    (fun _ => inf_le_left) comp
  exact ⟨g,hg,fun I => link (hu I).2 (uf I)⟩

/-- Cochains agreeing up to boundaries paste (up to boundaries).
First stiffen the agreement one rank at a time, holding fixed every class
already compatible. -/
lemma glue (h : B.Compatible 0 f) :
    ∃ x, ∀ I, x - f I ∈ B.D I 0 := by
  obtain ⟨g,hg,step⟩ := series
    (fun k u => B.Compatible k u ∧ ∀ I, u I - f I ∈ B.D I 0)
    (fun k u v => ∀ I, v I - u I ∈ B.D I k)
    ⟨f,h,by simp⟩ (by
      rintro k u ⟨hu,hf⟩
      obtain ⟨v,hv,t⟩ := B.stiffen free fin hu
      exact ⟨v, ⟨hv, fun I => link (B.D_anti le_rfl (Nat.zero_le k) (t I)) (hf I)⟩, t⟩)
  choose x hx _ using fun k => B.paste free (hg k).1
  obtain ⟨y,hy⟩ := B.limit x (by
    intro k s hs
    obtain ⟨I,hI⟩ := B.mem_piece free s
    have : x (k+1) - x k ∈ B.below I k :=
      link (B.below_anti le_rfl (Nat.le_succ k) (hx (k+1) I)) <|
      link (B.mem_Z.mp (B.D_Z free (step k I))).1 (revSub (hx k I))
    exact this s ⟨hI,hs⟩)
  refine ⟨y,fun I => ?_⟩
  obtain ⟨k,hk⟩ := B.bound I.fin
  refine link (B.N_D ?_) ((hg k).2 I)
  exact link (B.N_anti hk (hy k)) (B.N_anti (Set.subset_inter subset_rfl hk) (hx k I))

/-- A cochain admitting a primitive on every finite piece is exact.
This will rule out phantom maps. -/
lemma no_phantom (w : C P X (n+1))
    (h : ∀ I : B.Piece, ∃ x : C P X n, C.d (n+1) x - w ∈ B.N I.slots) :
    ∃ x : C P X n, C.d (n+1) x = w := by
  choose f hf using h
  -- Primary difference obstruction. Kill it by compactness.
  obtain ⟨g,hg,he⟩ := B.shift free fin (f := f) (fun I => B.Z I 0)
    (fun _ _ hij _ => B.Z_anti hij le_rfl) (fun _ => le_rfl) (by
    intro I J hIJ
    refine B.mem_Z.mpr ⟨B.below_zero, ?_⟩
    rw [map_sub]
    exact link (B.N_anti hIJ (hf J)) (revSub (hf I)))
  -- Now the primitives agree up to boundaries.
  obtain ⟨x,hx⟩ := B.glue free fin hg
  refine ⟨x, B.ext fun s => ?_⟩
  obtain ⟨I,hI⟩ := B.mem_piece free s
  have t := (B.mem_Z.mp (link (B.D_Z free (hx I)) (he I))).2
  rw [map_sub] at t
  exact B.sub_N.mp (link t (hf I)) s hI

end Cells

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
