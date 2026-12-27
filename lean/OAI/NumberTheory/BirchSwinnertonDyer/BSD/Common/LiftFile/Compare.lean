module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LiftChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Neron

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open BSDSpec.Abelian CategoryTheory AlgebraicGeometry

namespace LiftFile

open FrameGrid

variable {R : Type} [CommRing R] {G : GS R} {r : ℕ}

section
variable (B : Biext G G)

@[instance_reducible]
def specMarks (M : (B.obj (.id R)).Seat r) : LiftChart.Marks B.spec r :=
  ⟨M.y,M.h,fun i j => Prod.ext (M.fst i j) (M.snd i j)⟩

@[instance_reducible]
def ofMarks (D : LiftChart.Marks B.spec r) : (B.obj (.id R)).Seat r :=
  ⟨D.y,D.h,fun i j => congrArg Prod.fst (D.pt i j), fun i j => congrArg Prod.snd (D.pt i j)⟩

private lemma displayMarks {A : Type} [AddCommGroup A] {P : FrameGrid R A A}
    (M : P.Seat r) (n : ℕ) (z : Fin r → ℤ) (x y : M.J) :
    x = n • y + M.u z ↔
      x.base = n • y.base + ∑ i, z i • M.y i ∧
      ∀ j, x.frame j = P.h.add (P.h.spec.mul n (y.frame j))
        (P.h.spec.sum (M.y j) fun i => P.h.spec.mul (z i) (M.h i j)) := by
  rw [P.h.spec_mul,P.h.spec_sum]
  simpa [M.u_frame, Seat.point, Seat.dot_apply, funext_iff] using
    (BlochPt.ext_iff (x := x) (y := n • y + M.u z))

lemma spec_generates (M : (B.obj (.id R)).Seat r) {S : Type} [CommRing S]
    (f : R →+* S) (n : ℕ) :
    (specMarks B M).Generates f n ↔ (B.atSeat M f).Generates n := by
  let N := B.atSeat M f
  constructor
  · intro H x
    obtain ⟨y,e,h,z,a⟩ := H x.base x.frame (fun j => Prod.ext (x.fst j) (x.snd j))
    let w : N.J := ⟨y,e,fun j => congrArg Prod.fst (h j), fun j => congrArg Prod.snd (h j)⟩
    exact ⟨z,w,(displayMarks N n z x w).mpr a⟩
  · intro H
    dsimp only [LiftChart.Marks.Generates]
    intro x e h
    let w : N.J := ⟨x,e,fun j => congrArg Prod.fst (h j), fun j => congrArg Prod.snd (h j)⟩
    obtain ⟨z,y,a⟩ := H w
    exact ⟨y.base,y.frame,fun j => Prod.ext (y.fst j) (y.snd j),z,
      (displayMarks N n z w y).mp a⟩

end

private lemma spec_conn :
    (∃ X : G.spec.Model, GeometricallyConnected X.obj.hom) ↔ G.GeomConnected := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨G.spec.modelEquiv X,h⟩
  · rintro ⟨X,h⟩
    exact ⟨G.spec.modelEquiv.symm X,h⟩

private lemma spec_proper :
    (∃ X : G.spec.Model, IsProper X.obj.hom) ↔ IsProper G.scheme.hom := by
  constructor
  · rintro ⟨X,h⟩
    exact (Sch.prop_model_iff (@IsProper) (G.spec.modelEquiv X) G.model).mp h
  · exact fun h => ⟨G.spec.modelEquiv.symm G.model,h⟩

private lemma spec_av {k : Type} [Field k] (H : GS k) : H.spec.IsAV ↔ H.IsAV :=
  ⟨fun h => h.av.isAV,fun h => AV.spec_isAV ⟨H,h⟩⟩

private lemma same {G H : GS R} (e : G.spec = H.spec) : G = H := by
  have aux (X Y : Points R) (a b) (h : X = Y) : X.gs a = Y.gs b := by cases h; rfl
  exact aux G.spec H.spec ⟨G.spec.modelEquiv.symm G.model⟩ ⟨H.spec.modelEquiv.symm H.model⟩ e

variable {A : GS ℚ} {M : Biext A A} {p : Nat.Primes}

private lemma spec_neron_aux (N : GroupModel (LocalInt ℚ_[p]) (A.bc (adic p)))
    [N.scheme.FiniteType] (e : IsIso N.generic) :
    LiftChart.IsNeron A.spec N.scheme.spec ↔ N.IsNeron := by
  constructor
  · rintro ⟨X,h⟩
    let N' := X.usual (A.bc (adic p))
    have h' : N'.scheme = N.scheme := same h
    have hX : N'.IsNeron := X.usual_isNeron (A.bc (adic p))
    exact ⟨h' ▸ hX.smooth,h' ▸ hX.separated,e,by rw [← h']; exact hX.ump⟩
  · exact fun h => ⟨.ofModel N h,rfl⟩

lemma spec_use (N : GroupModel (LocalInt ℚ_[p]) (A.bc (adic p)))
    [N.scheme.FiniteType] (e : IsIso N.generic) :
    (LiftChart.IsNeron A.spec N.scheme.spec ∨
      ∃ X : (N.scheme.spec.bc (reduce p)).Model, GeometricallyConnected X.obj.hom) ↔
        (N.IsNeron ∨ (N.scheme.bc (reduce p)).GeomConnected) :=
  or_congr (spec_neron_aux N e) (spec_conn (G := N.scheme.bc (reduce p)))

@[instance_reducible]
def Sheet.spec (U : Sheet M p) : LiftChart.Sheet M.spec p where
  G := U.G.scheme.spec
  scheme := by
    let G := U.G.scheme
    exact ⟨G.spec.modelEquiv.symm G.model,GS.IsSmooth.onModel _ G.model,
      GS.Separated.onModel _ G.model,(GS.FiniteType.onModel _ G.model).2⟩
  usable := (spec_use U.G U.iso).mpr U.usable
  generic := U.G.generic.spec
  iso := U.G.generic.spec_isIso.mpr U.iso
  L := U.L.spec
  matchLine := U.matchLine.spec

lemma Sheet.spec_surjective : Function.Surjective (spec (M := M) (p := p)) := by
  rintro ⟨G,⟨X,h1,h2,h3⟩,h,φ,e,L,F⟩
  let G' := G.gs ⟨X⟩
  obtain ⟨L,rfl⟩ := Biext.spec_surjective (G := G') (H := G') L
  let N : GroupModel (LocalInt ℚ_[p]) (A.bc (adic p)) :=
    ⟨G',Points.homEquiv _ _ φ⟩
  have i : IsIso N.generic := N.generic.spec_isIso.mp e
  have ft : N.scheme.FiniteType := ⟨G.modelEquiv X,inferInstanceAs (LocallyOfFiniteType X.obj.hom),h3⟩
  exact ⟨{
    G := N
    iso := i
    smooth := ⟨G.modelEquiv X,h1⟩
    ft := ft
    separated := ⟨G.modelEquiv X,h2⟩
    usable := (spec_use N i).mp h
    L := L
    matchLine := .ofSpec F },rfl⟩

variable (C : LiftFile A r)

@[instance_reducible]
def spec : LiftChart A.spec r where
  M := C.M.spec
  swap := C.swap.spec
  marks := specMarks C.M C.marks
  symmetric := C.symmetric
  sheet p := (C.sheet p).spec
  integral p := specMarks _ (C.integral p)
  compatibility := C.match_lift

lemma spec_surjective : Function.Surjective (spec (A := A) (r := r)) := by
  rintro ⟨M,F,D,h,U,I,e⟩
  obtain ⟨M,rfl⟩ := Biext.spec_surjective M
  choose V hV using fun p => Sheet.spec_surjective (M := M) (U p)
  obtain rfl : U = fun p => (V p).spec := (funext hV).symm
  exact ⟨⟨M,.ofSpec F,ofMarks M D,h,V,fun p => ofMarks _ (I p),e⟩,rfl⟩

lemma spec_covers (P : Biext A A) (y m) :
    C.spec.Covers P.spec y m ↔ C.Covers P y m :=
  and_congr Iff.rfl ⟨Nonempty.map (fun f => .ofSpec f), Nonempty.map Biext.Morphism.spec⟩

lemma spec_neron : C.spec.Neron ↔ C.Neron :=
  forall_congr' fun p => spec_neron_aux _ (C.sheet p).iso

lemma spec_good (q : Nat.Primes) : C.spec.Good q ↔ C.Good q := by
  let G := (C.sheet q).G.scheme
  refine (and_congr (spec_proper (G := G)) (spec_av (G.bc (reduce q)))).trans ?_
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.proper,h.av⟩⟩

lemma spec_pass (q n) : C.spec.Pass q n ↔ C.Pass q n :=
  spec_generates _ (C.integral q) _ _

end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
