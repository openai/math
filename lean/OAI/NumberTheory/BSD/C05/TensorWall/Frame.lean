module
public import OAI.NumberTheory.BSD.C05.TensorWall.Mark

/-!
# Tensor systems by eventual laws

For a rank-ultraproduct construction it's enough to give objects with
arrows and verify conditions eventually per law (per tuple of parameters).
The joins go from tensor product to single object, rather than vice versa,
and need only be eventually surjective at positive definite widths.
Likewise the unit arrow is into the system from the tensor unit (here too
we ask surjectivity). They become invertible by lengths, using the volume
condition, which requires only convergence, not any pointwise bounds.

This file defines the data; realization goal/principle specified separately.

* `TensorWall.Frame`: raw data. No conditions; wall actions off the
  matching (source + weight = target) widths are irrelevant, not even
  required to be zero.
* `TensorWall.Approach`: conditions for constructing the tensor system in
  the ultraproduct.
* `ApproxTriangle`: additional condition for triangle.
* `Frame.Mark`, `MarkApproach`: for also constructing a marker payload.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.TensorWall

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {C : Stage} [C.Tensor]

variable (R C) in
structure Frame where
  obj {ι : Type} [Finite ι] : Herm ι R → C.Obj
  wall {ι : Type} [Finite ι] (p : WallPos ι R) (A B : Herm ι R) : obj A ⟶ₒ obj B
  reindex {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    obj A ⟶ₒ obj B
  join {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} (h : A.block B = S) :
    obj A ⊗ₒ obj B ⟶ₒ obj S
  one : C.unit ⟶ₒ obj (0 : Herm Empty R)

namespace Frame

structure Mark (Y : Frame R C) (M : MarkAlg) where
  act {ι : Type} [Finite ι] (a : M.Lbl ι) (A B : Herm ι R) : Y.obj A ⟶ₒ Y.obj B

variable {ι : Type} [Finite ι]

def image (Y : Frame R C) (p : WallPos ι R) (A : Herm ι R) : (Y.obj A).Cut :=
  (Y.wall p (A - p.weight) A).range

def single (Y : Frame R C) (a : Wall ι) (s : Thick R) (A : Herm ι R) : (Y.obj A).Cut :=
  Y.image (WallPos.single a s) A

def Mark.image {Y : Frame R C} {M : MarkAlg}
    (m : Y.Mark M) (a : M.Lbl ι) (A : Herm ι R) : (Y.obj A).Cut :=
  (m.act a (A - a.wt.cast R) A).range

end Frame

variable {I : Type} (l : Filter I) (Y : I → Frame R C)

/-- Eventual realization conditions for tensor systems. -/
structure Approach : Prop where
  tendsto_vol {ι : Type} [Finite ι] (A : Herm ι R) :
    Tendsto (fun i => ((Y i).obj A).vol) l (𝓝 (algebraMap R ℝ A.delta))
  zero {ι : Type} [Finite ι] (A : Herm ι R) :
    ∀ᶠ i in l, (Y i).wall 0 A A = ((Y i).obj A).id
  add {ι : Type} [Finite ι] (p q : WallPos ι R) {A B D : Herm ι R}
      (hq : A + q.weight = B) (hp : B + p.weight = D) :
    ∀ᶠ i in l, (Y i).wall (p + q) A D =
      (Y i).wall p B D ∘ₒ (Y i).wall q A B
  cover {ι : Type} [Finite ι] {a b : Wall ι} (h : a.Alt b)
      (s t : Thick R) (A : Herm ι R) (hA : (A - (s.val + t.val) • a.sq R).PD) :
    ∀ᶠ i in l, (Y i).single a s A ⊔ (Y i).single b t A = ⊤

  reindex_id {ι : Type} [Finite ι] (A : Herm ι R) (h : A.reindex (.refl _) = A) :
    ∀ᶠ i in l, (Y i).reindex (.refl _) h = ((Y i).obj A).id
  reindex_trans {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
      (e : ι ≃ κ) (f : κ ≃ μ) {A : Herm ι R} {B : Herm κ R} {D : Herm μ R}
      (he : A.reindex e = B) (hf : B.reindex f = D) (h : A.reindex (e.trans f) = D) :
    ∀ᶠ i in l, (Y i).reindex (e.trans f) h =
      (Y i).reindex f hf ∘ₒ (Y i).reindex e he
  reindex_nat {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (p : WallPos ι R) {A A' : Herm ι R} {B B' : Herm κ R}
      (h : A.reindex e = B) (h' : A'.reindex e = B') (ha : A + p.weight = A') :
    ∀ᶠ i in l, (Y i).reindex e h' ∘ₒ (Y i).wall p A A' =
      (Y i).wall (p.pad e.toEmbedding) B B' ∘ₒ (Y i).reindex e h

  join_nat {ι κ : Type} [Finite ι] [Finite κ]
      (p : WallPos ι R) (q : WallPos κ R)
      {A A' : Herm ι R} {B B' : Herm κ R} {S S' : Herm (ι ⊕ κ) R}
      (h : A.block B = S) (h' : A'.block B' = S')
      (ha : A + p.weight = A') (hb : B + q.weight = B') :
    ∀ᶠ i in l, (Y i).wall (p.pad .inl + q.pad .inr) S S' ∘ₒ (Y i).join h =
      (Y i).join h' ∘ₒ (Y i).wall p A A' ⊗ₕ (Y i).wall q B B'
  join_reindex {ι κ ι' κ' : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
      (e : ι ≃ ι') (f : κ ≃ κ')
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R}
      {A' : Herm ι' R} {B' : Herm κ' R} {S' : Herm (ι' ⊕ κ') R}
      (h : A.block B = S) (h' : A'.block B' = S')
      (ha : A.reindex e = A') (hb : B.reindex f = B')
      (hs : S.reindex (e.sumCongr f) = S') :
    ∀ᶠ i in l, (Y i).reindex (e.sumCongr f) hs ∘ₒ (Y i).join h =
      (Y i).join h' ∘ₒ (Y i).reindex e ha ⊗ₕ (Y i).reindex f hb

  assoc {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
      {A : Herm ι R} {B : Herm κ R} {E : Herm μ R}
      {AB : Herm (ι ⊕ κ) R} {BE : Herm (κ ⊕ μ) R}
      {L : Herm ((ι ⊕ κ) ⊕ μ) R} {T : Herm (ι ⊕ κ ⊕ μ) R}
      (h₁ : A.block B = AB) (h₂ : B.block E = BE)
      (hl : AB.block E = L) (ht : A.block BE = T)
      (he : L.reindex (Equiv.sumAssoc ι κ μ) = T) :
    ∀ᶠ i in l,
      (Y i).reindex (Equiv.sumAssoc ι κ μ) he ∘ₒ (Y i).join hl ∘ₒ
        (Y i).join h₁ ⊗ₕ ((Y i).obj E).id =
      (Y i).join ht ∘ₒ ((Y i).obj A).id ⊗ₕ (Y i).join h₂ ∘ₒ (Obj.assoc _ _ _).hom
  braid {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} {T : Herm (κ ⊕ ι) R}
      (h : A.block B = S) (h' : B.block A = T)
      (he : S.reindex (Equiv.sumComm ι κ) = T) :
    ∀ᶠ i in l, (Y i).reindex (Equiv.sumComm ι κ) he ∘ₒ (Y i).join h =
      (Y i).join h' ∘ₒ (Obj.braid _ _).hom
  unitLeft {ι : Type} [Finite ι]
      {A : Herm ι R} {S : Herm (Empty ⊕ ι) R}
      (h : Herm.block 0 A = S) (he : S.reindex (Equiv.emptySum Empty ι) = A) :
    ∀ᶠ i in l, (Y i).reindex (Equiv.emptySum Empty ι) he ∘ₒ (Y i).join h ∘ₒ
      (Y i).one ⊗ₕ ((Y i).obj A).id = (Obj.unitLeft _).hom
  unitRight {ι : Type} [Finite ι]
      {A : Herm ι R} {S : Herm (ι ⊕ Empty) R}
      (h : A.block 0 = S) (he : S.reindex (Equiv.sumEmpty ι Empty) = A) :
    ∀ᶠ i in l, (Y i).reindex (Equiv.sumEmpty ι Empty) he ∘ₒ (Y i).join h ∘ₒ
      ((Y i).obj A).id ⊗ₕ (Y i).one = (Obj.unitRight _).hom

  join_surjective {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R}
      (h : A.block B = S) (ha : A.PD) (hb : B.PD) :
    ∀ᶠ i in l, Function.Surjective ((Y i).join h)
  one_surjective : ∀ᶠ i in l, Function.Surjective (Y i).one

/-- Additional realization condition for triangles. -/
def ApproxTriangle : Prop :=
  ∀ (j : ℤ) (s t : Thick ℚ), 0 < s.val → s.val < 1/100 → 99/100 < t.val → t.val < 101/100 →
    ∀ᶠ i in l,
      let A : Herm (Fin 2) R := Herm.diag fun _ => 4
      let r (a : Wall (Fin 2)) (v : Thick ℚ) := (Y i).single a (Thick.cast R v) A
      let a := (Col.axis (0 : Fin 2)).wall j
      let b := (Col.axis (1 : Fin 2)).wall (-j)
      let c := (Col.pair (0 : Fin 2) 1).wall 0
      r c (s + t) ≤ r a s ⊔ r b t ∧ r b (s + t) ≤ r a s ⊔ r c t

/-- Additional conditions to also get a marker payload. -/
structure MarkApproach (K : C.Scalars Kalg)
    {M : MarkAlg} (m : ∀ i, (Y i).Mark M) : Prop where
  one {ι : Type} [Finite ι] (A : Herm ι R) :
    ∀ᶠ i in l, (m i).act 1 A A = ((Y i).obj A).id
  mul {ι : Type} [Finite ι] (a b : M.Lbl ι) {A B D : Herm ι R}
      (hb : A + b.wt.cast R = B) (ha : B + a.wt.cast R = D) :
    ∀ᶠ i in l, (m i).act (a * b) A D =
      (m i).act a B D ∘ₒ (m i).act b A B
  add {ι : Type} [Finite ι] {a b c : M.Lbl ι} (h : a.AddRel b c)
      {A B : Herm ι R} (ha : A + a.wt.cast R = B) :
    ∀ᶠ i in l, (m i).act c A B = (m i).act a A B + (m i).act b A B
  linear {ι : Type} [Finite ι] (r : Kalg) (A : Herm ι R) :
    ∀ᶠ i in l, (m i).act (M.scalar ι r) A A = K.map ((Y i).obj A) r
  commutes {ι : Type} [Finite ι] (a : M.Lbl ι) (p : WallPos ι R)
      {A B A' B' : Herm ι R} (ha : A + a.wt.cast R = A')
      (hb : B + a.wt.cast R = B') (hp : A + p.weight = B) :
    ∀ᶠ i in l, (m i).act a B B' ∘ₒ (Y i).wall p A B =
      (Y i).wall p A' B' ∘ₒ (m i).act a A A'
  cover {ι : Type} [Finite ι] {a b : M.Lbl ι} (h : a.Pencil b)
      (A : Herm ι R) (hA : (A - a.wt.cast R - b.wt.cast R).PD) :
    ∀ᶠ i in l, (m i).image a A ⊔ (m i).image b A = ⊤
  reindex_nat {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (a : M.Lbl ι) {A A' : Herm ι R} {B B' : Herm κ R}
      (h : A.reindex e = B) (h' : A'.reindex e = B') (ha : A + a.wt.cast R = A') :
    ∀ᶠ i in l, (Y i).reindex e h' ∘ₒ (m i).act a A A' =
      (m i).act (a.pad e.toEmbedding) B B' ∘ₒ (Y i).reindex e h
  join_nat {ι κ : Type} [Finite ι] [Finite κ]
      (a : M.Lbl ι) (b : M.Lbl κ)
      {A A' : Herm ι R} {B B' : Herm κ R} {S S' : Herm (ι ⊕ κ) R}
      (h : A.block B = S) (h' : A'.block B' = S')
      (ha : A + a.wt.cast R = A') (hb : B + b.wt.cast R = B') :
    ∀ᶠ i in l, (m i).act (a.pad .inl * b.pad .inr) S S' ∘ₒ (Y i).join h =
      (Y i).join h' ∘ₒ (m i).act a A A' ⊗ₕ (m i).act b B B'

end OAI.NumberTheory.BSD.TensorWall
