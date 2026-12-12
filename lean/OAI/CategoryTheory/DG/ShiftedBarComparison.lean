import OAI.CategoryTheory.DG.MarkedRestriction

/-!
Marked boundary data compare a region kernel with a bimodule by shifted isomorphisms at pairs of
labels.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DG.MarkedBimodule DG.GrassmannH

structure DG.ShiftedBarComparison.MarkedBoundary where
  LeftObj : Type
  leftCat : BigradedDG.Morita.IndexedCategory LeftObj
  RightObj : Type
  rightCat : BigradedDG.Morita.IndexedCategory RightObj
  modelCat : DG.DGCat
  Label : Type
  leftObj : Label → LeftObj
  modelObj : Label → modelCat.Obj
  dualOnObjs : LeftObj → RightObj
  duality : BigradedDG.Morita.QuasiFunctor leftCat rightCat.op dualOnObjs
  equiv : PureEquiv ⟨rightCat.toCategory, dualOnObjs ∘ leftObj⟩ ⟨modelCat, modelObj⟩

variable {S T : Type}

namespace DG.ShiftedBarComparison.MarkedBoundary

variable (A : MarkedBoundary)

abbrev dg := BigradedDG.Morita.IndexedCategory.ofCategory A.modelCat

abbrev rightObj (a : A.Label) : A.RightObj := A.dualOnObjs (A.leftObj a)

def pointedLeft (a : S → A.Label) : PointedDGCat S := ⟨A.leftCat.toCategory, A.leftObj ∘ a⟩

def pointedRight (a : S → A.Label) : PointedDGCat S := ⟨A.rightCat.toCategory, A.rightObj ∘ a⟩

def pointedModel (a : S → A.Label) : PointedDGCat S := ⟨A.modelCat, A.modelObj ∘ a⟩

def leftComparison (a : S → A.Label) : MarkedBimodule (A.pointedLeft a) (A.pointedModel a).op :=
  A.duality.markedBimodule (A.leftObj ∘ a) ◆ₛ (A.equiv.reindex a).inv.opBimodule

def rightComparison (a : S → A.Label) : MarkedBimodule (A.pointedRight a) (A.pointedModel a) :=
  (A.equiv.reindex a).hom

end DG.ShiftedBarComparison.MarkedBoundary

structure DG.ShiftedBarComparison.PairRegion (A B : MarkedBoundary) where
  PairObj : Type
  cat : BigradedDG.Morita.IndexedCategory PairObj
  joint : A.LeftObj × B.RightObj → PairObj
  jointFunctor : BigradedDG.Morita.QuasiFunctor (A.leftCat ⊠ B.rightCat) cat joint

variable {A B : DG.ShiftedBarComparison.MarkedBoundary}

/-- Marked pair region object. -/
abbrev DG.ShiftedBarComparison.PairRegion.meet (D : DG.ShiftedBarComparison.PairRegion A B) (a : A.Label) (b : B.Label) :=
  D.joint (A.leftObj a, B.rightObj b)

structure DG.ShiftedBarComparison.FiberComparison (D : DG.ShiftedBarComparison.PairRegion A B) (n : ℤ)
    (P : BigradedDG.Morita.Bimodule B.dg A.dg) (M : BigradedDG.Morita.LeftModule D.cat) where
  fiberMap (a : A.Label) (b : B.Label) :
    DG.ShiftedHomologyMap (P.c (B.modelObj b) (A.modelObj a)) (M.c (D.meet a b) ()) n
  bij (a b) : Function.Bijective (fiberMap a b)
  comparison {S : Type} (a : S → A.Label) (b : S → B.Label)
      (v : ∀ s, P.grassmannH (B.modelObj (b s)) (A.modelObj (a s))) :
    DG.ShiftedBarComparison n (A.leftComparison a) (B.rightComparison b)
      (ofBimodule (B.modelObj ∘ b) (A.modelObj ∘ a) P v)
      (pairBimodule D.jointFunctor M (A.leftObj ∘ a) (B.rightObj ∘ b)
        (fun s => (fiberMap (a s) (b s)).grassmann (v s)))

namespace DG.ShiftedBarComparison.FiberComparison

variable {D : PairRegion A B} {n : ℤ} {P P' : BigradedDG.Morita.Bimodule B.dg A.dg}
  {M : BigradedDG.Morita.LeftModule D.cat}

def grassmann (t : FiberComparison D n P M)
    (a : A.Label) (b : B.Label)
    (x : P.grassmannH (B.modelObj b) (A.modelObj a)) :
    M.grassmannH (D.meet a b) () :=
  (t.fiberMap a b).grassmann x

/-- Switch to an isomorphic bare kernel. -/
def precomp (t : FiberComparison D n P M) (e : Ho.of P' ≅ Ho.of P) :
    FiberComparison D n P' M where
  fiberMap a b := (t.fiberMap a b).pre (DerivedHom.fiberH e.hom)
  bij a b := (t.bij a b).comp (DerivedHom.fiberH_bijective ..)
  comparison a b v := by
    simp only [ShiftedHomologyMap.grassmann_pre]
    let y := fun s => DerivedHom.mapGrassmannH e.hom (v s)
    exact (t.comparison a b y).congr (.refl _) (.refl _)
      (ofBimodule_iso _ _ e v y (fun _ => rfl)).symm (.refl _)

lemma precomp_grassmann (t : FiberComparison D n P M) (e : Ho.of P' ≅ Ho.of P)
    (a b) (x) :
    (t.precomp e).grassmann a b x = t.grassmann a b (DerivedHom.mapGrassmannH e.hom x) :=
  (t.fiberMap a b).grassmann_pre ..

end DG.ShiftedBarComparison.FiberComparison

/-! ## Unit -/

variable {n : ℤ}

abbrev DG.ShiftedBarComparison.CapCompare (D : DG.ShiftedBarComparison.PairRegion A A) (n : ℤ)
    (M : BigradedDG.Morita.LeftModule D.cat) :=
  BigradedDG.Morita.DerivedEquivalence (A.duality.bimodule.shiftQ (-n))
    (D.jointFunctor.pullbackBimodule M)

def DG.ShiftedBarComparison.MarkedBoundary.mapClass (A : MarkedBoundary) (a b : A.Label)
    (x : A.rightCat.grassmannHom (A.rightObj a) (A.rightObj b)) :
    A.dg.diagonal.grassmannH (A.modelObj b) (A.modelObj a) :=
  map (A.equiv.mapHomology (s := a) (t := b)) x

def DG.ShiftedBarComparison.MarkedBoundary.shiftColumn (A : MarkedBoundary) (n : ℤ) (i : A.LeftObj)
    (j : A.RightObj) (x : A.rightCat.grassmannHom (A.dualOnObjs i) j) :
    (A.duality.bimodule.shiftQ n).grassmannH i j :=
  ShiftComparison.shiftMark n A.duality.bimodule (map (A.duality.column i j) (opHom x))

def DG.ShiftedBarComparison.mapCap {D : DG.ShiftedBarComparison.PairRegion A A} {M : BigradedDG.Morita.LeftModule D.cat}
    (e : DG.ShiftedBarComparison.CapCompare D n M) (i : A.LeftObj) (j : A.RightObj)
    (x : A.rightCat.grassmannHom (A.dualOnObjs i) j) :
    M.grassmannH (D.joint (i, j)) () :=
  D.jointFunctor.evalGrassmannPullback M (e.grassmannMap (A.shiftColumn (-n) i j x))

private lemma DG.ShiftedBarComparison.choose_de {I J : Type}
    {A : BigradedDG.Morita.IndexedCategory I} {B : BigradedDG.Morita.IndexedCategory J}
    {P Q : BigradedDG.Morita.Bimodule A B}
    (a : S → I) (b : S → J)
    (x : ∀ s, P.grassmannH (a s) (b s)) (y : ∀ s, Q.grassmannH (a s) (b s))
    (h : ofBimodule a b P x ≈ₛ ofBimodule a b Q y) :
    ∃ e : BigradedDG.Morita.DerivedEquivalence P Q, ∀ s, e.grassmannMap (x s) = y s :=
  ⟨h.derivedEquiv, h.derivedEquiv_mark⟩

namespace DG.ShiftedBarComparison.FiberComparison

variable {D : PairRegion A A} {M : BigradedDG.Morita.LeftModule D.cat}
    (t : FiberComparison D n A.dg.diagonal M)

private theorem cap_comparison
    (a b : S → A.Label) (x : ∀ s, A.rightCat.grassmannHom (A.rightObj (a s)) (A.rightObj (b s))) :
    ofBimodule (A.leftObj ∘ a) (A.rightObj ∘ b) (A.duality.bimodule.shiftQ (-n))
        (fun s => A.shiftColumn (-n) _ _ (x s)) ≈ₛ
      pairBimodule D.jointFunctor M (A.leftObj ∘ a) (A.rightObj ∘ b)
        (fun s => t.grassmann (a s) (b s) (A.mapClass (a s) (b s) (x s))) := by
  let y (s : S) := A.mapClass (a s) (b s) (x s)
  have h :=
    recover_cap (W := A.pointedLeft a) a b A.equiv (A.duality.markedBimodule (A.leftObj ∘ a)) x y
    (fun s => A.equiv.realizesMap (s := a s) (t := b s) (x s))
    (pairBimodule D.jointFunctor M (A.leftObj ∘ a) (A.rightObj ∘ b)
      (fun s => t.grassmann (a s) (b s) (y s)))
    (t.comparison a b y)
  have g := (op_columns A.duality (A.leftObj ∘ a) (A.rightObj ∘ b) x).shiftQ (-n)
  rw [ofBimodule_shiftQ] at g
  exact g.symm.trans h

theorem cap_exists :
    ∃ e : CapCompare D n M, ∀ (a b : A.Label)
      (x : A.rightCat.grassmannHom (A.rightObj a) (A.rightObj b)),
      mapCap e (A.leftObj a) (A.rightObj b) x =
        t.grassmann a b (A.mapClass a b x) := by
  let U := Σ (a b : A.Label), A.rightCat.grassmannHom (A.rightObj a) (A.rightObj b)
  let a (s : U) := s.1
  let b (s : U) := s.2.1
  let y (s : U) := t.grassmann (a s) (b s) (A.mapClass (a s) (b s) s.2.2)
  obtain ⟨e, g⟩ := choose_de (A.leftObj ∘ a) (A.rightObj ∘ b)
    (fun s => A.shiftColumn (-n) (A.leftObj (a s)) (A.rightObj (b s)) s.2.2)
    (fun s => D.jointFunctor.intoGrassmannPullback M (y s))
    (t.cap_comparison a b (fun s => s.2.2))
  refine ⟨e, fun i j x => ?_⟩
  let s : U := ⟨i, j, x⟩
  change D.jointFunctor.evalGrassmannPullback M
    (e.grassmannMap (A.shiftColumn (-n) (A.leftObj (a s)) (A.rightObj (b s)) s.2.2)) = y s
  rw [g s, BigradedDG.Morita.QuasiFunctor.evalGrassmannPullback_intoGrassmannPullback]

end DG.ShiftedBarComparison.FiberComparison

section
variable {U V X Y : Type} {A : BigradedDG.Morita.IndexedCategory U}
  {B : BigradedDG.Morita.IndexedCategory V} {C : BigradedDG.Morita.IndexedCategory X}
  {D : BigradedDG.Morita.IndexedCategory Y}
    {f : V → X} {F : BigradedDG.Morita.QuasiFunctor B C f}
    {P : BigradedDG.Morita.Bimodule A C} {Q : BigradedDG.Morita.Bimodule B D}
      {H : BigradedDG.Morita.Bimodule A D}
    {r : BigradedDG.Morita.RightAdjoint F}

def BigradedDG.Morita.ShiftedPairing.pairSp
    (b : BigradedDG.Morita.ShiftedPairing n P r Q H) {i k j}
    (x : P.grassmannH i (f k)) (y : Q.grassmannH k j) :
    H.grassmannH i j :=
  b.equivalence.grassmannMap (ShiftComparison.shiftMark n (P ⊚ r.bimodule ⊚ Q)
      (x ⋈ₕ pure (r.generator k) ⋈ₕ y))

private lemma DG.ShiftedBarComparison.equiv_shift_monomial {Q' : BigradedDG.Morita.Bimodule A C}
    (e : BigradedDG.Morita.DerivedEquivalence (P.shiftQ n) Q') {i j s} {x : P.grassmannH i j}
    {u : P.cohomology i j}
    (h : IsMonomial s x u) :
    IsMonomial s (e.grassmannMap (ShiftComparison.shiftMark n P x))
      (e.cohomMap (P.shiftQClass n u)) :=
  (h.shift n).map e.cohomMap

open scoped symmDiff in
lemma DG.GrassmannH.IsMonomial.sendGrassmann
    (b : BigradedDG.Morita.ShiftedPairing n P r Q H) {i k j}
    {x : P.grassmannH i (f k)} {y : Q.grassmannH k j}
    {s t : DG.Grassmann.Support} {u : P.cohomology i (f k)} {v : Q.cohomology k j}
    (hx : IsMonomial s x u) (hy : IsMonomial t y v)
    (e : DG.Grassmann.wedgeSign s t = 1) :
    IsMonomial (s ∆ t) (b.pairSp x y) (b.pair u v) := by
  have h₁ : IsMonomial t (pure (r.generator k) ⋈ₕ y) (r.generator k ⋈ v) :=
    (monomial_pure (r.generator_gr k)).post₂ hy (BigradedDG.Morita.Bimodule.insertPair ..)
  have h₂ : IsMonomial (s ∆ t) (x ⋈ₕ pure (r.generator k) ⋈ₕ y) (u ⋈ r.generator k ⋈ v) :=
    hx.post h₁ e (BigradedDG.Morita.Bimodule.insertPair ..)
  exact DG.ShiftedBarComparison.equiv_shift_monomial b.equivalence h₂

private theorem DG.ShiftedBarComparison.comp_equiv_on_marks
    (i : S → U) (k : S → V) (j : S → Y)
    (x : ∀ s, P.grassmannH (i s) (f (k s)))
    (y : ∀ s, Q.grassmannH (k s) (j s))
    (z : ∀ s, H.grassmannH (i s) (j s))
    (h :
      (ofBimodule i (f ∘ k) P x ◆ₛ r.basedMap k ◆ₛ ofBimodule k j Q y).shiftQ n
        ≈ₛ ofBimodule i j H z) :
    ∃ b : BigradedDG.Morita.ShiftedPairing n P r Q H, ∀ s, b.pairSp (x s) (y s) = z s := by
  have er :
      r.basedMap k = ofBimodule (f ∘ k) k r.bimodule (fun s => pure (r.generator (k s))) := rfl
  rw [er, ofBimodule_comp (f ∘ k) k j, ofBimodule_comp, ofBimodule_shiftQ] at h
  obtain ⟨e, he⟩ := choose_de _ _ _ _ h
  exact ⟨⟨e⟩, he⟩

end

variable {C : DG.ShiftedBarComparison.MarkedBoundary}

/-- Comparison per seam. -/
abbrev DG.ShiftedBarComparison.SeamCompare (D : DG.ShiftedBarComparison.PairRegion A B) (E : DG.ShiftedBarComparison.PairRegion B C)
    (V : DG.ShiftedBarComparison.PairRegion A C) (n : ℤ)
    (r : BigradedDG.Morita.RightAdjoint B.duality) (M : BigradedDG.Morita.LeftModule D.cat)
      (N : BigradedDG.Morita.LeftModule E.cat) (T : BigradedDG.Morita.LeftModule V.cat) :=
  BigradedDG.Morita.ShiftedPairing n (D.jointFunctor.pullbackBimodule M) r
    (E.jointFunctor.pullbackBimodule N) (V.jointFunctor.pullbackBimodule T)

variable {D : DG.ShiftedBarComparison.PairRegion A B} {E : DG.ShiftedBarComparison.PairRegion B C} {V : DG.ShiftedBarComparison.PairRegion A C}
  {M : BigradedDG.Morita.LeftModule D.cat} {N : BigradedDG.Morita.LeftModule E.cat}
    {T : BigradedDG.Morita.LeftModule V.cat}
  {r : BigradedDG.Morita.RightAdjoint B.duality}

def DG.ShiftedBarComparison.mapSeam
    (b : DG.ShiftedBarComparison.SeamCompare D E V n r M N T)
    (i : A.LeftObj) (k : B.LeftObj) (j : C.RightObj)
    (x : M.grassmannH (D.joint (i, B.dualOnObjs k)) ())
    (y : N.grassmannH (E.joint (k, j)) ()) :
    T.grassmannH (V.joint (i, j)) () :=
  V.jointFunctor.evalGrassmannPullback T (b.pairSp (D.jointFunctor.intoGrassmannPullback M x)
      (E.jointFunctor.intoGrassmannPullback N y))

namespace DG.ShiftedBarComparison.FiberComparison

variable {P : BigradedDG.Morita.Bimodule B.dg A.dg} {Q : BigradedDG.Morita.Bimodule C.dg B.dg}
    (left : FiberComparison D n P M)
    (right : FiberComparison E n Q N)
    (whole : FiberComparison V n (Q ⊚ P) T)
    (r : BigradedDG.Morita.RightAdjoint B.duality)
    (ff : B.duality.FullyFaithful)
    (gen : B.rightCat.op.bundled.Generates B.dualOnObjs)

include ff gen

private theorem seamEquiv_family
    (a : S → A.Label) (b : S → B.Label) (c : S → C.Label)
    (x : ∀ s, P.grassmannH (B.modelObj (b s)) (A.modelObj (a s)))
    (y : ∀ s, Q.grassmannH (C.modelObj (c s)) (B.modelObj (b s))) :
    ∃ e : SeamCompare D E V n r M N T, ∀ s,
      mapSeam e (A.leftObj (a s)) (B.leftObj (b s)) (C.rightObj (c s))
        (left.grassmann (a s) (b s) (x s))
        (right.grassmann (b s) (c s) (y s)) =
      whole.grassmann (a s) (c s) (y s ⋈ₕ x s) := by
  have hw := whole.comparison a c (fun s => y s ⋈ₕ x s)
  rw [← ofBimodule_comp (C.modelObj ∘ c) (B.modelObj ∘ b) (A.modelObj ∘ a) Q P y x] at hw

  have cup :=
    cancel_op_equiv (B.equiv.reindex b) (B.duality.markedBimodule (B.leftObj ∘ b))
      (r.basedMap (B.leftObj ∘ b))
    (r.basedMap_last (B.leftObj ∘ b) ff gen)
  have hraw := recover_comp (left.comparison a b x) (right.comparison b c y) hw
    (r.basedMap (B.leftObj ∘ b)) cup
  obtain ⟨e, he⟩ := comp_equiv_on_marks (r := r)
    (A.leftObj ∘ a) (B.leftObj ∘ b) (C.rightObj ∘ c)
    (fun s => D.jointFunctor.intoGrassmannPullback M (left.grassmann (a s) (b s) (x s)))
    (fun s => E.jointFunctor.intoGrassmannPullback N (right.grassmann (b s) (c s) (y s)))
    (fun s => V.jointFunctor.intoGrassmannPullback T (whole.grassmann (a s) (c s) (y s ⋈ₕ x s)))
    hraw
  refine ⟨e, fun s => ?_⟩
  rw [mapSeam, he, BigradedDG.Morita.QuasiFunctor.evalGrassmannPullback_intoGrassmannPullback]

theorem seamEquiv_exists :
    ∃ e : SeamCompare D E V n r M N T,
      ∀ (a : A.Label) (b : B.Label) (c : C.Label)
        (x : P.grassmannH (B.modelObj b) (A.modelObj a))
        (y : Q.grassmannH (C.modelObj c) (B.modelObj b)),
        mapSeam e (A.leftObj a) (B.leftObj b) (C.rightObj c)
          (left.grassmann a b x) (right.grassmann b c y) =
        whole.grassmann a c (y ⋈ₕ x) := by
  let U := Σ (a : A.Label) (b : B.Label) (c : C.Label),
    P.grassmannH (B.modelObj b) (A.modelObj a) × Q.grassmannH (C.modelObj c) (B.modelObj b)
  obtain ⟨e, he⟩ := seamEquiv_family left right whole r ff gen
    (fun s : U => s.1) (fun s => s.2.1) (fun s => s.2.2.1)
    (fun s => s.2.2.2.1) (fun s => s.2.2.2.2)
  exact ⟨e, fun a b c x y => he ⟨a, b, c, x, y⟩⟩

end DG.ShiftedBarComparison.FiberComparison

end

end OAI.CategoryTheory
