import OAI.Geometry.Skein.WeightedTangle.Realization.Naturality

/-!
A partial evaluation on finite input families extends to all input labels, with compatibility under
reindexing and transport.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.ExtendEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
  OAI.CategoryTheory.DG.CoherentSections
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

universe w
variable {S : SectionSystem.{w} SiteContexts} {X : Labels} {E : TermEvaluation S X}
variable {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {a : Site N}
    {t : ∀ i, Site (L i)} {v : ∀ i, Site (R i)}

def Dense (E : TermEvaluation S X) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s),
    ∃ y : ClosedTerm X True s, y.HasFiniteFibers True ∧ Nonempty (E.interpretation.iso y x)

structure FiniteReplacement (E : TermEvaluation S X) where
  erase {M : Manifold.Collars.CollaredPiece 2} {s : Site M} : ClosedTerm X True s → ClosedTerm X True s
  delta {M : Manifold.Collars.CollaredPiece 2} {s : Site M} : ClosedTerm X True s → BundledGrassmannHom (categoryAt S s)
  hasFiniteFibers {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) : (erase x).HasFiniteFibers True
  isoFromTo {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) :
    IsoFromTo (delta x) (E.eval (erase x)) (E.eval x)
  clean {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) :
    erase x = x ∧ delta x = .one (E.eval x)

lemma has_finiteReplacement (h : Dense E) : Nonempty (FiniteReplacement E) := by
  have key {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) :
      ∃ y : ClosedTerm X True s, ∃ b, y.HasFiniteFibers True ∧ IsoFromTo b (E.eval y) (E.eval x) ∧
        (x.HasFiniteFibers True → y = x ∧ b = .one (E.eval x)) := by
    by_cases f : x.HasFiniteFibers True
    · exact ⟨x, _, f, .one _, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨y, r, ⟨i⟩⟩ := h x
    exact ⟨y, _, r, .of_iso i, fun e => (f e).elim⟩
  choose a b p using @key
  exact ⟨⟨a, b, fun x => (p x).1, fun x => (p x).2.1, fun {_ _ x} => (p x).2.2⟩⟩

abbrev InputMaps (S : SectionSystem.{w} SiteContexts) (t : ∀ i, Site (L i)) :=
  ∀ i, BundledGrassmannHom (categoryAt S (t i))

structure FiniteOff (E : TermEvaluation S X) (I : Finset (Fin n))
    (x : InputTerms X t) (e : S.LiftedObject (inputContext t)) (u : InputMaps S t) : Prop where
  hasFiniteFibers (i) : i ∉ I → (x i).HasFiniteFibers True
  leg (i) : IsoFromTo (u i) (slotVal S e i) (E.eval (x i))

abbrev EvaluationRule (S : SectionSystem.{w} SiteContexts) (X : Labels) (t : ∀ i, Site (L i))
    (s : Site M) :=
  InputTerms X t → S.LiftedObject (inputContext t) → InputMaps S t → BundledGrassmannHom
    (categoryAt S s)

structure PartialCompatibility (Q : OperationEvaluation E True) (W : FunctorialAction E.interpretation)
    (A : StationaryOp t s)
    (I : Finset (Fin n)) (f : EvaluationRule S X t s) : Prop where
  finiteTransport {x e u} (h : E.Up True x e u) : f x e u = Q.opIso A x e u
  unused {x y e u v} (h : FiniteOff E I x e u) (k : FiniteOff E I y e v)
    (r : ∀ i : A.dom, x i = y i) (w : ∀ i : A.dom, u i = v i) :
    f x e u = f y e v
  isoFromTo {x e u} (h : FiniteOff E I x e u) :
    IsoFromTo (f x e u) (S.objectVal (S.push e A.arrow)) (E.eval (A.join x))
  stable {x} (b : S.LiftedArrow (inputContext t)) {u v}
    (h : FiniteOff E I x (S.src b) u) (k : FiniteOff E I x (S.dst b) v)
    (g : ∀ j, CommutesAtSource (slotHom S b j) (u j) (v j)) :
    CommutesAtSource (S.arrowVal (S.send b A.arrow)) (f x (S.src b) u) (f x (S.dst b) v)
  move (i : A.dom) {x y} (r : EqualExcept i x y) (b : S.LiftedArrow (inputContext t)) {u v}
    (h : FiniteOff E I x (S.src b) u) (k : FiniteOff E I y (S.dst b) v)
    (g : ∀ j, j ≠ i.val → CommutesAtSource (slotHom S b j) (u j) (v j))
    {m} (p : CommSquare (slotHom S b i) m (u i) (v i)) :
    CommSquare (S.arrowVal (S.send b A.arrow)) (transportHom W A i x y m)
      (f x (S.src b) u) (f y (S.dst b) v)

lemma up_empty {x : InputTerms X t} {e u} (h : FiniteOff E ∅ x e u) : E.Up True x e u :=
  ⟨fun i => h.hasFiniteFibers i (by simp), h.leg⟩

variable {Q : OperationEvaluation E True} {W : FunctorialAction E.interpretation}
  {A : StationaryOp t s}
    {I : Finset (Fin n)} {f : EvaluationRule S X t s}

lemma partialCompatibility_empty (valid : Q.Valid W.toContextAction) : PartialCompatibility Q W A ∅ (Q.opIso A) where
  finiteTransport _ := rfl
  unused h k r w := Q.unused A (up_empty h) (up_empty k)
    (fun i e => r ⟨i, e⟩) (fun i e => w ⟨i, e⟩)
  isoFromTo h := Q.isoFromTo A (up_empty h)
  stable b _ _ h k g := Q.stable A b (up_empty h) (up_empty k) g
  move i _ _ r b _ _ h k g m p := by
    have hm : At E m _ _ :=
      ⟨p.bottomLeft.symm.trans (h.leg i).dst, p.bottomRight.symm.trans (k.leg i).dst⟩
    rw [transportHom, mapBundled_eq W _ hm]
    exact valid A i r b (up_empty h) (up_empty k) g _
      (by rw [BundledGrassmannHom.put_asHom]; exact p)

namespace FiniteReplacement

variable (P : FiniteReplacement E) (j : Fin n)

def cut (x : InputTerms X t) : InputTerms X t :=
  Function.update x j (P.erase (x j))

def reset (x : InputTerms X t) (u : InputMaps S t) : InputMaps S t :=
  Function.update u j ((u j).compTotal (inverseOrSelf (P.delta (x j))))

variable {x y : InputTerms X t} {u v : InputMaps S t}

lemma equalExcept (x : InputTerms X t) : EqualExcept j (P.cut j x) x :=
  fun _ h => Function.update_of_ne h _ _

lemma reset_of_ne {i} (ne : i ≠ j) (x : InputTerms X t) (u) : P.reset j x u i = u i :=
  Function.update_of_ne ne _ _

lemma cut_here (x : InputTerms X t) : P.cut j x j = P.erase (x j) :=
  Function.update_self ..

lemma reset_here (x : InputTerms X t) (u) :
    P.reset j x u j = (u j).compTotal (inverseOrSelf (P.delta (x j))) :=
  Function.update_self ..

lemma change {e} (h : FiniteOff E (insert j I) x e u) :
    FiniteOff E I (P.cut j x) e (P.reset j x u) where
  hasFiniteFibers i m := by
    by_cases n : i = j
    · subst i; rw [cut_here]; exact P.hasFiniteFibers _
    rw [P.equalExcept j x i n]
    exact h.hasFiniteFibers i (by simp [n, m])
  leg i := by
    by_cases n : i = j
    · subst i; rw [cut_here, reset_here]
      exact (h.leg j).link (P.isoFromTo _).symm
    rw [P.equalExcept j x i n, P.reset_of_ne j n]
    exact h.leg i

lemma cut_congr (i) (h : x i = y i) : P.cut j x i = P.cut j y i := by
  by_cases n : i = j
  · subst i; rw [cut_here, cut_here, h]
  rw [P.equalExcept j x i n, P.equalExcept j y i n, h]

lemma reset_congr (i) (h : x i = y i) (k : u i = v i) : P.reset j x u i = P.reset j y v i := by
  by_cases n : i = j
  · subst i; rw [reset_here, reset_here, h, k]
  rw [P.reset_of_ne j n, P.reset_of_ne j n, k]

lemma isoFromTo_cut (x : InputTerms X t) :
    IsoFromTo (P.delta (x j)) (E.eval (P.cut j x j)) (E.eval (x j)) := by
  rw [cut_here]; exact P.isoFromTo _

lemma link_reset (d : (u j).dst = E.eval (x j)) :
    (P.reset j x u j).compTotal (P.delta (x j)) = u j := by
  have h := P.isoFromTo (x j)
  rw [reset_here, BundledGrassmannHom.assoc (d.trans h.symm.src.symm) (h.symm.meet h),
      h.invertible.partner.right_inv, h.symm.src, ← d, BundledGrassmannHom.compTotal_one]

lemma reset_placementMap (i) (z) (h : x i = y i) (d : (u i).dst = E.eval (x i))
    (g : CommutesAtSource z (u i) (v i)) :
    CommutesAtSource z (P.reset j x u i) (P.reset j y v i) := by
  by_cases n : i = j
  · subst i; rw [reset_here, reset_here, ← h]
    exact g.extend (d.trans (P.isoFromTo _).symm.src.symm)
  rw [P.reset_of_ne j n, P.reset_of_ne j n]
  exact g

lemma cut_finiteTransport {e} (h : E.Up True x e u) :
    P.cut j x = x ∧ P.reset j x u = u := by
  obtain ⟨hy, hy'⟩ := P.clean (h.hasFiniteFibers j)
  constructor
  · rw [cut, hy, update_eq_self]
  rw [reset, hy', inverseOrSelf_one, ← (h.leg j).dst, BundledGrassmannHom.compTotal_one,
      update_eq_self]

lemma skip (hh : PartialCompatibility Q W A I f) (hj : j ∉ A.dom) :
    PartialCompatibility Q W A (insert j I) (fun x e u => f (P.cut j x) e (P.reset j x u)) where
  finiteTransport h := by rw [(P.cut_finiteTransport j h).1,(P.cut_finiteTransport j h).2,hh.finiteTransport h]
  unused h k r w := hh.unused (P.change j h) (P.change j k)
    (fun i => P.cut_congr j i.val (r i))
    (fun i => P.reset_congr j i.val (r i) (w i))
  isoFromTo := by
    intro x e u h
    have r := hh.isoFromTo (P.change j h)
    rw [join_congr A (fun i => P.equalExcept j x i (fun e => hj (e ▸ i.prop)))] at r
    exact r
  stable b _ _ h k g :=
    hh.stable b (P.change j h) (P.change j k)
      (fun i => P.reset_placementMap j i _ rfl (h.leg i).dst (g i))
  move i x y r b _ _ h k g m p := by
    have ne (i : A.dom) : i.val ≠ j := fun e => hj (e ▸ i.prop)
    rw [← transportHom_congr W A i (fun l => P.equalExcept j x l (ne l))
        (P.equalExcept j y i (ne i))]
    exact hh.move i (fun l e => P.cut_congr j l (r l e)) b
      (P.change j h) (P.change j k)
      (fun l e => P.reset_placementMap j l _ (r l e) (h.leg l).dst (g l e))
      (by rw [P.reset_of_ne j (ne i), P.reset_of_ne j (ne i)]; exact p)

lemma reset_naturality {z m} (dx : (u j).dst = E.eval (x j)) (dy : (v j).dst = E.eval (y j))
    (p : CommSquare z m (u j) (v j)) :
    ∃ m', CommSquare z m' (P.reset j x u j) (P.reset j y v j) ∧
      CommSquare m' m (P.delta (x j)) (P.delta (y j)) := by
  have xx := P.isoFromTo (x j)
  have yy := P.isoFromTo (y j)
  obtain ⟨m', g⟩ := CommSquare.fill_top yy.invertible
    (xx.dst.trans (dx.symm.trans p.bottomLeft)) (yy.dst.trans (dy.symm.trans p.bottomRight))
  exact ⟨m', by rw [reset_here, reset_here]; exact p.stack (g.reverseVertical xx.invertible yy.invertible), g⟩

abbrev extendAction (W : FunctorialAction E.interpretation) (A : StationaryOp t s) (j : A.dom)
    (f : EvaluationRule S X t s) :
    EvaluationRule S X t s :=
  fun x e u => (f (P.cut j x) e (P.reset j x u)).compTotal
    (transportHom W A j (P.cut j x) x (P.delta (x j)))

lemma climb (j : A.dom) (hh : PartialCompatibility Q W A I f) :
    PartialCompatibility Q W A (insert j.val I) (P.extendAction W A j f) where
  finiteTransport h := by
    rw [extendAction, (P.cut_finiteTransport _ h).1, (P.cut_finiteTransport _ h).2,
        (P.clean (h.hasFiniteFibers j)).2, transportHom_one, hh.finiteTransport h,
      ← (Q.isoFromTo A h).dst, BundledGrassmannHom.compTotal_one]
  isoFromTo := fun {x _ _} h => (hh.isoFromTo (P.change j.val h)).link
    (transportHom_isoFromTo W A j (P.equalExcept j.val _) (P.isoFromTo_cut j.val x))

  unused h k r w := by
    have z := hh.unused (P.change j.val h) (P.change j.val k)
      (fun i => P.cut_congr j.val i.val (r i))
      (fun i => P.reset_congr j.val i.val (r i) (w i))
    rw [extendAction, extendAction, z, transportHom_congr W A j (fun i => P.cut_congr j.val i.val
          (r i)) (r j), r j]
  stable := by
    intro x b u v h k g
    exact (hh.stable b (P.change j.val h) (P.change j.val k)
      (fun i => P.reset_placementMap j.val i _ rfl (h.leg i).dst (g i))).extend
      ((hh.isoFromTo (P.change j.val h)).meet
        (transportHom_isoFromTo W A j (P.equalExcept j.val x) (P.isoFromTo_cut j.val x)))
  move i x y r b u v h k g m p := by
    have across : EqualExcept i.val (P.cut j.val x) (P.cut j.val y) :=
      fun l e => P.cut_congr j.val l (r l e)
    have square (z : BundledGrassmannHom (categoryAt S (t i))) :=
      hh.move i across b (P.change j.val h) (P.change j.val k)
      (fun l e => P.reset_placementMap j.val l _ (r l e) (h.leg l).dst (g l e)) (m := z)
    by_cases eq : i = j
    · subst i
      obtain ⟨z, left, right⟩ := P.reset_naturality j.val (x := x) (y := y) (u := u) (v := v)
        (h.leg j).dst (k.leg j).dst p
      exact (square _ left).stack
        (transportHom_parallel W A j across r (P.equalExcept j.val x) (P.equalExcept j.val y) right
          (at_of (P.isoFromTo_cut j.val x)) (at_of (P.isoFromTo_cut j.val y)))

    · have ne : i.val ≠ j.val := Subtype.val_injective.ne eq
      have left := square m (by rw [P.reset_of_ne _ ne, P.reset_of_ne _ ne]; exact p)
      have atM : At E m (x i) (y i) :=
        ⟨p.bottomLeft.symm.trans (h.leg i).dst, p.bottomRight.symm.trans (k.leg i).dst⟩
      rw [extendAction, extendAction, ← r j ne.symm]
      exact left.stack (transportHom_naturality W A i j ne across r (P.equalExcept j.val x)
          (P.equalExcept j.val y)
        (atM.adjust (P.equalExcept j.val x i ne).symm (P.equalExcept j.val y i ne).symm)
        (at_of (P.isoFromTo_cut j.val x)) (P.isoFromTo_cut j.val x).mono)

end FiniteReplacement

lemma exists_partialCompatibility (dense : Dense E) (valid : Q.Valid W.toContextAction) (A : StationaryOp t s)
    (I) :
    ∃ f, PartialCompatibility Q W A I f := by
  obtain ⟨P⟩ := has_finiteReplacement dense
  induction I using Finset.induction with
  | empty => exact ⟨_,partialCompatibility_empty valid⟩
  | @insert j I _ ih =>
    obtain ⟨f, hh⟩ := ih
    by_cases h : j ∈ A.dom
    · exact ⟨_, P.climb ⟨j, h⟩ hh⟩
    exact ⟨_, P.skip j hh h⟩

lemma finiteOff_univ {x : InputTerms X t} {e u} (h : E.Up False x e u) :
    FiniteOff E Finset.univ x e u :=
  ⟨fun _ hi => (hi (Finset.mem_univ _)).elim, h.leg⟩

lemma FiniteOff.up {x : InputTerms X t} {e u} (h : FiniteOff E I x e u) : E.Up False x e u :=
  ⟨fun i => (x i).hasFiniteFibers_false, h.leg⟩

structure Compatibility (Q : OperationEvaluation E True) (W : FunctorialAction E.interpretation)
    (A : StationaryOp t s)
    (f : EvaluationRule S X t s) : Prop where
  finiteTransport {x e u} (h : E.Up True x e u) : f x e u = Q.opIso A x e u
  unused {x y e u v} (h : E.Up False x e u) (k : E.Up False y e v)
    (r : ∀ i : A.dom, x i = y i) (w : ∀ i : A.dom, u i = v i) :
    f x e u = f y e v

  change (i : A.dom) {x y e u v} (h : E.Up False x e u) (k : E.Up False y e v)
    (r : EqualExcept i x y) (w : ∀ l, l ≠ i.val → u l = v l)
    {z} (pz : At E z (x i) (y i)) (mz : (u i).compTotal z = v i) :
    (f x e u).compTotal (transportHom W A i x y z) = f y e v

lemma PartialCompatibility.compatibility (hh : PartialCompatibility Q W A Finset.univ f) : Compatibility Q W A f where
  finiteTransport := hh.finiteTransport
  unused h k := hh.unused (finiteOff_univ h) (finiteOff_univ k)
  change i x y e u v h k r w z p m := by
    obtain ⟨b, hb, kb, q⟩ := S.refl_exists e
    have qb (l) : slotHom S b l = .one (slotVal S e l) := q (slotAt t l)
    have g : CommSquare (slotHom S b i) z (u i) (v i) := by
      rw [qb]
      exact ⟨(h.leg i).src, (h.leg i).dst.trans p.src.symm,
        (k.leg i).src, (k.leg i).dst.trans p.dst.symm,
        by rw [m,← (k.leg i).src,BundledGrassmannHom.one_compTotal]⟩
    have fixed (l) (ne : l ≠ i.val) : CommutesAtSource (slotHom S b l) (u l) (v l) := by
      rw [w l ne, qb, ← (k.leg l).src]
      exact CommutesAtSource.one _
    have gg := hh.move i r b (by rw [hb]; exact finiteOff_univ h) (by rw [kb]; exact finiteOff_univ k)
      fixed g
    rw [hb, kb, q, ← (hh.isoFromTo (finiteOff_univ k)).src] at gg
    exact gg.w.trans (BundledGrassmannHom.one_compTotal _)

lemma Compatibility.unique (dense : Dense E) {g} (r : Compatibility Q W A f)
    (k : Compatibility Q W A g)
    {x e u} (h : E.Up False x e u) : f x e u = g x e u := by
  obtain ⟨P⟩ := has_finiteReplacement dense
  suffices ∀ (I : Finset (Fin n)) {x u}, FiniteOff E I x e u → f x e u = g x e u from
    this _ (finiteOff_univ h)
  intro I
  induction I using Finset.induction with
  | empty =>
    intro x u m
    rw [r.finiteTransport (up_empty m), k.finiteTransport (up_empty m)]
  | @insert j I _ ih =>
    intro x u m
    have v := P.change j m
    have w l (ne : l ≠ j) := P.reset_of_ne j ne x u
    by_cases p : j ∈ A.dom
    · have z := P.link_reset j (x := x) (u := u) (m.leg j).dst
      rw [← r.change ⟨j, p⟩ v.up m.up (P.equalExcept j x) w (at_of (P.isoFromTo_cut j x)) z,
        ← k.change ⟨j, p⟩ v.up m.up (P.equalExcept j x) w (at_of (P.isoFromTo_cut j x)) z,
        ih v]
    · have ne (i : A.dom) : i.val ≠ j := fun h => p (h ▸ i.prop)
      rw [← r.unused v.up m.up (fun i => P.equalExcept j x i (ne i)) (fun i => w i (ne i)),
          ← k.unused v.up m.up (fun i => P.equalExcept j x i (ne i)) (fun i => w i (ne i)),
          ih v]

lemma compatibility_var (i : Fin n) : Compatibility Q W (.var t i) (fun _ _ u => u i) where
  finiteTransport h := (Q.var i h).symm
  unused _ _ _ w := w ⟨i, rfl⟩
  change j _ _ _ _ _ _ _ _ _ _ p z := by
    obtain rfl : j = ⟨i, rfl⟩ := Subtype.ext j.prop
    rw [transportHom_var W _ p]; exact z

section Group
variable {B : ∀ i, StationaryOp v (t i)} {g : ∀ i, EvaluationRule S X v (t i)}
  (hg : ∀ i, PartialCompatibility Q W (B i) Finset.univ (g i))
  (sep : DisjointSupports fun i => (B i).dom)
include hg

lemma grouped_up {x e u} (h : E.Up False x e u) :
    E.Up False (fun i => (B i).join x) (S.push e (castList B sep)) (fun i => g i x e u) where
  hasFiniteFibers _ := Term.hasFiniteFibers_false _
  leg i := by rw [slotVal_castList]; exact (hg i).isoFromTo (finiteOff_univ h)

lemma compatibility_sub (r : Compatibility Q W A f) :
    Compatibility Q W (A.sub B sep) (fun x e u =>
      f (fun i => (B i).join x) (S.push e (castList B sep)) (fun i => g i x e u)) where
  finiteTransport h := by
    rw [Q.sub _ _ _ h, funext (fun i => (hg i).finiteTransport h), r.finiteTransport (Q.up B sep h)]
  unused h k c w :=
    r.unused (grouped_up hg sep h) (grouped_up hg sep k)
      (fun i => join_congr _ (fun j => c (A.inc B sep i j)))
      (fun i => (hg i).compatibility.unused h k (fun j => c (A.inc B sep i j)) (fun j => w (A.inc B sep i j)))
  change index x y e u v h k c w z p mz := by
    obtain ⟨⟨i, j⟩, eidx⟩ := (A.inc_split B sep).2 index
    change A.inc B sep i j = index at eidx
    subst index
    change EqualExcept j.val x y at c
    have step := (hg i).compatibility.change j h k c w p mz
    have other (l) (ne : l ≠ i.val) (q : (B l).dom) : q.val ≠ j.val :=
      fun eq => ne (sep q.prop (eq.symm ▸ j.prop))
    rw [transportHom_sub W A i B sep j c p]
    exact r.change i (grouped_up hg sep h) (grouped_up hg sep k)
      (fun l ne => join_congr _ (fun q => c q (other l ne q)))
      (fun l ne => (hg l).compatibility.unused h k
        (fun q => c q (other l ne q)) (fun q => w q (other l ne q)))
      (transportHom_at W (B i) j c z) step

end Group

def Extends (Q : OperationEvaluation E True) (V : OperationEvaluation E False) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)}
    (A : StationaryOp t s) {x e u} (_h : E.Up True x e u),
    V.opIso A x e u = Q.opIso A x e u

theorem unrestrictedEvaluation (d : Dense E) (valid : Q.Valid W.toContextAction) :
    ∃ V : OperationEvaluation E False, Extends Q V ∧ V.Valid W.toContextAction := by
  have goal {M : Manifold.Collars.CollaredPiece 2} {n : ℕ}
      {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)} (A : StationaryOp t s) :=
    exists_partialCompatibility d valid A Finset.univ
  choose a ha using @goal
  let V : OperationEvaluation E False :=
    { opIso := a
      isoFromTo := fun A _ _ _ h => (ha A).isoFromTo (finiteOff_univ h)
      var := fun i _ _ _ h =>
        Compatibility.unique d (ha (.var _ i)).compatibility (compatibility_var i) h
      sub := fun A B sep _ _ _ h =>
        Compatibility.unique d (ha (A.sub B sep)).compatibility
          (compatibility_sub (fun i => ha (B i)) sep (ha A).compatibility) h
      stable := fun A _ b _ _ h k => (ha A).stable b (finiteOff_univ h) (finiteOff_univ k) }
  refine ⟨V, fun A => (ha A).finiteTransport, ?_⟩
  intro _ _ _ _ _ A x y i r b u v h k g z p
  have m := (ha A).move i r b (finiteOff_univ h) (finiteOff_univ k) g p
  rw [transportHom, mapBundled_put] at m
  exact m

lemma extension_valid {D : RestrictedTransport E.interpretation True}
    {H : RestrictedTransport E.interpretation False}
    (p : D.Extends H) (q : Q.Valid D.toContextAction) : Q.Valid H.toContextAction := by
  intro _ _ _ _ _ A x y i r b u v h k g z m
  have e : GrassmannH.map (H.act (x := x i) (y := y i) (A.partialContext x i)) z =
      GrassmannH.map (D.act (x := x i) (y := y i) (A.partialContext x i)) z := by
    apply Grassmann.ext; intro tag
    let w := Grassmann.coeff tag z
    exact Interpretation.arrow_injective (C := E.interpretation) _ _
      (p.action (A.partialContext x i) (E.interpretation.arrow (x i) (y i) w)
        (A.partialContext_hasFiniteFibers h.hasFiniteFibers i) ⟨h.hasFiniteFibers i, k.hasFiniteFibers i⟩).symm
  rw [e]
  exact q A i r b h k g z m

end

end OAI.Geometry.Skein.WeightedTangle.Realization.ExtendEvaluation
