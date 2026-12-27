module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Cech
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.BitCech

/-!
# Pass a Ticket to a literal path Čech diagram

1. Transport the presentation from the path space to the dual reader via trace duality,
   then to the dual H⁰ on the Čech model.
2. Lay out the model by a spec diagram recognized as a path Čech diagram.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open CategoryTheory BSD.Plate BSDSpec.RegImage
open P6.PathMark Function

namespace CechPass

/-! ## Transport of the presentation -/

variable {d : ℕ} {U : Cord meshQ} {p : U.space →ₗ[ℚ] ℚ}

private theorem traceIso {A B C : Cord meshQ} {pair} (e : B.Duel C pair)
    (g : A.space →ₗ[ℚ] B.space) (hg : A.HomQ B g) (bg : Bijective g) :
    ∃ t, A.dual.OverQ C t := by
  have i := e.pair.flip.curry
  let j := LinearEquiv.ofBijective g bg
  let k := LinearEquiv.ofBijective _ (e.right ())
  let u := k.trans j.dualMap
  have hu : C.OverQ A.dual u := hg.dualMap.comp i
  exact ⟨u.symm, hu.symm⟩

variable {D : Dia (QP ℚ)}

private theorem transport (T : Ticket U p d) (h : Surjective T.t)
    (f : (Bar.Reader.std T.x T.y).W d ⟶ᵈ D)
    (b : Bijective ((f.pt (arch (placeQ ()))).B ℚ)) :
    ∃ t, (D.cordNQ 0).dual.HomQ U t ∧ Surjective t := by
  let S := Bar.Reader.std T.x T.y
  let r := arch (placeQ ())
  let F := (f.pt r).B ℚ
  let J := Cord.into ((D.pt r).B ℚ) 0
  have w : (((S.W d).pt r).B ℚ).Single 0 :=
    (S.ends r).single ℚ (Bar.rose T.X r) d
  have j : Bijective J :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, w.of_injective F b.1 x⟩, rfl⟩⟩
  obtain ⟨e, he⟩ := traceIso (A := D.cordNQ 0) (S.duel placeQ d)
    (F.overQ.comp J) ((f.cord_B _).comp (D.cord_incl placeQ 0)) (b.comp j)
  exact ⟨T.t.comp e.toLinearMap, T.hom.comp he, h.comp e.surjective⟩

/-! ## Layout of a diagram -/

private def Row {A : Type*} (P : A → Prop) (w : Word A) : Prop :=
    ∃ (E : Type) (_ : Fintype E) (t : E → A) (c : E → ℤ), (∀ e, P (t e)) ∧
      ∀ {M : Type} [AddCommGroup M] (f : A → M), w.run f = ∑ e, c e • f (t e)

private theorem row {A : Type*} {P : A → Prop} {w : Word A} (h : w.All P) :
    Row P w := by
  refine h.induction ?_ ?_ ?_ ?_
  · intro a ha
    exact ⟨Unit, inferInstance, fun _ => a, fun _ => 1, fun _ => ha, by intros; simp⟩
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun e => e.elim, by intros; simp⟩
  · rintro _ _ ⟨E,_,t,c,h,r⟩ ⟨E',_,t',c',h',r'⟩
    refine ⟨E ⊕ E', inferInstance, Sum.elim t t', Sum.elim c c', ?_, ?_⟩
    · rintro (e|e)
      · exact h e
      · exact h' e
    · intros; rw [Fintype.sum_sum_type, Word.run_add, r, r']
      rfl
  · rintro _ ⟨E,_,t,c,h,r⟩
    refine ⟨E, inferInstance, t, fun e => -c e, h, ?_⟩
    intros; rw [Word.run_neg, r]; simp

private theorem lay (P : (i : D.I) → (Σ j, D.X i ⟶ D.X j) → Prop)
    (h : ∀ i, (D.δ i).All (P i)) :
    ∃ L : Layout D, ∀ i e, P i ⟨L.dst i e, unspaceQPHom (L.arrow i e)⟩ := by
  choose E edges t c ht run using fun i => row (h i)
  exact ⟨{
    fin := Fintype.ofFinite _
    E := E
    edges := edges
    dst i e := (t i e).1
    c := c
    arrow i e := spaceHom (t i e).2.hom
    run := run
  }, ht⟩

open Classical PathDiagram

private theorem entry_eq (L : Layout D) (i j : D.I) :
    entry L.diagram i j = Bar.Bits.inc D i j := by
  unfold Bar.Bits.inc entry
  rw [L.run]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (if L.dst i e = j then L.c i e else 0) =
    L.c i e • (if L.dst i e = j then 1 else 0)
  split <;> simp

private theorem cut {A : Type*} {I : Type} [Fintype I] (u : A → I) (g : I → ℤ)
    (w : Word A) :
    ∑ j, (w.run fun a => if u a = j then (1 : ℤ) else 0) * g j =
      w.run (fun a => g (u a)) := by
  induction w using Word.induction_on with
  | single => simp
  | zero => simp
  | add _ _ h h' => simp [add_mul, Finset.sum_add_distrib, h, h']
  | neg _ h => simp [neg_mul, h]

private theorem square [Fintype D.I] (i k : D.I) :
    ∑ j, Bar.Bits.inc D i j * Bar.Bits.inc D j k = 0 := by
  refine (cut Sigma.fst (fun j => Bar.Bits.inc D j k) (D.δ i)).trans ?_
  change ((D.δ ≫ₘ D.δ) i).run (fun a => if a.1 = k then 1 else 0) = (0 : ℤ)
  rw [D.δδ]
  rfl

/-! ## Recognition -/

private theorem recognition
    {X : QP ℚ} [X.AffCurve] {x y : X.Seat} (apart : x ≠ y)
    (C : Bar.Bits.Cech d D x y) :
    ∃ L : Layout D, PathDiagram d L.diagram := by
  obtain ⟨L, hL⟩ := lay _ C.compat
  refine ⟨L, ⟨{
    X := spaceQP X
    curve := ⟨spaceModel X.space.model, ?_, ?_, ?_⟩
    a := spaceHom x.hom
    z := spaceHom y.hom
    apart := fun h => apart (congrArg unspaceQPHom h)
    slot := C.bit
    grade := C.degree
    incidence := fun i j => by rw [entry_eq]; exact C.signed i j
    vanishing := fun i j => by rw [entry_eq]; exact C.zero i j
    square := ?_
    coord := fun i k => spaceHom (C.coord i k).hom
    tuples := ?_
    compat := ?_
  }⟩⟩
  · exact Common.Sch.IsAffineCurve.affine (X := X.space)
  · exact Common.Sch.IsAffineCurve.smoothDim (X := X.space)
  · exact Common.Sch.IsAffineCurve.connected (X := X.space)
  · intro i k
    simp only [entry_eq]
    exact @square D L.fin i k
  · intro i S _ r
    refine ⟨fun t _ => C.tuple i r t, ?_, ?_⟩
    · intro t _ t' _ h
      exact (C.fill i r _ (C.tuple i r t')).unique (congrFun h) (fun _ => rfl)
    · intro z hz
      obtain ⟨t, ht, -⟩ := C.fill i r z hz
      exact ⟨t, Set.mem_univ _, funext ht⟩
  · intro i e k
    exact congrArg (fun g => spaceHom g.hom) (hL i e k)

/-! ## Conclusion -/

public theorem cechPass (T : Ticket U p d) (h : Surjective T.t) :
    ∃ (D : Dia (QP ℚ)) (L : Layout D) (t : (D.cordNQ 0).dual.space →ₗ[ℚ] U.space),
      PathDiagram d L.diagram ∧ (D.cordNQ 0).dual.HomQ U t ∧ Surjective t := by
  obtain ⟨D, C, f, b⟩ := (Bar.Reader.std T.x T.y).cech T.apart d
  obtain ⟨L, hL⟩ := recognition T.apart C
  obtain ⟨t, ht⟩ := transport T h f (b _)
  exact ⟨D, L, t, hL, ht⟩

end CechPass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
